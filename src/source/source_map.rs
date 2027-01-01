//! SourceMap: owns source code and resolves spans to display location.
//!
//! Code is added via `add_code`, which assigns an immutable `SourceVersion`.
//! Each entry owns its optional display name and shared bytes; spans index into
//! those bytes directly and `locate(span)` computes line/col on demand from a
//! lazily-built line-offset index.

use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use super::{SourceVersion, Span};

#[derive(Debug, Clone)]
pub struct Code {
    pub name: Option<Arc<str>>,
    pub bytes: Arc<str>,
    /// Lazily computed on first `locate` for this file. Each entry is the
    /// byte offset of the start of a line; line 1 starts at byte 0.
    line_starts: OnceLock<Vec<u32>>,
}

impl Code {
    fn new(name: Option<Arc<str>>, bytes: Arc<str>) -> Self {
        Self {
            name,
            bytes,
            line_starts: OnceLock::new(),
        }
    }

    fn line_starts(&self) -> &[u32] {
        self.line_starts.get_or_init(|| {
            let mut v = vec![0u32];
            for (i, b) in self.bytes.as_bytes().iter().enumerate() {
                if *b == b'\n' {
                    let next = (i + 1) as u32;
                    if (next as usize) <= self.bytes.len() {
                        v.push(next);
                    }
                }
            }
            v
        })
    }
}

/// Characters in valid UTF-8 `bytes`: every byte that is not a continuation byte
/// starts one.
fn character_count(bytes: &[u8]) -> u32 {
    bytes.iter().filter(|b| (**b & 0xC0) != 0x80).count() as u32
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub source_version: SourceVersion,
    /// 1-based line number of `span.start`.
    pub line: u32,
    /// 1-based column at `span.start`, counted in characters from the start
    /// of the line. The renderer owns tab expansion.
    pub col: u32,
    /// Byte range `[start, end)` of the line containing `span.start`. Used
    /// by the renderer to extract the source snippet.
    pub line_start: u32,
    pub line_end: u32,
}

#[derive(Debug, Default, Clone)]
pub struct SourceMap {
    codes: Vec<Code>,
    /// The directory messages show file names relative to.
    working_directory: Option<PathBuf>,
}

impl SourceMap {
    #[cfg(test)]
    pub fn new() -> Self {
        Self::default()
    }

    /// The version of this exact name and text: the entry already holding
    /// them, or a new one. Submitting text that is already here therefore
    /// lowers to the same spans, and every fact built from them compares
    /// equal to the one already published.
    pub fn add_code<N>(&mut self, name: Option<N>, bytes: impl Into<Arc<str>>) -> SourceVersion
    where
        N: Into<String>,
    {
        let name = name.map(Into::into).map(Arc::<str>::from);
        let bytes = bytes.into();
        if let Some(index) = self
            .codes
            .iter()
            .position(|code| code.name == name && code.bytes == bytes)
        {
            return SourceVersion::from_index(index);
        }
        self.codes.push(Code::new(name, bytes));
        SourceVersion::from_index(self.codes.len() - 1)
    }

    pub fn code(&self, id: SourceVersion) -> &Code {
        &self.codes[id.index()]
    }

    pub fn name(&self, id: SourceVersion) -> Option<&str> {
        self.code(id).name.as_deref()
    }

    /// The name a message shows: a file under the working directory is named
    /// from there, and any other source by its own name.
    pub fn display_name(&self, id: SourceVersion) -> Option<&str> {
        let name = self.name(id)?;
        let shown = self
            .working_directory
            .as_ref()
            .and_then(|directory| Path::new(name).strip_prefix(directory).ok()?.to_str());
        Some(shown.unwrap_or(name))
    }

    pub fn set_working_directory(&mut self, directory: PathBuf) {
        self.working_directory = Some(directory);
    }

    pub(crate) fn code_count(&self) -> usize {
        self.codes.len()
    }

    /// Constructs provenance only after proving that its encoded version and
    /// byte range name an exact location in this source authority.
    pub(crate) fn checked_span(&self, version: u32, start: u32, end: u32) -> Option<Span> {
        if version == SourceVersion::NONE.as_u32() || end < start {
            return None;
        }
        let source_version = SourceVersion::from_encoded(version);
        let code = self.codes.get(source_version.index())?;
        (end as usize <= code.bytes.len()).then(|| Span::new(source_version, start, end))
    }

    /// The span of the text on 1-based `line` of `version`, from its first
    /// non-blank character to its end; `None` when the file has no such line.
    pub fn line_span(&self, version: SourceVersion, line: u32) -> Option<Span> {
        let code = self.code(version);
        let starts = code.line_starts();
        let start = *starts.get(usize::try_from(line).ok()?.checked_sub(1)?)?;
        let end = starts.get(line as usize).copied().unwrap_or(code.bytes.len() as u32);
        let text = &code.bytes[start as usize..end as usize];
        let text = text.trim_end_matches(['\n', '\r']);
        let indent = text.len() - text.trim_start().len();
        Some(Span::new(version, start + indent as u32, start + text.len() as u32))
    }

    /// Returns the location of `span.start`. Panics on DUMMY spans —
    /// callers are responsible for the is_dummy guard.
    pub fn locate(&self, span: Span) -> Location {
        assert!(!span.is_dummy(), "SourceMap::locate on DUMMY span");
        let f = self.code(span.source_version);
        let starts = f.line_starts();
        let off = span.start;
        let idx = match starts.binary_search(&off) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        let line_start = starts[idx];
        let line_end = starts.get(idx + 1).copied().unwrap_or(f.bytes.len() as u32);
        let line_end = if line_end > line_start && f.bytes.as_bytes().get((line_end - 1) as usize) == Some(&b'\n') {
            line_end - 1
        } else {
            line_end
        };
        Location {
            source_version: span.source_version,
            line: (idx + 1) as u32,
            col: character_count(&f.bytes.as_bytes()[line_start as usize..off as usize]) + 1,
            line_start,
            line_end,
        }
    }
}

#[cfg(test)]
#[path = "source_map_test.rs"]
mod source_map_test;
