//! Unified fixtures2 frontmatter.
//!
//! A fixtures2 source file may open with a comment-delimited block:
//!
//! ```text
//! #---
//! # purpose: closure call stays indirect
//! # root: main/0
//! # assert.metric.semantic.callsites: 2
//! # assert.edge: main/0[] | @66-71 | closure | main/0::lambda[@14-33]/1
//! # snapshot.call_edges: call_edges
//! #---
//! ```
//!
//! The language parser ignores the block as ordinary comments. Fixtures2
//! harnesses read it directly from raw source so one file remains the authority
//! for behavioural matrix metadata and compiler-shape contracts.

use std::fmt;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FixtureMetadata {
    pub purpose: Option<String>,
    pub matrix: FixtureMatrixMetadata,
    pub compiler: FixtureCompilerMetadata,
}

impl FixtureMetadata {
    pub fn participates_in_compiler_contracts(&self) -> bool {
        self.compiler.root.is_some()
            || !self.compiler.metric_assertions.is_empty()
            || !self.compiler.edge_assertions.is_empty()
            || self.compiler.call_edge_snapshot.is_some()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FixtureMatrixMetadata {
    pub kind: Option<FixtureKind>,
    pub expect: Option<FixtureExpect>,
    pub diagnostic_code: Option<String>,
    pub defer: Option<String>,
    pub path_deferrals: Vec<PathDeferral>,
    pub oracle: Option<String>,
    /// The `oracle.stamp` the header records: 16 lowercase hex digits, the
    /// value [`oracle_stamp`] computed when the oracle pair was last verified
    /// against Elixir. Present only alongside `oracle`.
    pub oracle_stamp: Option<String>,
    /// The program's command line: the tokens after the source path.
    pub args: Vec<String>,
    /// The counters the program is run counting, by the names `--count` takes,
    /// each given by its own `count` line. A fixture that reads a counter
    /// names it; the harness refuses a name `--count` does not know.
    pub count: Vec<String>,
    pub path_timeouts: Vec<PathTimeout>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FixtureKind {
    Run,
    Test,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FixtureExpect {
    Success,
    Abort,
    Diagnostic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FixtureMatrixPath {
    Run,
    Interp,
    Build,
}

impl FixtureMatrixPath {
    pub const ALL: [Self; 3] = [Self::Run, Self::Interp, Self::Build];

    pub fn id(self) -> &'static str {
        match self {
            Self::Run => "run",
            Self::Interp => "interp",
            Self::Build => "build",
        }
    }

    fn from_frontmatter_id(value: &str, line_no: usize, key: &str) -> Result<Self, FixtureMetadataError> {
        match value {
            "run" => Ok(Self::Run),
            "interp" => Ok(Self::Interp),
            "build" => Ok(Self::Build),
            _ => Err(FixtureMetadataError::new(
                line_no,
                format!("`{key}` must name `run`, `interp`, or `build`, got `{value}`"),
            )),
        }
    }

    fn from_filename_char(value: char, line_no: usize, stem: &str) -> Result<Self, FixtureMetadataError> {
        match value {
            'j' => Ok(Self::Run),
            'i' => Ok(Self::Interp),
            'a' => Ok(Self::Build),
            _ => Err(FixtureMetadataError::new(
                line_no,
                format!("fixture filename `{stem}` uses unknown route code `{value}`; expected only `i`, `j`, or `a`"),
            )),
        }
    }
}

impl fmt::Display for FixtureMatrixPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.id())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathTimeout {
    pub path: FixtureMatrixPath,
    pub seconds: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathDeferral {
    pub path: FixtureMatrixPath,
    pub rationale: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FixtureCompilerMetadata {
    pub root: Option<FixtureRoot>,
    pub metric_assertions: Vec<MetricAssertion>,
    pub edge_assertions: Vec<EdgeAssertion>,
    pub call_edge_snapshot: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixtureRoot {
    pub name: String,
    pub arity: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetricAssertion {
    pub name: String,
    pub expected: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeAssertion {
    pub caller: String,
    pub callsite: String,
    pub dispatch: String,
    pub target: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixtureMetadataError {
    line: usize,
    message: String,
}

impl FixtureMetadataError {
    fn new(line: usize, message: impl Into<String>) -> Self {
        Self {
            line,
            message: message.into(),
        }
    }
}

impl fmt::Display for FixtureMetadataError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fixture metadata line {}: {}", self.line, self.message)
    }
}

pub fn parse_fixture_metadata(source: &str) -> Result<Option<FixtureMetadata>, FixtureMetadataError> {
    let mut lines = source.lines().enumerate();
    let Some((first_line_idx, first_line)) = lines.next() else {
        return Ok(None);
    };
    if first_line.trim() != "#---" {
        return Ok(None);
    }

    let mut metadata = FixtureMetadata::default();
    let mut closed = false;
    for (line_idx, raw_line) in lines {
        let line_no = line_idx + 1;
        if raw_line.trim() == "#---" {
            closed = true;
            break;
        }
        let Some(comment) = raw_line.strip_prefix('#') else {
            return Err(FixtureMetadataError::new(
                line_no,
                "frontmatter lines must start with `#` comment syntax",
            ));
        };
        let line = comment.trim_start();
        if line.is_empty() {
            continue;
        }
        let Some((raw_key, raw_value)) = line.split_once(':') else {
            return Err(FixtureMetadataError::new(
                line_no,
                "expected `key: value` inside fixtures2 frontmatter",
            ));
        };
        let key = raw_key.trim();
        let value = raw_value.trim();
        if value.is_empty() {
            return Err(FixtureMetadataError::new(line_no, format!("`{key}` requires a value")));
        }
        match key {
            "purpose" => set_singleton(&mut metadata.purpose, unquote(value).to_string(), line_no, key)?,
            "kind" => {
                set_singleton(
                    &mut metadata.matrix.kind,
                    parse_kind(unquote(value), line_no)?,
                    line_no,
                    key,
                )?;
            }
            "expect" => {
                set_singleton(
                    &mut metadata.matrix.expect,
                    parse_expect(unquote(value), line_no)?,
                    line_no,
                    key,
                )?;
            }
            "diagnostic.code" => {
                set_singleton(
                    &mut metadata.matrix.diagnostic_code,
                    unquote(value).to_string(),
                    line_no,
                    key,
                )?;
            }
            "defer" => set_singleton(&mut metadata.matrix.defer, unquote(value).to_string(), line_no, key)?,
            "oracle" => set_singleton(&mut metadata.matrix.oracle, unquote(value).to_string(), line_no, key)?,
            "oracle.stamp" => set_singleton(
                &mut metadata.matrix.oracle_stamp,
                parse_oracle_stamp(unquote(value), line_no)?,
                line_no,
                key,
            )?,
            "args" => {
                if !metadata.matrix.args.is_empty() {
                    return Err(FixtureMetadataError::new(line_no, "`args` may only appear once"));
                }
                metadata.matrix.args = parse_args(value, line_no)?;
            }
            "count" => {
                let name = unquote(value).to_string();
                if metadata.matrix.count.contains(&name) {
                    return Err(FixtureMetadataError::new(
                        line_no,
                        format!("`count: {name}` may only appear once"),
                    ));
                }
                metadata.matrix.count.push(name);
            }
            "root" => set_singleton(&mut metadata.compiler.root, parse_root(value, line_no)?, line_no, key)?,
            "assert.edge" => metadata
                .compiler
                .edge_assertions
                .push(parse_edge_assertion(value, line_no)?),
            "snapshot.call_edges" => {
                set_singleton(
                    &mut metadata.compiler.call_edge_snapshot,
                    unquote(value).to_string(),
                    line_no,
                    key,
                )?;
            }
            _ if key.starts_with("assert.metric.") => metadata.compiler.metric_assertions.push(MetricAssertion {
                name: key["assert.metric.".len()..].to_string(),
                expected: parse_u64(value, line_no, key)?,
            }),
            _ if key.starts_with("defer.") => {
                metadata
                    .matrix
                    .path_deferrals
                    .push(parse_path_deferral(unquote(value), line_no, key)?)
            }
            _ if key.starts_with("timeout.") => metadata.matrix.path_timeouts.push(parse_timeout(value, line_no, key)?),
            _ => {
                return Err(FixtureMetadataError::new(
                    line_no,
                    format!("unknown fixtures2 frontmatter key `{key}`"),
                ));
            }
        }
    }

    if !closed {
        return Err(FixtureMetadataError::new(
            first_line_idx + 1,
            "fixtures2 frontmatter block is missing its closing `#---`",
        ));
    }

    if metadata.matrix.oracle_stamp.is_some() && metadata.matrix.oracle.is_none() {
        return Err(FixtureMetadataError::new(
            first_line_idx + 1,
            "`oracle.stamp` requires `oracle`",
        ));
    }

    Ok(Some(metadata))
}

const FNV1A_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A_PRIME: u64 = 0x0000_0100_0000_01b3;

fn fnv1a(hash: u64, bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .fold(hash, |hash, byte| (hash ^ u64::from(*byte)).wrapping_mul(FNV1A_PRIME))
}

/// The stamp of an oracle pair: 64-bit FNV-1a, as 16 lowercase hex digits,
/// over the oracle source bytes, a 0 byte, the golden bytes (empty when the
/// golden is absent), a 0 byte, and then each argument followed by a 0 byte.
/// The arguments are the exact tokens handed to `elixir` after the script
/// path. The stamp detects that the pair changed since Elixir last confirmed
/// it; it is not a security boundary.
pub fn oracle_stamp(oracle_source: &[u8], golden: &[u8], args: &[String]) -> String {
    let mut hash = fnv1a(FNV1A_OFFSET_BASIS, oracle_source);
    hash = fnv1a(hash, &[0]);
    hash = fnv1a(hash, golden);
    hash = fnv1a(hash, &[0]);
    for arg in args {
        hash = fnv1a(hash, arg.as_bytes());
        hash = fnv1a(hash, &[0]);
    }
    format!("{hash:016x}")
}

/// Returns `source` without its `oracle.stamp` line: the bytes a fixture that
/// is its own oracle hashes, since a stamp cannot hash itself. Every other byte
/// is untouched.
pub fn without_oracle_stamp(source: &str) -> Result<String, FixtureMetadataError> {
    let frontmatter_len = fixture_frontmatter_prefix_bytes(source)?
        .ok_or_else(|| FixtureMetadataError::new(1, "fixture has no frontmatter block"))?
        as usize;
    let (frontmatter, body) = source.split_at(frontmatter_len);
    let mut out = String::with_capacity(source.len());
    for line in frontmatter.split_inclusive('\n') {
        if frontmatter_key(line) != Some("oracle.stamp") {
            out.push_str(line);
        }
    }
    out.push_str(body);
    Ok(out)
}

/// Returns `source` with its frontmatter recording `stamp`: any existing
/// `oracle.stamp` line is dropped and the new one is written directly after the
/// `oracle` line. Every byte outside the frontmatter is untouched.
pub fn with_oracle_stamp(source: &str, stamp: &str) -> Result<String, FixtureMetadataError> {
    let frontmatter_len = fixture_frontmatter_prefix_bytes(source)?
        .ok_or_else(|| FixtureMetadataError::new(1, "fixture has no frontmatter block"))?
        as usize;
    let (frontmatter, body) = source.split_at(frontmatter_len);
    let mut out = String::with_capacity(source.len() + stamp.len() + 20);
    let mut stamped = false;
    for line in frontmatter.split_inclusive('\n') {
        match frontmatter_key(line) {
            Some("oracle.stamp") => {}
            Some("oracle") => {
                out.push_str(line);
                out.push_str(&format!("# oracle.stamp: {stamp}\n"));
                stamped = true;
            }
            _ => out.push_str(line),
        }
    }
    if !stamped {
        return Err(FixtureMetadataError::new(1, "`oracle.stamp` requires `oracle`"));
    }
    out.push_str(body);
    Ok(out)
}

fn frontmatter_key(line: &str) -> Option<&str> {
    let (key, _) = line.strip_prefix('#')?.split_once(':')?;
    Some(key.trim())
}

fn parse_oracle_stamp(value: &str, line_no: usize) -> Result<String, FixtureMetadataError> {
    let is_stamp = value.len() == 16 && value.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    if !is_stamp {
        return Err(FixtureMetadataError::new(
            line_no,
            format!("`oracle.stamp` must be 16 lowercase hex digits, got `{value}`"),
        ));
    }
    Ok(value.to_string())
}

pub fn fixture_frontmatter_prefix_bytes(source: &str) -> Result<Option<u32>, FixtureMetadataError> {
    if !source.starts_with("#---") {
        return Ok(None);
    }
    let mut consumed = 0usize;
    for (line_idx, line) in source.split_inclusive('\n').enumerate() {
        consumed += line.len();
        if line.trim() == "#---" && line_idx > 0 {
            return Ok(Some(consumed as u32));
        }
    }
    Err(FixtureMetadataError::new(
        1,
        "fixtures2 frontmatter block is missing its closing `#---`",
    ))
}

fn set_singleton<T>(slot: &mut Option<T>, value: T, line_no: usize, key: &str) -> Result<(), FixtureMetadataError> {
    if slot.is_some() {
        return Err(FixtureMetadataError::new(
            line_no,
            format!("`{key}` may only appear once"),
        ));
    }
    *slot = Some(value);
    Ok(())
}

fn unquote(value: &str) -> &str {
    let value = value.trim();
    if value.len() >= 2 && value.starts_with('"') && value.ends_with('"') {
        &value[1..value.len() - 1]
    } else {
        value
    }
}

/// Splits a command line on whitespace outside double quotes. A quoted token
/// keeps its spaces and may be empty; there are no escapes.
fn parse_args(value: &str, line_no: usize) -> Result<Vec<String>, FixtureMetadataError> {
    let mut args = Vec::new();
    let mut current = String::new();
    let mut started = false;
    let mut quoted = false;
    for ch in value.chars() {
        match ch {
            '"' => {
                quoted = !quoted;
                started = true;
            }
            ch if ch.is_whitespace() && !quoted => {
                if started {
                    args.push(std::mem::take(&mut current));
                    started = false;
                }
            }
            ch => {
                current.push(ch);
                started = true;
            }
        }
    }
    if quoted {
        return Err(FixtureMetadataError::new(
            line_no,
            "`args` has an unterminated double quote",
        ));
    }
    if started {
        args.push(current);
    }
    Ok(args)
}

fn parse_kind(value: &str, line_no: usize) -> Result<FixtureKind, FixtureMetadataError> {
    match value {
        "run" => Ok(FixtureKind::Run),
        "test" => Ok(FixtureKind::Test),
        _ => Err(FixtureMetadataError::new(
            line_no,
            format!("`kind` expects `run` or `test`, got `{value}`"),
        )),
    }
}

fn parse_expect(value: &str, line_no: usize) -> Result<FixtureExpect, FixtureMetadataError> {
    match value {
        "success" => Ok(FixtureExpect::Success),
        "abort" => Ok(FixtureExpect::Abort),
        "diagnostic" => Ok(FixtureExpect::Diagnostic),
        _ => Err(FixtureMetadataError::new(
            line_no,
            format!("`expect` expects `success`, `abort`, or `diagnostic`, got `{value}`"),
        )),
    }
}

fn parse_timeout(value: &str, line_no: usize, key: &str) -> Result<PathTimeout, FixtureMetadataError> {
    let path = key
        .strip_prefix("timeout.")
        .and_then(|suffix| suffix.strip_suffix("_secs"))
        .ok_or_else(|| {
            FixtureMetadataError::new(
                line_no,
                format!("timeout key must look like `timeout.<path>_secs`, got `{key}`"),
            )
        })?;
    Ok(PathTimeout {
        path: FixtureMatrixPath::from_frontmatter_id(path, line_no, key)?,
        seconds: parse_u64(value, line_no, key)?,
    })
}

fn parse_path_deferral(value: &str, line_no: usize, key: &str) -> Result<PathDeferral, FixtureMetadataError> {
    let path = key.strip_prefix("defer.").ok_or_else(|| {
        FixtureMetadataError::new(line_no, format!("defer key must look like `defer.<path>`, got `{key}`"))
    })?;
    if path.is_empty() {
        return Err(FixtureMetadataError::new(
            line_no,
            "defer key must name a path after `defer.`",
        ));
    }
    Ok(PathDeferral {
        path: FixtureMatrixPath::from_frontmatter_id(path, line_no, key)?,
        rationale: value.to_string(),
    })
}

pub fn fixture_matrix_paths_from_filename(path: &Path) -> Result<Option<Vec<FixtureMatrixPath>>, FixtureMetadataError> {
    let Some(stem) = path.file_stem().and_then(|stem| stem.to_str()) else {
        return Ok(None);
    };
    let route_stem = stem
        .split_once('_')
        .filter(|(prefix, _)| !prefix.is_empty() && prefix.chars().all(|ch| ch.is_ascii_digit()))
        .map(|(_, tail)| tail)
        .unwrap_or(stem);
    let route_token = route_stem
        .split_once('-')
        .map(|(token, _)| token)
        .filter(|token| !token.is_empty() && token.len() <= FixtureMatrixPath::ALL.len());
    let Some(route_token) = route_token else {
        return Ok(None);
    };

    let mut seen = Vec::new();
    for code in route_token.chars() {
        let path = FixtureMatrixPath::from_filename_char(code, 1, stem)?;
        if seen.contains(&path) {
            return Err(FixtureMetadataError::new(
                1,
                format!("fixture filename `{stem}` repeats route code `{code}`"),
            ));
        }
        seen.push(path);
    }
    if seen.is_empty() {
        return Ok(None);
    }

    Ok(Some(
        FixtureMatrixPath::ALL
            .into_iter()
            .filter(|candidate| seen.contains(candidate))
            .collect(),
    ))
}

fn parse_root(value: &str, line_no: usize) -> Result<FixtureRoot, FixtureMetadataError> {
    let Some((name, raw_arity)) = value.split_once('/') else {
        return Err(FixtureMetadataError::new(line_no, "root must look like `name/arity`"));
    };
    if name.trim().is_empty() {
        return Err(FixtureMetadataError::new(line_no, "root name may not be empty"));
    }
    Ok(FixtureRoot {
        name: name.trim().to_string(),
        arity: parse_usize(raw_arity.trim(), line_no, "root")?,
    })
}

fn parse_edge_assertion(value: &str, line_no: usize) -> Result<EdgeAssertion, FixtureMetadataError> {
    let parts = value.split('|').map(str::trim).collect::<Vec<_>>();
    if parts.len() != 4 || parts.iter().any(|part| part.is_empty()) {
        return Err(FixtureMetadataError::new(
            line_no,
            "edge assertion must look like `caller | callsite | dispatch | target`",
        ));
    }
    Ok(EdgeAssertion {
        caller: parts[0].to_string(),
        callsite: parts[1].to_string(),
        dispatch: parts[2].to_string(),
        target: parts[3].to_string(),
    })
}

fn parse_u64(value: &str, line_no: usize, key: &str) -> Result<u64, FixtureMetadataError> {
    value
        .parse::<u64>()
        .map_err(|_| FixtureMetadataError::new(line_no, format!("`{key}` expects an unsigned integer, got `{value}`")))
}

fn parse_usize(value: &str, line_no: usize, key: &str) -> Result<usize, FixtureMetadataError> {
    value
        .parse::<usize>()
        .map_err(|_| FixtureMetadataError::new(line_no, format!("`{key}` expects an unsigned integer, got `{value}`")))
}

#[cfg(test)]
mod lib_test;
