//! Helpers the integration-test targets share. A target pulls this in with
//! `mod support;`.

use std::env::temp_dir;
use std::ffi::{CString, OsStr, OsString};
use std::fs::remove_dir_all;
use std::io::Error;
use std::ops::Deref;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};

/// A path alone in a new directory under the temp dir. Nothing is there yet,
/// because the system picks a free name as it makes the directory. Going out of
/// scope removes the directory with all it holds: the file or tree made
/// at the path, and what a build leaves beside it.
///
/// It is spelled physically, however `TMPDIR` is: fz names a source by its path
/// with every `..` resolved, so such a path is the name its output shows.
pub struct ScratchPath {
    directory: PathBuf,
    path: PathBuf,
}

impl ScratchPath {
    pub fn new(name: &str, suffix: &str) -> Self {
        let directory = new_directory();
        let path = directory.join(format!("{name}{suffix}"));
        Self { directory, path }
    }
}

fn new_directory() -> PathBuf {
    let template = temp_dir()
        .canonicalize()
        .expect("the temp dir exists")
        .join("fz_XXXXXX");
    let mut name = CString::new(template.as_os_str().as_bytes())
        .expect("the temp dir's name holds no NUL")
        .into_bytes_with_nul();
    // SAFETY: `name` is a writable, NUL-terminated buffer, and mkdtemp keeps
    // its length.
    let made = unsafe { libc::mkdtemp(name.as_mut_ptr().cast()) };
    assert!(
        !made.is_null(),
        "make a directory in the temp dir: {}",
        Error::last_os_error()
    );
    name.pop();
    PathBuf::from(OsString::from_vec(name))
}

impl Deref for ScratchPath {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.path
    }
}

impl AsRef<Path> for ScratchPath {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

impl AsRef<OsStr> for ScratchPath {
    fn as_ref(&self) -> &OsStr {
        self.path.as_os_str()
    }
}

impl Drop for ScratchPath {
    fn drop(&mut self) {
        let _ = remove_dir_all(&self.directory);
    }
}
