//! Helpers the integration-test targets share. A target pulls this in with
//! `mod support;`.

use std::env::temp_dir;
use std::ffi::OsStr;
use std::fs::{remove_dir_all, remove_file};
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::process::id;
use std::sync::atomic::{AtomicU64, Ordering};

static NONCE: AtomicU64 = AtomicU64::new(0);

/// A path under the temp dir that is unique to this process and call, and that
/// is removed when it goes out of scope: a file, a directory tree, and the
/// object file a build leaves beside a binary. A test that panics or returns
/// early leaves nothing for a recycled pid to collide with.
///
/// It is spelled physically, however `TMPDIR` is: fz names a source by its path
/// with every `..` resolved, so such a path is the name its output shows.
pub struct ScratchPath(PathBuf);

impl ScratchPath {
    pub fn new(prefix: &str, suffix: &str) -> Self {
        let nonce = NONCE.fetch_add(1, Ordering::Relaxed);
        let directory = temp_dir().canonicalize().expect("the temp dir exists");
        Self(directory.join(format!("{}_{}_{}{}", prefix, id(), nonce, suffix)))
    }
}

impl Deref for ScratchPath {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl AsRef<Path> for ScratchPath {
    fn as_ref(&self) -> &Path {
        &self.0
    }
}

impl AsRef<OsStr> for ScratchPath {
    fn as_ref(&self) -> &OsStr {
        self.0.as_os_str()
    }
}

impl Drop for ScratchPath {
    fn drop(&mut self) {
        let _ = remove_dir_all(&self.0);
        let _ = remove_file(&self.0);
        let _ = remove_file(format!("{}.o", self.0.display()));
    }
}
