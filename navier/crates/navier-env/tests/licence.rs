//! A repository check. The manifest excludes this file from the package, since
//! the root licence it reads lies outside the package.

use std::fs;
use std::path::Path;

/// `navier-env` ships a regular copy of the root licence so packaging does not
/// rely on symlinks. The copy must not drift.
#[test]
fn licence_is_a_regular_copy_of_the_root_licence() {
    let package = Path::new(env!("CARGO_MANIFEST_DIR"));
    let copy = package.join("LICENSE");
    let kind = fs::symlink_metadata(&copy)
        .expect("navier-env licence")
        .file_type();
    assert!(
        kind.is_file(),
        "crates/navier-env/LICENSE is not a regular file"
    );
    let root = fs::read(package.join("../../LICENSE")).expect("root licence");
    assert!(
        fs::read(&copy).expect("navier-env licence") == root,
        "crates/navier-env/LICENSE differs from the root LICENSE"
    );
}
