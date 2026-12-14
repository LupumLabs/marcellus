//! Boundary controls for the exact coalescing and fold classifiers.

#[path = "../verification/coalescing_ownership.rs"]
mod coalescing_ownership;

use coalescing_ownership::{FoldOwner, ShearProfile, ShearStratum, classify_fold, classify_shear};

#[test]
fn shear_strata_include_exact_events_and_both_base_endpoints() {
    use ShearStratum::{DoubleTouch, LeftCrossing, Negative, Outside, Positive, RightCrossing};
    let cases = [
        (i16::MIN, Outside, Outside),
        (-257, Outside, Outside),
        (-256, Positive, Positive),
        (-129, Positive, Positive),
        (-128, Positive, LeftCrossing),
        (-127, Positive, Negative),
        (0, DoubleTouch, Negative),
        (127, Positive, Negative),
        (128, Positive, RightCrossing),
        (129, Positive, Positive),
        (256, Positive, Positive),
        (257, Outside, Outside),
        (i16::MAX, Outside, Outside),
    ];
    for (x, touch, split) in cases {
        assert_eq!(classify_shear(ShearProfile::Touch, x), touch, "x={x}");
        assert_eq!(classify_shear(ShearProfile::Split, x), split, "x={x}");
    }
}

#[test]
fn fold_owns_inner_edges_and_excludes_outer_edges_and_gap() {
    use FoldOwner::{Connected, Lower, Outside, Upper};
    let cases = [
        (i16::MIN, 0, Outside),
        (0, 0, Outside),
        (1, 0, Connected),
        (1, -16, Outside),
        (1, 16, Outside),
        (192, 0, Connected),
        (193, 0, Outside),
        (193, -16, Lower),
        (193, 16, Upper),
        (256, -128, Lower),
        (256, 128, Upper),
        (256, -127, Outside),
        (256, 127, Outside),
        (256, -256, Outside),
        (256, 256, Outside),
        (257, 0, Outside),
        (256, i16::MIN, Outside),
        (256, i16::MAX, Outside),
        (i16::MAX, i16::MIN, Outside),
    ];
    for (x, z, owner) in cases {
        assert_eq!(classify_fold(x, z), owner, "x={x}, z={z}");
    }
}
