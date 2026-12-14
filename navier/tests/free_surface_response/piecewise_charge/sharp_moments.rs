//! The erfc moment words against the proved table (Lean
//! `ErfcShape.MomentTableRows`). The kernel and proposer use the same
//! moment words, so the row passes with equality on the
//! benchmark basis; a word one ulp inside the table refuses, on the matrix
//! route after the box rows and at atlas construction before any node.
use super::definite::empty_box;
use super::sharp::{lowered, raised};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::DefiniteCandidatesV1;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;

/// `n / 2^e`.
fn tabled(n: u64, e: u32) -> Q {
    Q::new(BigInt::from(n), BigInt::from(1) << e)
}

#[test]
fn moment_table_is_the_proposer_words() {
    let moments = &MODEL_10.basis.premises.moments;
    for k in 0..81 {
        for m in 0..3 {
            let (nl, el, nh, eh) = ERFC_MOMENT_WORDS[3 * k + m];
            assert_eq!(value(moments[k][m].lower), tabled(nl, el), "lower {k} {m}");
            assert_eq!(value(moments[k][m].upper), tabled(nh, eh), "upper {k} {m}");
        }
    }
}

fn atlas_refusal(basis: &SharpBasisV1) -> AtlasRefusal {
    let words = AtlasNodeWordsV1 {
        lambda: 0,
        norm: 0,
        top: 0,
    };
    let empty = *empty_box::<81>();
    let boxes: Box<[_; ATLAS_NODES]> = vec![empty; ATLAS_NODES]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let factor = DefiniteCandidatesV1::<81> {
        multipliers: [[navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::ComplexWordsV1::ZERO; 81]; 81],
        pivots: [0; 81],
    };
    let factors: Box<[_; ATLAS_NODES]> = vec![factor; ATLAS_NODES]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    evaluate_atlas(basis, &[words; ATLAS_NODES], &boxes, &factors).expect_err("atlas accepted")
}

/// A word one ulp inside the table refuses with `MomentTable` at its node
/// and moment: at atlas construction before any node row, and on the matrix
/// route of a searched cell, whose box still encloses the narrower words.
#[test]
fn moment_table_row_refuses_a_word_inside_the_table() {
    let model = &*MODEL_10;
    // At the benchmark words the atlas passes the table and refuses its
    // first (empty) node.
    let r = atlas_refusal(&model.basis);
    assert!(
        matches!(r, AtlasRefusal::Node(SharpRefusal::Word { cell: 1, .. })),
        "{r:?}"
    );
    let s = search(model, 7);
    let p = &s.proposal;
    let mut cases = Vec::new();
    for (k, m) in [(40, 1), (80, 2), (1, 0)] {
        let mut raised_lower = model.basis;
        let interval = &mut raised_lower.premises.moments[k][m];
        interval.lower = raised(interval.lower);
        let mut lowered_upper = model.basis;
        let interval = &mut lowered_upper.premises.moments[k][m];
        interval.upper = lowered(interval.upper);
        cases.push((k, m, raised_lower));
        cases.push((k, m, lowered_upper));
    }
    for (k, m, basis) in &cases {
        let r = atlas_refusal(basis);
        assert!(
            matches!(r, AtlasRefusal::MomentTable { node, moment } if node == *k && moment == *m),
            "{r:?}"
        );
        let r = evaluate_sharp_cell(
            basis,
            &p.words,
            &p.matrix,
            &p.factor,
            SharpRateForm::Curvature,
        )
        .expect_err("a word inside the table accepted");
        assert!(
            matches!(r, SharpRefusal::MomentTable { node, moment } if node == *k && moment == *m),
            "{r:?}"
        );
    }
    let mut nan = model.basis;
    nan.premises.moments[3][2].upper = f64::NAN.to_bits();
    assert!(matches!(
        atlas_refusal(&nan),
        AtlasRefusal::Moment { node: 3, moment: 2 }
    ));
}
