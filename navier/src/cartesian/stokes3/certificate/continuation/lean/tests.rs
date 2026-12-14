use super::super::super::tests::{problem, r};
use super::super::{
    ContinuationRestart, ContinuationSubstep, ConvectionFactor, check_continuation_substep,
};
use super::*;

fn rows(count: usize) -> Vec<String> {
    (0..count).map(|i| format!("⟨{i}⟩")).collect()
}

fn tree(count: usize) -> String {
    Tree::new(0, count).list("q", true)
}

/// The chunk headers and the row count of each chunk.
fn chunks(text: &str) -> Vec<(String, usize)> {
    text.split("\n\n")
        .filter_map(|definition| {
            let (header, body) = definition.split_once('\n')?;
            header.ends_with('[').then_some(())?;
            Some((header.to_owned(), body.matches('⟨').count()))
        })
        .collect()
}

#[test]
fn chunks_hold_thirty_two_rows_and_the_tree_balances() {
    let cases: [(usize, &[usize], &str); 6] = [
        (1, &[1], "qc0"),
        (32, &[32], "qc0"),
        (33, &[32, 1], "qc0 ++ qc1"),
        (64, &[32, 32], "qc0 ++ qc1"),
        (65, &[32, 32, 1], "qc0 ++ (qc1 ++ qc2)"),
        (
            160,
            &[32, 32, 32, 32, 32],
            "(qc0 ++ qc1) ++ (qc2 ++ (qc3 ++ qc4))",
        ),
    ];
    for (count, sizes, expected) in cases {
        let text = record_text("q", &rows(count));
        let found = chunks(&text);
        assert_eq!(found.len(), sizes.len(), "{count} rows");
        for (k, ((header, rows), size)) in found.iter().zip(sizes).enumerate() {
            assert_eq!(*header, format!("noncomputable def qc{k} : List Row := ["));
            assert_eq!(rows, size, "{count} rows, chunk {k}");
        }
        assert!(text.ends_with(&format!(
            "\n\nnoncomputable def qRecord : List Row := {expected}\n"
        )));
        assert_eq!(tree(sizes.len()), expected);
    }
    assert_eq!(
        record_text("q", &rows(2)),
        "noncomputable def qc0 : List Row := [\n  ⟨0⟩,\n  ⟨1⟩]\n\n\
         noncomputable def qRecord : List Row := qc0\n"
    );
    assert_eq!(
        tree(8),
        "((qc0 ++ qc1) ++ (qc2 ++ qc3)) ++ ((qc4 ++ qc5) ++ (qc6 ++ qc7))"
    );
}

#[test]
fn junctions_are_post_order_and_distinct() {
    let mut five = String::new();
    Tree::new(0, 5).junctions("q", true, false, &mut five);
    assert_eq!(
        five,
        "theorem q_junction01 : junction qc0 qc1 = true := by decide +kernel\n\
         theorem q_junction34 : junction qc3 qc4 = true := by decide +kernel\n\
         theorem q_junction2 : junction qc2 (qc3 ++ qc4) = true := by decide +kernel\n\
         theorem q_junction : junction (qc0 ++ qc1) (qc2 ++ (qc3 ++ qc4)) = true := by\n  \
         decide +kernel\n"
    );
    for count in [8, 12, 40] {
        let mut text = String::new();
        Tree::new(0, count).junctions("q", true, count > 10, &mut text);
        let mut names: Vec<&str> = text
            .lines()
            .filter_map(|line| line.strip_prefix("theorem "))
            .filter_map(|line| line.split(' ').next())
            .collect();
        assert_eq!(names.len(), count - 1);
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), count - 1, "{count} chunks");
    }
}

#[test]
fn numerals_are_reduced_with_positive_denominators() {
    assert_eq!(pair(&r(6, 8)), ("3".into(), "4".into()));
    assert_eq!(pair(&r(0, 7)), ("0".into(), "1".into()));
    assert_eq!(pair(&r(12, 4)), ("3".into(), "1".into()));
    let wide = CertificateRational::from_binary64(0.1_f64.to_bits()).unwrap();
    assert_eq!(
        pair(&wide),
        ("3602879701896397".into(), "36028797018963968".into())
    );
    assert_eq!(tuple(&r(1, 20)), "(1, 20)");
    assert_eq!(real(&r(1, 20)), "1 / 20");
    assert_eq!(real(&r(2, 2)), "1");
}

/// Two substeps of width `1/10` on `[0, 1/5]`.
fn chain() -> ContinuationChain {
    let step = |incoming, outgoing| ContinuationSubstep {
        width: r(1, 10),
        velocity: r(1, 10),
        derivative: r(1, 10),
        residual: r(1, 1000),
        incoming,
        barrier: r(1, 10),
        outgoing,
        rate: r(3, 10),
        exponential: r(10305, 10000),
        taylor_order: 8,
        convection: ConvectionFactor::unit(),
    };
    let records = [step(r(0, 1), r(1, 5000)), step(r(1, 5000), r(1, 2000))]
        .iter()
        .map(|operands| check_continuation_substep(&r(1, 20), operands).unwrap())
        .collect();
    let restart = ContinuationRestart {
        ceiling: r(1, 1),
        forcing: r(453, 250),
        ball: r(2, 1),
        step: r(1, 500),
        heat_integral: r(1, 5),
        euler_lower: r(2, 1),
    };
    let times = vec![r(0, 1), r(1, 10), r(1, 5)];
    ContinuationChain::new(&problem(), r(1, 50), 4, times, records, restart).unwrap()
}

#[test]
fn a_one_chunk_chain_emits_rows_and_statements() {
    let chain = chain();
    let row = |incoming: &str, outgoing: &str| {
        format!(
            "⟨1, 10, 1, 10, 1, 10, 1, 1000, {incoming}, 1, 10, {outgoing}, 3, 10, \
             2061, 2000, 1, 1, 8⟩"
        )
    };
    assert_eq!(
        chain.lean_record("t").unwrap(),
        format!(
            "noncomputable def tc0 : List Row := [\n  {},\n  {}]\n\n\
             noncomputable def tRecord : List Row := tc0\n",
            row("0, 1", "1, 5000"),
            row("1, 5000", "1, 2000")
        )
    );
    let statements = chain.lean_statements("t", &r(1, 1)).unwrap();
    assert!(statements.starts_with(
        "theorem tc0_ok : chunkOk (1, 20) tc0 = true := by decide +kernel\n\n\
         /-- The T record passes the chain check. -/\n"
    ));
    assert!(
        statements
            .contains("verifyChain_intro (by decide +kernel) (by decide +kernel)\n    tc0_ok\n")
    );
    assert!(statements.contains("theorem t_length : tRecord.length = 2 := by decide +kernel\n"));
    assert!(statements.contains("verifyCeiling_intro rfl\n    tc0_ceiling\n"));
    assert!(statements.contains("theorem t_unit : tRecord.all Row.unitC = true :=\n  tc0_unit\n"));
    assert!(statements.contains("qeq_sound (b := (1, 5)) pos (Nat.succ_pos 4)"));
    assert!(statements.ends_with(
        "    1 / 2000 := by\n  have last : tRecord.getLast?.map Row.r1 =\n      \
         some (1, 2000) := by decide +kernel\n  unfold terminal\n  rw [last]\n  norm_num [qval]\n"
    ));
    let region = chain.lean_region("t", &r(1, 1)).unwrap();
    assert!(region.starts_with("-- BEGIN T RECORD\nnoncomputable def tc0"));
    assert!(region.contains("tc0\n-- END T RECORD\n\ntheorem tc0_ok"));
    assert_eq!(
        chain.lean_statements("t", &r(-1, 1)),
        Err(CertificateRefusal::NegativeOperand)
    );
}

#[test]
fn a_ceiling_below_some_reach_is_refused() {
    let chain = chain();
    // `V + b = 1/5` on both substeps.
    assert!(chain.lean_statements("t", &r(1, 5)).is_ok());
    let below = r(199_999_999, 1_000_000_000);
    assert_eq!(
        chain.lean_statements("t", &below),
        Err(CertificateRefusal::CeilingExceeded { substep: 0 })
    );
    assert_eq!(
        chain.lean_region("t", &below),
        Err(CertificateRefusal::CeilingExceeded { substep: 0 })
    );
}

#[test]
fn prefixes_must_be_lean_identifiers() {
    let chain = chain();
    for good in ["t", "n4", "N4_b2"] {
        assert!(chain.lean_record(good).is_ok(), "{good}");
    }
    for bad in ["", "4n", "_n", "n-4", "n 4", "n.4", "nα"] {
        assert_eq!(
            chain.lean_record(bad),
            Err(CertificateRefusal::LeanIdentifier),
            "{bad}"
        );
        assert_eq!(
            chain.lean_statements(bad, &r(1, 1)),
            Err(CertificateRefusal::LeanIdentifier),
            "{bad}"
        );
    }
}
