use super::*;
use CoverError::*;
use Endpoint::{Lower, Upper};
use Node::{Block14, Block23, Budget, Dual, Open, Split};
use proptest::prelude::*;

const fn span(lo: i16, hi: i16) -> Span {
    Span { lo, hi }
}

const fn at(x: i16) -> Span {
    span(x, x)
}

const ARCHIVE: Cell = Cell {
    a: span(7400, 7600),
    b: span(7400, 7600),
    rho: span(10000, 10300),
    ..SEARCH
};

const SLAB: Cell = Cell {
    a: span(9500, 10500),
    b: span(6000, 7000),
    rho: span(10000, 10100),
    x: SEARCH.x,
    z: span(5000, 5100),
    v: span(-100, 100),
    t: span(-4100, -3900),
};

#[test]
fn cap_range_and_dual_ceiling_are_distinct() {
    for units in u8::MIN..=u8::MAX {
        assert_eq!(
            CostCap::new(units).map(CostCap::value),
            (1..=220).contains(&units).then_some(i128::from(units))
        );
    }
    assert_eq!(
        verify_cell_at(CostCap::new(201).unwrap(), ARCHIVE, &[Dual]),
        Ok(())
    );
    assert_eq!(
        verify_cell_at(CostCap::new(202).unwrap(), ARCHIVE, &[Dual]),
        Err(Inconclusive(0))
    );
}

#[test]
fn coupled_sum_closes_a_cell_that_neither_independent_block_can_close() {
    let cell = Cell {
        rho: at(10000),
        z: at(5000),
        v: at(0),
        ..CAP_SEARCH
    };
    for leaf in [Block14(Lower), Block23(Lower)] {
        assert_eq!(verify_cell(cell, &[leaf]), Err(Inconclusive(0)));
        assert_eq!(
            verify_cell_at(CostCap::new(200).unwrap(), cell, &[leaf]),
            Ok(())
        );
    }
}

// The sum bound on the child lies below the lower end of its own diagonal.
#[test]
fn cutting_an_excluded_cell_keeps_the_exclusion() {
    let parent = Cell {
        a: at(4800),
        b: at(7500),
        rho: at(10_000),
        x: at(0),
        z: Span { lo: 3700, hi: 5700 },
        v: at(300),
        t: at(100),
    };
    let cap = CostCap::new(200).unwrap();
    let leaf = Block14(Lower);
    let proof = [Split(Axis::Z, 4700), leaf, leaf];
    assert_eq!(verify_cell_at(cap, parent, &[leaf]), Ok(()));
    assert_eq!(verify_cell_at(cap, parent, &proof), Ok(()));
}

#[test]
fn coupled_empty_range_excludes_on_bottom_and_block23_at_both_endpoints() {
    // At rho = 14000, the quadratic penalty g vanishes identically, so cost_cap factors out.
    // Both fixtures keep nonnegative diagonal ceilings at both endpoints and in both split
    // children while inverting exactly one coupled interval (bottom for Block14, top for Block23),
    // so negative_minor alone cannot close them without the empty-range guard.
    let bottom_empty = Cell {
        a: at(10000),
        b: at(0),
        rho: at(14000),
        x: at(2500),
        z: span(4900, 5100),
        v: at(0),
        t: at(0),
    };
    let top_empty_b23 = Cell {
        a: at(10000),
        b: at(10000),
        rho: at(14000),
        x: at(3500),
        z: span(4900, 5100),
        v: at(1500),
        t: at(-2500),
    };
    for (cell, leaf) in [
        (bottom_empty, Block14(Lower)),
        (bottom_empty, Block14(Upper)),
        (top_empty_b23, Block23(Lower)),
        (top_empty_b23, Block23(Upper)),
    ] {
        assert_eq!(verify_cell(cell, &[leaf]), Err(Inconclusive(0)));
        for units in [1, 220] {
            let cap = CostCap::new(units).unwrap();
            assert_eq!(verify_cell_at(cap, cell, &[leaf]), Ok(()));
            assert_eq!(
                verify_cell_at(cap, cell, &[Split(Axis::Z, 5000), leaf, leaf]),
                Ok(())
            );
        }
    }
}

#[test]
fn budget_equality_is_inconclusive() {
    let cell = Cell {
        rho: at(10000),
        z: at(6000),
        v: at(0),
        t: at(-4000),
        ..CAP_SEARCH
    };
    assert_eq!(
        verify_cell_at(CostCap::new(203).unwrap(), cell, &[Budget]),
        Ok(())
    );
    assert_eq!(
        verify_cell_at(CostCap::new(204).unwrap(), cell, &[Budget]),
        Err(Inconclusive(0))
    );
}

#[test]
fn complementary_blocks_need_both_children() {
    let proof = [Split(Axis::X, 2000), Block23(Lower), Block14(Lower)];
    assert_eq!(verify_cell(SLAB, &proof), Ok(()));
    for leaf in &proof[1..] {
        assert_eq!(verify_cell(SLAB, &[*leaf]), Err(Inconclusive(0)));
    }
    assert_eq!(verify_cell(SLAB, &proof[..2]), Err(Missing(2)));
    let mut swapped = proof;
    swapped.swap(1, 2);
    assert_eq!(verify_cell(SLAB, &swapped), Err(Inconclusive(1)));
    assert_eq!(verify_global(&proof), Err(Inconclusive(1)));
}

#[test]
fn archived_leaf_cannot_certify_the_full_root_or_leave_a_sibling_open() {
    assert_eq!(verify_cell(ARCHIVE, &[Dual]), Ok(()));
    assert_eq!(verify_global(&[Dual]), Err(Inconclusive(0)));
    assert_eq!(verify_cell(ARCHIVE, &[Dual, Open]), Err(Trailing(1)));
    let wider = Cell {
        rho: span(10000, 10301),
        ..ARCHIVE
    };
    assert_eq!(verify_cell(wider, &[Dual]), Err(Inconclusive(0)));
    assert_eq!(
        verify_cell(wider, &[Split(Axis::Ratio, 10300), Dual, Open]),
        Err(Inconclusive(2))
    );
    assert_eq!(
        verify_cell(wider, &[Split(Axis::Ratio, 10300), Dual, Dual]),
        Err(Inconclusive(2))
    );
}

#[test]
fn spurious_zero_penalty_face_requires_the_cost_budget() {
    let face = Cell {
        a: at(10000),
        b: at(10000),
        rho: at(14000),
        x: at(2500),
        z: at(5000),
        v: at(2500),
        t: at(-2500),
    };
    for leaf in [
        Block14(Lower),
        Block14(Upper),
        Block23(Lower),
        Block23(Upper),
    ] {
        assert_eq!(verify_cell(face, &[leaf]), Err(Inconclusive(0)));
        assert_eq!(
            verify_cell_at(CostCap::new(220).unwrap(), face, &[leaf]),
            Err(Inconclusive(0))
        );
    }
    assert_eq!(verify_cell(face, &[Budget]), Ok(()));
    assert_eq!(
        verify_cell_at(CostCap::new(220).unwrap(), face, &[Budget]),
        Ok(())
    );
    assert_eq!(
        verify_cell(
            Cell {
                rho: span(13999, 14000),
                ..face
            },
            &[Budget]
        ),
        Ok(())
    );
}

#[test]
fn negative_determinants_with_positive_diagonals_exclude_independently() {
    let cell = Cell {
        a: at(10000),
        b: at(10000),
        rho: at(13900),
        x: at(2600),
        z: at(5200),
        v: at(0),
        t: at(-2500),
    };
    // Both lower blocks have diagonals above 0.02 and cross terms above 0.5.
    assert_eq!(verify_cell(cell, &[Block14(Lower)]), Ok(()));
    assert_eq!(verify_cell(cell, &[Block23(Lower)]), Ok(()));
}

#[test]
fn full_word_intervals_enclose_zero_and_both_signs() {
    let all = span(i16::MIN, i16::MAX);
    let cell = Cell {
        a: all,
        b: all,
        rho: SEARCH.rho,
        x: all,
        z: all,
        v: all,
        t: all,
    };
    for leaf in [
        Block14(Lower),
        Block23(Lower),
        Block14(Upper),
        Block23(Upper),
        Budget,
    ] {
        assert_eq!(verify_cell(cell, &[leaf]), Err(Inconclusive(0)));
        for units in [1, 220] {
            assert_eq!(
                verify_cell_at(CostCap::new(units).unwrap(), cell, &[leaf]),
                Err(Inconclusive(0))
            );
        }
    }
}

#[test]
fn malformed_or_over_budget_trees_never_pass() {
    for bad in [span(11000, 10999), span(9999, 10000), span(10000, 14001)] {
        assert_eq!(
            verify_cell(Cell { rho: bad, ..SEARCH }, &[Budget]),
            Err(InvalidRoot)
        );
    }
    assert_eq!(
        verify_cell(
            Cell {
                v: span(1, 0),
                ..ARCHIVE
            },
            &[Dual]
        ),
        Err(InvalidRoot)
    );
    assert_eq!(verify_global(&[]), Err(Missing(0)));
    for cut in [i16::MIN, SEARCH.v.lo, SEARCH.v.hi, i16::MAX] {
        assert_eq!(verify_global(&[Split(Axis::V, cut)]), Err(InvalidCut(0)));
    }
    assert_eq!(verify_global(&vec![Open; 1_048_576]), Err(NodeLimit));
    let mut proof = vec![Dual];
    for i in 1..=49 {
        proof.insert(0, Split(Axis::X, ARCHIVE.x.lo + i));
        proof.push(Dual);
        if i == 48 {
            assert_eq!(verify_cell(ARCHIVE, &proof), Ok(()));
        }
    }
    assert_eq!(verify_cell(ARCHIVE, &proof), Err(DepthLimit(48)));
}

// Independent singleton calculation with the rank-one determinant expanded
// after clearing denominators. Big integers keep the oracle width-independent.
fn oracle(c: Cell, endpoint: Endpoint, first: bool, cap: i128) -> bool {
    use num_bigint::BigInt;
    let [a, b, rho, x, z, v, t] = [c.a, c.b, c.rho, c.x, c.z, c.v, c.t].map(|i| i128::from(i.lo));
    let d = 10_000_i128;
    let r = if endpoint == Lower { d } else { rho };
    let g = 3 * rho * (7 * d - 5 * rho);
    let (p, q, h, u) = if first {
        (
            4 * r * (d * z - a * x) - d.pow(3),
            4 * r * b * t + 7 * d.pow(3) / 5,
            2 * r * (b * z - a * v + d * t),
            z,
        )
    } else {
        (
            4 * r * a * x - d.pow(3),
            7 * d.pow(3) / 5 - 4 * r * (d * z + b * t),
            2 * r * (a * z - b * v - d * x),
            v,
        )
    };
    let scale = cap * d / 40;
    let det = BigInt::from(scale) * (p * q - h * h)
        - BigInt::from(g) * (p * t * t + q * u * u - 2 * h * u * t);
    scale * p < g * u * u || scale * q < g * t * t || det < BigInt::from(0)
}

proptest! {
    #[test]
    fn leaves_that_exclude_a_cell_exclude_its_subcells(
        ends in any::<[[i16; 4]; 6]>(), mut ratios in any::<[u16; 4]>(), width in 1i16..=2000,
        units in 1u8..=220, corner in prop::option::of(prop::array::uniform6(0.0..1.0_f64))
    ) {
        // Four sorted words give a cell and a cell inside it, at the origin or in the search box.
        // Only the search box has positive lower ends that a sum bound can undercut.
        let search = CAP_SEARCH;
        let axes = [search.a, search.b, search.x, search.z, search.v, search.t];
        let starts = corner.map_or([0; 6], |at| std::array::from_fn(|i| {
            let Span { lo, hi } = axes[i];
            lo + (at[i] * f64::from(hi - lo)) as i16
        }));
        let nest = |i: usize| {
            let mut w = ends[i].map(|x| starts[i] + x % width);
            w.sort_unstable();
            [Span { lo: w[0], hi: w[3] }, Span { lo: w[1], hi: w[2] }]
        };
        ratios = ratios.map(|r| 10_000 + r % 4_001);
        ratios.sort_unstable();
        let [r0, r1, r2, r3] = ratios.map(|r| r as i16);
        let rho = [Span { lo: r0, hi: r3 }, Span { lo: r1, hi: r2 }];
        let [a, b, x, z, v, t] = std::array::from_fn(nest);
        let [cell, inner] = [0, 1].map(|i| Cell {
            a: a[i], b: b[i], rho: rho[i], x: x[i], z: z[i], v: v[i], t: t[i],
        });
        let cap = CostCap::new(units).unwrap();
        for leaf in [Block14(Lower), Block14(Upper), Block23(Lower), Block23(Upper), Budget] {
            if verify_cell_at(cap, cell, &[leaf]).is_ok() {
                prop_assert_eq!(verify_cell_at(cap, inner, &[leaf]), Ok(()));
            }
        }
    }

    #[test]
    fn singleton_minors_agree_with_expanded_determinants(
        words in any::<[i16; 6]>(), ratio in 10000i16..=14000, units in 1u8..=220
    ) {
        let [a,b,x,z,v,t] = words.map(at);
        let cell = Cell { a,b,x,z,v,t,rho:at(ratio) };
        let cap = CostCap::new(units).unwrap();
        for end in [Lower, Upper] {
            prop_assert_eq!(verify_cell(cell, &[Block14(end)]).is_ok(), oracle(cell,end,true,200));
            prop_assert_eq!(verify_cell(cell, &[Block23(end)]).is_ok(), oracle(cell,end,false,200));
            // Coupling can move a rejection between blocks, never change their conjunction.
            let first = verify_cell_at(cap, cell, &[Block14(end)]);
            let second = verify_cell_at(cap, cell, &[Block23(end)]);
            prop_assert_eq!(
                first.is_ok() || second.is_ok(),
                oracle(cell, end, true, cap.value()) || oracle(cell, end, false, cap.value())
            );
        }
    }
}
