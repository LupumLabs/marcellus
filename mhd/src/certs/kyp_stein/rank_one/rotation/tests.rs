use super::*;
use num_bigint::BigInt;
use proptest::prelude::*;
use std::cmp::Ordering;

fn unit_rotations(v: i16) -> RotationSlice {
    // X = 2, Y = 3, a = b = 1.
    RotationSlice {
        z: 5,
        v,
        p: 2,
        b: 3,
        h: 5 - v - 3,
        k: 5 - v - 2,
    }
}

#[test]
fn both_signs_and_the_decoupled_face_keep_exact_hits() {
    for v in [-4, 0, 4] {
        let slice = unit_rotations(v);
        assert_eq!(locate(slice, 0), Ok(Position::Below));
        assert_eq!(locate(slice, 2), Ok(Position::Below));
        assert_eq!(locate(slice, 3), Ok(Position::Equal));
        assert_eq!(locate(slice, 4), Ok(Position::Above));
    }
}

#[test]
fn distinct_frequency_witness_straddles_adjacent_cuts() {
    // The Lean endpoint proof uses units of 1/53052 at ratio 100001/100000.
    let sample = RotationSlice {
        z: 32246,
        v: 10942,
        p: 13854,
        b: 16123,
        h: -7082,
        k: -2403,
    };
    assert_eq!(locate(sample, 22263), Ok(Position::Below));
    assert_eq!(locate(sample, 22264), Ok(Position::Above));
}

#[test]
fn a_shared_negative_root_is_not_a_hit() {
    // X = −1 solves both equations here, but violates the positive chart.
    let slice = RotationSlice {
        z: 5,
        v: 3,
        p: 1,
        b: 1,
        h: 7,
        k: -7,
    };
    assert_eq!(locate(slice, 1), Ok(Position::Above));
}

#[test]
fn invalid_chart_and_cut_are_distinct() {
    for v in [i16::MIN, -5, 5, i16::MAX] {
        assert_eq!(
            locate(
                RotationSlice {
                    v,
                    ..unit_rotations(0)
                },
                0
            ),
            Err(ChartError::Transverse)
        );
    }
    let s = unit_rotations(1);
    assert_eq!(
        locate(RotationSlice { p: 0, ..s }, 1),
        Err(ChartError::Product)
    );
    assert_eq!(
        locate(RotationSlice { b: -1, ..s }, 1),
        Err(ChartError::Product)
    );
    assert_eq!(locate(s, i16::MIN), Err(ChartError::Cut));
}

// Substitute the positive quadratic root explicitly. Compare a + b√d
// by sign and magnitude, without rounding the radical.
fn radical_oracle(s: RotationSlice, cut: i16) -> Position {
    let [z, v, p, b, h, k, y] = [s.z, s.v, s.p, s.b, s.h, s.k, cut].map(BigInt::from);
    let d = &z * &z - &v * &v;
    let l = &z * &k + &v * (&y + &h);
    let disc = &l * &l + 4_i32 * &z * &d * p;
    let m = &v * &y;
    let c = &y * (&z * (&y + h) + &v * k) - d * b;
    let a = 2_i32 * z * c - &m * l;
    let zero = BigInt::from(0);
    let sign = if m == zero || a.sign() == m.sign() {
        a.cmp(&zero)
    } else {
        let cmp = (&a * &a).cmp(&(&m * &m * disc));
        if m > zero { cmp.reverse() } else { cmp }
    };
    match sign {
        Ordering::Less => Position::Below,
        Ordering::Equal => Position::Equal,
        Ordering::Greater => Position::Above,
    }
}

#[test]
fn maximum_word_corners() {
    for v in [-32766, 32766] {
        for h in [i16::MIN, i16::MAX] {
            for k in [i16::MIN, i16::MAX] {
                let s = RotationSlice {
                    z: i16::MAX,
                    v,
                    p: i16::MAX,
                    b: i16::MAX,
                    h,
                    k,
                };
                assert_eq!(locate(s, i16::MAX), Ok(radical_oracle(s, i16::MAX)));
            }
        }
    }
}

proptest! {
    #[test]
    fn matches_arbitrary_precision_radicals(
        (z, v) in (1i16..=i16::MAX).prop_flat_map(|z| (Just(z), (1-z)..z)),
        p in 1i16..=i16::MAX, b in 1i16..=i16::MAX,
        h in any::<i16>(), k in any::<i16>(), cut in 0i16..=i16::MAX,
    ) {
        let s = RotationSlice { z, v, p, b, h, k };
        prop_assert_eq!(locate(s, cut), Ok(radical_oracle(s, cut)));
    }
}

#[test]
fn a_real_cut_can_be_attained_between_adjacent_grid_values() {
    // V = 0 gives Y(Y + H) = ZB. At Y = 3 the only possible B is 12/5.
    let lo = RotationSlice {
        h: 1,
        b: 2,
        ..unit_rotations(0)
    };
    let hi = RotationSlice { b: 3, ..lo };
    let range = locate_cell(RotationCell { lo, hi }, 3).unwrap();
    assert_eq!(range.at_minimum(), Position::Above);
    assert_eq!(range.at_maximum(), Position::Below);
    assert!(range.is_attained());
}

#[test]
fn extrema_include_singletons_and_closed_faces() {
    let s = unit_rotations(2);
    let lower = RotationSlice { p: 1, ..s };
    let upper = RotationSlice { p: 3, ..s };
    for (lo, hi, min, max) in [
        (s, s, Position::Equal, Position::Equal),
        (lower, s, Position::Equal, Position::Below),
        (s, upper, Position::Above, Position::Equal),
    ] {
        let range = locate_cell(RotationCell { lo, hi }, 3).unwrap();
        assert_eq!(range.at_minimum(), min);
        assert_eq!(range.at_maximum(), max);
        assert!(range.is_attained());
    }
}

#[test]
fn negative_v_reverses_the_product_direction() {
    let s = unit_rotations(-1);
    let lo = RotationSlice { p: 1, ..s };
    let hi = RotationSlice { p: 3, ..s };
    assert_eq!(locate(lo, 3), Ok(Position::Above));
    assert_eq!(locate(hi, 3), Ok(Position::Below));
    assert_eq!(
        locate_cell(RotationCell { lo, hi }, 3),
        Err(CellError::NegativeV)
    );
}

#[test]
fn validation_covers_mixed_corners_and_each_axis() {
    let lo = unit_rotations(1);
    let hi = RotationSlice { z: 8, v: 5, ..lo };
    assert!(locate(lo, 3).is_ok() && locate(hi, 3).is_ok());
    assert_eq!(
        locate_cell(RotationCell { lo, hi }, 3),
        Err(CellError::Chart(ChartError::Transverse))
    );
    for hi in [
        RotationSlice { z: 4, ..lo },
        RotationSlice { v: 0, ..lo },
        RotationSlice { p: 1, ..lo },
        RotationSlice { b: 2, ..lo },
        RotationSlice { h: 0, ..lo },
        RotationSlice { k: 1, ..lo },
    ] {
        assert_eq!(
            locate_cell(RotationCell { lo, hi }, 3),
            Err(CellError::Reversed)
        );
    }
    for bad in [RotationSlice { p: 0, ..lo }, RotationSlice { b: 0, ..lo }] {
        assert_eq!(
            locate_cell(RotationCell { lo: bad, hi: lo }, 3),
            Err(CellError::Chart(ChartError::Product))
        );
    }
    assert_eq!(
        locate_cell(RotationCell { lo, hi: lo }, -1),
        Err(CellError::Chart(ChartError::Cut))
    );
}

#[test]
fn matrix_feasible_trial_lies_below_every_compatible_storage() {
    // The Lean example checks the pencil inequalities in units of 1/1000.
    let cell = RotationCell {
        lo: RotationSlice {
            z: 620,
            v: 200,
            p: 265,
            b: 310,
            h: -124,
            k: -40,
        },
        hi: RotationSlice {
            z: 621,
            v: 201,
            p: 266,
            b: 311,
            h: -123,
            k: -39,
        },
    };
    let probe = CellProbe {
        block: PencilBlock::Block14,
        x: 0,
        y: 9,
        z: 1,
        cut: 400,
    };
    assert_eq!(verify_cell_exclusion(cell, 1000, 2293, probe), Ok(()));
    assert_eq!(
        verify_cell_exclusion(cell, 1000, 2293, CellProbe { cut: 380, ..probe }),
        Err(ExclusionError::Inconclusive)
    );
    // Both endpoint tests pass at 425, but this cut lies inside the range.
    let inside = CellProbe { cut: 425, ..probe };
    let range = locate_cell(cell, inside.cut).unwrap();
    assert_eq!(range.at_minimum(), Position::Above);
    assert_eq!(range.at_maximum(), Position::Below);
    for mask in 0..64 {
        let vertex = corner(cell.lo, cell.hi, mask);
        assert!(fails_at(vertex, 1000, 2293, inside, 10));
        assert!(fails_at(vertex, 1000, 2293, inside, 11));
    }
    assert_eq!(
        verify_cell_exclusion(cell, 1000, 2293, inside),
        Err(ExclusionError::Inconclusive)
    );
    for cut in [380, 400] {
        let range = locate_cell(cell, cut).unwrap();
        assert_eq!(range.at_minimum(), Position::Below);
        assert_eq!(range.at_maximum(), Position::Below);
        assert!(!range.is_attained());
    }
}

fn corner(lo: RotationSlice, hi: RotationSlice, mask: u8) -> RotationSlice {
    let pick = |bit: u8, x, y| if mask & (1 << bit) == 0 { x } else { y };
    RotationSlice {
        z: pick(0, lo.z, hi.z),
        v: pick(1, lo.v, hi.v),
        p: pick(2, lo.p, hi.p),
        b: pick(3, lo.b, hi.b),
        h: pick(4, lo.h, hi.h),
        k: pick(5, lo.k, hi.k),
    }
}

#[test]
fn neither_ratio_endpoint_may_touch_zero() {
    // At cap the 14 form vanishes at 1 and 11/10 respectively.
    for (grid, cap, y, cut) in [(1000, 640, 10, 50), (1100, 528, 1, 550)] {
        let s = RotationSlice {
            z: grid as i16,
            v: 0,
            p: 250,
            b: 350,
            h: 0,
            k: 0,
        };
        let cell = RotationCell { lo: s, hi: s };
        let p = CellProbe {
            block: PencilBlock::Block14,
            x: 0,
            y,
            z: 1,
            cut,
        };
        assert_eq!(verify_cell_exclusion(cell, grid, cap - 1, p), Ok(()));
        assert_eq!(
            verify_cell_exclusion(cell, grid, cap, p),
            Err(ExclusionError::Inconclusive)
        );
    }
}

#[test]
fn negative_scale_component_needs_an_upper_cut() {
    // Y(Y+950)=500000, so 0 is on the wrong side even though both scores are negative.
    let s = RotationSlice {
        z: 1000,
        v: 0,
        p: 250,
        b: 500,
        h: 950,
        k: 0,
    };
    let cell = RotationCell { lo: s, hi: s };
    let p = CellProbe {
        block: PencilBlock::Block14,
        x: 0,
        y: 10,
        z: -1,
        cut: 400,
    };
    assert_eq!(verify_cell_exclusion(cell, 1000, 2293, p), Ok(()));
    assert_eq!(
        verify_cell_exclusion(cell, 1000, 2293, CellProbe { cut: 0, ..p }),
        Err(ExclusionError::Inconclusive)
    );
    assert_eq!(
        verify_cell_exclusion(cell, 1000, 2293, CellProbe { cut: -1, ..p }),
        Err(ExclusionError::Cell(CellError::Chart(ChartError::Cut)))
    );
    assert_eq!(
        verify_cell_exclusion(cell, 0, 2293, p),
        Err(ExclusionError::ZeroGrid)
    );
}

#[test]
fn zero_vector_never_separates() {
    let s = unit_rotations(0);
    let cell = RotationCell { lo: s, hi: s };
    let p = CellProbe {
        block: PencilBlock::Block23,
        x: 0,
        y: 0,
        z: 0,
        cut: 3,
    };
    assert_eq!(
        verify_cell_exclusion(cell, u16::MAX, 0, p),
        Err(ExclusionError::Inconclusive)
    );
    // At zero yz no bound on Y is needed. The first diagonal alone fails.
    let x_only = CellProbe { x: i16::MIN, ..p };
    assert_eq!(
        verify_cell_exclusion(cell, u16::MAX, u16::MAX, x_only),
        Ok(())
    );
}

fn cells() -> impl Strategy<Value = RotationCell> {
    (
        prop::array::uniform4(0i16..i16::MAX),
        prop::array::uniform4(1i16..=i16::MAX),
        any::<[i16; 4]>(),
    )
        .prop_map(|(transverse, products, cross)| {
            let mut sorted = transverse;
            sorted.sort_unstable();
            let [v, w, z, t] = sorted;
            let [p, q, b, d] = products;
            let [h, i, k, l] = cross;
            let lo = RotationSlice {
                z: z + 1,
                v,
                p: p.min(q),
                b: b.min(d),
                h: h.min(i),
                k: k.min(l),
            };
            let hi = RotationSlice {
                z: t + 1,
                v: w,
                p: p.max(q),
                b: b.max(d),
                h: h.max(i),
                k: k.max(l),
            };
            RotationCell { lo, hi }
        })
}

// Evaluate the original lifted quadratic at a single vertex, before collecting any terms.
fn fails_at(s: RotationSlice, grid: u16, cap: u16, p: CellProbe, ratio_tenths: i128) -> bool {
    let [z, v, a, b, h, k] = [s.z, s.v, s.p, s.b, s.h, s.k].map(i128::from);
    let [x, y, w, cut] = [p.x, p.y, p.z, p.cut].map(i128::from);
    let (top, off, bottom, u) = match p.block {
        PencilBlock::Block14 => (z - a, h, b, z),
        PencilBlock::Block23 => (a, k, z - b, v),
    };
    let n = i128::from(grid);
    let r = ratio_tenths;
    let q_den = 32 * r * (70 - 5 * r);
    let physical =
        (4 * r * top - 10 * n) * x * x + 4 * r * off * x * y + (14 * n - 4 * r * bottom) * y * y;
    4 * q_den * physical + 300 * q_den * (u * x - cut * y) * w + 1500 * n * i128::from(cap) * w * w
        < 0
}

proptest! {
    #[test]
    fn range_agrees_with_all_64_vertices(
        RotationCell { lo, hi } in cells(), cut in 0i16..=i16::MAX,
    ) {
        let range = locate_cell(RotationCell { lo, hi }, cut).unwrap();
        let mut below = false;
        let mut above = false;
        let mut equal = false;
        for mask in 0..64 {
            match radical_oracle(corner(lo, hi, mask), cut) {
                Position::Below => below = true,
                Position::Above => above = true,
                Position::Equal => equal = true,
            }
        }
        let min = if above { Position::Above } else if equal { Position::Equal } else { Position::Below };
        let max = if below { Position::Below } else if equal { Position::Equal } else { Position::Above };
        prop_assert_eq!(range.at_minimum(), min);
        prop_assert_eq!(range.at_maximum(), max);
        prop_assert_eq!(range.is_attained(), equal || (below && above));
    }

    #[test]
    fn exclusion_agrees_with_all_vertex_forms(
        cell in cells(), grid in 1u16..=u16::MAX, cap in 0u16..=2500,
        [x, y, z] in any::<[i16; 3]>(), cut in 0i16..=i16::MAX, first in any::<bool>(),
    ) {
        let block = if first { PencilBlock::Block14 } else { PencilBlock::Block23 };
        let p = CellProbe { block, x, y, z, cut };
        let yz = i32::from(y) * i32::from(z);
        let expected = (0..64).all(|mask| {
            let s = corner(cell.lo, cell.hi, mask);
            let side = radical_oracle(s, cut);
            (yz <= 0 || side != Position::Above) && (yz >= 0 || side != Position::Below)
                && fails_at(s, grid, cap, p, 10) && fails_at(s, grid, cap, p, 11)
        });
        prop_assert_eq!(verify_cell_exclusion(cell, grid, cap, p).is_ok(), expected);
    }
}
