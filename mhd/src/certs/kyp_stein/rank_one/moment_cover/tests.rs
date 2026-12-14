use super::{Pencil::*, Test::*, *};
use proptest::prelude::*;

// Singleton certificate at (51/50, 17/50), in units of 10^-24.
const SLICE: [Row; 22] = [
    Row {
        weight: 3666577128289824640000,
        test: MinusG1,
    },
    Row {
        weight: 20234113512714071040000,
        test: G2,
    },
    Row {
        weight: 11697505430000,
        test: Square(
            Lower14,
            [10000, 564, -1787, 564, -1442, -1215, -1787, -1215, -1613],
        ),
    },
    Row {
        weight: 16302284610000,
        test: Square(Upper23, [0, 6312, 3041, -6312, 0, 10000, -3041, -10000, 0]),
    },
    Row {
        weight: 16066519940000,
        test: Square(Lower14, [0, 8624, 10000, -8624, 0, 4147, -10000, -4147, 0]),
    },
    Row {
        weight: 9608563730000,
        test: Mixed([539, -4179, -8037, 1087, -10000, -2188, 1133, -1638, 3609]),
    },
    Row {
        weight: 298022696060000,
        test: WithY(Lower23, [10000, -557, -2308]),
    },
    Row {
        weight: 11591861000000,
        test: Mixed([10000, 8028, -1488, -636, -5746, -510, 2196, -5337, -374]),
    },
    Row {
        weight: 11341046100000,
        test: Mixed([10000, -8545, -3914, 9843, 1792, -1620, 1757, 4718, 465]),
    },
    Row {
        weight: 582831230000,
        test: Square(Lower14, [0, 2684, -10000, -2684, 0, 3909, 10000, -3909, 0]),
    },
    Row {
        weight: 256292836140000,
        test: Square(Lower23, [0, 488, 2000, -488, 0, -63, -2000, 63, 0]),
    },
    Row {
        weight: 3206026310000,
        test: Square(Upper23, [0, 7706, 3113, -7706, 0, -10000, -3113, 10000, 0]),
    },
    Row {
        weight: 1278534080000,
        test: Square(
            Lower14,
            [10000, 3308, -6267, 3308, 2215, -219, -6267, -219, 5019],
        ),
    },
    Row {
        weight: 17692511160000,
        test: Square(
            Lower23,
            [5000, 1060, -1550, 1060, -646, -377, -1550, -377, 409],
        ),
    },
    Row {
        weight: 19008434630000,
        test: Mixed([3520, -1724, -231, -5689, 4849, 2874, -10000, 4354, 2998]),
    },
    Row {
        weight: 2962371520000,
        test: Square(
            Lower23,
            [10000, -1994, 280, -1994, -104, 339, 280, 339, -590],
        ),
    },
    Row {
        weight: 5148358720000,
        test: Square(Lower23, [0, 10000, -3724, -10000, 0, 2237, 3724, -2237, 0]),
    },
    Row {
        weight: 1298754355620000,
        test: WithY(Lower14, [5000, -652, -3325]),
    },
    Row {
        weight: 153897186030000,
        test: WithY(Upper14, [655, 10000, 3764]),
    },
    Row {
        weight: 142715918850000,
        test: WithY(Upper23, [526, 10000, 4059]),
    },
    Row {
        weight: 4216678170000,
        test: Mixed([6896, -1477, -7366, 10000, -706, -1655, 1686, 483, 3392]),
    },
    Row {
        weight: 8424070220000,
        test: Mixed([6491, 2376, 10000, 5593, 2219, -1843, -527, -417, -7054]),
    },
];

#[test]
fn named_slice_is_not_a_rectangle_certificate() {
    let proof = [Node::Leaf(&SLICE)];
    assert_eq!(verify_region(Region::Slice, &proof), Ok(()));
    for region in [Region::Fast, Region::Low, Region::High, Region::Pilot] {
        assert!(matches!(
            verify_region(region, &proof),
            Err(CoverError::Inconclusive { .. })
        ));
    }
}

#[test]
fn lower_child_precedes_the_only_splittable_child() {
    let mut cell = root(Region::Slice);
    cell.rho.lo -= 1;
    cell.rho.hi += 2;
    cell.t.lo -= 1;
    cell.t.hi += 1;
    let margin = SCALE / 100_000_000;
    let split = Node::Split(Axis::Speed);
    let leaf = Node::Leaf(&SLICE);
    let proof = [split, leaf, split, leaf, leaf];
    assert_eq!(verify_cover(cell, &proof, margin), Ok(()));
    assert_eq!(
        verify_cover(cell, &proof[..4], margin),
        Err(CoverError::Missing(4))
    );
    let reversed = [split, split, leaf, leaf, leaf];
    assert_eq!(
        verify_cover(cell, &reversed, margin),
        Err(CoverError::InvalidSplit(1))
    );
}

#[test]
fn signs_directions_and_margin_are_binding() {
    let rejects = |rows: &[Row]| {
        assert!(matches!(
            verify_region(Region::Slice, &[Node::Leaf(rows)]),
            Err(CoverError::Inconclusive { .. })
        ));
    };
    rejects(&SLICE[1..]);
    let mut rows = SLICE;
    rows[0].test = G2;
    rejects(&rows);
    let mut rows = SLICE;
    for r in &mut rows {
        if let Mixed(v) = &mut r.test {
            for i in 0..3 {
                for j in 0..i {
                    v.swap(i * 3 + j, j * 3 + i);
                }
            }
        }
    }
    rejects(&rows);
    let mut rows = SLICE;
    for r in &mut rows {
        r.weight /= 100;
    }
    rejects(&rows);
}

#[test]
fn incomplete_extra_and_exhausted_proofs_fail_closed() {
    use CoverError::*;
    let split = Node::Split(Axis::Speed);
    let leaf = Node::Leaf(&SLICE);
    assert_eq!(
        verify_region(Region::Slice, &[leaf, leaf]),
        Err(Trailing(1))
    );
    assert_eq!(verify_region(Region::Slice, &[split]), Err(InvalidSplit(0)));
    assert_eq!(verify_region(Region::Fast, &[split]), Err(Missing(1)));
    assert_eq!(verify_region(Region::Fast, &[split; 1024]), Err(NodeLimit));
    assert_eq!(
        verify_region(Region::Fast, &[Node::Leaf(&[])]),
        Err(RowCount(0))
    );
    assert_eq!(
        verify_region(Region::Fast, &[Node::Leaf(&[SLICE[0]; 33])]),
        Err(RowCount(0))
    );
    for bad in [
        Row {
            weight: 0,
            test: G2,
        },
        Row {
            weight: u128::MAX,
            test: Mixed([0; 9]),
        },
    ] {
        assert_eq!(
            verify_region(Region::Slice, &[Node::Leaf(&[bad])]),
            Err(ZeroTerm { node: 0, row: 0 })
        );
    }
}

proptest! {
    #[test]
    fn closed_splits_preserve_exact_endpoints(lo: u32, hi: u32, speed: bool) {
        let span = Span { lo, hi };
        let mut cell = root(Region::Fast);
        let axis = if speed {
            cell.rho = span;
            Axis::Speed
        } else {
            cell.t = span;
            Axis::Transverse
        };
        let split = bisect(cell, axis);
        let mid = u32::midpoint(lo, hi);
        if lo < mid && mid < hi {
            let (mut l, mut r) = (cell, cell);
            if speed {
                l.rho.hi = mid;
                r.rho.lo = mid;
            } else {
                l.t.hi = mid;
                r.t.lo = mid;
            }
            prop_assert_eq!(split, Some((l, r)));
        } else {
            prop_assert_eq!(split, None);
        }
    }
}
