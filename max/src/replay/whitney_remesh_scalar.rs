//! Exact integration controls for scalar Whitney boundary midpoint splits.

use std::num::NonZeroU64;

use crate::replay::curl::RationalValue;
use crate::replay::whitney::{
    PlanarWhitneyRemap, PlanarWhitneySplit, PlanarWhitneyTriangle, PlanarWriteError,
    PlanarWriteWitness,
};

const fn rational(numerator: i64, denominator: u64) -> RationalValue {
    RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

const ZERO: RationalValue = rational(0, 1);
// Eight grid ticks per coordinate unit in the report.
const VERTICES: [[i16; 2]; 5] = [[0, 0], [8, -8], [8, 8], [-2, 1], [-2, -1]];
const MIDPOINT: usize = VERTICES.len();
const FACES: [[usize; 3]; 4] = [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 1]];
const COARSE_EDGES: [[usize; 2]; 8] = [
    [0, 1],
    [0, 2],
    [0, 3],
    [0, 4],
    [1, 2],
    [1, 4],
    [2, 3],
    [3, 4],
];

const fn scalar_triangle(vertices: [usize; 3], weight: RationalValue) -> PlanarWhitneyTriangle {
    PlanarWhitneyTriangle {
        vertices,
        electric: [weight, ZERO, weight],
        magnetic: rational(1, 2),
    }
}

fn scalar_fan(weights: [i64; FACES.len()]) -> PlanarWhitneyRemap {
    let cells: [_; FACES.len()] =
        std::array::from_fn(|face| scalar_triangle(FACES[face], rational(weights[face], 1)));
    let remap = PlanarWhitneyRemap::register(PlanarWhitneySplit {
        vertices: &VERTICES,
        cells: &cells,
        split_edge: [1, 2],
    })
    .unwrap();
    assert_eq!(remap.coarse_edges(), &COARSE_EDGES);
    remap
}

#[test]
fn scalar_fan_projection_needs_radius_two_for_its_unit_gain_witness() {
    let remap = scalar_fan([1, 1, 16, 1]);
    assert_eq!(remap.write_release_layers(), &[1, 1, 2, 2, 0, 1, 1, 2]);

    // The potential is in units of 1/72. Its gradient p gives the
    // projection columns p and p/2 in inward detail order.
    let potential = [0, 40, 40, -1, -1];
    let gradient = COARSE_EDGES.map(|[tail, head]| potential[head] - potential[tail]);
    let projection = gradient.map(|n| [rational(n, 72), rational(n, 144)]);
    let witness = PlanarWriteWitness {
        projected: &projection,
        correction: &projection,
    };

    let protected_spoke = COARSE_EDGES
        .iter()
        .position(|&edge| edge == [0, 3])
        .unwrap();
    assert_eq!(
        remap.verify(1, ZERO, witness).err(),
        Some(PlanarWriteError::ExteriorWrite {
            edge: protected_spoke,
        })
    );
    let verified = remap.verify(2, ZERO, witness).unwrap();

    // The midpoint hat has zero old-edge integrals and coefficient one in
    // both details. The returned gradient is 3p/2, in units of 1/48.
    let fine = remap
        .fine_edges()
        .iter()
        .map(|&[tail, head]| rational(i64::from(head == MIDPOINT) - i64::from(tail == MIDPOINT), 1))
        .collect::<Vec<_>>();
    let coarse = verified.apply(&fine, &[ZERO; FACES.len() + 1]).unwrap();
    assert_eq!(coarse.electric.len(), gradient.len());
    for (edge, (&actual, expected)) in coarse.electric.iter().zip(gradient).enumerate() {
        assert_eq!(
            i128::from(actual.numerator) * 48,
            i128::from(expected) * i128::from(actual.denominator.get()),
            "electric cochain on edge {:?}",
            COARSE_EDGES[edge],
        );
    }
}

#[test]
fn constant_material_on_the_same_fan_has_nonzero_projection_curl() {
    let remap = scalar_fan([1; FACES.len()]);
    // The exact mass solve for uniform material gives these median
    // numerators over 11205. The second column is half the first.
    let projection = [6320, 6320, -608, -608, 0, -6064, -6064, 0]
        .map(|n| [rational(n, 11205), rational(n, 22410)]);
    let witness = PlanarWriteWitness {
        projected: &projection,
        correction: &[[ZERO; 2]; COARSE_EDGES.len()],
    };

    // The median column has signed circulation 32/415 on face [0, 2, 3].
    assert_eq!(
        remap.verify(2, ZERO, witness).err(),
        Some(PlanarWriteError::GlobalCurl { cell: 1, detail: 0 })
    );
}
