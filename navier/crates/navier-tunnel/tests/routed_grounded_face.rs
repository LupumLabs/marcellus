use navier_tunnel::{
    Domain, Face, Grid, GroundedNumerator, GroundedPotentialError, GroundedPotentialWitness,
    GroundedVoxel, replay_grounded_potential,
};

const ROUTED: &str = include_str!("data/routed-grounded-potential.txt");
const A: [usize; 3] = [50, 7, 7];
const B: [usize; 3] = [50, 7, 8];
const FACES: [Face; 6] = [
    Face::XMin,
    Face::XMax,
    Face::YMin,
    Face::YMax,
    Face::ZMin,
    Face::ZMax,
];

fn decimal(word: &str) -> GroundedNumerator {
    let mut limbs = [0_u64; 4];
    for digit in word.bytes() {
        assert!(digit.is_ascii_digit());
        let mut carry = u128::from(digit - b'0');
        for limb in &mut limbs {
            let product = u128::from(*limb) * 10 + carry;
            *limb = product as u64;
            carry = product >> 64;
        }
        assert_eq!(carry, 0);
    }
    limbs
}

fn fixture() -> (Domain, GroundedNumerator, Vec<GroundedVoxel>) {
    let mut lines = ROUTED.lines();
    let dims: Vec<_> = lines
        .next()
        .unwrap()
        .split_whitespace()
        .map(|word| word.parse::<usize>().unwrap())
        .collect();
    assert_eq!(dims, [101, 15, 16]);
    let grid = Grid::new([0.0; 3], dims.try_into().unwrap(), 1.0).unwrap();
    let denominator = decimal(lines.next().unwrap());
    let mut solid = vec![true; grid.cell_count()];
    let mut voxels = vec![GroundedVoxel::Solid; grid.cell_count()];
    let mut count = 0;
    for line in lines {
        let mut fields = line.split_whitespace();
        let cell = core::array::from_fn(|_| fields.next().unwrap().parse().unwrap());
        let index = grid.index(cell).unwrap();
        assert!(solid[index], "duplicate fixture cell {cell:?}");
        solid[index] = false;
        voxels[index] = GroundedVoxel::Active(decimal(fields.next().unwrap()));
        assert!(fields.next().is_none());
        count += 1;
    }
    assert_eq!(count, 2498);
    (Domain::new(grid, solid).unwrap(), denominator, voxels)
}

fn times_small(mut words: [u64; 5], factor: u64) -> [u64; 5] {
    let mut carry = 0;
    for word in &mut words {
        let product = u128::from(*word) * u128::from(factor) + carry;
        *word = product as u64;
        carry = product >> 64;
    }
    assert_eq!(carry, 0);
    words
}

#[test]
fn routed_global_field_gives_the_complete_swapped_face() {
    let (domain, denominator, voxels) = fixture();
    let potential = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions: domain.grid().dimensions(),
            denominator,
            voxels: &voxels,
        },
    )
    .unwrap();
    let face = potential.face(A, Face::ZMax).unwrap();
    assert_eq!(face.normal(), Face::ZMax);
    assert_eq!(face.midpoint_half_cells(), [101, 15, 16]);
    assert_eq!(face.grid(), domain.grid());
    assert_eq!(face.denominator(), denominator);
    assert_eq!(face.traces().map(|trace| trace.cell()), [A, B]);

    // Reference outward fluxes in archived audit_global.md.
    let expected = [
        [
            (-1639008_i64, 79427),
            (22605, 364),
            (-1434240, 79427),
            (21075, 364),
            (-6457992, 79427),
            (0, 1),
        ],
        [
            (-1434240, 79427),
            (21075, 364),
            (-1639008, 79427),
            (22605, 364),
            (0, 1),
            (-6457992, 79427),
        ],
    ];
    let [d0, d1, d2, d3] = denominator;
    let widened_denominator = [d0, d1, d2, d3, 0];
    for (trace, rates) in face.traces().iter().zip(expected) {
        for (face, (numerator, divisor)) in FACES.into_iter().zip(rates) {
            let actual = trace.outward_numerator(face);
            assert_eq!(actual.is_negative(), numerator < 0);
            assert_eq!(
                times_small(actual.magnitude(), divisor),
                times_small(widened_denominator, numerator.unsigned_abs()),
                "trace {:?} at {face:?}",
                trace.cell(),
            );
        }
    }

    let reverse = potential.face(B, Face::ZMin).unwrap();
    assert_eq!(reverse.midpoint_half_cells(), face.midpoint_half_cells());
    assert_eq!(reverse.traces(), &[face.traces()[1], face.traces()[0]]);
}

#[test]
fn replay_refuses_a_changed_numerator_denominator_and_missing_cell() {
    let (domain, denominator, mut voxels) = fixture();
    let dimensions = domain.grid().dimensions();
    let mut wrong_denominator = denominator;
    wrong_denominator[0] ^= 1;
    assert!(matches!(
        replay_grounded_potential(
            &domain,
            GroundedPotentialWitness {
                dimensions,
                denominator: wrong_denominator,
                voxels: &voxels,
            }
        ),
        Err(GroundedPotentialError::UnbalancedRow { .. }),
    ));

    let i = domain.grid().index(A).unwrap();
    let GroundedVoxel::Active(mut changed) = voxels[i] else {
        panic!("A must be active");
    };
    changed[0] ^= 1;
    voxels[i] = GroundedVoxel::Active(changed);
    assert!(matches!(
        replay_grounded_potential(
            &domain,
            GroundedPotentialWitness {
                dimensions,
                denominator,
                voxels: &voxels,
            }
        ),
        Err(GroundedPotentialError::UnbalancedRow { .. }),
    ));

    voxels[i] = GroundedVoxel::Enclosed;
    assert_eq!(
        replay_grounded_potential(
            &domain,
            GroundedPotentialWitness {
                dimensions,
                denominator,
                voxels: &voxels,
            }
        )
        .unwrap_err(),
        GroundedPotentialError::MissingPotential { cell: A },
    );
}
