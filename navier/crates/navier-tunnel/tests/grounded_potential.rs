use navier_tunnel::{
    Domain, Face, Grid, GroundedPotentialError, GroundedPotentialWitness, GroundedVoxel,
    replay_grounded_potential,
};

#[test]
fn grounded_debug_summarizes_unchecked_and_checked_inventories() {
    let oversized = [GroundedVoxel::Solid; 4096];
    let witness = GroundedPotentialWitness {
        dimensions: [2, 1, 1],
        denominator: [2, 0, 0, 0],
        voxels: &oversized,
    };
    let unchecked = format!("{witness:?}");
    assert!(unchecked.len() < 256);
    assert!(unchecked.contains("dimensions: [2, 1, 1]"));
    assert!(unchecked.contains("denominator: [2, 0, 0, 0]"));
    assert!(unchecked.contains("voxel_count: 4096"));
    assert!(!unchecked.contains("Solid"));

    let dimensions = [128, 1, 1];
    let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let voxels: Vec<_> = (0..128)
        .rev()
        .map(|x| GroundedVoxel::Active([2 * x + 1, 0, 0, 0]))
        .collect();
    let checked = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions,
            denominator: witness.denominator,
            voxels: &voxels,
        },
    )
    .unwrap();
    let debug = format!("{checked:?}");
    assert!(debug.len() < 512);
    assert!(debug.contains("grid: Grid"));
    assert!(debug.contains("denominator: [2, 0, 0, 0]"));
    assert!(debug.contains("voxel_count: 128"));
    assert!(!debug.contains("stencils") && !debug.contains("solid") && !debug.contains("Active("));
}

#[test]
fn grounded_traces_are_exact_in_both_orientations_of_each_axis() {
    let dimensions = [3, 2, 2];
    let grid = Grid::new([1.0, 2.0, 3.0], dimensions, 0.25).unwrap();
    // Four inlet cells flow through the sole middle voxel, then fan out
    // at the outlet. The two lateral inlet traces are nonzero.
    let entries = [
        Some(55),
        Some(31),
        Some(7),
        Some(64),
        None,
        Some(2),
        Some(64),
        None,
        Some(2),
        Some(67),
        None,
        Some(1),
    ];
    let domain = Domain::new(grid, entries.iter().map(Option::is_none).collect()).unwrap();
    let voxels = entries.map(|entry| match entry {
        Some(numerator) => GroundedVoxel::Active([numerator, 0, 0, 0]),
        None => GroundedVoxel::Solid,
    });
    let denominator = [6, 0, 0, 0];
    let potential = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions,
            denominator,
            voxels: &voxels,
        },
    )
    .unwrap();
    let faces = [
        Face::XMin,
        Face::XMax,
        Face::YMin,
        Face::YMax,
        Face::ZMin,
        Face::ZMax,
    ];
    // Exact six-face values over 6 from the independent rational row solve.
    let traces = [
        ([0, 0, 0], [-6_i64, 24, 0, -9, 0, -9]),
        ([1, 0, 0], [-24, 24, 0, 0, 0, 0]),
        ([0, 1, 0], [-6, 0, 9, 0, 0, -3]),
        ([0, 0, 1], [-6, 0, 0, -3, 9, 0]),
        ([2, 0, 0], [-24, 14, 0, 5, 0, 5]),
    ];
    for (forward, backward, from, to, midpoint) in [
        (Face::XMax, Face::XMin, 0, 1, [2, 1, 1]),
        (Face::YMax, Face::YMin, 0, 2, [1, 2, 1]),
        (Face::ZMax, Face::ZMin, 0, 3, [1, 1, 2]),
        (Face::XMax, Face::XMin, 1, 4, [4, 1, 1]),
    ] {
        let (first, first_rates) = traces[from];
        let (second, second_rates) = traces[to];
        let face = potential.face(first, forward).unwrap();
        let reversed = potential.face(second, backward).unwrap();
        assert_eq!(face.normal(), forward);
        assert_eq!(reversed.normal(), backward);
        assert_eq!(face.midpoint_half_cells(), midpoint);
        assert_eq!(reversed.midpoint_half_cells(), midpoint);
        assert_eq!(face.denominator(), denominator);
        assert_eq!(face.traces().map(|trace| trace.cell()), [first, second]);
        assert_eq!(reversed.traces(), &[face.traces()[1], face.traces()[0]]);
        let plus = face.traces()[0].outward_numerator(forward);
        let minus = reversed.traces()[0].outward_numerator(backward);
        assert_ne!(plus.is_negative(), minus.is_negative());
        assert_eq!(minus.magnitude(), plus.magnitude());
        for (trace, outward) in face.traces().iter().zip([first_rates, second_rates]) {
            for (axis_face, numerator) in faces.into_iter().zip(outward) {
                let value = trace.outward_numerator(axis_face);
                assert_eq!(value.is_negative(), numerator < 0);
                assert_eq!(value.magnitude(), [numerator.unsigned_abs(), 0, 0, 0, 0]);
            }
        }
    }
}

#[test]
fn equipotential_shared_face_has_a_canonical_zero_in_both_directions() {
    let dimensions = [2, 1, 2];
    let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let voxels = [3, 1, 3, 1].map(|value| GroundedVoxel::Active([value, 0, 0, 0]));
    let potential = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions,
            denominator: [2, 0, 0, 0],
            voxels: &voxels,
        },
    )
    .unwrap();
    let lower = potential.face([0, 0, 0], Face::ZMax).unwrap();
    let upper = potential.face([0, 0, 1], Face::ZMin).unwrap();
    for face in [lower, upper] {
        let zero = face.traces()[0].outward_numerator(face.normal());
        assert!(!zero.is_negative());
        assert_eq!(zero.magnitude(), [0; 5]);
    }
}

#[test]
fn grounded_traces_preserve_the_borrow_and_carry_across_limbs() {
    let dimensions = [2, 1, 1];
    let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    // In base B = 2^64 the inlet potential is 3(B-1), the outlet
    // potential is B-1, and the denominator is 2(B-1).
    let max = u64::MAX;
    let voxels = [
        GroundedVoxel::Active([max - 2, 2, 0, 0]),
        GroundedVoxel::Active([max, 0, 0, 0]),
    ];
    let potential = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions,
            denominator: [max - 1, 1, 0, 0],
            voxels: &voxels,
        },
    )
    .unwrap();
    let shared = potential.face([0, 0, 0], Face::XMax).unwrap();
    let [upstream, downstream] = shared.traces();
    let forward = upstream.outward_numerator(Face::XMax);
    let backward = downstream.outward_numerator(Face::XMin);
    let outlet = downstream.outward_numerator(Face::XMax);
    assert!(!forward.is_negative());
    assert!(backward.is_negative());
    assert!(!outlet.is_negative());
    assert_eq!(forward.magnitude(), [max - 1, 1, 0, 0, 0]);
    assert_eq!(backward.magnitude(), forward.magnitude());
    assert_eq!(outlet.magnitude(), forward.magnitude());
}

#[test]
fn grounded_rows_reject_an_imbalance_only_in_the_terminal_carry() {
    let dimensions = [2, 1, 1];
    let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    // Adding 2^255 to both potentials preserves the inlet row. The
    // outlet residual is 2^256, so every low limb of that residual is zero.
    let voxels = [
        GroundedVoxel::Active([3, 0, 0, 1 << 63]),
        GroundedVoxel::Active([1, 0, 0, 1 << 63]),
    ];
    let error = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions,
            denominator: [2, 0, 0, 0],
            voxels: &voxels,
        },
    )
    .unwrap_err();
    assert_eq!(
        error,
        GroundedPotentialError::UnbalancedRow { cell: [1, 0, 0] },
    );
}

#[test]
fn grounded_rows_bind_the_enclosed_mask_and_preserve_high_carries() {
    let dimensions = [5, 3, 1];
    let grid = Grid::new([1.0, 2.0, 3.0], dimensions, 0.25).unwrap();
    // A straight corridor along y = 0 and one isolated fluid cell at (2, 2, 0).
    // Multiply the common denominator and numerators by 2^248 to make some
    // valid rows overflow their 256-bit inputs.
    let active = |word: u64| GroundedVoxel::Active([0, 0, 0, word << 56]);
    let mut voxels = [
        active(131),
        active(101),
        active(71),
        active(41),
        active(11),
        active(151),
        GroundedVoxel::Solid,
        GroundedVoxel::Solid,
        GroundedVoxel::Solid,
        active(3),
        active(161),
        GroundedVoxel::Solid,
        GroundedVoxel::Enclosed,
        GroundedVoxel::Solid,
        active(1),
    ];
    let solid: Vec<_> = voxels
        .iter()
        .map(|&voxel| voxel == GroundedVoxel::Solid)
        .collect();
    let domain = Domain::new(grid, solid.clone()).unwrap();
    let inlet = [0, 0, 0];
    let cavity = [2, 2, 0];
    let denominator = [0, 0, 0, 10 << 56];
    let candidate = GroundedPotentialWitness {
        dimensions,
        denominator,
        voxels: &voxels,
    };
    let potential = replay_grounded_potential(&domain, candidate).unwrap();
    let face = potential.face(inlet, Face::XMax).unwrap();
    assert_eq!(face.grid(), grid);
    assert_eq!(face.midpoint_half_cells(), [2, 1, 1]);
    assert_eq!(face.denominator(), denominator);
    assert_eq!(face.traces()[1].cell(), [1, 0, 0]);
    let inlet_flux = face.traces()[0].outward_numerator(Face::XMin);
    let forward = face.traces()[0].outward_numerator(Face::XMax);
    let backward = face.traces()[1].outward_numerator(Face::XMin);
    assert!(inlet_flux.is_negative());
    assert_eq!(inlet_flux.magnitude(), [0, 0, 0, 10 << 56, 0]);
    assert!(!forward.is_negative() && backward.is_negative());
    assert_eq!(forward.magnitude(), [0, 0, 0, 30 << 56, 0]);
    assert_eq!(forward.magnitude(), backward.magnitude());
    let outlet_face = potential.face([4, 0, 0], Face::XMin).unwrap();
    let outlet_flux = outlet_face.traces()[0].outward_numerator(Face::XMax);
    assert!(!outlet_flux.is_negative());
    assert_eq!(outlet_flux.magnitude(), [0, 0, 0, 22 << 56, 0]);
    assert_eq!(
        potential.face(inlet, Face::XMin),
        Err(GroundedPotentialError::NotSharedFace {
            cell: inlet,
            face: Face::XMin
        }),
    );
    assert_eq!(
        potential.face(cavity, Face::XMax),
        Err(GroundedPotentialError::NotSharedFace {
            cell: cavity,
            face: Face::XMax
        }),
    );

    let error = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            denominator: [0; 4],
            ..candidate
        },
    )
    .unwrap_err();
    assert_eq!(error, GroundedPotentialError::ZeroDenominator);
    let error = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            denominator: [1, 0, 0, denominator[3]],
            ..candidate
        },
    )
    .unwrap_err();
    assert_eq!(error, GroundedPotentialError::UnbalancedRow { cell: inlet });

    let error = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions: [5, 1, 3],
            ..candidate
        },
    )
    .unwrap_err();
    assert_eq!(error, GroundedPotentialError::WrongDimensions);

    let error = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            voxels: &voxels[..14],
            ..candidate
        },
    )
    .unwrap_err();
    assert_eq!(
        error,
        GroundedPotentialError::WrongVoxelCount {
            expected: 15,
            actual: 14
        }
    );

    let cavity_index = grid.index(cavity).unwrap();
    let mut other_solid = solid;
    other_solid[cavity_index] = true;
    let without_cavity = Domain::new(grid, other_solid).unwrap();
    assert_eq!(
        replay_grounded_potential(&without_cavity, candidate).unwrap_err(),
        GroundedPotentialError::MaskMismatch { cell: cavity },
    );

    let refusal = |voxels: &[GroundedVoxel]| {
        replay_grounded_potential(
            &domain,
            GroundedPotentialWitness {
                dimensions,
                denominator,
                voxels,
            },
        )
        .unwrap_err()
    };
    voxels[0] = GroundedVoxel::Active([1, 0, 0, 131 << 56]);
    assert_eq!(
        refusal(&voxels),
        GroundedPotentialError::UnbalancedRow { cell: inlet },
    );
    voxels[0] = GroundedVoxel::Enclosed;
    assert_eq!(
        refusal(&voxels),
        GroundedPotentialError::MissingPotential { cell: inlet },
    );
    voxels[0] = active(131);
    voxels[cavity_index] = active(0);
    assert_eq!(
        refusal(&voxels),
        GroundedPotentialError::InactivePotential { cell: cavity },
    );
}
