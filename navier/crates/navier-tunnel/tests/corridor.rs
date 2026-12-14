use navier_tunnel::{
    CorridorError, Domain, Face, Grid, GroundedPotentialWitness, GroundedVoxel, certify_corridor,
    replay_grounded_potential,
};

fn open_domain(dimensions: [usize; 3]) -> Domain {
    let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
    Domain::new(grid, vec![false; grid.cell_count()]).unwrap()
}

#[test]
fn preserves_terminal_openings_and_reverses_the_same_chain() {
    let domain = open_domain([4, 1, 1]);
    let vertices = [[0, 0, 0], [1, 0, 0], [2, 0, 0], [3, 0, 0]];
    let corridor = certify_corridor(&domain, &vertices).unwrap();
    assert!(core::ptr::eq(corridor.domain(), &domain));
    assert_eq!(corridor.edge_length(), 3);
    assert_eq!(corridor.endpoints(), [vertices[0], vertices[3]]);
    assert!(corridor.cells().eq(vertices));

    let reversed = corridor.reversed();
    assert!(core::ptr::eq(reversed.domain(), &domain));
    assert_eq!(reversed.edge_length(), 3);
    assert_eq!(reversed.endpoints(), [vertices[3], vertices[0]]);
    assert!(reversed.cells().eq(vertices.into_iter().rev()));
    assert!(reversed.reversed().cells().eq(vertices));
}

#[test]
fn admits_one_edge_between_terminals_with_other_contacts() {
    let domain = open_domain([2, 2, 1]);
    let vertices = [[0, 0, 0], [1, 0, 0]];
    let corridor = certify_corridor(&domain, &vertices).unwrap();
    assert_eq!(corridor.edge_length(), 1);
    assert_eq!(corridor.endpoints(), vertices);
}

#[test]
fn bent_corridor_matches_both_signed_terminal_fluxes_of_a_grounded_field() {
    let dimensions = [7, 2, 1];
    let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
    // Both inlet cells feed the one bent chain, and both outlet cells drain it.
    let numerators = [
        Some(67),
        Some(59),
        Some(51),
        None,
        Some(19),
        Some(11),
        Some(3),
        Some(71),
        None,
        Some(43),
        Some(35),
        Some(27),
        None,
        Some(1),
    ];
    let domain = Domain::new(grid, numerators.iter().map(Option::is_none).collect()).unwrap();
    let vertices = [
        [0, 0, 0],
        [1, 0, 0],
        [2, 0, 0],
        [2, 1, 0],
        [3, 1, 0],
        [4, 1, 0],
        [4, 0, 0],
        [5, 0, 0],
        [6, 0, 0],
    ];
    let corridor = certify_corridor(&domain, &vertices).unwrap();
    let voxels = numerators.map(|entry| {
        entry.map_or(GroundedVoxel::Solid, |word| {
            GroundedVoxel::Active([word, 0, 0, 0])
        })
    });
    let denominator = [4, 0, 0, 0];
    let field = replay_grounded_potential(
        &domain,
        GroundedPotentialWitness {
            dimensions,
            denominator,
            voxels: &voxels,
        },
    )
    .unwrap();
    let [start, finish] = corridor.endpoints();
    let word = |cell| numerators[grid.index(cell).unwrap()].unwrap();
    let drop = word(start) - word(finish);
    let length = u64::try_from(corridor.edge_length()).unwrap();
    assert_eq!(drop % length, 0);
    let series_current = [drop / length, 0, 0, 0, 0];
    assert_eq!(series_current, [8, 0, 0, 0, 0]);

    let along_x = (Face::XMax, Face::XMin);
    let directions = [
        along_x,
        along_x,
        (Face::YMax, Face::YMin),
        along_x,
        along_x,
        (Face::YMin, Face::YMax),
        along_x,
        along_x,
    ];
    for ((from, to), (outgoing, incoming)) in corridor
        .cells()
        .zip(corridor.cells().skip(1))
        .zip(directions)
    {
        let face = field.face(from, outgoing).unwrap();
        assert_eq!(face.denominator(), denominator);
        assert_eq!(face.traces().map(|trace| trace.cell()), [from, to]);
        let [upstream, downstream] = face.traces();
        let toward_finish = upstream.outward_numerator(outgoing);
        let toward_start = downstream.outward_numerator(incoming);
        assert!(!toward_finish.is_negative());
        assert!(toward_start.is_negative());
        assert_eq!(toward_finish.magnitude(), series_current);
        assert_eq!(toward_start.magnitude(), series_current);
    }
}

#[test]
fn rejects_unordered_and_repeated_cells() {
    let domain = open_domain([3, 2, 1]);
    let missing = |from, to| Err(CorridorError::MissingSharedFace { from, to });
    let skip = [[0, 0, 0], [2, 0, 0]];
    let wrap = [[2, 0, 0], [0, 1, 0]];
    assert_eq!(
        certify_corridor(&domain, &skip).map(|_| ()),
        missing(skip[0], skip[1])
    );
    assert_eq!(
        certify_corridor(&domain, &wrap).map(|_| ()),
        missing(wrap[0], wrap[1])
    );
    assert_eq!(
        certify_corridor(&domain, &[[0, 0, 0], [1, 0, 0], [0, 0, 0]]).unwrap_err(),
        CorridorError::RepeatedCell { cell: [0, 0, 0] },
    );
    assert_eq!(
        certify_corridor(&domain, &[]).unwrap_err(),
        CorridorError::TooShort
    );
    assert_eq!(
        certify_corridor(&domain, &[[0, 0, 0]; 7]).unwrap_err(),
        CorridorError::TooLong {
            maximum: 6,
            actual: 7
        },
    );
}

#[test]
fn repeats_take_precedence_over_a_backtrack_or_missing_face() {
    let domain = open_domain([6, 1, 1]);
    let cells = [[0, 0, 0], [1, 0, 0], [2, 0, 0], [3, 0, 0]];
    for (prefix, repeat) in [
        (&cells[..3], cells[1]),
        (&cells[..], cells[1]),
        (&cells[..2], cells[1]),
    ] {
        let vertices: Vec<_> = prefix.iter().copied().chain([repeat]).collect();
        assert_eq!(
            certify_corridor(&domain, &vertices).unwrap_err(),
            CorridorError::RepeatedCell { cell: repeat },
        );
    }
    let inactive = [usize::MAX, 0, 0];
    assert_eq!(
        certify_corridor(&domain, &[inactive, inactive]).unwrap_err(),
        CorridorError::InactiveCell { cell: inactive },
    );
}

#[test]
fn a_cycle_with_degree_two_interiors_still_repeats_the_start() {
    let grid = Grid::new([0.0; 3], [6, 4, 1], 1.0).unwrap();
    let vertices = [[2, 2, 0], [3, 2, 0], [3, 3, 0], [2, 3, 0], [2, 2, 0]];
    let mut solid = vec![true; grid.cell_count()];
    let openings = (0..4).flat_map(|y| [[0, y, 0], [5, y, 0]]);
    let outlet_connected_branch = (0..6).map(|x| [x, 0, 0]).chain([[2, 1, 0]]);
    for cell in openings.chain(outlet_connected_branch).chain(vertices) {
        solid[grid.index(cell).unwrap()] = false;
    }
    let domain = Domain::new(grid, solid).unwrap();
    assert_eq!(
        certify_corridor(&domain, &vertices).unwrap_err(),
        CorridorError::RepeatedCell { cell: vertices[0] },
    );
}

#[test]
fn rejects_both_kinds_of_opening_at_degree_two_interiors() {
    let domain = open_domain([4, 2, 1]);
    for vertices in [
        [[0, 0, 0], [0, 1, 0], [1, 1, 0]],
        [[2, 1, 0], [3, 1, 0], [3, 0, 0]],
    ] {
        assert_eq!(
            certify_corridor(&domain, &vertices).unwrap_err(),
            CorridorError::InteriorOpening { cell: vertices[1] },
        );
    }
}

#[test]
fn rejects_solids_enclosed_cells_and_out_of_box_indices() {
    let grid = Grid::new([0.0; 3], [5, 3, 1], 1.0).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    for cell in [[1, 1, 0], [2, 1, 0], [3, 1, 0], [1, 2, 0], [3, 2, 0]] {
        solid[grid.index(cell).unwrap()] = true;
    }
    let domain = Domain::new(grid, solid).unwrap();
    for cell in [[2, 1, 0], [2, 2, 0], [usize::MAX, 0, 0]] {
        assert_eq!(
            certify_corridor(&domain, &[[2, 0, 0], cell]).unwrap_err(),
            CorridorError::InactiveCell { cell },
        );
    }
}

fn u_path(start: usize, turn: usize, rail: [usize; 2], cap: &[[usize; 2]]) -> Vec<[usize; 3]> {
    let [y, z] = rail;
    let [last_y, last_z] = *cap.last().unwrap();
    (start..=turn)
        .map(|x| [x, y, z])
        .chain(cap.iter().map(|&[y, z]| [turn, y, z]))
        .chain((start..turn).rev().map(|x| [x, last_y, last_z]))
        .collect()
}

#[test]
fn reconstructs_l14_routes_and_rejects_an_induced_shortcut() {
    let paths = [
        u_path(7, 13, [0, 0], &[[1, 0], [2, 0]]),
        u_path(7, 18, [10, 0], &[[11, 0], [12, 0], [12, 1]]),
        u_path(11, 16_259, [3, 1], &[[4, 1], [5, 1]]),
    ];

    let nx = 16_264;
    let grid = Grid::new([0.0; 3], [nx, 13, 2], 1.0).unwrap();
    let mut solid = vec![true; grid.cell_count()];
    let reflect = |[x, y, z]: [usize; 3]| [x, 12 - y, z];
    let mut open = |cell| solid[grid.index(reflect(cell)).unwrap()] = false;
    for x in [0, 1, 2, 3, 4, nx - 1] {
        for y in 0..13 {
            for z in 0..2 {
                open([x, y, z]);
            }
        }
    }
    for x in 5..=6 {
        for y in 0..=6 {
            open([x, y, 1]);
            open([x, 12 - y, 0]);
        }
    }
    for x in 5..=7 {
        for [y, z] in [[0, 0], [2, 0], [2, 1], [10, 0], [10, 1], [12, 1]] {
            open([x, y, z]);
        }
    }
    for x in 7..=8 {
        open([x, 6, 0]);
        open([x, 6, 1]);
    }
    open([7, 3, 1]);
    open([7, 9, 0]);
    for x in 8..=11 {
        open([x, 6, 0]);
        open([x, 3, 1]);
        open([x, 5, 1]);
        open([x, 7, 1]);
    }
    for y in [5, 7] {
        open([11, y, 0]);
    }
    for x in 11..nx {
        open([x, 6, 0]);
    }
    for path in &paths {
        for &cell in path {
            open(cell);
        }
    }
    assert_eq!(solid.iter().filter(|&&cell| !cell).count(), 49_006);
    let domain = Domain::new(grid, solid).unwrap();
    let reflected = paths.map(|path| path.into_iter().map(reflect).collect::<Vec<_>>());
    for (path, length) in reflected.iter().zip([14, 25, 32_498]) {
        let corridor = certify_corridor(&domain, path).unwrap();
        assert_eq!(corridor.edge_length(), length);
        assert!(corridor.cells().eq(path.iter().copied()));
    }

    let mut shortcut = domain.solid_mask().to_vec();
    shortcut[grid.index(reflect([8, 1, 0])).unwrap()] = false;
    let changed = Domain::new(grid, shortcut).unwrap();
    assert_eq!(
        certify_corridor(&changed, &reflected[0]).unwrap_err(),
        CorridorError::InteriorContact {
            cell: reflect([8, 0, 0])
        },
    );
}
