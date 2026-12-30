//! Exact-reference controls for marked-face heat inferred from conductance probes.

use max::Node::{Cell, Electrode};
use max::heat::{
    BranchHeatCutoff, BranchHeatDecision, BranchHeatProbeError, BranchHeatProbes, BranchHeatRun,
    WattInterval,
};
use max::{
    Axis, Circuit, Error, Face, Field, Limits, Node, PotentialInputs, SolveError, SolveOptions,
};

const DRIVE: [f64; 2] = [1.0, 0.0];
const EXACT: SolveOptions = SolveOptions {
    tolerance_amperes: 0.0,
    max_iterations: 8,
};
const TIGHT: SolveOptions = SolveOptions {
    tolerance_amperes: 2e-14,
    ..EXACT
};

fn face(tail: Node, head: Node, conductivity: f64) -> Face {
    Face {
        tail,
        head,
        axis: Axis::X,
        area: 1.0,
        distance: 1.0,
        conductivity,
    }
}

fn circuit<const N: usize>(cells: usize, faces: [Face; N]) -> Circuit {
    Circuit::new(
        vec![1.0; cells],
        2,
        faces.into(),
        Limits {
            cells,
            electrodes: 2,
            faces: N,
        },
    )
    .unwrap()
}

fn series(marked: f64, other: f64) -> Circuit {
    circuit(
        1,
        [
            face(Electrode(0), Cell(0), marked),
            face(Cell(0), Electrode(1), other),
        ],
    )
}

fn shunted_series(parallel: f64, return_conductance: f64, shunt: f64) -> [Circuit; 3] {
    [0.5, 1.5, 2.5].map(|marked| {
        circuit(
            2,
            [
                face(Electrode(0), Cell(0), marked),
                face(Electrode(0), Cell(0), parallel),
                face(Cell(0), Electrode(1), return_conductance),
                face(Electrode(0), Cell(1), 2.0 * shunt),
                face(Cell(1), Electrode(1), 2.0 * shunt),
            ],
        )
    })
}

fn probes<'a>(
    weaker: &'a Circuit,
    stronger: &'a Circuit,
    electrode_potential: &'a [f64],
) -> BranchHeatProbes<'a> {
    BranchHeatProbes {
        face: 0,
        weaker,
        stronger,
        electrode_potential,
    }
}

fn total(circuit: &Circuit, drive: &[f64], options: SolveOptions) -> WattInterval {
    let zero_vectors = vec![[0.0; 3]; circuit.faces().len()];
    circuit
        .solve_potential_with_heat_certificate(
            PotentialInputs {
                electrode_potential: drive,
                velocity: &zero_vectors,
                magnetic_induction: &zero_vectors,
                boundary_inflow: &vec![0.0; circuit.volumes().len()],
            },
            options,
        )
        .unwrap()
        .certificate()
        .unwrap()
        .steady_heat()
}

fn bounds(interval: WattInterval) -> [f64; 2] {
    [interval.lower(), interval.upper()]
}

fn assert_contains(interval: WattInterval, value: f64) {
    assert!(
        interval.lower() <= value && value <= interval.upper(),
        "{value} is outside {interval:?}"
    );
}

#[test]
fn series_probes_certify_exact_equality_and_scale_with_voltage_squared() {
    let [base, weaker, stronger] = [0.25, 1.25, 2.25].map(|marked| series(marked, 0.75));
    for voltage in [1.0, -2.0] {
        let drive = [voltage, 0.0];
        let scale = voltage * voltage;
        // The series conductances are 3/16, 15/32 and 9/16 S.
        for (circuit, unit_power) in
            [&base, &weaker, &stronger]
                .into_iter()
                .zip([3.0 / 16.0, 15.0 / 32.0, 9.0 / 16.0])
        {
            assert_eq!(
                bounds(total(circuit, &drive, EXACT)),
                [scale * unit_power; 2]
            );
        }
        let input = probes(&weaker, &stronger, &drive);
        // The baseline marked face drops 3/4 of the applied voltage at 1/4 S.
        let marked = scale * (9.0 / 64.0);
        let certificate = base
            .certify_marked_branch_heat(input, marked, EXACT)
            .unwrap();
        assert_eq!(bounds(certificate.marked_heat()), [marked; 2]);
        assert_eq!(certificate.decision(), BranchHeatDecision::AtOrBelow);
        assert_eq!(
            base.certify_marked_branch_heat(input, marked.next_down(), EXACT)
                .unwrap()
                .decision(),
            BranchHeatDecision::Above
        );
    }
}

#[test]
fn stronger_probe_separates_twins_with_the_same_baseline_and_weaker_power() {
    let a = shunted_series(0.25, 0.25, 21.0 / 16.0);
    let b = shunted_series(6.0, 1.5, 9.0 / 32.0);
    let threshold = 3.0 / 128.0;
    for ([base, weaker, stronger], marked, decision) in [
        (&a, 1.0 / 32.0, BranchHeatDecision::Above),
        (&b, 9.0 / 512.0, BranchHeatDecision::AtOrBelow),
    ] {
        // The baseline and weaker powers are 3/2 and 49/32 W in both circuits.
        assert_contains(total(base, &DRIVE, TIGHT), 1.5);
        assert_contains(total(weaker, &DRIVE, TIGHT), 49.0 / 32.0);
        let certificate = base
            .certify_marked_branch_heat(probes(weaker, stronger, &DRIVE), threshold, TIGHT)
            .unwrap();
        assert_contains(certificate.marked_heat(), marked);
        assert_eq!(certificate.decision(), decision);
    }
    // The stronger powers are 37/24 and 249/160 W.
    assert!(total(&a[2], &DRIVE, TIGHT).upper() < total(&b[2], &DRIVE, TIGHT).lower());
    let at_exact_heat = a[0]
        .certify_marked_branch_heat(probes(&a[1], &a[2], &DRIVE), 1.0 / 32.0, TIGHT)
        .unwrap();
    assert_eq!(at_exact_heat.decision(), BranchHeatDecision::Inconclusive);
}

#[test]
fn equal_nonzero_totals_certify_zero_heat_on_the_dangling_face() {
    let [base, weaker, stronger] = [0.5, 1.5, 2.5].map(|marked| {
        circuit(
            2,
            [
                face(Electrode(0), Cell(0), marked),
                face(Electrode(0), Cell(1), 1.0),
                face(Cell(1), Electrode(1), 1.0),
            ],
        )
    });
    for circuit in [&base, &weaker, &stronger] {
        assert_eq!(bounds(total(circuit, &DRIVE, EXACT)), [0.5; 2]);
    }
    let certificate = base
        .certify_marked_branch_heat(probes(&weaker, &stronger, &DRIVE), 0.0, EXACT)
        .unwrap();
    assert_eq!(bounds(certificate.marked_heat()), [0.0; 2]);
    assert_eq!(certificate.decision(), BranchHeatDecision::AtOrBelow);
}

#[test]
fn a_large_shunt_can_hide_a_positive_marked_response() {
    let shunt = 2.0_f64.powi(52);
    let [base, weaker, stronger] = shunted_series(0.25, 0.25, shunt);
    // All three exact totals lie between adjacent watt words, while marked heat is 1/32 W.
    for circuit in [&base, &weaker, &stronger] {
        let enclosure = total(circuit, &DRIVE, TIGHT);
        assert_contains(enclosure, shunt);
        assert_contains(enclosure, shunt.next_up());
    }
    assert_eq!(
        base.certify_marked_branch_heat(probes(&weaker, &stronger, &DRIVE), 1.0 / 32.0, TIGHT),
        Err(BranchHeatProbeError::UnresolvedDifference)
    );
}

#[test]
fn cutoff_decides_at_an_exact_limit_with_identical_probe_bands() {
    let shunt = 2.0_f64.powi(54);
    let [base, weaker, stronger] = [3.0, 9.0, 39.0].map(|marked| {
        circuit(
            2,
            [
                face(Electrode(0), Cell(0), marked),
                face(Cell(0), Electrode(1), 9.0),
                face(Electrode(0), Cell(1), 2.0 * shunt),
                face(Cell(1), Electrode(1), 2.0 * shunt),
            ],
        )
    });
    let input = probes(&weaker, &stronger, &DRIVE);
    assert_eq!(bounds(total(&base, &DRIVE, EXACT)), [shunt, shunt + 4.0]);
    for probe in [&weaker, &stronger] {
        assert_eq!(
            bounds(total(probe, &DRIVE, EXACT)),
            [shunt + 4.0, shunt + 8.0]
        );
    }
    // The baseline heat is 27/16 W. The physical arm alone is too small here.
    let physical_arm = 1587.0 / 1024.0;
    let cutoff = BranchHeatCutoff::new(9, 32).unwrap();
    let limit = 175.0_f64 / 64.0;
    assert_eq!(
        base.certify_marked_branch_heat(input, limit, EXACT),
        Err(BranchHeatProbeError::UnresolvedDifference)
    );
    assert_eq!(
        base.decide_marked_branch_heat(input, limit, cutoff, EXACT),
        Ok(BranchHeatDecision::AtOrBelow)
    );
    for limit in [limit.next_down(), physical_arm] {
        assert_eq!(
            base.decide_marked_branch_heat(input, limit, cutoff, EXACT),
            Ok(BranchHeatDecision::Inconclusive)
        );
    }
}

#[test]
fn physical_cutoff_refutes_a_candidate_when_probe_span_exceeds_range() {
    let shunt = 2.0_f64.powi(54);
    let [base, weaker, stronger] = [1.0, 2.0, 2.0_f64.powi(130)].map(|marked| {
        circuit(
            4,
            [
                face(Cell(0), Cell(1), marked),
                face(Electrode(0), Cell(2), 2.0 * shunt),
                face(Cell(2), Electrode(1), 2.0 * shunt),
                face(Electrode(0), Cell(3), 2.0),
                face(Cell(3), Electrode(1), 2.0),
            ],
        )
    });
    for circuit in [&base, &weaker, &stronger] {
        assert_eq!(bounds(total(circuit, &DRIVE, EXACT)), [shunt, shunt + 4.0]);
    }
    let input = probes(&weaker, &stronger, &DRIVE);
    let cutoff = BranchHeatCutoff::new(0, 1).unwrap();
    assert_eq!(
        base.certify_marked_branch_heat(input, 0.5, EXACT),
        Err(BranchHeatProbeError::UnresolvedDifference)
    );
    assert_eq!(
        base.decide_marked_branch_heat(input, 0.5, cutoff, EXACT),
        Ok(BranchHeatDecision::Inconclusive)
    );
    assert_eq!(
        base.decide_marked_branch_heat(input, 1.0, cutoff, EXACT),
        Err(BranchHeatProbeError::ArithmeticRange)
    );
}

#[test]
fn both_cutoff_bounds_can_equal_the_true_heat() {
    let [base, weaker, stronger] = [1.0, 3.0, 7.0].map(|marked| series(marked, 1.0));
    let input = probes(&weaker, &stronger, &[1.0, -0.0]);
    let cutoff = BranchHeatCutoff::new(1, 2).unwrap();
    let exact_heat = 0.25_f64;
    assert_eq!(
        base.certify_marked_branch_heat(input, exact_heat, EXACT)
            .unwrap()
            .decision(),
        BranchHeatDecision::Inconclusive
    );
    assert_eq!(
        base.decide_marked_branch_heat(input, exact_heat, cutoff, EXACT),
        Ok(BranchHeatDecision::AtOrBelow)
    );
    assert_eq!(
        base.decide_marked_branch_heat(input, exact_heat.next_down(), cutoff, EXACT),
        Ok(BranchHeatDecision::Inconclusive)
    );
    assert_eq!(
        base.decide_marked_branch_heat(input, exact_heat / 2.0, cutoff, EXACT),
        Ok(BranchHeatDecision::Above)
    );
}

#[test]
fn equivalent_cutoff_fractions_share_the_exact_equality_verdict() {
    const REDUCED: Option<BranchHeatCutoff> = BranchHeatCutoff::new(1, 2);
    const UNREDUCED: Option<BranchHeatCutoff> = BranchHeatCutoff::new(1_073_741_823, 2_147_483_646);
    assert_eq!(REDUCED, UNREDUCED);
    let scale = 1.0 + 2.0_f64.powi(-30);
    let [base, weaker, stronger] =
        [scale, 3.0 * scale, 7.0 * scale].map(|marked| series(marked, scale));
    let input = probes(&weaker, &stronger, &DRIVE);
    let limit = scale / 4.0;
    assert_eq!(
        base.certify_marked_branch_heat(input, limit, EXACT)
            .unwrap()
            .decision(),
        BranchHeatDecision::Inconclusive
    );
    for cutoff in [REDUCED.unwrap(), UNREDUCED.unwrap()] {
        assert_eq!(
            base.decide_marked_branch_heat(input, limit, cutoff, EXACT),
            Ok(BranchHeatDecision::AtOrBelow)
        );
    }
}

#[test]
fn cutoff_requires_one_positive_level_and_a_fraction_within_the_unit_interval() {
    assert!(BranchHeatCutoff::new(0, 0).is_none());
    assert!(BranchHeatCutoff::new(2, 1).is_none());
    assert!(BranchHeatCutoff::new(1, 1).is_some());
    let cutoff = BranchHeatCutoff::new(0, 1).unwrap();
    let [base, weaker, stronger] = [1.0, 3.0, 7.0].map(|marked| series(marked, 1.0));
    for drive in [[1.0, 0.5], [0.0, 0.0], [-1.0, 0.0], [f64::INFINITY, 0.0]] {
        assert_eq!(
            base.decide_marked_branch_heat(probes(&weaker, &stronger, &drive), 0.25, cutoff, EXACT),
            Err(BranchHeatProbeError::CutoffDrive)
        );
    }
    let oversized_drive = [f64::NAN, 0.0, 1.0];
    assert_eq!(
        base.decide_marked_branch_heat(
            probes(&weaker, &stronger, &oversized_drive),
            0.25,
            cutoff,
            EXACT
        ),
        Err(BranchHeatProbeError::Solve {
            run: BranchHeatRun::Baseline,
            error: SolveError::Evaluation(Error::Shape {
                field: Field::ElectrodePotential,
                expected: 2,
                actual: 3,
            }),
        })
    );
}

#[test]
fn probes_bind_ordered_faces_unmarked_materials_and_the_common_drive() {
    let base = series(0.25, 0.75);
    let weaker = series(1.25, 0.75);
    let stronger = series(2.25, 0.75);
    let extra_edit = series(1.25, 1.0);
    let reordered = circuit(1, [stronger.faces()[1], stronger.faces()[0]]);
    for (input, expected) in [
        (
            probes(&extra_edit, &stronger, &DRIVE),
            BranchHeatProbeError::UnmarkedChange {
                run: BranchHeatRun::Weaker,
                face: 1,
            },
        ),
        (
            probes(&weaker, &reordered, &DRIVE),
            BranchHeatProbeError::FaceGeometry {
                run: BranchHeatRun::Stronger,
                face: 0,
            },
        ),
        (
            probes(&stronger, &weaker, &DRIVE),
            BranchHeatProbeError::ConductanceOrder,
        ),
        (
            probes(&weaker, &stronger, &[1.0]),
            BranchHeatProbeError::Solve {
                run: BranchHeatRun::Baseline,
                error: SolveError::Evaluation(Error::Shape {
                    field: Field::ElectrodePotential,
                    expected: 2,
                    actual: 1,
                }),
            },
        ),
    ] {
        assert_eq!(
            base.certify_marked_branch_heat(input, 0.0, EXACT),
            Err(expected)
        );
    }
}

#[test]
fn nominal_conductivity_increases_can_leave_stored_conductance_unchanged() {
    let area = f64::from_bits(1);
    let conductivities = [1.0, 1.0_f64.next_up(), 2.0];
    assert_eq!(
        conductivities.map(|conductivity| conductivity * area),
        [area, area, 2.0 * area]
    );
    let [base, weaker, stronger] = conductivities.map(|conductivity| {
        circuit(
            1,
            [
                Face {
                    area,
                    ..face(Electrode(0), Cell(0), conductivity)
                },
                face(Cell(0), Electrode(1), 1.0),
            ],
        )
    });
    assert_eq!(
        base.certify_marked_branch_heat(probes(&weaker, &stronger, &DRIVE), 0.0, EXACT),
        Err(BranchHeatProbeError::ConductanceOrder)
    );
}

#[test]
fn positive_heat_below_the_smallest_word_leaves_zero_limit_inconclusive() {
    let smallest = f64::from_bits(1);
    let [base, weaker, stronger] = [smallest, 1.0, 2.0].map(|marked| series(marked, 1.0));
    let options = SolveOptions {
        tolerance_amperes: 1e-12,
        ..EXACT
    };
    let input = probes(&weaker, &stronger, &[0.5, 0.0]);
    let certificate = base
        .certify_marked_branch_heat(input, 0.0, options)
        .unwrap();
    // The exact heat is smallest / (4 * (1 + smallest)^2).
    assert_eq!(certificate.marked_heat().lower(), 0.0);
    assert!(certificate.marked_heat().upper() >= smallest);
    assert_eq!(certificate.decision(), BranchHeatDecision::Inconclusive);
    let cutoff = BranchHeatCutoff::new(1, 2).unwrap();
    assert_eq!(
        base.decide_marked_branch_heat(input, 0.0, cutoff, options),
        Ok(BranchHeatDecision::Inconclusive)
    );
    assert_eq!(
        base.decide_marked_branch_heat(input, smallest, cutoff, options),
        Err(BranchHeatProbeError::ArithmeticRange)
    );
}
