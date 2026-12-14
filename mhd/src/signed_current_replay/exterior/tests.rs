use std::num::NonZeroU128;

use super::*;

const ZERO: Rational = Rational::ZERO;
const ONE: Rational = Rational::ONE;
const SMALL: Limits = Limits {
    faces: 8,
    cells: 6,
    probes: 2,
    scratch_values: 64,
    exterior_reads: 1,
};

fn fraction(numerator: i128, denominator: u128) -> Rational {
    Rational::new(numerator, NonZeroU128::new(denominator).unwrap()).unwrap()
}

fn unit_faces<const N: usize>(endpoints: [(usize, usize); N]) -> [Face; N] {
    endpoints.map(|(tail, head)| Face::new(tail, head, ONE).unwrap())
}

fn rows<const N: usize, const D: usize>(
    ids: [usize; N],
    currents: &[[Rational; D]; N],
) -> [FlowRow<'_>; N] {
    std::array::from_fn(|i| FlowRow {
        face: ids[i],
        currents: &currents[i],
    })
}

struct Detour {
    faces: [Face; 5],
    current: [Rational; 5],
    potential: [Rational; 5],
}

impl Detour {
    fn new() -> Self {
        Self {
            faces: unit_faces([(0, 4), (0, 1), (1, 2), (2, 3), (3, 4)]),
            current: [ONE, ZERO, ZERO, ZERO, ZERO],
            potential: [fraction(-1, 3), ZERO, ZERO, ZERO, fraction(1, 3)],
        }
    }

    fn source(&self, exterior_reads: usize) -> Source<'_> {
        Source::verify(
            &self.faces,
            5,
            ONE,
            SourceWitness {
                current: &self.current,
                correction: &self.current,
                potential: &self.potential,
            },
            Limits {
                exterior_reads,
                ..SMALL
            },
        )
        .unwrap()
    }

    fn probes(&self) -> [Probe<'_>; 1] {
        [Probe {
            face: 0,
            share: ONE,
            potential: &self.potential,
        }]
    }
}

#[test]
fn detour_needs_both_middle_records_and_keeps_the_best_interval() {
    let detour = Detour::new();
    let source = detour.source(2);
    assert_eq!(source.residual_budget(), fraction(1, 3));
    let probes = detour.probes();
    let mut replay = Replay::new(&source, &[0, 4], &probes).unwrap();
    assert!(replay.best_interval().is_none());
    let request = HeatRange::new(ZERO, fraction(1, 3)).unwrap();
    let direct = rows([0], &[[ONE]]);
    for (exterior, reads, visits) in [(&[][..], 0, 3), (&[2][..], 1, 7)] {
        let certificate = replay
            .verify(
                PrimalWitness {
                    exterior,
                    flow: &direct,
                },
                request,
            )
            .unwrap();
        // Omitted crossing rows still contribute the trial gradient.
        assert_eq!(certificate.gram_entry(0, 0), Some(fraction(1, 3)));
        assert_eq!(certificate.verdict(), Verdict::Unresolved);
        assert_eq!(
            (replay.exterior_reads(), replay.row_visits()),
            (reads, visits)
        );
    }

    let detour_currents = [4, 1, 1, 1, 1].map(|n| [fraction(n, 5)]);
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[2, 3],
                flow: &rows([0, 1, 2, 3, 4], &detour_currents),
            },
            request,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(fraction(2, 15)));
    assert_eq!(certificate.verdict(), Verdict::Contained);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (2, 12));
    let best = certificate.interval();
    assert_eq!(replay.best_interval(), Some(best));

    let repeated = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &direct,
            },
            request,
        )
        .unwrap();
    assert_eq!(repeated.gram_entry(0, 0), Some(fraction(1, 3)));
    assert_eq!(repeated.interval(), best);
    assert_eq!(repeated.verdict(), Verdict::Contained);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (2, 15));
}

#[test]
fn invalid_support_leaves_the_ledger_and_bad_balance_spends_the_read() {
    let detour = Detour::new();
    let source = detour.source(1);
    let probes = detour.probes();
    let mut replay = Replay::new(&source, &[0, 4], &probes).unwrap();
    let request = HeatRange::new(ZERO, fraction(1, 3)).unwrap();
    let direct = rows([0], &[[ONE]]);
    let best = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &direct,
            },
            request,
        )
        .unwrap()
        .interval();

    for (exterior, face, error, reads, visits) in [
        (&[2][..], 3, Error::FlowSupport(3), 0, 3),
        (&[2][..], 2, Error::ProbeBalance { probe: 0, cell: 0 }, 1, 7),
        // A cached face remains outside support unless this witness admits it.
        (&[][..], 2, Error::FlowSupport(2), 1, 7),
        (
            &[3][..],
            0,
            Error::ReadCap {
                required: 2,
                limit: 1,
            },
            1,
            7,
        ),
    ] {
        let evidence = replay.verify(
            PrimalWitness {
                exterior,
                flow: &rows([face], &[[ONE]]),
            },
            request,
        );
        assert_eq!(evidence.unwrap_err(), error);
        assert_eq!(
            (replay.exterior_reads(), replay.row_visits()),
            (reads, visits)
        );
        assert_eq!(replay.best_interval(), Some(best));
    }

    let retry = replay
        .verify(
            PrimalWitness {
                exterior: &[2],
                flow: &direct,
            },
            request,
        )
        .unwrap();
    assert_eq!(retry.interval(), best);
    assert_eq!(retry.verdict(), Verdict::Unresolved);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (1, 11));
}

#[test]
fn opposite_current_signs_are_settled_by_different_exterior_records() {
    let faces = unit_faces([
        (0, 1),
        (0, 2),
        (0, 3),
        (4, 1),
        (5, 2),
        (3, 4),
        (3, 5),
        (4, 5),
    ]);
    let potential = [ZERO; 6];
    let probes = [0, 1].map(|face| Probe {
        face,
        share: ONE,
        potential: &potential,
    });
    let direct = rows([0, 1], &[[ONE, ZERO], [ZERO, ONE]]);
    let private_currents =
        [[3, 0], [0, 4], [1, 0], [1, 0], [1, 0]].map(|row| row.map(|n| fraction(n, 4)));
    let coupled_currents =
        [[4, 1], [1, 4], [1, -1], [-1, 1], [-1, 1]].map(|row| row.map(|n| fraction(n, 5)));
    let private = rows([0, 1, 2, 3, 5], &private_currents);
    let coupled = rows([0, 1, 3, 4, 7], &coupled_currents);

    for (sign, current, (lower, upper), expected) in [
        (
            -1,
            [4, -4, 0, -3, 3, 0, 0, 3],
            (fraction(6, 5), Rational::integer(3)),
            [Verdict::Unresolved, Verdict::Contained],
        ),
        (
            1,
            [4, 4, -6, -3, -3, -3, -3, 0],
            (fraction(21, 20), fraction(19, 6)),
            [Verdict::Contained, Verdict::Unresolved],
        ),
    ] {
        let request = HeatRange::new(lower, upper).unwrap();
        let current = current.map(|n| fraction(n, 4));
        let correction = [1, sign, 0, 0, 0, 0, 0, 0].map(|n| fraction(n, 4));
        let source = Source::verify(
            &faces,
            6,
            ONE,
            SourceWitness {
                current: &current,
                correction: &correction,
                potential: &potential,
            },
            SMALL,
        )
        .unwrap();
        assert_eq!(source.residual_budget(), fraction(1, 8));

        for ((edge, flow, [diagonal0, cross, diagonal1]), verdict) in [
            (5, &private, [fraction(3, 4), ZERO, ONE]),
            (
                7,
                &coupled,
                [fraction(4, 5), fraction(1, 5), fraction(4, 5)],
            ),
        ]
        .into_iter()
        .zip(expected)
        {
            let mut replay = Replay::new(&source, &[0, 1, 2], &probes).unwrap();
            let base = replay
                .verify(
                    PrimalWitness {
                        exterior: &[],
                        flow: &direct,
                    },
                    request,
                )
                .unwrap();
            assert_eq!(base.verdict(), Verdict::Unresolved);
            assert_eq!(base.gram_entry(0, 0), Some(ONE));
            assert_eq!(base.gram_entry(0, 1), Some(ZERO));
            assert_eq!(base.gram_entry(1, 1), Some(ONE));

            let certificate = replay
                .verify(
                    PrimalWitness {
                        exterior: &[edge],
                        flow,
                    },
                    request,
                )
                .unwrap();
            assert_eq!(certificate.gram_entry(0, 0), Some(diagonal0));
            assert_eq!(certificate.gram_entry(0, 1), Some(cross));
            assert_eq!(certificate.gram_entry(1, 0), Some(cross));
            assert_eq!(certificate.gram_entry(1, 1), Some(diagonal1));
            assert_eq!(
                certificate.verdict(),
                verdict,
                "sign {sign}, exterior record {edge}"
            );
            assert_eq!((replay.exterior_reads(), replay.row_visits()), (1, 11));

            if edge == 5 {
                let best = certificate.interval();
                let evidence = replay.verify(
                    PrimalWitness {
                        exterior: &[7],
                        flow: &coupled,
                    },
                    request,
                );
                assert_eq!(
                    evidence.unwrap_err(),
                    Error::ReadCap {
                        required: 2,
                        limit: 1,
                    }
                );
                assert_eq!((replay.exterior_reads(), replay.row_visits()), (1, 11));
                assert_eq!(replay.best_interval(), Some(best));
            }
        }
    }
}

#[test]
fn reversed_parallel_probes_preserve_a_null_direction_and_closed_endpoints() {
    let faces = [
        Face::new(0, 1, fraction(1, 3)).unwrap(),
        Face::from_conductance(1, 0, Rational::integer(3)).unwrap(),
    ];
    let duration = Rational::integer(2);
    let potential = [ZERO; 2];
    let probes = [0, 1].map(|face| Probe {
        face,
        share: fraction(3, 4),
        potential: &potential,
    });
    let source = Source::verify(
        &faces,
        2,
        duration,
        SourceWitness {
            current: &[ONE, ONE],
            correction: &[ONE, ONE],
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(source.residual_budget(), fraction(2, 3));
    assert_eq!(
        Source::verify(
            &faces,
            2,
            duration,
            SourceWitness {
                current: &[ONE, ONE],
                correction: &[ONE, ZERO],
                potential: &potential,
            },
            SMALL,
        )
        .unwrap_err(),
        Error::SourceBalance(0)
    );
    assert_eq!(
        Replay::new(&source, &[0], &probes).unwrap_err(),
        Error::ProbeSupport(0)
    );

    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    let currents = [[1, -1], [-1, 1]].map(|row| row.map(|n| fraction(n, 2)));
    let flow = rows([0, 1], &currents);
    let two = Rational::integer(2);
    let three = Rational::integer(3);
    for (lower, upper, expected) in [
        (ONE, two, Verdict::Contained),
        (ZERO, ONE, Verdict::Unresolved),
        (two, three, Verdict::Unresolved),
        (ZERO, fraction(1, 2), Verdict::Separated),
        (fraction(5, 2), three, Verdict::Separated),
    ] {
        let certificate = replay
            .verify(
                PrimalWitness {
                    exterior: &[],
                    flow: &flow,
                },
                HeatRange::new(lower, upper).unwrap(),
            )
            .unwrap();
        assert_eq!(certificate.gram_entry(0, 0), Some(fraction(1, 6)));
        assert_eq!(certificate.gram_entry(1, 1), Some(fraction(1, 6)));
        assert_eq!(certificate.gram_entry(0, 1), Some(fraction(-1, 6)));
        assert_eq!(certificate.gram_entry(1, 0), Some(fraction(-1, 6)));
        // The linear allowance vanishes in direction (1, 1) despite positive diagonals.
        assert_eq!(certificate.interval().bounds(), (ONE, two));
        assert_eq!(certificate.verdict(), expected);
    }
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (0, 10));
}

#[test]
fn resistance_reduces_the_source_budget_before_the_second_residual_product() {
    let conductance = Rational::from_f64(0.1).unwrap();
    let faces = [Face::from_conductance(0, 1, conductance).unwrap()];
    let potential = [ZERO, fraction(1, 1 << 30)];
    let source = Source::verify(
        &faces,
        2,
        ONE,
        SourceWitness {
            current: &[ZERO],
            correction: &[ZERO],
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(
        source.residual_budget(),
        fraction(3_602_879_701_896_397, 1 << 115)
    );
}

#[test]
fn zero_budget_gives_exact_heat_without_a_directional_contraction() {
    let faces = unit_faces([(0, 1), (1, 0)]);
    let current = [fraction(1, 1 << 30); 2];
    let source = Source::verify(
        &faces,
        2,
        Rational::from_f64(0.1).unwrap(),
        SourceWitness {
            current: &current,
            correction: &[ZERO; 2],
            potential: &[ZERO; 2],
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(source.residual_budget(), ZERO);
    let probes = [0, 1].map(|face| Probe {
        face,
        share: ONE,
        potential: &[ZERO; 2],
    });
    let heat = fraction(3_602_879_701_896_397, 1 << 114);
    let point = HeatRange::new(heat, heat).unwrap();
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    let flow = rows([0, 1], &[[ONE, ZERO], [ZERO, ONE]]);
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &flow,
            },
            point,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(ONE));
    assert_eq!(certificate.interval(), point);
    assert_eq!(certificate.verdict(), Verdict::Contained);
}

#[test]
fn nonzero_source_residual_work_moves_the_exact_probe_center() {
    let faces = unit_faces([(7, 15), (7, 15)]);
    let mut source_potential = [ZERO; 16];
    source_potential[15] = fraction(1, 4);
    let source = Source::verify(
        &faces,
        16,
        ONE,
        SourceWitness {
            current: &[ONE, ZERO],
            correction: &[ONE, ZERO],
            potential: &source_potential,
        },
        Limits { cells: 16, ..SMALL },
    )
    .unwrap();
    assert_eq!(source.residual_budget(), fraction(5, 8));

    let mut probe_potential = [ZERO; 16];
    probe_potential[15] = fraction(1, 2);
    let probes = [Probe {
        face: 0,
        share: ONE,
        potential: &probe_potential,
    }];
    let mut replay = Replay::new(&source, &[7, 15], &probes).unwrap();
    let half_flows = [[fraction(1, 2)]; 2];
    let flow = rows([0, 1], &half_flows);
    // The residual inflow at cell 15 contributes (1/2)(1/2) to the correction drop.
    // The center current is 1 - 1/4 - 1/4 = 1/2.
    let heat = fraction(1, 4);
    let point = HeatRange::new(heat, heat).unwrap();
    assert_eq!(
        replay
            .verify(
                PrimalWitness {
                    exterior: &[],
                    flow: &flow[..1],
                },
                point,
            )
            .unwrap_err(),
        Error::ProbeBalance { probe: 0, cell: 7 }
    );
    assert!(replay.best_interval().is_none());
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &flow,
            },
            point,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(ZERO));
    assert_eq!(certificate.interval(), point);
    assert_eq!(certificate.verdict(), Verdict::Contained);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (0, 4));
}

#[test]
fn zero_center_cancels_resistance_before_forming_a_wide_product() {
    let resistance = Rational::from_f64(0.0001).unwrap();
    assert_eq!(resistance, fraction(7_378_697_629_483_821, 1 << 66));
    let faces = [
        Face::new(0, 1, resistance).unwrap(),
        Face::new(1, 1, resistance).unwrap(),
    ];
    let potential = [ZERO; 2];
    let source = Source::verify(
        &faces,
        2,
        ONE,
        SourceWitness {
            current: &[ZERO; 2],
            correction: &[ZERO, ONE],
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(source.residual_budget(), resistance);
    let probes = [Probe {
        face: 0,
        share: ONE,
        potential: &potential,
    }];
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    // The zero-center upper bound is R * R / R. R² needs a 133-bit denominator.
    let request = HeatRange::new(ZERO, resistance).unwrap();
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &rows([0], &[[ONE]]),
            },
            request,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(resistance));
    assert_eq!(certificate.interval(), request);
    assert_eq!(certificate.verdict(), Verdict::Contained);
}

#[test]
fn tiny_budget_preserves_the_signed_null_direction() {
    let faces = unit_faces([(0, 1), (1, 0)]);
    let correction = [fraction(1, 1 << 60); 2];
    let potential = [ZERO; 2];
    let source = Source::verify(
        &faces,
        2,
        ONE,
        SourceWitness {
            current: &[ONE; 2],
            correction: &correction,
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(source.residual_budget(), fraction(1, 1 << 119));
    let probes = [0, 1].map(|face| Probe {
        face,
        share: fraction(1, 1 << 6),
        potential: &potential,
    });
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    let currents = [[1, -1], [-1, 1]].map(|row| row.map(|value| fraction(value, 2)));
    let flow = rows([0, 1], &currents);
    // The directional allowance is exactly zero. Only the diagonal tail
    // adds to the center heat, by 2^-125.
    let request = HeatRange::new(fraction(1, 1 << 5), fraction((1 << 120) + 1, 1 << 125)).unwrap();
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &flow,
            },
            request,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 1), Some(fraction(-1, 2)));
    assert_eq!(certificate.interval(), request);
    assert_eq!(certificate.verdict(), Verdict::Contained);
}

#[test]
fn balance_overflow_before_material_access_leaves_the_exterior_read_available() {
    let max = i128::MAX;
    let faces = [
        Face::new(0, 1, ONE).unwrap(),
        Face::new(0, 2, fraction(1, max as u128)).unwrap(),
        Face::new(3, 2, ONE).unwrap(),
        Face::new(3, 4, ONE).unwrap(),
    ];
    let potential = [ZERO; 5];
    let source = Source::verify(
        &faces,
        5,
        ONE,
        SourceWitness {
            current: &[ZERO; 4],
            correction: &[ZERO; 4],
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    let probes = [Probe {
        face: 0,
        share: ONE,
        potential: &potential,
    }];
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    let request = HeatRange::new(ZERO, ZERO).unwrap();
    // The base Gram fits at i128::MAX. The next row overflows the cell 2 balance
    // before accessing its resistance.
    let proof = replay.verify(
        PrimalWitness {
            exterior: &[2],
            flow: &rows([1, 2], &[[fraction(max, 1)], [ONE]]),
        },
        request,
    );
    assert_eq!(proof.unwrap_err(), Error::Arithmetic(Stage::Probe));
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (0, 3));
    assert!(replay.best_interval().is_none());

    let retry = replay
        .verify(
            PrimalWitness {
                exterior: &[3],
                flow: &rows([0], &[[ONE]]),
            },
            request,
        )
        .unwrap();
    assert_eq!(retry.gram_entry(0, 0), Some(ONE));
    assert_eq!(retry.interval(), request);
    assert_eq!(retry.verdict(), Verdict::Contained);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (1, 6));
}

#[test]
fn joint_variance_overflow_leaves_later_exterior_reads_available() {
    let faces = unit_faces([(0, 1), (0, 1), (0, 2), (4, 1), (2, 3), (2, 4)]);
    let potential = [ZERO; 5];
    let magnitude = 1 << 32;
    let current = [
        fraction(magnitude, 1),
        fraction(-magnitude, 1),
        ZERO,
        ZERO,
        ZERO,
        ZERO,
    ];
    let source = Source::verify(
        &faces,
        5,
        ONE,
        SourceWitness {
            current: &current,
            correction: &[ONE, fraction(-1, 1), ZERO, ZERO, ZERO, ZERO],
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(source.residual_budget(), fraction(2, 1));
    let probes = [0, 1].map(|face| Probe {
        face,
        share: ONE,
        potential: &potential,
    });
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    let request = HeatRange::new(ZERO, fraction(2 * magnitude * magnitude + 12, 1)).unwrap();

    // The first base row has a variance contribution of 2^129 while its Gram fits.
    let currents = [[magnitude, 0], [1 - magnitude, 1]].map(|row| row.map(|n| fraction(n, 1)));
    let proof = replay.verify(
        PrimalWitness {
            exterior: &[4],
            flow: &rows([0, 1], &currents),
        },
        request,
    );
    assert_eq!(proof.unwrap_err(), Error::Arithmetic(Stage::Heat));
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (0, 1));
    assert!(replay.best_interval().is_none());

    let retry = replay
        .verify(
            PrimalWitness {
                exterior: &[5],
                flow: &rows([2, 3, 5], &[[ONE, ONE]; 3]),
            },
            request,
        )
        .unwrap();
    assert_eq!(retry.gram_entry(0, 1), Some(fraction(3, 1)));
    assert_eq!(
        retry.interval().bounds(),
        (fraction(2 * magnitude * magnitude, 1), request.upper)
    );
    assert_eq!(retry.verdict(), Verdict::Contained);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (1, 6));
}

#[test]
fn debug_summaries_omit_unread_material_and_frozen_input_tables() {
    let unread_resistance = 9_876_543_211;
    let source_voltage = 8_765_432_109;
    let probe_voltage = 7_654_321_098;
    let faces = [
        Face::new(0, 1, ONE).unwrap(),
        Face::new(2, 3, Rational::integer(unread_resistance)).unwrap(),
    ];
    let source_potential = [Rational::integer(source_voltage); 4];
    let source = Source::verify(
        &faces,
        4,
        ONE,
        SourceWitness {
            current: &[ZERO; 2],
            correction: &[ZERO; 2],
            potential: &source_potential,
        },
        Limits {
            exterior_reads: 0,
            ..SMALL
        },
    )
    .unwrap();
    let probe_potential = [
        Rational::integer(probe_voltage),
        Rational::integer(probe_voltage),
        ZERO,
        ZERO,
    ];
    let probes = [Probe {
        face: 0,
        share: ONE,
        potential: &probe_potential,
    }];
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &rows([0], &[[ONE]]),
            },
            HeatRange::new(ZERO, ZERO).unwrap(),
        )
        .unwrap();
    assert_eq!(replay.exterior_reads(), 0);

    for (name, summary) in [
        ("Source", format!("{source:#?}")),
        ("Replay", format!("{replay:#?}")),
        ("Certificate", format!("{certificate:#?}")),
    ] {
        assert!(summary.starts_with(name), "{summary}");
        for value in [unread_resistance, source_voltage, probe_voltage] {
            assert!(!summary.contains(&value.to_string()), "{summary}");
        }
        for table in [
            "faces",
            "current",
            "potential",
            "residual",
            "probes",
            "gram",
        ] {
            assert!(!summary.contains(&format!("{table}: [")), "{summary}");
        }
    }
}

#[test]
fn scratch_limit_counts_gram_and_sparse_balance_together() {
    let faces = unit_faces([(0, 1), (1, 0), (2, 3)]);
    let potential = [ZERO; 4];
    let probes = [0, 1].map(|face| Probe {
        face,
        share: ONE,
        potential: &potential,
    });
    let flow = rows([0, 1], &[[ONE, ZERO], [ZERO, ONE]]);
    let witness = PrimalWitness {
        exterior: &[2],
        flow: &flow,
    };
    let request = HeatRange::new(ZERO, ZERO).unwrap();
    // Two probes need four Gram values and four balance values at cells 0 and 1.
    for scratch_values in [7, 8] {
        let source = Source::verify(
            &faces,
            4,
            ONE,
            SourceWitness {
                current: &[ZERO; 3],
                correction: &[ZERO; 3],
                potential: &potential,
            },
            Limits {
                scratch_values,
                ..SMALL
            },
        )
        .unwrap();
        let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
        let result = replay.verify(witness, request);
        if scratch_values == 7 {
            assert_eq!(result.unwrap_err(), Error::Limit(Table::ScratchValues));
            assert_eq!((replay.exterior_reads(), replay.row_visits()), (0, 0));
            assert!(replay.best_interval().is_none());
        } else {
            let certificate = result.unwrap();
            assert_eq!(certificate.interval(), request);
            assert_eq!(certificate.verdict(), Verdict::Contained);
            assert_eq!((replay.exterior_reads(), replay.row_visits()), (1, 3));
        }
    }
}

#[test]
fn exact_root_with_wide_heat_endpoints_uses_the_coarse_outward_root() {
    let faces = unit_faces([(0, 1), (1, 0), (1, 1)]);
    let potential = [ZERO; 2];
    let denominator = 1_u128 << 40;
    let current = [fraction(1, denominator), fraction(1, denominator), ZERO];
    let correction_denominator = denominator + 1;
    let correction = [ZERO, ZERO, fraction(1, correction_denominator)];
    let source = Source::verify(
        &faces,
        2,
        ONE,
        SourceWitness {
            current: &current,
            correction: &correction,
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(
        source.residual_budget(),
        fraction(1, correction_denominator.pow(2))
    );
    let probes = [Probe {
        face: 0,
        share: ONE,
        potential: &potential,
    }];
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    // The exact radius 1/(2^40 + 1) leaves a reduced squared denominator over
    // 128 bits. Rounding the radius up to 2^-24 gives (2^-40 + 2^-24)^2.
    let request = HeatRange::new(ZERO, fraction(65_537_i128.pow(2), 1 << 80)).unwrap();
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &rows([0], &[[ONE]]),
            },
            request,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(ONE));
    assert_eq!(certificate.interval(), request);
    assert_eq!(certificate.verdict(), Verdict::Contained);
}

#[test]
fn wide_directional_contraction_preserves_an_exact_null_direction() {
    let faces = unit_faces([(0, 1), (1, 0)]);
    let half = fraction(1, 2);
    let current = [half; 2];
    let duration_numerator = 3_602_879_701_896_397;
    let duration = Rational::from_f64(0.1).unwrap();
    assert_eq!(duration, fraction(duration_numerator, 1 << 55));
    let source = Source::verify(
        &faces,
        2,
        duration,
        SourceWitness {
            current: &current,
            correction: &current,
            potential: &[ZERO; 2],
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(source.residual_budget(), half);

    let trial_numerator = (1 << 19) - 1;
    let trials = [trial_numerator, -trial_numerator].map(|n| [ZERO, fraction(n, 1 << 20)]);
    let probes = [0, 1].map(|face| Probe {
        face,
        share: ONE,
        potential: &trials[face],
    });
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    let minus_half = fraction(-1, 2);
    let currents = [[half, minus_half], [minus_half, half]];
    let flow = rows([0, 1], &currents);

    // The two residual columns have opposite signs with equal heat weights.
    // Only the trace allowance widens the interval from D/2 to D/2 + D/2^39.
    let request = HeatRange::new(
        fraction(duration_numerator, 1 << 56),
        fraction(duration_numerator * ((1 << 38) + 1), 1 << 94),
    )
    .unwrap();
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &flow,
            },
            request,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(fraction(1, 1 << 39)));
    assert_eq!(certificate.gram_entry(1, 1), Some(fraction(1, 1 << 39)));
    assert_eq!(certificate.gram_entry(0, 1), Some(fraction(-1, 1 << 39)));
    assert_eq!(certificate.gram_entry(1, 0), Some(fraction(-1, 1 << 39)));
    assert_eq!(certificate.interval(), request);
    assert_eq!(certificate.verdict(), Verdict::Contained);
}

#[test]
fn joint_heat_scales_duration_after_taking_the_variance_root() {
    let faces = unit_faces([(0, 1), (1, 0)]);
    let potential = [ZERO; 2];
    let correction = [fraction(1, 1 << 15); 2];
    let duration = Rational::from_f64(0.1).unwrap();
    let source = Source::verify(
        &faces,
        2,
        duration,
        SourceWitness {
            current: &[ONE; 2],
            correction: &correction,
            potential: &potential,
        },
        SMALL,
    )
    .unwrap();
    assert_eq!(source.residual_budget(), fraction(1, 1 << 29));

    let probes = [0, 1].map(|face| Probe {
        face,
        share: ONE,
        potential: &potential,
    });
    let mut replay = Replay::new(&source, &[0, 1], &probes).unwrap();
    // At duration D the endpoints are D(2 - 2^-13) and D(2 + 2^-13 + 2^-28).
    let duration_numerator = duration.numerator();
    let request = HeatRange::new(
        fraction(duration_numerator * ((1 << 14) - 1), 1 << 68),
        fraction(duration_numerator * ((1 << 29) + (1 << 15) + 1), 1 << 83),
    )
    .unwrap();
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &rows([0, 1], &[[ONE, ZERO], [ZERO, ONE]]),
            },
            request,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(ONE));
    assert_eq!(certificate.gram_entry(1, 1), Some(ONE));
    assert_eq!(certificate.gram_entry(0, 1), Some(ZERO));
    assert_eq!(certificate.gram_entry(1, 0), Some(ZERO));
    assert_eq!(certificate.interval(), request);
    assert_eq!(certificate.verdict(), Verdict::Contained);
}
