use navier_tunnel::{
    MAX_STATIONARY_FACE_PANELS, StationaryFaceFamily, StationaryFaceLimitError as Error,
    StationaryFaceLimitLabel as Label, StationaryFacePanel, StationaryFacePanelDurations as Phases,
    StationaryFacePolynomial as Poly, StationaryFaceSchedule, certify_stationary_face_family,
};

fn word(value: i32) -> Poly {
    [value, 0, 0]
}

fn one_panel(normal: Poly) -> StationaryFacePanel {
    StationaryFacePanel {
        end_x: 8,
        lateral: [word(0), word(8)],
        normal,
    }
}

fn family(panels: &[StationaryFacePanel]) -> StationaryFaceFamily<'_> {
    StationaryFaceFamily {
        denominator: 8,
        axial: [word(8); 2],
        launch_y: word(0),
        launch_z: [0, -4, 0],
        lateral_strip: [-8, 24],
        normal_strip: [-8, 8],
        deadline: panels.last().unwrap().end_x,
        gate: [4, 6],
        panels,
    }
}

fn check(family: StationaryFaceFamily<'_>, durations: &[Phases]) -> Result<Label, Error> {
    certify_stationary_face_family(
        family,
        StationaryFaceSchedule {
            factor: word(1),
            durations,
        },
    )
}

#[test]
fn unchecked_debug_reports_counts_for_large_borrowed_slices() {
    let panels = vec![one_panel(word(0)); 4096];
    let durations = vec![Phases::Single(word(8)); 4096];
    let supplied = format!("{:?}", family(&panels));
    let timing = format!(
        "{:?}",
        StationaryFaceSchedule {
            factor: word(1),
            durations: &durations,
        },
    );
    assert!(supplied.len() < 512 && supplied.contains("panel_count: 4096"));
    assert!(timing.len() < 128 && timing.contains("duration_count: 4096"));
    assert!(!supplied.contains("StationaryFacePanel"));
    assert!(!timing.contains("Single("));
}

#[test]
fn gate_and_clock_ties_preserve_the_actual_positive_scale_sign() {
    let panels = [one_panel([0, 8, 0])];
    let no_lateral = [StationaryFacePanel {
        lateral: [word(0); 2],
        ..panels[0]
    }];
    for (shift, gate_label, clock_label) in [
        (-1, Label::Low, Label::Deadline),
        (0, Label::Hit, Label::Hit),
        (1, Label::Hit, Label::Hit),
    ] {
        let lower_gate = StationaryFaceFamily {
            launch_z: [0, -4, 8 * shift],
            gate: [4, 8],
            ..family(&panels)
        };
        let before = [4, -8 * shift, 0];
        let timings = [Phases::Crossing {
            before,
            after: [4, 8 * shift, 0],
        }];
        assert_eq!(check(lower_gate, &timings), Ok(gate_label));

        let upper_gate = StationaryFaceFamily {
            gate: [0, 4],
            ..lower_gate
        };
        let upper_label = if shift > 0 { Label::High } else { Label::Hit };
        assert_eq!(check(upper_gate, &timings), Ok(upper_label));

        let clock = StationaryFaceFamily {
            axial: [word(8), word(16)],
            launch_z: lower_gate.launch_z,
            deadline: 6,
            gate: [-1, 1],
            ..family(&no_lateral)
        };
        assert_eq!(
            check(
                clock,
                &[Phases::Crossing {
                    before,
                    after: [2, 4 * shift, 0]
                }]
            ),
            Ok(clock_label),
        );
    }
}

#[test]
fn correlated_panels_use_one_joint_field() {
    let half_crossing = Phases::Crossing {
        before: word(4),
        after: word(4),
    };
    for sign in [-1, 1] {
        let panels = [
            one_panel([0, 8 * sign, 0]),
            StationaryFacePanel {
                end_x: 16,
                ..one_panel([0, -8 * sign, 0])
            },
        ];
        let proposal = if sign > 0 {
            half_crossing
        } else {
            Phases::Single(word(8))
        };
        let coupled = StationaryFaceFamily {
            gate: [10, 14],
            ..family(&panels)
        };
        assert_eq!(check(coupled, &[proposal; 2]), Ok(Label::Low));
    }

    let mixed = [
        one_panel([0, 8, 0]),
        StationaryFacePanel {
            end_x: 16,
            ..one_panel([0, 8, 0])
        },
    ];
    assert_eq!(
        check(
            StationaryFaceFamily {
                gate: [10, 14],
                ..family(&mixed)
            },
            &[half_crossing, Phases::Single(word(8))],
        ),
        Ok(Label::Hit),
    );
}

#[test]
fn a_second_normal_scale_and_rational_duration_both_replay_exactly() {
    let panels = [
        StationaryFacePanel {
            lateral: [word(0); 2],
            ..one_panel([0, 8, 0])
        },
        StationaryFacePanel {
            end_x: 16,
            ..one_panel([0, 0, 8])
        },
    ];
    for (r2, expected) in [(2, Label::Hit), (6, Label::Low)] {
        let supplied = StationaryFaceFamily {
            launch_z: [0, -8, -r2],
            gate: [4, 7],
            ..family(&panels)
        };
        assert_eq!(
            check(
                supplied,
                &[
                    Phases::Single(word(8)),
                    Phases::Crossing {
                        before: word(r2),
                        after: word(8 - r2)
                    }
                ]
            ),
            Ok(expected),
        );

        // The above-face speed 1 - epsilon + epsilon^2 makes the
        // final duration rational in the same scale.
        let rational = StationaryFaceFamily {
            axial: [word(8), [8, -8, 8]],
            deadline: 24,
            ..supplied
        };
        assert_eq!(
            certify_stationary_face_family(
                rational,
                StationaryFaceSchedule {
                    factor: [1, -1, 1],
                    durations: &[
                        Phases::Single([8, -8, 8]),
                        Phases::Crossing {
                            before: [r2, -r2, r2],
                            after: word(8 - r2)
                        },
                    ],
                },
            ),
            Ok(expected),
        );
    }

    let false_crossing = StationaryFaceFamily {
        launch_z: [0, -8, -16],
        ..family(&panels)
    };
    assert_eq!(
        check(
            false_crossing,
            &[
                Phases::Single(word(8)),
                Phases::Crossing {
                    before: word(16),
                    after: word(-8)
                }
            ]
        ),
        Err(Error::InvalidSegment { panel: 1 }),
    );
}

#[test]
fn gate_residual_can_depend_on_the_full_fourth_degree() {
    let panels = [StationaryFacePanel {
        lateral: [word(0), [0, 0, 8]],
        ..one_panel([0, 8, -8])
    }];
    let supplied = StationaryFaceFamily {
        launch_y: [0, 0, -4],
        gate: [0, 8],
        ..family(&panels)
    };
    // Final lateral position is -epsilon^3 / (2*(1-epsilon)).
    // Over the common output denominator the only nonzero term is degree four.
    assert_eq!(
        certify_stationary_face_family(
            supplied,
            StationaryFaceSchedule {
                factor: [0, 1, -1],
                durations: &[Phases::Crossing {
                    before: [0, 4, 0],
                    after: [0, 4, -8]
                }],
            },
        ),
        Ok(Label::Low),
    );
}

#[test]
fn reaching_the_final_plane_cannot_compensate_for_missing_an_internal_axial_end() {
    let panels = [
        one_panel(word(0)),
        StationaryFacePanel {
            end_x: 16,
            ..one_panel(word(0))
        },
    ];
    let supplied = StationaryFaceFamily {
        gate: [0, 0],
        ..family(&panels)
    };

    assert_eq!(
        check(supplied, &[Phases::Single(word(8)); 2]),
        Ok(Label::Hit),
    );
    // The durations sum to two, but the first ends at x = 1 + ε/8.
    assert_eq!(
        check(
            supplied,
            &[Phases::Single([8, 1, 0]), Phases::Single([8, -1, 0])]
        ),
        Err(Error::WrongAxialEnd { panel: 0 }),
    );
}

#[test]
fn false_crossings_internal_face_contacts_and_closed_strip_endpoints_are_refused() {
    let panels = [one_panel([0, 8, 0])];
    assert_eq!(
        check(
            family(&panels),
            &[Phases::Crossing {
                before: word(2),
                after: word(6)
            }]
        ),
        Err(Error::InvalidCrossing { panel: 0 }),
    );
    assert_eq!(
        check(family(&panels), &[Phases::Single(word(8))]),
        Err(Error::InvalidSegment { panel: 0 }),
    );
    assert_eq!(
        check(
            StationaryFaceFamily {
                launch_z: [0, -8, 0],
                gate: [0, 0],
                ..family(&panels)
            },
            &[Phases::Single(word(8))],
        ),
        Ok(Label::Hit),
    );

    let pair = [
        panels[0],
        StationaryFacePanel {
            end_x: 16,
            ..panels[0]
        },
    ];
    assert_eq!(
        check(
            StationaryFaceFamily {
                launch_z: [0, -8, 0],
                ..family(&pair)
            },
            &[Phases::Single(word(8)); 2]
        ),
        Err(Error::OnInternalBoundary { panel: 0 }),
    );

    let moving = [StationaryFacePanel {
        lateral: [word(8); 2],
        ..one_panel(word(0))
    }];
    assert_eq!(
        check(
            StationaryFaceFamily {
                lateral_strip: [-8, 8],
                ..family(&moving)
            },
            &[Phases::Single(word(8))]
        ),
        Err(Error::LeavesStrip { panel: 0 }),
    );
    let oversized = [panels[0]; MAX_STATIONARY_FACE_PANELS + 1];
    assert_eq!(check(family(&oversized), &[]), Err(Error::TooManyPanels));
    assert_eq!(
        certify_stationary_face_family(
            family(&panels),
            StationaryFaceSchedule {
                factor: [0, -1, 0],
                durations: &[Phases::Single(word(8))],
            },
        ),
        Err(Error::InvalidTimeFactor),
    );
}
