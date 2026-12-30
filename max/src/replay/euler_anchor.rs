//! Replay fitted moment anchors against exact admitted Euler words.

use crate::replay::euler::euler_word::window::{
    AnchorCertificate, Error, MAX_ANCHOR_PRECISION, MAX_TAYLOR_ORDER, Ratio, SignedRatio,
    SpectralFrame, verify_anchors,
};
use crate::replay::euler::euler_word::{Admitted, Duration, State, StepHeader, Word, verify};

const fn q(numerator: u128, denominator: u128) -> Ratio {
    Ratio {
        numerator,
        denominator,
    }
}

const fn s(numerator: i128, denominator: u128) -> SignedRatio {
    SignedRatio {
        negative: numerator < 0,
        magnitude: q(numerator.unsigned_abs(), denominator),
    }
}

const fn step(numerator: u32, generator_denominator: u32) -> StepHeader {
    StepHeader {
        generator_denominator,
        duration: Duration {
            numerator,
            denominator: 1,
        },
        next_denominator: 1,
    }
}

const ZERO: Ratio = q(0, 1);
const ONE: Ratio = q(1, 1);
const HALF: Ratio = q(1, 2);
const NODES: [Ratio; 4] = [q(1, 8), q(3, 8), q(5, 8), ONE];
#[rustfmt::skip]
const MIX: [Ratio; 12] = [
    ONE,  ZERO, ZERO,
    ZERO, ZERO, HALF,
    ZERO, ZERO, HALF,
    ZERO, ONE,  ZERO,
];
#[rustfmt::skip]
const FITTED: [SignedRatio; 9] = [
    s(1, 1),  s(1, 1), s(1, 1),
    s(1, 8),  s(1, 1), s(1, 2),
    s(1, 64), s(1, 1), s(35, 128),
];
#[rustfmt::skip]
const INVERSE: [SignedRatio; 9] = [
    s(232, 147), s(-248, 49), s(512, 147),
    s(9, 49),    s(-88, 49),  s(128, 49),
    s(-16, 21),  s(48, 7),    s(-128, 21),
];

// The last anchor mixes 3/8 and 5/8 equally. Its true second moment is
// 17/64, so its fitted value 35/128 differs by 1/128.
const MIXED: AnchorCertificate<'static> = AnchorCertificate {
    degrees: &[1, 2],
    nodes: &NODES,
    mix: &MIX,
    fitted: &FITTED,
    inverse: &INVERSE,
    radius: q(1, 48),
    precision: 12,
    taylor_order: 2,
};

const FRAME: SpectralFrame<'static> = SpectralFrame {
    spacing: HALF,
    degrees: &[0, 1, 2],
    vectors: &[1, 0, 0, 0, 1, 1, 0, 1, -1],
};

fn mixed_word() -> Admitted<'static> {
    const STEPS: [StepHeader; 3] = [step(2, 4), step(16, 4), step(2, 4)];
    verify(Word {
        initial: State {
            numerators: &[1, 0, 0],
            denominator: 1,
        },
        steps: &STEPS,
        generators: &[
            0, 0, 0, 0, 3, -1, 0, -1, 3, // first step
            0, 0, 0, 0, 3, -1, 0, -1, 3, // same generator, different duration
            0, 0, 0, 0, 2, 0, 0, 0, 6, // different generator
        ],
        endpoints: &[1, 0, 0, 1, 0, 0, 1, 0, 0],
    })
    .unwrap()
}

fn mixed_error(certificate: AnchorCertificate<'_>) -> Error {
    verify_anchors(mixed_word(), 0, q(6, 1), FRAME, certificate).unwrap_err()
}

const SCALAR_DENOMINATOR: u32 = u32::MAX;
const SCALAR_EXACT: AnchorCertificate<'static> = AnchorCertificate {
    degrees: &[1],
    nodes: &[HALF, ONE],
    mix: &[ONE, ZERO, ZERO, ONE],
    fitted: &[s(1, 1), s(1, 1), s(1, 2), s(1, 1)],
    inverse: &[s(2, 1), s(-2, 1), s(-1, 1), s(2, 1)],
    radius: q(1, 1 << 65),
    precision: 1,
    taylor_order: 1,
};

fn scalar_request_at_half_cutoff() -> (Admitted<'static>, SpectralFrame<'static>, Ratio) {
    const D: u32 = SCALAR_DENOMINATOR;
    const STEPS: [StepHeader; 1] = [StepHeader {
        generator_denominator: D,
        duration: Duration {
            numerator: D - 1,
            denominator: D,
        },
        next_denominator: 1,
    }];
    const GENERATORS: [i64; 1] = [D as i64 + 1];
    let admitted = verify(Word {
        initial: State {
            numerators: &[0],
            denominator: 1,
        },
        steps: &STEPS,
        generators: &GENERATORS,
        endpoints: &[0],
    })
    .unwrap();
    let frame = SpectralFrame {
        spacing: q(u128::from(D) + 1, u128::from(D)),
        degrees: &[1],
        vectors: &[1],
    };
    // The selected step has gamma = (D^2 - 1)/D^2 and the deadline gives span = 1.
    let deadline = q(u128::from(D), u128::from(D) + 1);
    (admitted, frame, deadline)
}

#[test]
fn exact_fit_replays_a_public_step_at_the_half_cutoff() {
    let (admitted, frame, deadline) = scalar_request_at_half_cutoff();
    let certificate = SCALAR_EXACT;
    let replay = verify_anchors(admitted, 0, deadline, frame, certificate).unwrap();
    assert_eq!(replay.window().word().word(), admitted.word());
    assert_eq!(replay.window().deadline(), deadline);
    assert_eq!(replay.certificate().nodes, certificate.nodes);

    let squareable = AnchorCertificate {
        radius: q(1, u64::MAX as u128),
        ..certificate
    };
    verify_anchors(admitted, 0, deadline, frame, squareable).unwrap();

    for radius in [ZERO, q(1, 0)] {
        assert_eq!(
            verify_anchors(
                admitted,
                0,
                deadline,
                frame,
                AnchorCertificate {
                    radius,
                    ..certificate
                },
            )
            .unwrap_err(),
            Error::InvalidCertificate
        );
    }
    assert_eq!(
        verify_anchors(
            admitted,
            0,
            deadline,
            frame,
            AnchorCertificate {
                nodes: &[q(1, 4), ONE],
                ..certificate
            },
        )
        .unwrap_err(),
        Error::ArithmeticLimit
    );

    // Both fitted masses stay positive when the first inverse row doubles.
    let wrong_inverse = [s(4, 1), s(-4, 1), s(-1, 1), s(2, 1)];
    let wrong_first_row = [s(0, 1), s(1, 1), s(1, 2), s(1, 1)];
    for invalid in [
        AnchorCertificate {
            inverse: &wrong_inverse,
            ..certificate
        },
        AnchorCertificate {
            fitted: &wrong_first_row,
            ..certificate
        },
    ] {
        for (radius, expected) in [
            (q(1, 1 << 64), Error::ArithmeticLimit),
            (q(1, u64::MAX as u128), Error::InvalidCertificate),
        ] {
            assert_eq!(
                verify_anchors(
                    admitted,
                    0,
                    deadline,
                    frame,
                    AnchorCertificate { radius, ..invalid },
                )
                .unwrap_err(),
                expected
            );
        }
    }
}

#[test]
fn scalar_linear_replay_accepts_a_perturbed_fit_at_the_half_cutoff() {
    let (admitted, frame, deadline) = scalar_request_at_half_cutoff();
    let step_denominator = u128::from(SCALAR_DENOMINATOR);
    let target_numerator = step_denominator.pow(2);
    let target_denominator = 2 * target_numerator - 1;
    assert!(target_denominator.checked_mul(target_denominator).is_none());

    // Moving the first fitted moment below 1/2 by half the radius makes the
    // scalar displacement and the right facet inequalities both tight.
    let certificate = AnchorCertificate {
        fitted: &[
            s(1, 1),
            s(1, 1),
            s(target_numerator as i128 - 1, target_denominator),
            s(1, 1),
        ],
        inverse: &[
            s(target_denominator as i128, target_numerator),
            s(-(target_denominator as i128), target_numerator),
            s(1 - target_numerator as i128, target_numerator),
            s(target_denominator as i128, target_numerator),
        ],
        radius: q(1, target_denominator),
        ..SCALAR_EXACT
    };
    let replay = verify_anchors(admitted, 0, deadline, frame, certificate).unwrap();
    assert_eq!(replay.certificate().fitted, certificate.fitted);
    assert_eq!(replay.certificate().radius, certificate.radius);

    // Halving the first inverse row preserves the scalar inequalities for
    // that row but breaks the inverse identity.
    let wrong_inverse = [
        s(target_denominator as i128, 2 * target_numerator),
        s(-(target_denominator as i128), 2 * target_numerator),
        certificate.inverse[2],
        certificate.inverse[3],
    ];
    assert_eq!(
        verify_anchors(
            admitted,
            0,
            deadline,
            frame,
            AnchorCertificate {
                inverse: &wrong_inverse,
                ..certificate
            },
        )
        .unwrap_err(),
        Error::ArithmeticLimit
    );
}

#[test]
fn exact_fit_checks_every_mixed_anchor_coordinate() {
    let mut fitted = FITTED;
    fitted[8] = s(17, 64);
    #[rustfmt::skip]
    let inverse = [
        s(120, 77), s(-376, 77), s(256, 77),
        s(13, 77),  s(-128, 77), s(192, 77),
        s(-8, 11),  s(72, 11),   s(-64, 11),
    ];
    let radius = q(1, 1 << 65);
    let certificate = AnchorCertificate {
        fitted: &fitted,
        inverse: &inverse,
        radius,
        ..MIXED
    };
    verify_anchors(mixed_word(), 0, q(6, 1), FRAME, certificate).unwrap();
    assert_eq!(
        mixed_error(AnchorCertificate { radius, ..MIXED }),
        Error::ArithmeticLimit
    );
}

#[test]
fn matching_only_one_directed_endpoint_does_not_certify_an_exact_fit() {
    const STEPS: [StepHeader; 1] = [step(1, 9)];
    let admitted = verify(Word {
        initial: State {
            numerators: &[0],
            denominator: 1,
        },
        steps: &STEPS,
        generators: &[1],
        endpoints: &[0],
    })
    .unwrap();
    let frame = SpectralFrame {
        spacing: q(1, 9),
        degrees: &[1],
        vectors: &[1],
    };
    // The degree-one interval for 5/8 is [1/2, 3/4] at precision two.
    // The target 9/10 has positive masses for either fit, and each misses the radius bound.
    for (left_fit, inverse) in [
        (s(1, 2), [s(2, 1), s(-2, 1), s(-1, 1), s(2, 1)]),
        (s(3, 4), [s(4, 1), s(-4, 1), s(-3, 1), s(4, 1)]),
    ] {
        let certificate = AnchorCertificate {
            degrees: &[1],
            nodes: &[q(5, 8), ONE],
            mix: &[ONE, ZERO, ZERO, ONE],
            fitted: &[s(1, 1), s(1, 1), left_fit, s(1, 1)],
            inverse: &inverse,
            radius: q(1, 16),
            precision: 2,
            taylor_order: 1,
        };
        assert_eq!(
            verify_anchors(admitted, 0, q(9, 1), frame, certificate).unwrap_err(),
            Error::InvalidCertificate
        );
    }
}

#[test]
fn scalar_displacement_at_equality_still_requires_facet_margin() {
    const STEPS: [StepHeader; 1] = [step(1, 7)];
    let admitted = verify(Word {
        initial: State {
            numerators: &[0],
            denominator: 1,
        },
        steps: &STEPS,
        generators: &[9],
        endpoints: &[0],
    })
    .unwrap();
    let frame = SpectralFrame {
        spacing: q(9, 7),
        degrees: &[1],
        vectors: &[1],
    };
    let certificate = AnchorCertificate {
        degrees: &[1],
        nodes: &[HALF, ONE],
        mix: &[ONE, ZERO, ZERO, ONE],
        fitted: &[s(1, 1), s(1, 1), s(3, 8), s(1, 1)],
        inverse: &[s(8, 5), s(-8, 5), s(-3, 5), s(8, 5)],
        radius: q(1, 4),
        precision: 1,
        taylor_order: 1,
    };
    // The target 7/16 has fitted masses 9/10 and 1/10. The displacement
    // equals half the radius, but the slope comparison needs mass 2/5.
    assert_eq!(
        verify_anchors(admitted, 0, q(7, 9), frame, certificate).unwrap_err(),
        Error::InvalidCertificate
    );
}

#[test]
fn mixed_anchor_replay_binds_the_selected_word_step_and_physical_deadline() {
    let admitted = mixed_word();
    let deadline = q(6, 1);
    let certificate = MIXED;
    // This two-degree fit has nonzero error in its last coordinate and uses squared replay.
    let replay = verify_anchors(admitted, 0, deadline, FRAME, certificate).unwrap();
    let window = replay.window();
    assert_eq!(window.word().word(), admitted.word());
    assert_eq!(window.step_index(), 0);
    assert_eq!(window.deadline(), deadline);
    assert_eq!(window.spacing(), FRAME.spacing);
    assert_eq!(replay.certificate().degrees, MIXED.degrees);
    assert_eq!(replay.certificate().nodes, MIXED.nodes);
    assert_eq!(replay.certificate().mix, MIXED.mix);
    assert!(std::ptr::eq(
        replay.certificate().fitted,
        certificate.fitted
    ));
    assert!(std::ptr::eq(
        replay.certificate().inverse,
        certificate.inverse
    ));

    assert_eq!(
        verify_anchors(admitted, 1, deadline, FRAME, MIXED).unwrap_err(),
        Error::InvalidCertificate
    );
    assert_eq!(
        verify_anchors(admitted, 2, deadline, FRAME, MIXED).unwrap_err(),
        Error::InvalidSpectrum
    );
    assert_eq!(
        verify_anchors(admitted, 0, q(5, 1), FRAME, MIXED).unwrap_err(),
        Error::InvalidCertificate
    );
    assert_eq!(
        mixed_error(AnchorCertificate {
            degrees: &[1, 3],
            ..MIXED
        }),
        Error::UncoveredSpectrum
    );
}

#[test]
fn anchor_dimensions_and_precision_are_bounded_before_replay() {
    // Four nodes for two degrees are allowed. The five-node table has the
    // correct mixing length but exceeds the coefficient-count profile.
    verify_anchors(mixed_word(), 0, q(6, 1), FRAME, MIXED).unwrap();
    let five_nodes = AnchorCertificate {
        nodes: &[q(1, 8), q(1, 4), q(3, 8), q(5, 8), ONE],
        mix: &[
            HALF, ZERO, ZERO, HALF, ZERO, ZERO, ZERO, ZERO, HALF, ZERO, ZERO, HALF, ZERO, ONE, ZERO,
        ],
        ..MIXED
    };
    for certificate in [
        five_nodes,
        AnchorCertificate {
            precision: MAX_ANCHOR_PRECISION + 1,
            ..MIXED
        },
        AnchorCertificate {
            taylor_order: MAX_TAYLOR_ORDER + 1,
            ..MIXED
        },
    ] {
        assert_eq!(mixed_error(certificate), Error::ProfileLimit);
    }
    for certificate in [
        AnchorCertificate {
            degrees: &[1, 1],
            ..MIXED
        },
        AnchorCertificate {
            nodes: &[],
            ..MIXED
        },
        AnchorCertificate {
            mix: &MIX[..11],
            ..MIXED
        },
        AnchorCertificate {
            fitted: &FITTED[..8],
            ..MIXED
        },
        AnchorCertificate {
            inverse: &INVERSE[..8],
            ..MIXED
        },
    ] {
        assert_eq!(mixed_error(certificate), Error::InvalidCertificate);
    }
}

#[test]
fn support_nodes_must_be_positive_distinct_ordered_and_at_most_one() {
    for nodes in [
        [ZERO, NODES[1], NODES[2], ONE],
        [NODES[0], q(2, 16), NODES[2], ONE],
        [NODES[0], NODES[2], NODES[1], ONE],
        [NODES[0], NODES[1], NODES[2], q(9, 8)],
    ] {
        assert_eq!(
            mixed_error(AnchorCertificate {
                nodes: &nodes,
                ..MIXED
            }),
            Error::InvalidCertificate
        );
    }
}

#[test]
fn support_comparison_does_not_require_the_product_to_fit() {
    const STEPS: [StepHeader; 1] = [step(1, 2)];
    let admitted = verify(Word {
        initial: State {
            numerators: &[0],
            denominator: 1,
        },
        steps: &STEPS,
        generators: &[1],
        endpoints: &[0],
    })
    .unwrap();
    let frame = SpectralFrame {
        spacing: HALF,
        degrees: &[1],
        vectors: &[1],
    };
    let certificate = AnchorCertificate {
        degrees: &[1],
        nodes: &[q((1 << 50) + 1, 1 << 51), ONE],
        mix: &[ONE, ZERO, ZERO, ONE],
        fitted: &[s(1, 1), s(1, 1), s(1, 2), s(1, 1)],
        inverse: &[s(2, 1), s(-2, 1), s(-1, 1), s(2, 1)],
        radius: q(1, 8),
        precision: 52,
        taylor_order: 1,
    };
    // The sum is 2 + 2^-80. Its product with the first node has reduced
    // denominator 2^131, but the node and the reciprocal each fit.
    let deadline = q((1 << 80) + 1, 1 << 79);
    verify_anchors(admitted, 0, deadline, frame, certificate).unwrap();
    assert_eq!(
        verify_anchors(
            admitted,
            0,
            deadline,
            frame,
            AnchorCertificate {
                nodes: &[q((1 << 50) - 1, 1 << 51), ONE],
                ..certificate
            },
        )
        .unwrap_err(),
        Error::InvalidCertificate
    );
    verify_anchors(
        admitted,
        0,
        q(2, 1),
        frame,
        AnchorCertificate {
            nodes: &[HALF, ONE],
            ..certificate
        },
    )
    .unwrap();
}

#[test]
fn mixed_columns_require_normalization_and_every_node_must_be_used() {
    let mut unused = MIX;
    unused[5] = ZERO;
    unused[8] = ONE;
    let mut unnormalized = MIX;
    unnormalized[5] = q(1, 4);
    let mut malformed = MIX;
    malformed[5] = q(1, 0);
    for mix in [&unused, &unnormalized, &malformed] {
        assert_eq!(
            mixed_error(AnchorCertificate { mix, ..MIXED }),
            Error::InvalidCertificate
        );
    }
}

#[test]
fn fitted_inverse_and_both_radius_inequalities_are_checked() {
    let mut wrong_inverse = INVERSE;
    wrong_inverse[1] = s(248, 49);
    for certificate in [
        AnchorCertificate {
            inverse: &wrong_inverse,
            ..MIXED
        },
        AnchorCertificate {
            radius: ZERO,
            ..MIXED
        },
        AnchorCertificate {
            radius: q(1, 24),
            ..MIXED
        },
        AnchorCertificate {
            radius: q(1, 96),
            ..MIXED
        },
        AnchorCertificate {
            precision: 1,
            ..MIXED
        },
    ] {
        assert_eq!(mixed_error(certificate), Error::InvalidCertificate);
    }
    assert_eq!(
        mixed_error(AnchorCertificate {
            radius: q(1, u128::MAX),
            ..MIXED
        }),
        Error::ArithmeticLimit
    );
}

#[test]
fn the_fitted_mass_row_requires_ones_even_with_an_exact_inverse() {
    const STEPS: [StepHeader; 1] = [step(1, 1)];
    let admitted = verify(Word {
        initial: State {
            numerators: &[0],
            denominator: 1,
        },
        steps: &STEPS,
        generators: &[1],
        endpoints: &[0],
    })
    .unwrap();
    let frame = SpectralFrame {
        spacing: ONE,
        degrees: &[1],
        vectors: &[1],
    };
    // Both fitted masses are 2/7. The normalized true moments require masses 2 and -1.
    let certificate = AnchorCertificate {
        degrees: &[1],
        nodes: &[q(3, 4), ONE],
        mix: &[ONE, ZERO, ZERO, ONE],
        fitted: &[s(7, 4), s(7, 4), s(3, 4), s(1, 1)],
        inverse: &[s(16, 7), s(-4, 1), s(-12, 7), s(4, 1)],
        radius: q(1, 32),
        precision: 4,
        taylor_order: 1,
    };
    assert_eq!(
        verify_anchors(admitted, 0, ONE, frame, certificate).unwrap_err(),
        Error::InvalidCertificate
    );
}

#[test]
fn displacement_budget_sums_squared_errors_across_moments() {
    let mut fitted = FITTED;
    fitted[5] = s(65, 128);
    #[rustfmt::skip]
    let inverse = [
        s(640, 413),  s(-1984, 413), s(192, 59),
        s(215, 1239), s(-704, 413),  s(448, 177),
        s(-128, 177), s(384, 59),    s(-1024, 177),
    ];
    let certificate = AnchorCertificate {
        fitted: &fitted,
        inverse: &inverse,
        ..MIXED
    };
    // Each coordinate error is 1/128 and fits under 1/96 by itself.
    assert_eq!(mixed_error(certificate), Error::InvalidCertificate);
    verify_anchors(
        mixed_word(),
        0,
        q(6, 1),
        FRAME,
        AnchorCertificate {
            radius: q(1, 40),
            ..certificate
        },
    )
    .unwrap();
}

#[test]
fn a_full_width_binary_degree_uses_directed_node_powers() {
    const RATE: i64 = (1 << 61) - 2;
    const STEPS: [StepHeader; 1] = [step(1, 1)];
    let admitted = verify(Word {
        initial: State {
            numerators: &[0],
            denominator: 1,
        },
        steps: &STEPS,
        generators: &[RATE],
        endpoints: &[0],
    })
    .unwrap();
    // Narrowing the first degree to 32 bits would give the constant power.
    for degree in [1_u64 << 63, u64::MAX] {
        let frame = SpectralFrame {
            spacing: q(RATE as u128, degree as u128),
            degrees: &[degree],
            vectors: &[1],
        };
        let certificate = AnchorCertificate {
            degrees: &[degree],
            nodes: &[HALF, ONE],
            mix: &[ONE, ZERO, ZERO, ONE],
            fitted: &[s(1, 1), s(1, 1), s(0, 1), s(1, 1)],
            inverse: &[s(1, 1), s(-1, 1), s(0, 1), s(1, 1)],
            radius: q(1, 1 << 61),
            precision: MAX_ANCHOR_PRECISION,
            taylor_order: 1,
        };
        let deadline = q(degree as u128, RATE as u128);
        verify_anchors(admitted, 0, deadline, frame, certificate).unwrap();
        assert_eq!(
            verify_anchors(
                admitted,
                0,
                deadline,
                frame,
                AnchorCertificate {
                    precision: 61,
                    ..certificate
                },
            )
            .unwrap_err(),
            Error::InvalidCertificate
        );
    }
}
