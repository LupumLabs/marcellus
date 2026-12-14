use super::*;
use std::collections::BTreeSet;
use std::string::ToString;

fn words(value: f64) -> RadiusWordsV1 {
    decimal::of_f64(value).unwrap()
}

fn wind(speed: f64) -> WindSpeed {
    WindSpeed::new(speed).unwrap()
}

/// The benchmark water, `h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7`.
fn water() -> Medium {
    Medium::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7].map(f64::to_bits))
}

const CELL: Window = Window::Cell {
    start: 0,
    duration: 0x3fc0_0000_0000_0000, // 0.125
};

/// The laminar step at `speed` inside its window, `Re_s` 82.9 at 0.5 s.
fn laminar(speed: f64) -> WindClosure {
    let model = DriftModel::LaminarStep(Regime::Laminar {
        reynolds: 82.9_f64.to_bits(),
    });
    WindClosure(Closure::Drift {
        wind: wind(speed),
        model,
    })
}

fn drift(
    value: f64,
    ground: Ground,
    premises: &[Premise],
) -> Reading<HeightErrorRoot, WindClosure> {
    Reading::bounded(
        laminar(10.0),
        water(),
        CELL,
        words(value),
        ground,
        Premises::of(premises),
    )
}

#[test]
fn premises_are_indexed_named_and_stated_once() {
    let mut names = BTreeSet::new();
    for (index, premise) in Premise::ALL.into_iter().enumerate() {
        assert_eq!(premise as usize, index);
        assert!(names.insert(premise.name()), "{premise:?}");
        for text in [premise.name(), premise.statement()] {
            assert!(
                !text.is_empty() && !text.contains('\u{2014}'),
                "{premise:?}"
            );
        }
    }
    let set = Premises::of(&[Premise::TripletScore, Premise::Piola, Premise::Piola]);
    assert_eq!(set.to_string(), "Piola denotation; triplet score");
    assert_eq!(Premises::NONE.to_string(), "none");
    assert!(set.union(Premises::NONE) == set && set.contains(Premise::Piola));
}

#[test]
fn closures_name_their_wind_and_premises() {
    let at = wind(10.0);
    assert_eq!(
        WindClosure(Closure::Port(at)).to_string(),
        "R2 port law at U10 = 10 m/s"
    );
    assert_eq!(
        WindClosure(Closure::ThreeTermAir(wind(20.0))).to_string(),
        "R2 three-term air law, stored route, at U10 = 20 m/s"
    );
    assert_eq!(
        laminar(5.0).closure().premises().to_string(),
        "Piola denotation; weak solution; self-similar slice; drag law; \
         molecular perturbation viscosity; step profile"
    );
    let past = Closure::Drift {
        wind: at,
        model: DriftModel::LaminarStep(Regime::Extrapolated {
            reynolds: 1326.97_f64.to_bits(),
            closed: 2.1704_f64.to_bits(),
        }),
    };
    assert_eq!(
        past.to_string(),
        "laminar step drift layer at U10 = 10 m/s, EXTRAPOLATED past the laminar window: \
         Re_s 1327.0 > Re_c 360 diagnostic, closed at 2.170 s"
    );
    assert_ne!(WindClosure(past), laminar(10.0));
    for (model, text) in [
        (
            DriftModel::LaminarHistory,
            "laminar history drift layer at U10 = 10 m/s",
        ),
        (
            DriftModel::UniformDiffusivity,
            "uniform-diffusivity drift layer at U10 = 10 m/s",
        ),
        (
            DriftModel::MeasuredProfile,
            "measured-profile drift layer at U10 = 10 m/s",
        ),
    ] {
        let closure = Closure::Drift { wind: at, model };
        assert_eq!(closure.to_string(), text);
        assert!(closure.premises().contains(Premise::MolecularViscosity));
        assert!(!closure.premises().contains(Premise::Slice));
    }
    assert!(
        Closure::Drift {
            wind: at,
            model: DriftModel::UniformDiffusivity
        }
        .premises()
        .contains(Premise::UnresolvedStress)
    );
    assert_eq!(
        Closure::ThreeTermAir(at).premises().to_string(),
        "paired added-mass solution; added mass rho_a/q; time-invariant coefficients"
    );
    assert_eq!(WindSpeed::new(0.0), None);
    assert_eq!(WindSpeed::new(f64::NAN), None);
    let tank = Physical::new(Site::Tank(FacilityId::new("SUSTAIN")));
    assert_eq!(tank.to_string(), "R3 wave tank SUSTAIN");
    assert_ne!(tank, Physical::new(Site::Tank(FacilityId::new("ZS17"))));
    assert_ne!(tank, Physical::new(Site::Sea));
}

#[test]
fn windows_print_their_words() {
    assert_eq!(CELL.to_string(), "[0, 0.125] s");
    let inexact = Window::Cell {
        start: 0.1_f64.to_bits(),
        duration: 0.2_f64.to_bits(),
    };
    assert_eq!(inexact.to_string(), "[0.1, 0.1 + 0.2] s");
    let span = Window::Span {
        start: 0,
        end: 8.0_f64.to_bits(),
    };
    assert_eq!(span.to_string(), "[0, 8] s");
    let instant = Window::Instant {
        start: 0.5_f64.to_bits(),
        duration: 0.125_f64.to_bits(),
        theta: 0.25_f64.to_bits(),
    };
    assert_eq!(instant.to_string(), "theta 0.25 of [0.5, 0.625] s");
    let signed = Window::Span {
        start: (-0.0_f64).to_bits(),
        end: 8.0_f64.to_bits(),
    };
    assert_ne!(signed, span);
    assert_eq!(signed.to_string(), "[-0, 8] s");
}

#[test]
fn readings_print_radius_rung_authority_and_premises() {
    let checked = drift(
        0.013,
        Ground::FamilyCheckedHeight,
        &[Premise::StepProfile, Premise::ExactStart],
    );
    assert_eq!(
        checked.to_string(),
        "height error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 0.125] s: <= 1.300e-2 sqrt(J/m^2) \
         | R2 laminar step drift layer at U10 = 10 m/s, laminar window Re_s 82.9 <= Re_c 360 \
         diagnostic | certified computation (meaning DriftFamilyHeight.family_checked_height_bound \
         over DriftFamilyRoutes.portFamily_of_route) | premises: step profile; exact start"
    );
    assert_eq!(checked.authority(), Some(Authority::CertifiedComputation));
    let sea = checked.raised(Physical::new(Site::Sea));
    assert_eq!(
        sea.to_string(),
        "height error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 0.125] s: unbounded | R3 physical sea \
         | no gap supplier reaches this rung"
    );
    assert_eq!(
        (sea.radius(), sea.authority(), sea.premises()),
        (None, None, Premises::NONE)
    );
    assert_eq!(sea.unbounded_by(), Some(Unbounded::NoSupplier));
    assert!(Authority::Diagnostic < Authority::CertifiedComputation);
    assert!(Authority::SourceQualified < Authority::LeanTheorem);
    assert_eq!(
        Ground::PortCellSuccessful.authority(),
        Authority::LeanTheorem
    );
}

/// The ground of a drift readout over every state of its steps: the
/// theorem and the premises it leaves, from the steps alone; and how a
/// step joins a run.
#[test]
fn drift_grounds_follow_what_the_steps_read() {
    use super::drift::{declared_grounds, grounded};
    use DriftSteps as S;
    let family = Premises::of(&[Premise::Slice, Premise::StepProfile]);
    let cases = [
        (S::Empty, Ground::FamilyCheckedHeight, family),
        (
            S::StepLayers,
            Ground::RouteStepCheckedHeight,
            Premises::of(&[Premise::StepCoefficients]),
        ),
        (
            S::CheckedLayers,
            Ground::FamilyCheckedHeight,
            family.with(Premise::LayerWords),
        ),
        (
            S::Assumed { checked: false },
            Ground::RouteHeight,
            family.with(Premise::AssumedAllowance),
        ),
        (
            S::Assumed { checked: true },
            Ground::RouteHeight,
            family
                .with(Premise::AssumedAllowance)
                .with(Premise::LayerWords),
        ),
    ];
    for (steps, ground, premises) in cases {
        assert_eq!(grounded(steps), (ground, premises), "{steps:?}");
    }
    assert_eq!(
        declared_grounds(),
        (
            Ground::FamilyDeclaredHeight,
            family
                .with(Premise::DeclaredLayer)
                .with(Premise::ProjectionRemainder)
        )
    );
    let all = cases.map(|(steps, ..)| steps);
    for a in all {
        assert_eq!(S::Empty.then(a), a);
        assert_eq!(a.then(S::Empty), a);
        for b in all {
            let joined = a.then(b);
            let assumed = |s: S| matches!(s, S::Assumed { .. });
            let checked = |s: S| {
                matches!(
                    s,
                    S::StepLayers | S::CheckedLayers | S::Assumed { checked: true }
                )
            };
            let expected = if assumed(a) || assumed(b) {
                S::Assumed {
                    checked: checked(a) || checked(b),
                }
            } else if a == S::Empty {
                b
            } else if b == S::Empty || (a == S::StepLayers && b == S::StepLayers) {
                a
            } else {
                S::CheckedLayers
            };
            assert_eq!(joined, expected, "{a:?} then {b:?}");
        }
    }
}

#[test]
fn sums_add_within_one_key_and_refuse_across_keys() {
    let a = drift(0.5, Ground::FamilyCheckedHeight, &[Premise::ExactStart]);
    let b = drift(0.25, Ground::FamilyDeclaredHeight, &[Premise::HistoryEntry]);
    let sum = a.sum(&b).unwrap();
    assert_eq!(sum.radius(), Some(words(0.75)));
    assert_eq!(
        sum.premises(),
        Premises::of(&[Premise::ExactStart, Premise::HistoryEntry])
    );
    assert!(
        sum.grounds().contains(Ground::FamilyCheckedHeight)
            && sum.grounds().contains(Ground::FamilyDeclaredHeight)
    );
    // Another closure: the same law at another wind.
    let five = Reading::<HeightErrorRoot, WindClosure>::bounded(
        laminar(5.0),
        water(),
        CELL,
        words(0.5),
        Ground::FamilyCheckedHeight,
        Premises::NONE,
    );
    assert_eq!(a.sum(&five), Err(KeyMismatch::Rung));
    let later = Reading::<HeightErrorRoot, WindClosure>::bounded(
        a.rung(),
        water(),
        Window::Span {
            start: 0,
            end: 8.0_f64.to_bits(),
        },
        words(0.5),
        Ground::FamilyCheckedHeight,
        Premises::NONE,
    );
    assert_eq!(a.sum(&later), Err(KeyMismatch::Window));
    // Another medium: another domain and norm.
    let deeper = Reading::<HeightErrorRoot, WindClosure>::bounded(
        a.rung(),
        Medium::new([2.0, 1000.0, 0.001, 9.81, 0.072, 0.7].map(f64::to_bits)),
        CELL,
        words(0.5),
        Ground::FamilyCheckedHeight,
        Premises::NONE,
    );
    assert_eq!(a.sum(&deeper), Err(KeyMismatch::Medium));
    // A Lean theorem and a certified computation are two keys.
    let port = |ground| {
        Reading::<JointErrorRoot, WindClosure>::bounded(
            WindClosure(Closure::Port(wind(10.0))),
            water(),
            CELL,
            words(1.0),
            ground,
            Premises::NONE,
        )
    };
    let lean = port(Ground::PortCellSuccessful);
    assert_eq!(
        lean.sum(&port(Ground::MassWindCell)),
        Err(KeyMismatch::Authority)
    );
    assert_eq!(lean.sum(&lean).unwrap().radius(), Some(words(2.0)));
    // An unbounded operand leaves the sum unbounded.
    let rate = Reading::<JointErrorRoot, WindClosure>::unbounded(
        lean.rung(),
        water(),
        CELL,
        Unbounded::RateChannel,
    );
    assert_eq!(
        lean.sum(&rate).unwrap().unbounded_by(),
        Some(Unbounded::RateChannel)
    );
}
