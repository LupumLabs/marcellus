//!. At the common reading time the two normalized quadratic outputs
//! have the same denominator a₁² a₂. Subtract their numerators before squaring.

use super::{Path, Polynomial, Q, Wave, X, frozen, linear, sensor_pair};

fn winning_planes() -> Path {
    let mut sensor = sensor_pair(1);
    sensor.extend(sensor_pair(2));
    linear(&sensor)
}

fn mixed_output(f: &Path) -> Polynomial {
    let mut result = Polynomial::new();
    // Character 1 receives (2,-1) and (-1,2), character 2 only (1,1).
    // quadratic stores the coefficient of -i, so β - α uses +g₁ - g₂.
    for (mode, c) in frozen::quadratic(f) {
        if mode.direction != X {
            continue;
        }
        let signed = match mode.wave {
            Wave(1, 1) => c,
            Wave(2, 1) => -c,
            _ => continue,
        };
        let rate = u32::try_from(mode.seed + mode.rate).unwrap();
        let power = u32::try_from(mode.power).unwrap();
        *result.entry((rate, power)).or_default() += signed;
    }
    result.retain(|_, c| c != &Q::default());
    result
}

pub(super) fn mismatch() -> Polynomial {
    mixed_output(&winning_planes())
}

pub(super) fn second_gain() -> Polynomial {
    let mut gain = Polynomial::new();
    // Reading S(T) S*(T) ell at the positive wave gives the squared row norm.
    for (mode, c) in linear(&sensor_pair(2)) {
        if mode.wave == Wave(2, 1) && mode.direction == X {
            let rate = u32::try_from(mode.seed + mode.rate).unwrap();
            *gain.entry((rate, 0)).or_default() += c;
        }
    }
    gain.retain(|_, c| c != &Q::default());
    gain
}

#[test]
fn clipping_the_third_sideband_understates_the_cubic() {
    use super::{ratio, replay::peak_box};
    let mut full = winning_planes();
    let exact = mixed_output(&full);
    full.retain(|m, _| m.wave.1.abs() <= 2);
    let clipped = mixed_output(&full);

    assert_eq!(exact[&(31, 0)], ratio(3, 100));
    assert!(!clipped.contains_key(&(31, 0)));
    assert!(peak_box(&clipped).hi < peak_box(&exact).lo);
}

#[test]
fn imaginary_adjoint_projection_recovers_both_forward_orders() {
    use super::{ratio, replay::peak_box, tangent};

    // Pair q b_t with i S₂*(T) ell₂. Conjugacy pays for the factor 1/2
    // in the real energy pairing, so only positive second waves remain.
    let field = tangent(true);
    let mut projection = Polynomial::new();
    for seed in sensor_pair(2).into_iter().filter(|s| s.wave.0 == 2) {
        for (&(wave, axis, rate, power), c) in &field {
            if wave == seed.wave {
                let key = (
                    (rate + seed.rate).try_into().unwrap(),
                    power.try_into().unwrap(),
                );
                *projection.entry(key).or_default() +=
                    c * &seed.scale * ratio(seed.direction[axis], 1);
            }
        }
    }
    assert!(peak_box(&projection).hi < 0);

    // The first plane alone feeds only the second sensor. Adding the
    // signed projection must recover the full mismatch coefficientwise.
    let mut reconstructed = mixed_output(&linear(&sensor_pair(1)));
    for (key, c) in projection {
        *reconstructed.entry(key).or_default() += c;
    }
    reconstructed.retain(|_, c| c != &Q::default());
    assert_eq!(reconstructed, mismatch());
}

// At degree four a translation-invariant monomial has equally many
// conjugated and unconjugated factors of each harmonic. Subtracting the
// pure fourth powers therefore isolates the coefficient of |A|²|D|².
pub(super) fn transverse_forms() -> (Polynomial, Polynomial) {
    let mut sensor = sensor_pair(1);
    let first = super::quartic_form(&sensor);
    let second = super::quartic_form(&sensor_pair(2));
    sensor.extend(sensor_pair(2));
    let mut mixed = super::quartic_form(&sensor);
    for terms in [&first, &second] {
        for (&key, c) in terms {
            *mixed.entry(key).or_default() -= c;
        }
    }
    mixed.retain(|_, c| c != &Q::default());
    (second, mixed)
}

#[test]
fn unequal_signed_seeds_recover_the_same_mixed_form() {
    use super::{quartic_form, quartic_numerator, ratio};

    let (second, mixed) = transverse_forms();
    let mut sensor = sensor_pair(1);
    for term in &mut sensor {
        term.scale *= ratio(-2, 1);
    }
    sensor.extend(sensor_pair(2));
    let mut expected = second;
    for (factor, terms) in [(16, quartic_numerator()), (4, mixed)] {
        for (key, c) in terms {
            *expected.entry(key).or_default() += c * ratio(factor, 1);
        }
    }
    expected.retain(|_, c| c != &Q::default());
    assert_eq!(quartic_form(&sensor), expected);
}
