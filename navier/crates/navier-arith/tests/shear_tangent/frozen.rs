//! Frozen-seed amplitude from the quadratic trajectory and the sensor adjoint.

use super::{Flow, Mode, Path, Q, Term, convolve, dot, linear, propagate, ratio, sensor_adjoint};
use std::collections::BTreeMap;

// Build q² g = -i ∫ S(r-u) Π Σ (a · k_b) b du from a, b in q f.
// Store the real factor multiplying -i. Project at the sum wave before shear.
pub(super) fn quadratic(f: &Path) -> Path {
    let mut g = Path::new();
    for (a, ca) in f {
        for (b, cb) in f {
            let advect = dot(a.direction, b.wave.vector());
            if advect == 0 {
                continue;
            }
            let k = a.wave.plus(b.wave);
            for term in propagate(Flow::Forward, k, b.direction) {
                let scale = ca * cb * ratio(advect, 1) * term.scale;
                convolve(
                    a.rate + b.rate,
                    term.rate,
                    a.power + b.power,
                    |rate, power, c| {
                        let mode = Mode {
                            wave: term.wave,
                            direction: term.direction,
                            seed: a.seed + b.seed,
                            rate,
                            power,
                        };
                        *g.entry(mode).or_default() += &scale * c;
                    },
                );
            }
        }
    }
    g.retain(|_, c| c != &Q::default());
    g
}

// φ = S*(t-r) ell is solenoidal at the output wave, absorbing the last projection.
fn pair(a: &Mode, b: &Mode, phi: &Term) -> i32 {
    dot(a.direction, b.wave.vector()) * dot(b.direction, phi.direction)
}

pub(super) fn numerator(sensor: &[Term], include_reverse: bool) -> BTreeMap<(i32, i32), Q> {
    let f = linear(sensor);
    let g = quadratic(&f);
    let mut result = BTreeMap::new();
    for (a, ca) in &f {
        for (b, cb) in &g {
            let k = a.wave.plus(b.wave);
            for phi in sensor.iter().filter(|phi| phi.wave == k) {
                // (-i)² from two interactions, and 1/2 for the energy pairing.
                let mut mixed = pair(a, b, phi);
                if include_reverse {
                    mixed += pair(b, a, phi);
                }
                if mixed == 0 {
                    continue;
                }
                let scale = ca * cb * &phi.scale * ratio(-mixed, 2);
                convolve(
                    a.rate + b.rate,
                    phi.rate,
                    a.power + b.power,
                    |rate, power, c| {
                        let key = (a.seed + b.seed + rate, power);
                        *result.entry(key).or_default() += &scale * c;
                    },
                );
            }
        }
    }
    result.retain(|_, c| c != &Q::default());
    result
}

#[test]
fn both_ordered_interactions_contribute() {
    let sensor = sensor_adjoint();
    let full = numerator(&sensor, true);
    let only_fg = numerator(&sensor, false);
    assert_eq!(full.len(), 39);
    // Omitting B(g,f) reverses the s^27 sign and changes the ts^9 resonance.
    assert_eq!(full[&(27, 0)], ratio(13033, 122500));
    assert_eq!(only_fg[&(27, 0)], ratio(-7127, 122500));
    assert_eq!(full[&(9, 1)], ratio(1152, 25));
    assert_eq!(only_fg[&(9, 1)], ratio(288, 5));
}
