//! Instantaneous norm growth in the (0,1,n) sector. Adding its real
//! conjugate doubles both the rate and the mass.

use super::{Flow, Q, Vector, Wave, dot, propagate, ratio};

fn trial(n: i32) -> Vector {
    let u = match n.abs() {
        1 => -65,
        3 => -1,
        _ => 0,
    };
    let w = match n.abs() {
        0 => 100,
        2 => 5,
        _ => 0,
    };
    [u, -n * w, w]
}

// Differentiate the exact projected propagator at zero. A cutoff here
// changes the initial datum, with no time evolution on a truncated grid.
fn growth(cutoff: i32) -> Q {
    let mut rate = Q::default();
    let mut mass = 0;
    for n in -cutoff..=cutoff {
        let k = Wave(1, n);
        let v = trial(n);
        assert_eq!(dot(k.vector(), v), 0);
        mass += dot(v, v);
        for term in propagate(Flow::Forward, k, v) {
            assert_eq!(term.wave.0, 1);
            if term.wave.1.abs() <= cutoff {
                let pairing = dot(trial(term.wave.1), term.direction);
                rate += term.scale * ratio(-term.rate * pairing, 1);
            }
        }
    }
    rate / ratio(mass, 1)
}

#[test]
fn the_third_sideband_defeats_a_tighter_growth_bound() {
    let lower = ratio(2_876, 1_000);
    let full = growth(3);
    assert_eq!(full, ratio(8_965, 3_117));
    assert!(growth(2) < lower);
    assert!(lower < full && full < ratio(2_877, 1_000));
}

#[test]
fn dropping_incompressibility_loses_the_improved_estimate() {
    // Relax the form before projection, allowing u = -w and v = 0.
    // At n = 1 this violates v + n w = 0.
    let w = |n: i32| [100, 72, 29, 7, 1, 0][n.unsigned_abs() as usize];
    assert_ne!(dot(Wave(1, 1).vector(), [-w(1), 0, w(1)]), 0);
    let mut rate = 0;
    let mut mass = 0;
    for n in -4..=4 {
        let m = 2 * w(n) * w(n);
        mass += m;
        rate += 6 * w(n) * (w(n - 1) + w(n + 1)) - Wave(1, n).rate() * m;
    }
    let relaxed = ratio(rate, mass);
    assert_eq!(relaxed, ratio(36_908, 11_075));
    assert!(ratio(2_877, 1_000) < relaxed && relaxed < ratio(167, 50));
}
