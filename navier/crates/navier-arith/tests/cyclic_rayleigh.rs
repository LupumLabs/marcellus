//! H1. A physical test vector with real-part quotient below 0.688455.
//!
//! Take the velocity coefficients i v_k and strong coordinates x_k = i |k|² v_k.
//! Oddness of v gives conjugate symmetry. Transversality removes both Leray
//! projections from ⟨x,Kx⟩, and |l|² in x_l cancels the input denominator.
//! The form is real, hence equals ⟨x,Bx⟩. It is negative on this vector,
//! giving an upper bound on the floor of I+K and a lower bound on ‖B‖.
//! The vector vanishes off its finite support. Every edge with either endpoint
//! outside contributes zero to this one-step form, even if Kx has a halo.

use std::collections::BTreeMap;

// Discovery only: take a bottom eigenvector of B in cube seven in the symmetry
// class expanded below. Keep the 55 signed cyclic orbits with greatest ℓ² mass,
// then solve again on their union. Divide out i |k|², scale to v_(3,0,0) =
// (0,-32767,0) and round each representative to the nearest transverse integer
// triple respecting its symmetries. Replay needs neither eigenvalue isolation
// nor a claim that the selected symmetry class contains the spectral edge.
const SEEDS: [([i16; 3], [i16; 3]); 55] = [
    ([3, 0, 0], [0, -32767, 0]),
    ([3, 0, 1], [0, 16871, 0]),
    ([3, 0, 2], [0, -9015, 0]),
    ([3, 1, 0], [0, 0, 22501]),
    ([3, 1, 1], [653, 6196, -8155]),
    ([3, 1, 2], [-1327, -2265, 3123]),
    ([3, 2, 0], [5518, -8277, 0]),
    ([3, 2, 1], [-394, 2920, -4658]),
    ([3, 2, 2], [832, -2072, 824]),
    ([3, 3, 0], [0, 0, 5329]),
    ([3, 3, 1], [-1143, 1126, 51]),
    ([3, 3, 2], [-305, -335, 960]),
    ([4, 0, 1], [-393, 0, 1572]),
    ([4, 0, 2], [483, 0, -966]),
    ([4, 0, 3], [-360, 0, 480]),
    ([4, 1, 0], [0, 0, -3193]),
    ([4, 1, 1], [126, -1775, 1271]),
    ([4, 1, 2], [2, 1094, -551]),
    ([4, 1, 3], [34, -508, 124]),
    ([4, 2, 0], [-508, 1016, 0]),
    ([4, 2, 1], [-80, -527, 1374]),
    ([4, 2, 2], [44, 285, -373]),
    ([4, 2, 3], [-67, -58, 128]),
    ([4, 3, 0], [0, 0, -1180]),
    ([4, 3, 1], [176, -256, 64]),
    ([4, 3, 2], [14, 118, -205]),
    ([4, 3, 3], [21, -34, 6]),
    ([4, 4, 0], [-87, 87, 0]),
    ([4, 4, 1], [-15, -15, 120]),
    ([4, 4, 2], [-15, 14, 2]),
    ([4, 4, 3], [-4, -2, 8]),
    ([5, 0, 0], [0, -110, 0]),
    ([5, 0, 1], [0, 148, 0]),
    ([5, 0, 2], [0, -135, 0]),
    ([5, 0, 3], [0, 78, 0]),
    ([5, 0, 4], [0, -20, 0]),
    ([5, 1, 0], [0, 0, 246]),
    ([5, 1, 1], [12, 92, -152]),
    ([5, 1, 2], [-27, -55, 95]),
    ([5, 1, 3], [19, 16, -37]),
    ([5, 1, 4], [-5, -3, 7]),
    ([5, 2, 0], [30, -75, 0]),
    ([5, 2, 1], [5, 72, -169]),
    ([5, 2, 2], [0, -50, 50]),
    ([5, 2, 3], [1, 20, -15]),
    ([5, 3, 0], [0, 0, 151]),
    ([5, 3, 1], [-13, 27, -16]),
    ([5, 3, 2], [-3, -13, 27]),
    ([5, 4, 0], [8, -10, 0]),
    ([5, 4, 1], [1, 3, -17]),
    ([6, 1, 0], [0, 0, -10]),
    ([6, 1, 1], [0, -7, 7]),
    ([6, 1, 2], [1, 4, -5]),
    ([6, 2, 1], [-1, -3, 12]),
    ([6, 3, 0], [0, 0, -12]),
];

type Triple = [i128; 3];

fn dot(a: Triple, b: Triple) -> i128 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn witness() -> BTreeMap<Triple, Triple> {
    let mut modes = BTreeMap::new();
    for (wave, velocity) in SEEDS {
        let mut k = wave.map(i128::from);
        let mut v = velocity.map(i128::from);
        assert!((3..=6).contains(&k.into_iter().map(i128::abs).max().unwrap()));
        for _ in 0..3 {
            for mask in 0..8 {
                let d: Triple = std::array::from_fn(|j| 1 - 2 * i128::from(mask & (1 << j) != 0));
                // For k-l = ±e_j the phase ratio is d_j d_(j+1).
                // These signs just encode the vector. Check every signed edge.
                let phase: i128 = (0..3)
                    .filter(|&j| k[j] % 2 != 0)
                    .map(|j| d[j] * d[(j + 1) % 3])
                    .product();
                let key = std::array::from_fn(|j| d[j] * k[j]);
                let value = std::array::from_fn(|j| phase * d[j] * v[j]);
                assert_eq!(*modes.entry(key).or_insert(value), value);
            }
            k.rotate_left(1);
            v.rotate_left(1);
        }
    }
    modes
}

#[test]
fn physical_rayleigh_quotient_rules_out_a_floor_of_688455_millionths() {
    let modes = witness();
    let mut mass = 0;
    let mut form = 0;
    let mut edges = 0;
    // At most 55·24 modes, |k|² ≤ 108 and |v_j| ≤ 2^15. Both sums
    // stay below 2^56, leaving room for the final comparison in i128.
    for (&k, &v) in &modes {
        assert_eq!(dot(k, v), 0);
        assert_eq!(modes[&k.map(|x| -x)], v.map(|x| -x));
        let a = dot(k, k);
        mass += a * a * dot(v, v);
        for j in 0..3 {
            let h = (j + 1) % 3;
            for s in [-1, 1] {
                let mut l = k;
                l[j] -= s;
                if let Some(&u) = modes.get(&l) {
                    form += 3 * a * (s * l[h] * dot(v, u) + v[h] * u[j]);
                    edges += 1;
                }
            }
        }
    }
    assert_eq!((modes.len(), edges), (1_020, 4_944));
    assert_eq!((form, mass), (-843_881_291_352, 2_708_697_674_166));
    assert!(1_000_000 * (mass + form) < 688_455 * mass);
}
