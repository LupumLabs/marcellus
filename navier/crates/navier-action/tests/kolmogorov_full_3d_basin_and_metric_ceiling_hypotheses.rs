//! The lattice count behind `proofs/Navier/KolmogorovFull3DBasinAndMetricCeilingHypotheses.lean`.
//!
//! `beltrami_cross_projection_strain_witness_and_o24_k13` proves the character
//! arithmetic there and takes the vector `(18340, -14, 4, 0, -36)` from here.

/// Characters of the shifted-ABC symmetry group on the divergence-free modes
/// `0 < |k|^2 <= 13^2`, one per conjugacy class `E, 8 C3, 3 C2, 6 C4, 6 C2'`.
///
/// `x -> A x + b` contributes `i^(b . k) (tr A - 1)` for each `k` that `A`
/// fixes, the trace on the plane normal to `k`, with `b` in quarter periods.
#[test]
fn shifted_abc_characters_at_radius_thirteen() {
    let (mut e, mut c3, mut c2, mut c2p) = (0_i64, 0_i64, 0_i64, 0_i64);
    // The normal plane turns by a right angle, so every `C4` trace is zero.
    let c4 = 0;
    for kx in -13_i64..=13 {
        for ky in -13_i64..=13 {
            for kz in -13_i64..=13 {
                if !(1..=169).contains(&(kx * kx + ky * ky + kz * kz)) {
                    continue;
                }
                e += 2;
                // (x, y, z) -> (y, z, x), b = 0.
                if kx == ky && ky == kz {
                    c3 -= 1;
                }
                // (x, y, z) -> (-x, -y, z), b = (0, 2, 2).
                if kx == 0 && ky == 0 {
                    c2 += if kz % 2 == 0 { -2 } else { 2 };
                }
                // (x, y, z) -> (-y, -x, -z), b = (3, 3, 3), so `b . k = 0`.
                if ky == -kx && kz == 0 {
                    c2p -= 2;
                }
            }
        }
    }
    assert_eq!((e, c3, c2, c4, c2p), (18_340, -14, 4, 0, -36));

    // Multiplicities of A1, A2, E, T1, T2.
    let multiplicities = [
        e + 8 * c3 + 3 * c2 + 6 * c4 + 6 * c2p,
        e + 8 * c3 + 3 * c2 - 6 * c4 - 6 * c2p,
        2 * e - 8 * c3 + 6 * c2,
        3 * e - 3 * c2 + 6 * c4 - 6 * c2p,
        3 * e - 3 * c2 - 6 * c4 + 6 * c2p,
    ];
    assert_eq!(
        multiplicities,
        [751, 769, 1534, 2301, 2283].map(|count| 24 * count)
    );
}
