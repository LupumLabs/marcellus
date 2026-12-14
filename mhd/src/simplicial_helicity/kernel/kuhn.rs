//! Streaming cubical-to-Kuhn Whitney helicity bridge audit kernels.

#![allow(clippy::question_mark, clippy::manual_abs_diff)]

use super::{
    GRID_COCHAIN_LIMIT, KuhnAuditMode, KuhnBridgeSummary, MAX_GRID_EXTENT, MAX_GRID_SITES,
    SimplicialReject, abs_i128, add, apply_orient, check_i64_cap, mul, sub,
};
fn validate_grid_extents(extents: [usize; 3]) -> Result<usize, SimplicialReject> {
    let nx = extents[0];
    let ny = extents[1];
    let nz = extents[2];
    if nx == 0 || ny == 0 || nz == 0 {
        return Err(SimplicialReject::InvalidGridExtents);
    }
    if nx > MAX_GRID_EXTENT || ny > MAX_GRID_EXTENT || nz > MAX_GRID_EXTENT {
        return Err(SimplicialReject::InvalidGridExtents);
    }
    let Some(plane) = nx.checked_mul(ny) else {
        return Err(SimplicialReject::InvalidGridExtents);
    };
    let Some(sites) = plane.checked_mul(nz) else {
        return Err(SimplicialReject::InvalidGridExtents);
    };
    if sites > MAX_GRID_SITES {
        return Err(SimplicialReject::InvalidGridExtents);
    }
    Ok(sites)
}

fn validate_grid_slice(rows: &[[i64; 3]], sites: usize) -> Result<(), SimplicialReject> {
    if rows.len() != sites {
        return Err(SimplicialReject::DimensionMismatch);
    }
    let mut i = 0;
    while i < sites {
        let row = rows[i];
        let _ = tri!(check_i64_cap(row[0], GRID_COCHAIN_LIMIT));
        let _ = tri!(check_i64_cap(row[1], GRID_COCHAIN_LIMIT));
        let _ = tri!(check_i64_cap(row[2], GRID_COCHAIN_LIMIT));
        i += 1;
    }
    Ok(())
}

/// Six permutations of `(0, 1, 2)` with their orientation signs `(+1, -1, -1, +1, +1, -1)`.
const KUHN_ORDERS: [([usize; 3], i8); 6] = [
    ([0, 1, 2], 1),
    ([0, 2, 1], -1),
    ([1, 0, 2], -1),
    ([1, 2, 0], 1),
    ([2, 0, 1], 1),
    ([2, 1, 0], -1),
];

/// Map nonzero 3-bit cube displacement `(dx, dy, dz) in {0,1}^3 \ {0}` to channel index `0..7`:
/// `0:+x, 1:+y, 2:+z, 3:+xy, 4:+xz, 5:+yz, 6:+xyz`.
#[inline]
const fn displacement_channel(mask: usize) -> usize {
    match mask {
        1 => 0,
        2 => 1,
        4 => 2,
        3 => 3,
        5 => 4,
        6 => 5,
        _ => 6,
    }
}

/// Compute `6 * P_2` outward fluxes `[g6_0, g6_1, g6_2, g6_3]` on one Kuhn tetrahedron
/// defined by axis permutation `(i, j, k)`.
#[inline]
fn kuhn_tet_flux6(
    i: usize,
    j: usize,
    k: usize,
    lower: [i128; 3],
    upper: [i128; 3],
) -> Result<[i128; 4], SimplicialReject> {
    let g0 = tri!(mul(3, upper[i]));
    let top_j = tri!(add(lower[j], tri!(mul(2, upper[j]))));
    let top_i = tri!(add(lower[i], tri!(mul(2, upper[i]))));
    let g1 = tri!(sub(top_j, top_i));
    let bot_k = tri!(add(tri!(mul(2, lower[k])), upper[k]));
    let bot_j = tri!(add(tri!(mul(2, lower[j])), upper[j]));
    let g2 = tri!(sub(bot_k, bot_j));
    let g3 = tri!(mul(-3, lower[k]));
    Ok([g0, g1, g2, g3])
}

/// Evaluate `6 * P_1 alpha` along the 6 monotone edges `(01, 02, 03, 12, 13, 23)` of the
/// Kuhn tetrahedron `(0, e_i, e_i + e_j, 111)` from the 8 corner edge vectors `corners[mask]`.
fn kuhn_tet_edges6(
    i: usize,
    j: usize,
    k: usize,
    corners: &[[i128; 3]; 8],
    body_diag6: i128,
) -> Result<[i128; 6], SimplicialReject> {
    let bi = 1_usize << i;
    let bj = 1_usize << j;
    let bk = 1_usize << k;
    let bij = bi | bj;
    let bik = bi | bk;

    let e01 = tri!(mul(6, corners[0][i]));
    let e12 = tri!(mul(6, corners[bi][j]));
    let e23 = tri!(mul(6, corners[bij][k]));
    let p02 = tri!(add(
        tri!(add(corners[0][i], corners[bi][j])),
        tri!(add(corners[0][j], corners[bj][i])),
    ));
    let e02 = tri!(mul(3, p02));
    let p13 = tri!(add(
        tri!(add(corners[bi][j], corners[bij][k])),
        tri!(add(corners[bi][k], corners[bik][j])),
    ));
    let e13 = tri!(mul(3, p13));

    Ok([e01, e02, body_diag6, e12, e13, e23])
}

/// Compute `6 * P_1 alpha` along the cube body diagonal `(000 -> 111)` (average of all 6 paths).
fn kuhn_body_diag6(corners: &[[i128; 3]; 8]) -> Result<i128, SimplicialReject> {
    let sx = tri!(add(
        tri!(mul(2, tri!(add(corners[0][0], corners[6][0])))),
        tri!(add(corners[2][0], corners[4][0])),
    ));
    let sy = tri!(add(
        tri!(mul(2, tri!(add(corners[0][1], corners[5][1])))),
        tri!(add(corners[1][1], corners[4][1])),
    ));
    let sz = tri!(add(
        tri!(mul(2, tri!(add(corners[0][2], corners[3][2])))),
        tri!(add(corners[1][2], corners[2][2])),
    ));
    add(tri!(add(sx, sy)), sz)
}

/// Stream exact cubical-to-Kuhn prolongation `(6 P_1, 6 P_2)` over a periodic x-fastest grid
/// in `O(N)` time and `O(1)` scratch without materializing a tetrahedral mesh table.
///
/// `alpha` and `flux` store `[x, y, z]` edge and face integrals at each lower vertex in
/// x-fastest order `site = x + nx * (y + ny * z)`. The fluctuation flux `flux - guide`
/// is paired against `alpha` under both the native cubical tensor stencil (`native_eighths`)
/// and the commuting 6-tet Kuhn prolongation (`kuhn_whitney_108`, `kuhn_pairing_432`), while
/// tracking the local body-diagonal Nyquist detector (`72 * Q_tet P_2 (flux - guide)`).
pub fn audit_kuhn_bridge(
    extents: [usize; 3],
    guide: [i64; 3],
    alpha: &[[i64; 3]],
    flux: &[[i64; 3]],
    mode: KuhnAuditMode,
) -> Result<KuhnBridgeSummary, SimplicialReject> {
    let sites = tri!(validate_grid_extents(extents));
    let g0 = tri!(check_i64_cap(guide[0], GRID_COCHAIN_LIMIT));
    let g1 = tri!(check_i64_cap(guide[1], GRID_COCHAIN_LIMIT));
    let g2 = tri!(check_i64_cap(guide[2], GRID_COCHAIN_LIMIT));
    tri!(validate_grid_slice(alpha, sites));
    tri!(validate_grid_slice(flux, sites));

    let nx = extents[0];
    let ny = extents[1];
    let nz = extents[2];
    let plane = nx * ny;

    let mut native_eighths = 0_i128;
    let mut kuhn_whitney_108 = 0_i128;
    let mut kuhn_pairing_432 = 0_i128;
    let mut body_diag_linf_72 = 0_i128;
    let mut body_diag_l1_72 = 0_i128;
    let mut body_diag_nonzero_cells = 0_usize;

    let mut z = 0;
    while z < nz {
        let zp = if z + 1 == nz { 0 } else { z + 1 };
        let z_off = z * plane;
        let zp_off = zp * plane;

        let mut y = 0;
        while y < ny {
            let yp = if y + 1 == ny { 0 } else { y + 1 };
            let yz_off = z_off + y * nx;
            let ypz_off = z_off + yp * nx;
            let yzp_off = zp_off + y * nx;
            let ypzp_off = zp_off + yp * nx;

            let mut x = 0;
            while x < nx {
                let xp = if x + 1 == nx { 0 } else { x + 1 };

                let s000 = yz_off + x;
                let s100 = yz_off + xp;
                let s010 = ypz_off + x;
                let s110 = ypz_off + xp;
                let s001 = yzp_off + x;
                let s101 = yzp_off + xp;
                let s011 = ypzp_off + x;
                let s111 = ypzp_off + xp;

                let corners: [[i128; 3]; 8] = [
                    [
                        alpha[s000][0] as i128,
                        alpha[s000][1] as i128,
                        alpha[s000][2] as i128,
                    ],
                    [
                        alpha[s100][0] as i128,
                        alpha[s100][1] as i128,
                        alpha[s100][2] as i128,
                    ],
                    [
                        alpha[s010][0] as i128,
                        alpha[s010][1] as i128,
                        alpha[s010][2] as i128,
                    ],
                    [
                        alpha[s110][0] as i128,
                        alpha[s110][1] as i128,
                        alpha[s110][2] as i128,
                    ],
                    [
                        alpha[s001][0] as i128,
                        alpha[s001][1] as i128,
                        alpha[s001][2] as i128,
                    ],
                    [
                        alpha[s101][0] as i128,
                        alpha[s101][1] as i128,
                        alpha[s101][2] as i128,
                    ],
                    [
                        alpha[s011][0] as i128,
                        alpha[s011][1] as i128,
                        alpha[s011][2] as i128,
                    ],
                    [
                        alpha[s111][0] as i128,
                        alpha[s111][1] as i128,
                        alpha[s111][2] as i128,
                    ],
                ];

                let lower = [
                    tri!(sub(flux[s000][0] as i128, g0)),
                    tri!(sub(flux[s000][1] as i128, g1)),
                    tri!(sub(flux[s000][2] as i128, g2)),
                ];
                let upper = [
                    tri!(sub(flux[s100][0] as i128, g0)),
                    tri!(sub(flux[s010][1] as i128, g1)),
                    tri!(sub(flux[s001][2] as i128, g2)),
                ];

                match mode {
                    KuhnAuditMode::ExactPotential => {
                        let cx = tri!(sub(
                            tri!(sub(corners[2][2], corners[0][2])),
                            tri!(sub(corners[4][1], corners[0][1])),
                        ));
                        let cy = tri!(sub(
                            tri!(sub(corners[4][0], corners[0][0])),
                            tri!(sub(corners[1][2], corners[0][2])),
                        ));
                        let cz = tri!(sub(
                            tri!(sub(corners[1][1], corners[0][1])),
                            tri!(sub(corners[2][0], corners[0][0])),
                        ));
                        if cx != lower[0] || cy != lower[1] || cz != lower[2] {
                            return Err(SimplicialReject::CurlMismatch);
                        }
                    }
                    KuhnAuditMode::DivergenceFreePairing => {
                        let div = tri!(add(
                            tri!(add(
                                tri!(sub(upper[0], lower[0])),
                                tri!(sub(upper[1], lower[1])),
                            )),
                            tri!(sub(upper[2], lower[2])),
                        ));
                        if div != 0 {
                            return Err(SimplicialReject::DivergenceMismatch);
                        }
                    }
                    KuhnAuditMode::UnconstrainedPairing => {}
                }

                // Native cubical tensor helicity cell term (8 * H_{c,tensor}).
                let fx = tri!(add(lower[0], upper[0]));
                let fy = tri!(add(lower[1], upper[1]));
                let fz = tri!(add(lower[2], upper[2]));
                let ax_sum = tri!(add(
                    tri!(add(corners[0][0], corners[2][0])),
                    tri!(add(corners[4][0], corners[6][0])),
                ));
                let ay_sum = tri!(add(
                    tri!(add(corners[0][1], corners[1][1])),
                    tri!(add(corners[4][1], corners[5][1])),
                ));
                let az_sum = tri!(add(
                    tri!(add(corners[0][2], corners[1][2])),
                    tri!(add(corners[2][2], corners[3][2])),
                ));
                let cell_native = tri!(add(
                    tri!(add(tri!(mul(ax_sum, fx)), tri!(mul(ay_sum, fy)))),
                    tri!(mul(az_sum, fz)),
                ));
                native_eighths = tri!(add(native_eighths, cell_native));

                // Local interior body-diagonal load 72 * (Q_tet P_2 (flux - guide))_{body}.
                let body_diag_72 = tri!(mul(6, tri!(add(tri!(add(fx, fy)), fz))));
                let body_abs = tri!(abs_i128(body_diag_72));
                if body_abs != 0 {
                    body_diag_nonzero_cells += 1;
                    body_diag_l1_72 = tri!(add(body_diag_l1_72, body_abs));
                    if body_abs > body_diag_linf_72 {
                        body_diag_linf_72 = body_abs;
                    }
                }

                // 6 Kuhn tetrahedra: exact 108 * H_{w,tet} and 432 * P_{tet}.
                let diag6 = tri!(kuhn_body_diag6(&corners));
                let mut o = 0;
                while o < 6 {
                    let (axes, orient) = KUHN_ORDERS[o];
                    let i = axes[0];
                    let j = axes[1];
                    let k = axes[2];

                    let e6 = tri!(kuhn_tet_edges6(i, j, k, &corners, diag6));
                    let g6 = tri!(kuhn_tet_flux6(i, j, k, lower, upper));

                    let w_raw = tri!(add(
                        tri!(sub(tri!(mul(e6[0], e6[5])), tri!(mul(e6[1], e6[4])))),
                        tri!(mul(e6[2], e6[3])),
                    ));
                    kuhn_whitney_108 =
                        tri!(add(kuhn_whitney_108, tri!(apply_orient(w_raw, orient))));

                    let p_tet = tri!(add(
                        tri!(add(
                            tri!(add(
                                tri!(mul(e6[0], tri!(sub(g6[0], g6[1])))),
                                tri!(mul(e6[1], tri!(sub(g6[0], g6[2])))),
                            )),
                            tri!(add(
                                tri!(mul(e6[2], tri!(sub(g6[0], g6[3])))),
                                tri!(mul(e6[3], tri!(sub(g6[1], g6[2])))),
                            )),
                        )),
                        tri!(add(
                            tri!(mul(e6[4], tri!(sub(g6[1], g6[3])))),
                            tri!(mul(e6[5], tri!(sub(g6[2], g6[3])))),
                        )),
                    ));
                    kuhn_pairing_432 = tri!(add(kuhn_pairing_432, p_tet));

                    o += 1;
                }

                x += 1;
            }
            y += 1;
        }
        z += 1;
    }

    if mode == KuhnAuditMode::ExactPotential {
        let expected = tri!(mul(4, kuhn_whitney_108));
        if kuhn_pairing_432 != expected {
            return Err(SimplicialReject::LedgerMismatch);
        }
    }

    Ok(KuhnBridgeSummary {
        native_eighths,
        kuhn_whitney_108,
        kuhn_pairing_432,
        body_diag_linf_72,
        body_diag_l1_72,
        body_diag_nonzero_cells,
    })
}

/// Accumulate the exact 7-channel periodic Kuhn Whitney pairing load
/// `72 * Q_tet P_2 (flux - guide)` into caller-supplied `out_channels_72`.
///
/// Channel ordering at each periodic site `base = (x, y, z)` is:
/// `0: +x`, `1: +y`, `2: +z`, `3: +xy`, `4: +xz`, `5: +yz`, `6: +xyz`.
/// The output buffer is cleared before accumulation so repeated calls allocate nothing.
pub fn accumulate_kuhn_pairing_72(
    extents: [usize; 3],
    guide: [i64; 3],
    flux: &[[i64; 3]],
    out_channels_72: &mut [[i128; 7]],
) -> Result<(), SimplicialReject> {
    let sites = tri!(validate_grid_extents(extents));
    let g0 = tri!(check_i64_cap(guide[0], GRID_COCHAIN_LIMIT));
    let g1 = tri!(check_i64_cap(guide[1], GRID_COCHAIN_LIMIT));
    let g2 = tri!(check_i64_cap(guide[2], GRID_COCHAIN_LIMIT));
    tri!(validate_grid_slice(flux, sites));
    if out_channels_72.len() != sites {
        return Err(SimplicialReject::DimensionMismatch);
    }

    let mut clear_idx = 0;
    while clear_idx < sites {
        out_channels_72[clear_idx] = [0; 7];
        clear_idx += 1;
    }

    let nx = extents[0];
    let ny = extents[1];
    let nz = extents[2];
    let plane = nx * ny;

    let mut z = 0;
    while z < nz {
        let zp = if z + 1 == nz { 0 } else { z + 1 };
        let z_off = z * plane;
        let zp_off = zp * plane;

        let mut y = 0;
        while y < ny {
            let yp = if y + 1 == ny { 0 } else { y + 1 };
            let yz_off = z_off + y * nx;
            let ypz_off = z_off + yp * nx;
            let yzp_off = zp_off + y * nx;
            let ypzp_off = zp_off + yp * nx;

            let mut x = 0;
            while x < nx {
                let xp = if x + 1 == nx { 0 } else { x + 1 };

                let site_of_mask: [usize; 8] = [
                    yz_off + x,
                    yz_off + xp,
                    ypz_off + x,
                    ypz_off + xp,
                    yzp_off + x,
                    yzp_off + xp,
                    ypzp_off + x,
                    ypzp_off + xp,
                ];

                let lower = [
                    tri!(sub(flux[site_of_mask[0]][0] as i128, g0)),
                    tri!(sub(flux[site_of_mask[0]][1] as i128, g1)),
                    tri!(sub(flux[site_of_mask[0]][2] as i128, g2)),
                ];
                let upper = [
                    tri!(sub(flux[site_of_mask[1]][0] as i128, g0)),
                    tri!(sub(flux[site_of_mask[2]][1] as i128, g1)),
                    tri!(sub(flux[site_of_mask[4]][2] as i128, g2)),
                ];

                let mut o = 0;
                while o < 6 {
                    let (axes, _) = KUHN_ORDERS[o];
                    let i = axes[0];
                    let j = axes[1];
                    let k = axes[2];
                    let g6 = tri!(kuhn_tet_flux6(i, j, k, lower, upper));

                    let bi = 1_usize << i;
                    let bj = 1_usize << j;
                    let bk = 1_usize << k;
                    let vmask: [usize; 4] = [0, bi, bi | bj, 7];

                    let pairs: [(usize, usize, usize); 6] = [
                        (0, 1, bi),
                        (0, 2, bi | bj),
                        (0, 3, 7),
                        (1, 2, bj),
                        (1, 3, bj | bk),
                        (2, 3, bk),
                    ];
                    let mut p = 0;
                    while p < 6 {
                        let (r, s, disp) = pairs[p];
                        let origin_site = site_of_mask[vmask[r]];
                        let ch = displacement_channel(disp);
                        let delta = tri!(sub(g6[r], g6[s]));
                        out_channels_72[origin_site][ch] =
                            tri!(add(out_channels_72[origin_site][ch], delta));
                        p += 1;
                    }

                    o += 1;
                }

                x += 1;
            }
            y += 1;
        }
        z += 1;
    }

    Ok(())
}
