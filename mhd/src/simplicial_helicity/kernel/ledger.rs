//! Simplicial curl, divergence, Whitney/mixed/cup helicity evaluations, and step-ledger verifiers.

#![allow(clippy::question_mark, clippy::manual_abs_diff)]

use super::mesh_validation::{
    eval_csr_chain, validate_bounded_wall, validate_closed_boundary, validate_exact_boundary,
    validate_mesh, validate_state,
};
use super::{
    BoundaryTriangle, BoundedStepLedger, BoundedWall, COCHAIN_LIMIT, ClosedStepLedger,
    ClosedStepPolicy, CupStepLedger, MAX_BOUNDARY_FACES, MAX_EDGES, RelativeStepLedger,
    SimplicialHelicities, SimplicialMesh, SimplicialReject, SimplicialScratch, SimplicialState,
    SimplicialTet, add, apply_orient, gather_tet_edges, load_i64_capped, mul, sub,
    validate_cochain_slice,
};

#[inline]
fn gather_tet_faces(tet: &SimplicialTet, b: &[i64]) -> Result<[i128; 4], SimplicialReject> {
    Ok([
        tri!(load_i64_capped(b, tet.faces[0], COCHAIN_LIMIT)),
        tri!(load_i64_capped(b, tet.faces[1], COCHAIN_LIMIT)),
        tri!(load_i64_capped(b, tet.faces[2], COCHAIN_LIMIT)),
        tri!(load_i64_capped(b, tet.faces[3], COCHAIN_LIMIT)),
    ])
}

#[inline]
fn local_whitney3(a: [i128; 6]) -> Result<i128, SimplicialReject> {
    add(
        tri!(sub(tri!(mul(a[0], a[5])), tri!(mul(a[1], a[4])))),
        tri!(mul(a[2], a[3])),
    )
}

#[inline]
fn local_mixed12(x: [i128; 6], b: [i128; 4]) -> Result<i128, SimplicialReject> {
    let t0 = tri!(mul(x[0], tri!(add(b[2], b[3]))));
    let t1 = tri!(mul(x[1], tri!(sub(b[3], b[1]))));
    let t2 = tri!(mul(x[2], tri!(add(b[0], b[3]))));
    let t3 = tri!(mul(x[3], tri!(sub(0, tri!(add(b[1], b[2]))))));
    let t4 = tri!(mul(x[4], tri!(sub(b[0], b[2]))));
    let t5 = tri!(mul(x[5], tri!(add(b[0], b[1]))));
    add(
        tri!(add(tri!(add(t0, t1)), tri!(add(t2, t3)))),
        tri!(add(t4, t5)),
    )
}

#[inline]
fn local_tri6(x: [i128; 3], y: [i128; 3]) -> Result<i128, SimplicialReject> {
    let p01 = tri!(sub(tri!(mul(x[0], y[1])), tri!(mul(x[1], y[0]))));
    let p02 = tri!(sub(tri!(mul(x[0], y[2])), tri!(mul(x[2], y[0]))));
    let p12 = tri!(sub(tri!(mul(x[1], y[2])), tri!(mul(x[2], y[1]))));
    add(tri!(add(p01, p02)), p12)
}

fn verify_curl_validated(
    mesh: &SimplicialMesh<'_>,
    a: &[i64],
    b: &[i64],
) -> Result<(), SimplicialReject> {
    tri!(validate_cochain_slice(a, mesh.edges.len(), COCHAIN_LIMIT));
    tri!(validate_cochain_slice(b, mesh.faces.len(), COCHAIN_LIMIT));

    let mut i = 0;
    while i < mesh.faces.len() {
        let f = mesh.faces[i];
        let e0 = a[f.edges[0] as usize] as i128;
        let e1 = a[f.edges[1] as usize] as i128;
        let e2 = a[f.edges[2] as usize] as i128;
        let expected = b[i] as i128;
        let curl = tri!(add(tri!(sub(e0, e1)), e2));
        if curl != expected {
            return Err(SimplicialReject::CurlMismatch);
        }
        i += 1;
    }
    Ok(())
}

/// Verify exact discrete curl `b = D a` on every face in `mesh`, enforcing full
/// mesh incidence and amplitude bounds across all declared edges and faces.
pub fn verify_curl(
    mesh: &SimplicialMesh<'_>,
    a: &[i64],
    b: &[i64],
) -> Result<(), SimplicialReject> {
    tri!(validate_mesh(mesh));
    verify_curl_validated(mesh, a, b)
}

/// Verify exact discrete divergence-free constraint `D2 b = 0` on every tetrahedron,
/// after validating complete mesh incidence and face amplitude caps.
pub fn verify_divergence_free(
    mesh: &SimplicialMesh<'_>,
    b: &[i64],
) -> Result<(), SimplicialReject> {
    tri!(validate_mesh(mesh));
    tri!(validate_cochain_slice(b, mesh.faces.len(), COCHAIN_LIMIT));

    let mut i = 0;
    while i < mesh.tets.len() {
        let tet = &mesh.tets[i];
        let f = tri!(gather_tet_faces(tet, b));
        let div = tri!(sub(tri!(add(tri!(sub(f[3], f[2])), f[1])), f[0]));
        if div != 0 {
            return Err(SimplicialReject::DivergenceMismatch);
        }
        i += 1;
    }
    Ok(())
}

/// Evaluate exact Whitney (`3 H_w`) and Alexander-Whitney cup (`H_c`) self-helicities
/// after validating complete mesh incidence, full cochain caps, and exact discrete curl.
pub fn eval_helicities(
    mesh: &SimplicialMesh<'_>,
    state: SimplicialState<'_>,
) -> Result<SimplicialHelicities, SimplicialReject> {
    tri!(verify_curl(mesh, state.a, state.b));

    let mut whitney3 = 0_i128;
    let mut cup = 0_i128;
    let mut i = 0;
    while i < mesh.tets.len() {
        let tet = &mesh.tets[i];
        let a = tri!(gather_tet_edges(tet, state.a));
        let b = tri!(gather_tet_faces(tet, state.b));
        let w = tri!(apply_orient(tri!(local_whitney3(a)), tet.orient));
        let cp = tri!(apply_orient(tri!(mul(a[0], b[3])), tet.orient));
        whitney3 = tri!(add(whitney3, w));
        cup = tri!(add(cup, cp));
        i += 1;
    }

    Ok(SimplicialHelicities { whitney3, cup })
}

/// Evaluate exact unrolled Whitney mixed edge-face pairing `12 * P(a, b)` after validating
/// complete mesh incidence and full cochain amplitude caps.
pub fn eval_pairing12(
    mesh: &SimplicialMesh<'_>,
    a: &[i64],
    b: &[i64],
) -> Result<i128, SimplicialReject> {
    tri!(validate_mesh(mesh));
    tri!(validate_cochain_slice(a, mesh.edges.len(), COCHAIN_LIMIT));
    tri!(validate_cochain_slice(b, mesh.faces.len(), COCHAIN_LIMIT));

    let mut total = 0_i128;
    let mut i = 0;
    while i < mesh.tets.len() {
        let tet = &mesh.tets[i];
        let av = tri!(gather_tet_edges(tet, a));
        let bv = tri!(gather_tet_faces(tet, b));
        let cell = tri!(apply_orient(tri!(local_mixed12(av, bv)), tet.orient));
        total = tri!(add(total, cell));
        i += 1;
    }
    Ok(total)
}

/// Evaluate exact boundary triangle skew pairing `6 * U_bdry(x, y)` after checking
/// full edge-cochain amplitude caps.
pub fn eval_boundary_skew6(
    triangles: &[BoundaryTriangle],
    x: &[i64],
    y: &[i64],
) -> Result<i128, SimplicialReject> {
    if triangles.len() > MAX_BOUNDARY_FACES || x.len() > MAX_EDGES || y.len() > MAX_EDGES {
        return Err(SimplicialReject::CapacityExceeded);
    }
    if x.len() != y.len() {
        return Err(SimplicialReject::DimensionMismatch);
    }
    tri!(validate_cochain_slice(x, x.len(), COCHAIN_LIMIT));
    tri!(validate_cochain_slice(y, y.len(), COCHAIN_LIMIT));

    let mut total = 0_i128;
    let mut i = 0;
    while i < triangles.len() {
        let tri_cell = triangles[i];
        let xv = [
            tri!(load_i64_capped(x, tri_cell.edges[0], COCHAIN_LIMIT)),
            tri!(load_i64_capped(x, tri_cell.edges[1], COCHAIN_LIMIT)),
            tri!(load_i64_capped(x, tri_cell.edges[2], COCHAIN_LIMIT)),
        ];
        let yv = [
            tri!(load_i64_capped(y, tri_cell.edges[0], COCHAIN_LIMIT)),
            tri!(load_i64_capped(y, tri_cell.edges[1], COCHAIN_LIMIT)),
            tri!(load_i64_capped(y, tri_cell.edges[2], COCHAIN_LIMIT)),
        ];
        let cell = tri!(apply_orient(tri!(local_tri6(xv, yv)), tri_cell.orient));
        total = tri!(add(total, cell));
        i += 1;
    }
    Ok(total)
}

/// Single-pass closed oriented 3-pseudomanifold midpoint helicity ledger verification.
///
/// Validates unique canonical simplices, complete mesh incidence, oriented 3-pseudomanifold
/// face degrees with empty induced boundary (`partial(mesh) == 0`; vertex/edge-link
/// manifoldness is an explicit caller precondition), full cochain caps, `b0 = D a0`,
/// `b1 = D a1`, `D gauge = 0`, `a1 - a0 + emf + gauge = 0`, and
/// `4 * (3 H_w(a1) - 3 H_w(a0)) + 12 P(emf, b0 + b1) == 0`.
#[allow(clippy::too_many_arguments)]
pub fn verify_closed_step(
    mesh: &SimplicialMesh<'_>,
    old: SimplicialState<'_>,
    new: SimplicialState<'_>,
    emf: &[i64],
    gauge: &[i64],
    policy: ClosedStepPolicy,
    face_scratch: &mut [i128],
) -> Result<ClosedStepLedger, SimplicialReject> {
    tri!(validate_mesh(mesh));
    tri!(validate_closed_boundary(mesh, face_scratch));
    tri!(validate_state(mesh, old));
    tri!(validate_state(mesh, new));
    tri!(validate_cochain_slice(emf, mesh.edges.len(), COCHAIN_LIMIT));
    tri!(validate_cochain_slice(
        gauge,
        mesh.edges.len(),
        COCHAIN_LIMIT
    ));

    let mut e_idx = 0;
    while e_idx < mesh.edges.len() {
        let a0 = old.a[e_idx] as i128;
        let a1 = new.a[e_idx] as i128;
        let ev = emf[e_idx] as i128;
        let gv = gauge[e_idx] as i128;
        if tri!(add(tri!(add(tri!(sub(a1, a0)), ev)), gv)) != 0 {
            return Err(SimplicialReject::UpdateMismatch);
        }
        e_idx += 1;
    }

    let mut f_idx = 0;
    while f_idx < mesh.faces.len() {
        let f = mesh.faces[f_idx];
        let a0_0 = old.a[f.edges[0] as usize] as i128;
        let a0_1 = old.a[f.edges[1] as usize] as i128;
        let a0_2 = old.a[f.edges[2] as usize] as i128;
        if tri!(add(tri!(sub(a0_0, a0_1)), a0_2)) != (old.b[f_idx] as i128) {
            return Err(SimplicialReject::CurlMismatch);
        }
        let a1_0 = new.a[f.edges[0] as usize] as i128;
        let a1_1 = new.a[f.edges[1] as usize] as i128;
        let a1_2 = new.a[f.edges[2] as usize] as i128;
        if tri!(add(tri!(sub(a1_0, a1_1)), a1_2)) != (new.b[f_idx] as i128) {
            return Err(SimplicialReject::CurlMismatch);
        }
        let g0 = gauge[f.edges[0] as usize] as i128;
        let g1 = gauge[f.edges[1] as usize] as i128;
        let g2 = gauge[f.edges[2] as usize] as i128;
        if tri!(add(tri!(sub(g0, g1)), g2)) != 0 {
            return Err(SimplicialReject::CurlMismatch);
        }
        f_idx += 1;
    }

    let mut whitney3_before = 0_i128;
    let mut whitney3_after = 0_i128;
    let mut work12 = 0_i128;
    let mut t_idx = 0;
    while t_idx < mesh.tets.len() {
        let tet = &mesh.tets[t_idx];
        let a0 = tri!(gather_tet_edges(tet, old.a));
        let a1 = tri!(gather_tet_edges(tet, new.a));
        let b0 = tri!(gather_tet_faces(tet, old.b));
        let b1 = tri!(gather_tet_faces(tet, new.b));
        let ev = tri!(gather_tet_edges(tet, emf));
        let bsum = [
            tri!(add(b0[0], b1[0])),
            tri!(add(b0[1], b1[1])),
            tri!(add(b0[2], b1[2])),
            tri!(add(b0[3], b1[3])),
        ];

        whitney3_before = tri!(add(
            whitney3_before,
            tri!(apply_orient(tri!(local_whitney3(a0)), tet.orient)),
        ));
        whitney3_after = tri!(add(
            whitney3_after,
            tri!(apply_orient(tri!(local_whitney3(a1)), tet.orient)),
        ));
        work12 = tri!(add(
            work12,
            tri!(apply_orient(tri!(local_mixed12(ev, bsum)), tet.orient)),
        ));
        t_idx += 1;
    }

    let lhs = tri!(add(
        tri!(mul(4, tri!(sub(whitney3_after, whitney3_before)))),
        work12,
    ));
    if lhs != 0 {
        return Err(SimplicialReject::LedgerMismatch);
    }
    if policy == ClosedStepPolicy::RequireNeutral && work12 != 0 {
        return Err(SimplicialReject::LedgerMismatch);
    }

    Ok(ClosedStepLedger {
        whitney3_before,
        whitney3_after,
        work12,
    })
}

/// Single-pass bounded oriented 3-pseudomanifold midpoint helicity ledger verification.
///
/// Validates unique canonical simplices, complete mesh incidence, oriented 3-pseudomanifold
/// face degrees with exact equality `boundary == partial(mesh)` (vertex/edge-link
/// manifoldness is an explicit caller precondition), full cochain caps, `b0 = D a0`,
/// `b1 = D a1`, and the exact integer identity
/// `4 * (3 H_w(a1) - 3 H_w(a0)) == 12 P(a1 - a0, b0 + b1) - 6 U_bdry(a0 + a1, a1 - a0)`.
pub fn verify_bounded_step(
    mesh: &SimplicialMesh<'_>,
    boundary: &[BoundaryTriangle],
    old: SimplicialState<'_>,
    new: SimplicialState<'_>,
    face_scratch: &mut [i128],
) -> Result<BoundedStepLedger, SimplicialReject> {
    tri!(validate_mesh(mesh));
    tri!(validate_exact_boundary(mesh, boundary, face_scratch));
    tri!(verify_curl_validated(mesh, old.a, old.b));
    tri!(verify_curl_validated(mesh, new.a, new.b));

    let mut whitney3_before = 0_i128;
    let mut whitney3_after = 0_i128;
    let mut interior12 = 0_i128;
    let mut t_idx = 0;
    while t_idx < mesh.tets.len() {
        let tet = &mesh.tets[t_idx];
        let a0 = tri!(gather_tet_edges(tet, old.a));
        let a1 = tri!(gather_tet_edges(tet, new.a));
        let b0 = tri!(gather_tet_faces(tet, old.b));
        let b1 = tri!(gather_tet_faces(tet, new.b));
        let da = [
            tri!(sub(a1[0], a0[0])),
            tri!(sub(a1[1], a0[1])),
            tri!(sub(a1[2], a0[2])),
            tri!(sub(a1[3], a0[3])),
            tri!(sub(a1[4], a0[4])),
            tri!(sub(a1[5], a0[5])),
        ];
        let bsum = [
            tri!(add(b0[0], b1[0])),
            tri!(add(b0[1], b1[1])),
            tri!(add(b0[2], b1[2])),
            tri!(add(b0[3], b1[3])),
        ];
        whitney3_before = tri!(add(
            whitney3_before,
            tri!(apply_orient(tri!(local_whitney3(a0)), tet.orient)),
        ));
        whitney3_after = tri!(add(
            whitney3_after,
            tri!(apply_orient(tri!(local_whitney3(a1)), tet.orient)),
        ));
        interior12 = tri!(add(
            interior12,
            tri!(apply_orient(tri!(local_mixed12(da, bsum)), tet.orient)),
        ));
        t_idx += 1;
    }

    let mut boundary6 = 0_i128;
    let mut bi = 0;
    while bi < boundary.len() {
        let tri_cell = boundary[bi];
        let s0 = [
            tri!(add(
                old.a[tri_cell.edges[0] as usize] as i128,
                new.a[tri_cell.edges[0] as usize] as i128,
            )),
            tri!(add(
                old.a[tri_cell.edges[1] as usize] as i128,
                new.a[tri_cell.edges[1] as usize] as i128,
            )),
            tri!(add(
                old.a[tri_cell.edges[2] as usize] as i128,
                new.a[tri_cell.edges[2] as usize] as i128,
            )),
        ];
        let da = [
            tri!(sub(
                new.a[tri_cell.edges[0] as usize] as i128,
                old.a[tri_cell.edges[0] as usize] as i128,
            )),
            tri!(sub(
                new.a[tri_cell.edges[1] as usize] as i128,
                old.a[tri_cell.edges[1] as usize] as i128,
            )),
            tri!(sub(
                new.a[tri_cell.edges[2] as usize] as i128,
                old.a[tri_cell.edges[2] as usize] as i128,
            )),
        ];
        boundary6 = tri!(add(
            boundary6,
            tri!(apply_orient(tri!(local_tri6(s0, da)), tri_cell.orient)),
        ));
        bi += 1;
    }

    let lhs = tri!(mul(4, tri!(sub(whitney3_after, whitney3_before))));
    let rhs = tri!(sub(interior12, boundary6));
    if lhs != rhs {
        return Err(SimplicialReject::LedgerMismatch);
    }

    Ok(BoundedStepLedger {
        whitney3_before,
        whitney3_after,
        interior12,
        boundary6,
    })
}

fn eval_relative12_validated(
    mesh: &SimplicialMesh<'_>,
    wall: &BoundedWall<'_>,
    handles: usize,
    target: SimplicialState<'_>,
    reference: SimplicialState<'_>,
) -> Result<i128, SimplicialReject> {
    tri!(validate_state(mesh, target));
    tri!(validate_state(mesh, reference));

    let mut fi = 0;
    while fi < mesh.faces.len() {
        let f = mesh.faces[fi];
        let ct = tri!(add(
            tri!(sub(
                target.a[f.edges[0] as usize] as i128,
                target.a[f.edges[1] as usize] as i128,
            )),
            target.a[f.edges[2] as usize] as i128,
        ));
        if ct != (target.b[fi] as i128) {
            return Err(SimplicialReject::CurlMismatch);
        }
        let cr = tri!(add(
            tri!(sub(
                reference.a[f.edges[0] as usize] as i128,
                reference.a[f.edges[1] as usize] as i128,
            )),
            reference.a[f.edges[2] as usize] as i128,
        ));
        if cr != (reference.b[fi] as i128) {
            return Err(SimplicialReject::CurlMismatch);
        }
        fi += 1;
    }

    let mut bi = 0;
    while bi < wall.boundary.len() {
        let fid = wall.boundary[bi].face as usize;
        if target.b[fid] != reference.b[fid] {
            return Err(SimplicialReject::BoundaryTraceMismatch);
        }
        bi += 1;
    }

    let mut total = 0_i128;
    let mut t_idx = 0;
    while t_idx < mesh.tets.len() {
        let tet = &mesh.tets[t_idx];
        let at = tri!(gather_tet_edges(tet, target.a));
        let bt = tri!(gather_tet_faces(tet, target.b));
        let ar = tri!(gather_tet_edges(tet, reference.a));
        let br = tri!(gather_tet_faces(tet, reference.b));
        let s = [
            tri!(add(at[0], ar[0])),
            tri!(add(at[1], ar[1])),
            tri!(add(at[2], ar[2])),
            tri!(add(at[3], ar[3])),
            tri!(add(at[4], ar[4])),
            tri!(add(at[5], ar[5])),
        ];
        let d = [
            tri!(sub(bt[0], br[0])),
            tri!(sub(bt[1], br[1])),
            tri!(sub(bt[2], br[2])),
            tri!(sub(bt[3], br[3])),
        ];
        total = tri!(add(
            total,
            tri!(apply_orient(tri!(local_mixed12(s, d)), tet.orient)),
        ));
        t_idx += 1;
    }

    let mut h = 0;
    while h < handles {
        let period = tri!(add(
            tri!(eval_csr_chain(wall.longitudes, h, target.a)),
            tri!(eval_csr_chain(wall.longitudes, h, reference.a)),
        ));
        let flux = tri!(sub(
            tri!(eval_csr_chain(wall.cuts, h, target.b)),
            tri!(eval_csr_chain(wall.cuts, h, reference.b)),
        ));
        total = tri!(sub(total, tri!(mul(12, tri!(mul(period, flux))))));
        h += 1;
    }

    Ok(total)
}

/// Evaluate cut-corrected relative helicity `12 * H_R^#(target, reference)`.
///
/// Validates complete mesh incidence, exact induced boundary `wall.boundary == partial(mesh)`
/// (vertex/edge-link manifoldness is an explicit caller precondition), full handle basis
/// completeness (`b_1 == k`), longitude/cut duality, rim incidence, discrete curls `b = D a`,
/// normal boundary trace agreement `b|_bdry = b_ref|_bdry`, and returns
/// `12 * P(a + a_ref, b - b_ref) - 12 * sum_i G_i(a + a_ref) * F_i(b - b_ref)`.
pub fn verify_relative_snapshot(
    mesh: &SimplicialMesh<'_>,
    wall: &BoundedWall<'_>,
    target: SimplicialState<'_>,
    reference: SimplicialState<'_>,
    scratch: &mut SimplicialScratch<'_>,
) -> Result<i128, SimplicialReject> {
    tri!(validate_mesh(mesh));
    let handles = tri!(validate_bounded_wall(mesh, wall, scratch));
    eval_relative12_validated(mesh, wall, handles, target, reference)
}

/// Verify the exact 5-term cut-corrected relative helicity midpoint ledger on a bounded
/// or multiply connected simplicial 3-complex.
///
/// Validates complete mesh incidence, exact induced boundary (vertex/edge-link manifoldness is
/// an explicit caller precondition), complete handle basis and cut duality once, checks both
/// endpoint snapshots and discrete Faraday `b_old - b_new = D emf` for both target and
/// reference fields, and checks exact equality `sum(terms24) == 2 * (relative12_after - relative12_before)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_relative_step(
    mesh: &SimplicialMesh<'_>,
    wall: &BoundedWall<'_>,
    old_target: SimplicialState<'_>,
    old_ref: SimplicialState<'_>,
    new_target: SimplicialState<'_>,
    new_ref: SimplicialState<'_>,
    emf_target: &[i64],
    emf_ref: &[i64],
    scratch: &mut SimplicialScratch<'_>,
) -> Result<RelativeStepLedger, SimplicialReject> {
    tri!(validate_mesh(mesh));
    let handles = tri!(validate_bounded_wall(mesh, wall, scratch));
    tri!(validate_cochain_slice(
        emf_target,
        mesh.edges.len(),
        COCHAIN_LIMIT
    ));
    tri!(validate_cochain_slice(
        emf_ref,
        mesh.edges.len(),
        COCHAIN_LIMIT
    ));

    let relative12_before = tri!(eval_relative12_validated(
        mesh, wall, handles, old_target, old_ref
    ));
    let relative12_after = tri!(eval_relative12_validated(
        mesh, wall, handles, new_target, new_ref
    ));

    // Verify discrete Faraday on every global face: b_old - b_new = D emf.
    let mut f_idx = 0;
    while f_idx < mesh.faces.len() {
        let f = mesh.faces[f_idx];
        let et0 = emf_target[f.edges[0] as usize] as i128;
        let et1 = emf_target[f.edges[1] as usize] as i128;
        let et2 = emf_target[f.edges[2] as usize] as i128;
        let dt = tri!(sub(
            old_target.b[f_idx] as i128,
            new_target.b[f_idx] as i128
        ));
        if tri!(add(tri!(sub(et0, et1)), et2)) != dt {
            return Err(SimplicialReject::UpdateMismatch);
        }

        let er0 = emf_ref[f.edges[0] as usize] as i128;
        let er1 = emf_ref[f.edges[1] as usize] as i128;
        let er2 = emf_ref[f.edges[2] as usize] as i128;
        let dr = tri!(sub(old_ref.b[f_idx] as i128, new_ref.b[f_idx] as i128));
        if tri!(add(tri!(sub(er0, er1)), er2)) != dr {
            return Err(SimplicialReject::UpdateMismatch);
        }
        f_idx += 1;
    }

    let mut term0 = 0_i128;
    let mut term1 = 0_i128;
    let mut t_idx = 0;
    while t_idx < mesh.tets.len() {
        let tet = &mesh.tets[t_idx];
        let bt0 = tri!(gather_tet_faces(tet, old_target.b));
        let bt1 = tri!(gather_tet_faces(tet, new_target.b));
        let et = tri!(gather_tet_edges(tet, emf_target));
        let bt_sum = [
            tri!(add(bt0[0], bt1[0])),
            tri!(add(bt0[1], bt1[1])),
            tri!(add(bt0[2], bt1[2])),
            tri!(add(bt0[3], bt1[3])),
        ];
        let pt = tri!(apply_orient(tri!(local_mixed12(et, bt_sum)), tet.orient));
        term0 = tri!(sub(term0, tri!(mul(2, pt))));

        let br0 = tri!(gather_tet_faces(tet, old_ref.b));
        let br1 = tri!(gather_tet_faces(tet, new_ref.b));
        let er = tri!(gather_tet_edges(tet, emf_ref));
        let br_sum = [
            tri!(add(br0[0], br1[0])),
            tri!(add(br0[1], br1[1])),
            tri!(add(br0[2], br1[2])),
            tri!(add(br0[3], br1[3])),
        ];
        let pr = tri!(apply_orient(tri!(local_mixed12(er, br_sum)), tet.orient));
        term1 = tri!(add(term1, tri!(mul(2, pr))));
        t_idx += 1;
    }

    let mut term2 = 0_i128;
    let mut bi = 0;
    while bi < wall.boundary.len() {
        let tri_cell = wall.boundary[bi];
        let e0 = tri_cell.edges[0] as usize;
        let e1 = tri_cell.edges[1] as usize;
        let e2 = tri_cell.edges[2] as usize;
        let s_sum = [
            tri!(add(
                tri!(add(old_target.a[e0] as i128, old_ref.a[e0] as i128)),
                tri!(add(new_target.a[e0] as i128, new_ref.a[e0] as i128)),
            )),
            tri!(add(
                tri!(add(old_target.a[e1] as i128, old_ref.a[e1] as i128)),
                tri!(add(new_target.a[e1] as i128, new_ref.a[e1] as i128)),
            )),
            tri!(add(
                tri!(add(old_target.a[e2] as i128, old_ref.a[e2] as i128)),
                tri!(add(new_target.a[e2] as i128, new_ref.a[e2] as i128)),
            )),
        ];
        let ed = [
            tri!(sub(emf_target[e0] as i128, emf_ref[e0] as i128)),
            tri!(sub(emf_target[e1] as i128, emf_ref[e1] as i128)),
            tri!(sub(emf_target[e2] as i128, emf_ref[e2] as i128)),
        ];
        let u6 = tri!(apply_orient(tri!(local_tri6(s_sum, ed)), tri_cell.orient));
        term2 = tri!(add(term2, tri!(mul(2, u6))));
        bi += 1;
    }

    let mut term3 = 0_i128;
    let mut term4 = 0_i128;
    let mut h = 0;
    while h < handles {
        let voltage = tri!(add(
            tri!(eval_csr_chain(wall.longitudes, h, emf_target)),
            tri!(eval_csr_chain(wall.longitudes, h, emf_ref)),
        ));
        let flux_old = tri!(sub(
            tri!(eval_csr_chain(wall.cuts, h, old_target.b)),
            tri!(eval_csr_chain(wall.cuts, h, old_ref.b)),
        ));
        let flux_new = tri!(sub(
            tri!(eval_csr_chain(wall.cuts, h, new_target.b)),
            tri!(eval_csr_chain(wall.cuts, h, new_ref.b)),
        ));
        term3 = tri!(add(
            term3,
            tri!(mul(12, tri!(mul(voltage, tri!(add(flux_old, flux_new)))))),
        ));

        let period_old = tri!(add(
            tri!(eval_csr_chain(wall.longitudes, h, old_target.a)),
            tri!(eval_csr_chain(wall.longitudes, h, old_ref.a)),
        ));
        let period_new = tri!(add(
            tri!(eval_csr_chain(wall.longitudes, h, new_target.a)),
            tri!(eval_csr_chain(wall.longitudes, h, new_ref.a)),
        ));
        let delta_rim = tri!(sub(
            tri!(eval_csr_chain(wall.rims, h, emf_target)),
            tri!(eval_csr_chain(wall.rims, h, emf_ref)),
        ));
        term4 = tri!(add(
            term4,
            tri!(mul(
                12,
                tri!(mul(tri!(add(period_old, period_new)), delta_rim))
            )),
        ));
        h += 1;
    }

    let sum_terms = tri!(add(
        tri!(add(tri!(add(term0, term1)), tri!(add(term2, term3)))),
        term4,
    ));
    let expected = tri!(mul(2, tri!(sub(relative12_after, relative12_before))));
    if sum_terms != expected {
        return Err(SimplicialReject::LedgerMismatch);
    }

    Ok(RelativeStepLedger {
        relative12_before,
        relative12_after,
        terms24: [term0, term1, term2, term3, term4],
    })
}

/// Verify the exact polarized Alexander-Whitney cup helicity step identity on any
/// canonical oriented tetrahedron chain (no pseudomanifold face-degree limit is required,
/// because the polarized identity holds cellwise).
///
/// Because `Q_c D` is asymmetric even on closed manifolds, naive `-2 <E, b>_cup`
/// ledgers fail; this kernel verifies the exact full polarization
/// `2 * (H_c(a1, b1) - H_c(a0, b0)) == C(a1 - a0, b0 + b1) + C(a0 + a1, b1 - b0)`.
pub fn verify_cup_step(
    mesh: &SimplicialMesh<'_>,
    old: SimplicialState<'_>,
    new: SimplicialState<'_>,
) -> Result<CupStepLedger, SimplicialReject> {
    tri!(validate_mesh(mesh));
    tri!(verify_curl_validated(mesh, old.a, old.b));
    tri!(verify_curl_validated(mesh, new.a, new.b));

    let mut cup_before = 0_i128;
    let mut cup_after = 0_i128;
    let mut left_term2 = 0_i128;
    let mut right_term2 = 0_i128;

    let mut t_idx = 0;
    while t_idx < mesh.tets.len() {
        let tet = &mesh.tets[t_idx];
        let a0 = tri!(gather_tet_edges(tet, old.a));
        let a1 = tri!(gather_tet_edges(tet, new.a));
        let b0 = tri!(gather_tet_faces(tet, old.b));
        let b1 = tri!(gather_tet_faces(tet, new.b));

        cup_before = tri!(add(
            cup_before,
            tri!(apply_orient(tri!(mul(a0[0], b0[3])), tet.orient)),
        ));
        cup_after = tri!(add(
            cup_after,
            tri!(apply_orient(tri!(mul(a1[0], b1[3])), tet.orient)),
        ));
        left_term2 = tri!(add(
            left_term2,
            tri!(apply_orient(
                tri!(mul(tri!(sub(a1[0], a0[0])), tri!(add(b0[3], b1[3])))),
                tet.orient,
            )),
        ));
        right_term2 = tri!(add(
            right_term2,
            tri!(apply_orient(
                tri!(mul(tri!(add(a0[0], a1[0])), tri!(sub(b1[3], b0[3])))),
                tet.orient,
            )),
        ));
        t_idx += 1;
    }

    let lhs = tri!(mul(2, tri!(sub(cup_after, cup_before))));
    let rhs = tri!(add(left_term2, right_term2));
    if lhs != rhs {
        return Err(SimplicialReject::LedgerMismatch);
    }

    Ok(CupStepLedger {
        cup_before,
        cup_after,
        left_term2,
        right_term2,
    })
}
