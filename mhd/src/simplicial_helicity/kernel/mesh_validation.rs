//! Combinatorial simplicial mesh, closed/bounded wall, and handle-CSR validation kernels.

#![allow(clippy::question_mark, clippy::manual_abs_diff)]

use super::{
    BoundaryTriangle, BoundedWall, CHAIN_COEFF_LIMIT, COCHAIN_LIMIT, ChainCsr, MAX_BOUNDARY_FACES,
    MAX_CHAIN_TERMS, MAX_EDGES, MAX_FACES, MAX_HANDLE_WORK, MAX_HANDLES, MAX_TETS, MAX_VERTICES,
    SimplicialMesh, SimplicialReject, SimplicialScratch, SimplicialState, SimplicialTet, add,
    apply_orient, gather_tet_edges, load_i64_capped, mul, sub, validate_cochain_slice,
};
pub(super) fn clear_i128(buf: &mut [i128], len: usize) {
    let mut i = 0;
    while i < len {
        buf[i] = 0;
        i += 1;
    }
}

/// Validate complete combinatorial incidence and canonical simplex uniqueness of a
/// simplicial 3-mesh: strictly lexicographically sorted ascending edge, face, and
/// tetrahedron vertex tuples (forbidding duplicate simplices), valid tet orientations,
/// and exact match between each tet's four induced face edge tuples and `mesh.faces`.
pub fn validate_mesh(mesh: &SimplicialMesh<'_>) -> Result<(), SimplicialReject> {
    let n_verts = mesh.n_vertices;
    let n_edges = mesh.edges.len();
    let n_faces = mesh.faces.len();
    let n_tets = mesh.tets.len();
    if n_verts > MAX_VERTICES || n_edges > MAX_EDGES || n_faces > MAX_FACES || n_tets > MAX_TETS {
        return Err(SimplicialReject::CapacityExceeded);
    }

    let mut e_idx = 0;
    while e_idx < n_edges {
        let e = mesh.edges[e_idx];
        let u = e[0] as usize;
        let v = e[1] as usize;
        if u >= n_verts || v >= n_verts {
            return Err(SimplicialReject::IndexOutOfRange);
        }
        if u >= v {
            return Err(SimplicialReject::FaceIncidenceMismatch);
        }
        if e_idx > 0 {
            let prev = mesh.edges[e_idx - 1];
            let strictly_greater = e[0] > prev[0] || (e[0] == prev[0] && e[1] > prev[1]);
            if !strictly_greater {
                return Err(SimplicialReject::UnsortedOrDuplicateSimplex);
            }
        }
        e_idx += 1;
    }

    let mut prev_face_verts = [0_u32; 3];
    let mut f_idx = 0;
    while f_idx < n_faces {
        let f = mesh.faces[f_idx];
        let e0 = f.edges[0] as usize;
        let e1 = f.edges[1] as usize;
        let e2 = f.edges[2] as usize;
        if e0 >= n_edges || e1 >= n_edges || e2 >= n_edges {
            return Err(SimplicialReject::IndexOutOfRange);
        }
        let v01 = mesh.edges[e0];
        let v02 = mesh.edges[e1];
        let v12 = mesh.edges[e2];
        if v01[0] != v02[0] || v01[1] != v12[0] || v02[1] != v12[1] {
            return Err(SimplicialReject::FaceIncidenceMismatch);
        }
        let fv = [v01[0], v01[1], v02[1]];
        if f_idx > 0 {
            let strictly_greater = fv[0] > prev_face_verts[0]
                || (fv[0] == prev_face_verts[0] && fv[1] > prev_face_verts[1])
                || (fv[0] == prev_face_verts[0]
                    && fv[1] == prev_face_verts[1]
                    && fv[2] > prev_face_verts[2]);
            if !strictly_greater {
                return Err(SimplicialReject::UnsortedOrDuplicateSimplex);
            }
        }
        prev_face_verts = fv;
        f_idx += 1;
    }

    let mut prev_tet_verts = [0_u32; 4];
    let mut t_idx = 0;
    while t_idx < n_tets {
        let tet = &mesh.tets[t_idx];
        if tet.orient != 1 && tet.orient != -1 {
            return Err(SimplicialReject::InvalidOrientation);
        }
        let mut ek = 0;
        while ek < 6 {
            if (tet.edges[ek] as usize) >= n_edges {
                return Err(SimplicialReject::IndexOutOfRange);
            }
            ek += 1;
        }
        let mut fk = 0;
        while fk < 4 {
            if (tet.faces[fk] as usize) >= n_faces {
                return Err(SimplicialReject::IndexOutOfRange);
            }
            fk += 1;
        }
        let f0 = mesh.faces[tet.faces[0] as usize].edges;
        let f1 = mesh.faces[tet.faces[1] as usize].edges;
        let f2 = mesh.faces[tet.faces[2] as usize].edges;
        let f3 = mesh.faces[tet.faces[3] as usize].edges;
        if f0[0] != tet.edges[0] || f0[1] != tet.edges[1] || f0[2] != tet.edges[3] {
            return Err(SimplicialReject::TetIncidenceMismatch);
        }
        if f1[0] != tet.edges[0] || f1[1] != tet.edges[2] || f1[2] != tet.edges[4] {
            return Err(SimplicialReject::TetIncidenceMismatch);
        }
        if f2[0] != tet.edges[1] || f2[1] != tet.edges[2] || f2[2] != tet.edges[5] {
            return Err(SimplicialReject::TetIncidenceMismatch);
        }
        if f3[0] != tet.edges[3] || f3[1] != tet.edges[4] || f3[2] != tet.edges[5] {
            return Err(SimplicialReject::TetIncidenceMismatch);
        }
        let tv = [
            mesh.edges[tet.edges[0] as usize][0],
            mesh.edges[tet.edges[0] as usize][1],
            mesh.edges[tet.edges[1] as usize][1],
            mesh.edges[tet.edges[2] as usize][1],
        ];
        if t_idx > 0 {
            let strictly_greater = tv[0] > prev_tet_verts[0]
                || (tv[0] == prev_tet_verts[0] && tv[1] > prev_tet_verts[1])
                || (tv[0] == prev_tet_verts[0]
                    && tv[1] == prev_tet_verts[1]
                    && tv[2] > prev_tet_verts[2])
                || (tv[0] == prev_tet_verts[0]
                    && tv[1] == prev_tet_verts[1]
                    && tv[2] == prev_tet_verts[2]
                    && tv[3] > prev_tet_verts[3]);
            if !strictly_greater {
                return Err(SimplicialReject::UnsortedOrDuplicateSimplex);
            }
        }
        prev_tet_verts = tv;
        t_idx += 1;
    }

    Ok(())
}

pub(super) fn validate_state(
    mesh: &SimplicialMesh<'_>,
    state: SimplicialState<'_>,
) -> Result<(), SimplicialReject> {
    tri!(validate_cochain_slice(
        state.a,
        mesh.edges.len(),
        COCHAIN_LIMIT
    ));
    validate_cochain_slice(state.b, mesh.faces.len(), COCHAIN_LIMIT)
}

/// Packed face incidence counter: low 32 bits store `+1` outward count, bits 32..64 store `-1` count.
const NEG_INCIDENT_BIT: i128 = 1_i128 << 32;
const POS_INCIDENT_MASK: i128 = 0xFFFF_FFFF;
/// Count of a face shared by two tetrahedra with opposite signs.
const INTERIOR: i128 = 1 + NEG_INCIDENT_BIT;

#[inline]
fn record_face_incidence(
    face_scratch: &mut [i128],
    face_id: usize,
    outward_sign: i8,
) -> Result<(), SimplicialReject> {
    let cur = face_scratch[face_id];
    if outward_sign == 1 {
        if (cur & POS_INCIDENT_MASK) != 0 {
            return Err(SimplicialReject::NonManifoldFace);
        }
        face_scratch[face_id] = cur + 1;
    } else {
        if ((cur >> 32) & POS_INCIDENT_MASK) != 0 {
            return Err(SimplicialReject::NonManifoldFace);
        }
        face_scratch[face_id] = cur + NEG_INCIDENT_BIT;
    }
    Ok(())
}

fn accumulate_induced_boundary(
    mesh: &SimplicialMesh<'_>,
    face_scratch: &mut [i128],
) -> Result<(), SimplicialReject> {
    let n_faces = mesh.faces.len();
    if face_scratch.len() < n_faces {
        return Err(SimplicialReject::ScratchTooSmall);
    }
    clear_i128(face_scratch, n_faces);

    let mut t_idx = 0;
    while t_idx < mesh.tets.len() {
        let tet = &mesh.tets[t_idx];
        let pos = tet.orient;
        let neg = -pos;
        tri!(record_face_incidence(
            face_scratch,
            tet.faces[0] as usize,
            neg,
        ));
        tri!(record_face_incidence(
            face_scratch,
            tet.faces[1] as usize,
            pos,
        ));
        tri!(record_face_incidence(
            face_scratch,
            tet.faces[2] as usize,
            neg,
        ));
        tri!(record_face_incidence(
            face_scratch,
            tet.faces[3] as usize,
            pos,
        ));
        t_idx += 1;
    }
    Ok(())
}

/// Verify that `mesh.tets` has manifold face incidence (at most one `+1` and one `-1`
/// incident tetrahedron per face) and identically empty induced boundary.
pub(super) fn validate_closed_boundary(
    mesh: &SimplicialMesh<'_>,
    face_scratch: &mut [i128],
) -> Result<(), SimplicialReject> {
    tri!(accumulate_induced_boundary(mesh, face_scratch));
    let mut f = 0;
    while f < mesh.faces.len() {
        let cur = face_scratch[f];
        let pos = cur & POS_INCIDENT_MASK;
        let neg = (cur >> 32) & POS_INCIDENT_MASK;
        if pos != neg {
            return Err(SimplicialReject::MeshNotClosed);
        }
        f += 1;
    }
    Ok(())
}

/// Verify manifold face incidence and that `boundary` is strictly sorted by `face` and
/// matches `partial(mesh)` exactly (every nonzero induced boundary face appears once with
/// its exact outward sign, and no extra interior or duplicate faces appear).
///
/// Also rejects a face that belongs to no tetrahedron. Such a face can span a handle, and
/// deducing an edge from it would certify a first Betti number that is too small.
pub(crate) fn validate_exact_boundary(
    mesh: &SimplicialMesh<'_>,
    boundary: &[BoundaryTriangle],
    face_scratch: &mut [i128],
) -> Result<(), SimplicialReject> {
    if boundary.len() > MAX_BOUNDARY_FACES {
        return Err(SimplicialReject::CapacityExceeded);
    }
    tri!(accumulate_induced_boundary(mesh, face_scratch));

    let mut i = 0;
    while i < boundary.len() {
        let tri_cell = boundary[i];
        if tri_cell.orient != 1 && tri_cell.orient != -1 {
            return Err(SimplicialReject::InvalidOrientation);
        }
        if i > 0 && boundary[i - 1].face >= tri_cell.face {
            return Err(SimplicialReject::BoundaryIncidenceMismatch);
        }
        let fid = tri_cell.face as usize;
        if fid >= mesh.faces.len() {
            return Err(SimplicialReject::IndexOutOfRange);
        }
        let f = mesh.faces[fid];
        if tri_cell.edges[0] != f.edges[0]
            || tri_cell.edges[1] != f.edges[1]
            || tri_cell.edges[2] != f.edges[2]
        {
            return Err(SimplicialReject::BoundaryIncidenceMismatch);
        }
        let cur = face_scratch[fid];
        let pos = cur & POS_INCIDENT_MASK;
        let neg = (cur >> 32) & POS_INCIDENT_MASK;
        let matches = (tri_cell.orient == 1 && pos == 1 && neg == 0)
            || (tri_cell.orient == -1 && pos == 0 && neg == 1);
        if !matches {
            return Err(SimplicialReject::BoundaryIncidenceMismatch);
        }
        face_scratch[fid] = INTERIOR;
        i += 1;
    }

    let mut f = 0;
    while f < mesh.faces.len() {
        match face_scratch[f] {
            INTERIOR => {}
            0 => return Err(SimplicialReject::NonManifoldFace),
            _ => return Err(SimplicialReject::BoundaryIncidenceMismatch),
        }
        f += 1;
    }
    Ok(())
}

pub(super) fn validate_csr(
    csr: ChainCsr<'_>,
    expected_chains: usize,
) -> Result<(), SimplicialReject> {
    if expected_chains > MAX_HANDLES || csr.terms.len() > MAX_CHAIN_TERMS {
        return Err(SimplicialReject::CapacityExceeded);
    }
    if csr.offsets.len() != expected_chains + 1 {
        return Err(SimplicialReject::InvalidCsr);
    }
    if csr.offsets[0] != 0 {
        return Err(SimplicialReject::InvalidCsr);
    }
    let mut i = 0;
    while i < expected_chains {
        if csr.offsets[i] > csr.offsets[i + 1] {
            return Err(SimplicialReject::InvalidCsr);
        }
        i += 1;
    }
    if (csr.offsets[expected_chains] as usize) != csr.terms.len() {
        return Err(SimplicialReject::InvalidCsr);
    }
    Ok(())
}

pub(super) fn eval_csr_chain(
    csr: ChainCsr<'_>,
    chain_idx: usize,
    cochain: &[i64],
) -> Result<i128, SimplicialReject> {
    let start = csr.offsets[chain_idx] as usize;
    let end = csr.offsets[chain_idx + 1] as usize;
    let mut sum = 0_i128;
    let mut i = start;
    while i < end {
        let term = csr.terms[i];
        if term.coeff < -CHAIN_COEFF_LIMIT || term.coeff > CHAIN_COEFF_LIMIT {
            return Err(SimplicialReject::MagnitudeExceeded);
        }
        let val = tri!(load_i64_capped(cochain, term.index, COCHAIN_LIMIT));
        sum = tri!(add(sum, tri!(mul(term.coeff as i128, val))));
        i += 1;
    }
    Ok(sum)
}

/// Binary search a strictly face-sorted `boundary` slice without integer division.
#[inline]
pub(super) fn is_sorted_boundary_face(boundary: &[BoundaryTriangle], face_id: u32) -> bool {
    let mut lo = 0_usize;
    let mut hi = boundary.len();
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        let cur = boundary[mid].face;
        if cur == face_id {
            return true;
        }
        if cur < face_id {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    false
}

/// Sentinel offset (`2^100`) distinguishing boundary edges from interior edges in `scratch.edges`.
/// Any net CSR rim sum has magnitude at most `MAX_CHAIN_TERMS * CHAIN_COEFF_LIMIT = 2^40 << 2^99`.
const BDRY_EDGE_BASE: i128 = 1_i128 << 100;
const BDRY_EDGE_THRESHOLD: i128 = 1_i128 << 99;
/// Sentinel bit distinguishing boundary faces while packing `(t_pos + 1, t_neg + 1)` into `scratch.faces`.
const BDRY_FACE_PACK_BIT: i128 = 1_i128 << 64;

/// Compute the local Whitney pairing coefficient `(12 Q^T h)` contributed by `tet` to `face_id`.
#[inline]
fn tet_face_q12(tet: &SimplicialTet, face_id: u32, hj: &[i64]) -> Result<i128, SimplicialReject> {
    let hv = tri!(gather_tet_edges(tet, hj));
    let raw = if tet.faces[0] == face_id {
        tri!(add(tri!(add(hv[2], hv[4])), hv[5]))
    } else if tet.faces[1] == face_id {
        tri!(sub(tri!(sub(hv[5], hv[1])), hv[3]))
    } else if tet.faces[2] == face_id {
        tri!(sub(tri!(sub(hv[0], hv[3])), hv[4]))
    } else {
        tri!(add(tri!(add(hv[0], hv[1])), hv[2]))
    };
    apply_orient(raw, tet.orient)
}

#[inline]
fn pack_interior_face_tet(
    face_scratch: &mut [i128],
    face_id: usize,
    tet_idx: usize,
    outward_sign: i8,
) {
    let cur = face_scratch[face_id];
    if (cur & BDRY_FACE_PACK_BIT) != 0 {
        return;
    }
    let encoded = (tet_idx as i128) + 1;
    if outward_sign == 1 {
        face_scratch[face_id] = cur | encoded;
    } else {
        face_scratch[face_id] = cur | (encoded << 32);
    }
}

/// Verify longitude 1-cycle closedness (`partial_1 G_i == 0`), cohomology generator closedness
/// (`D_1 h_j == 0`), and identity pairing (`G_i(h_j) == delta_{ij}`).
///
/// Assumes `mesh` and `longitudes` (with `handles` rows) have already been validated and
/// `cohomology_generators.len() == handles * mesh.edges.len()`.
pub(crate) fn verify_handle_basis_duality(
    mesh: &SimplicialMesh<'_>,
    longitudes: ChainCsr<'_>,
    handles: usize,
    cohomology_generators: &[i64],
    scratch_vertices: &mut [i128],
) -> Result<(), SimplicialReject> {
    let n_verts = mesh.n_vertices;
    let n_edges = mesh.edges.len();
    let n_faces = mesh.faces.len();
    if scratch_vertices.len() < n_verts {
        return Err(SimplicialReject::ScratchTooSmall);
    }

    // Verify each longitude G_i is a 1-cycle (partial_1 G_i == 0 at every vertex)
    // in O(V + nnz(G)) by clearing once and checking only referenced endpoints per row.
    clear_i128(scratch_vertices, n_verts);
    let mut h = 0;
    while h < handles {
        let start = longitudes.offsets[h] as usize;
        let end = longitudes.offsets[h + 1] as usize;
        let mut ti = start;
        while ti < end {
            let term = longitudes.terms[ti];
            if term.coeff < -CHAIN_COEFF_LIMIT || term.coeff > CHAIN_COEFF_LIMIT {
                return Err(SimplicialReject::MagnitudeExceeded);
            }
            let eid = term.index as usize;
            if eid >= n_edges {
                return Err(SimplicialReject::IndexOutOfRange);
            }
            let u = mesh.edges[eid][0] as usize;
            let v = mesh.edges[eid][1] as usize;
            let c = term.coeff as i128;
            scratch_vertices[u] = tri!(sub(scratch_vertices[u], c));
            scratch_vertices[v] = tri!(add(scratch_vertices[v], c));
            ti += 1;
        }
        let mut ti_check = start;
        while ti_check < end {
            let eid = longitudes.terms[ti_check].index as usize;
            let u = mesh.edges[eid][0] as usize;
            let v = mesh.edges[eid][1] as usize;
            if scratch_vertices[u] != 0 || scratch_vertices[v] != 0 {
                return Err(SimplicialReject::InvalidHandleBasis);
            }
            ti_check += 1;
        }
        h += 1;
    }

    // Verify each cohomology generator h_j is closed (D_1 h_j == 0) and G_i(h_j) == delta_{ij}.
    let mut j = 0;
    while j < handles {
        let base = j * n_edges;
        let hj = &cohomology_generators[base..(base + n_edges)];
        tri!(validate_cochain_slice(hj, n_edges, COCHAIN_LIMIT));

        let mut fi = 0;
        while fi < n_faces {
            let f = mesh.faces[fi];
            let a0 = hj[f.edges[0] as usize] as i128;
            let a1 = hj[f.edges[1] as usize] as i128;
            let a2 = hj[f.edges[2] as usize] as i128;
            if tri!(add(tri!(sub(a0, a1)), a2)) != 0 {
                return Err(SimplicialReject::InvalidHandleBasis);
            }
            fi += 1;
        }

        let mut i = 0;
        while i < handles {
            let pair = tri!(eval_csr_chain(longitudes, i, hj));
            let expected = if i == j { 1_i128 } else { 0_i128 };
            if pair != expected {
                return Err(SimplicialReject::InvalidHandleBasis);
            }
            i += 1;
        }
        j += 1;
    }
    Ok(())
}

/// Verify complete bounded wall and handle basis against `mesh`:
/// 1. Exact induced boundary `wall.boundary == partial(mesh)`.
/// 2. Basis completeness `b_1(M) <= k` via rooted spanning forest + `k` free edges + triangle deduction.
/// 3. Longitude 1-cycle closedness `partial_1 G_i == 0`.
/// 4. Cohomology generator closedness `D_1 h_j == 0` and duality `G_i(h_j) == delta_{ij}` (`b_1(M) >= k`).
/// 5. Cut rim incidence `partial_2 F_i == L_i` with every rim edge on `partial(mesh)`.
/// 6. Exact interior cut duality `12 Q^T h_j - 12 F_j == D_2^T u_j` on every interior face.
pub(super) fn validate_bounded_wall(
    mesh: &SimplicialMesh<'_>,
    wall: &BoundedWall<'_>,
    scratch: &mut SimplicialScratch<'_>,
) -> Result<usize, SimplicialReject> {
    let n_verts = mesh.n_vertices;
    let n_edges = mesh.edges.len();
    let n_faces = mesh.faces.len();
    let n_tets = mesh.tets.len();
    if scratch.vertices.len() < n_verts
        || scratch.edges.len() < n_edges
        || scratch.faces.len() < n_faces
    {
        return Err(SimplicialReject::ScratchTooSmall);
    }

    tri!(validate_exact_boundary(mesh, wall.boundary, scratch.faces));

    if wall.longitudes.offsets.is_empty() {
        return Err(SimplicialReject::InvalidCsr);
    }
    let handles = wall.longitudes.offsets.len() - 1;
    tri!(validate_csr(wall.longitudes, handles));
    tri!(validate_csr(wall.cuts, handles));
    tri!(validate_csr(wall.rims, handles));
    let Some(w0) = wall.longitudes.terms.len().checked_add(n_edges) else {
        return Err(SimplicialReject::CapacityExceeded);
    };
    let Some(w1) = w0.checked_add(n_faces) else {
        return Err(SimplicialReject::CapacityExceeded);
    };
    let Some(per_handle_work) = w1.checked_add(n_tets) else {
        return Err(SimplicialReject::CapacityExceeded);
    };
    let Some(total_handle_work) = handles.checked_mul(per_handle_work) else {
        return Err(SimplicialReject::CapacityExceeded);
    };
    if total_handle_work > MAX_HANDLE_WORK {
        return Err(SimplicialReject::CapacityExceeded);
    }

    let w = &wall.witness;
    if w.free_edges.len() != handles {
        return Err(SimplicialReject::IncompleteHandleBasis);
    }
    let Some(expected_gen_len) = handles.checked_mul(n_edges) else {
        return Err(SimplicialReject::CapacityExceeded);
    };
    let Some(expected_pot_len) = handles.checked_mul(n_tets) else {
        return Err(SimplicialReject::CapacityExceeded);
    };
    if w.cohomology_generators.len() != expected_gen_len
        || w.cut_dual_potentials.len() != expected_pot_len
    {
        return Err(SimplicialReject::DimensionMismatch);
    }

    // Step 1: Verify b_1(M) <= handles using rooted spanning forest + free_edges + deduction_faces.
    clear_i128(scratch.vertices, n_verts);
    clear_i128(scratch.edges, n_edges);

    let mut r_idx = 0;
    while r_idx < w.roots.len() {
        let v = w.roots[r_idx] as usize;
        if v >= n_verts {
            return Err(SimplicialReject::IndexOutOfRange);
        }
        if scratch.vertices[v] != 0 {
            return Err(SimplicialReject::IncompleteHandleBasis);
        }
        scratch.vertices[v] = 1;
        r_idx += 1;
    }

    let mut te_idx = 0;
    while te_idx < w.tree_edges.len() {
        let eid = w.tree_edges[te_idx] as usize;
        if eid >= n_edges {
            return Err(SimplicialReject::IndexOutOfRange);
        }
        let u = mesh.edges[eid][0] as usize;
        let v = mesh.edges[eid][1] as usize;
        let su = scratch.vertices[u];
        let sv = scratch.vertices[v];
        // Each spanning-forest edge must connect exactly one visited vertex to one new vertex.
        if (su == 0 && sv == 0) || (su != 0 && sv != 0) {
            return Err(SimplicialReject::IncompleteHandleBasis);
        }
        scratch.vertices[u] = 1;
        scratch.vertices[v] = 1;
        scratch.edges[eid] = 1;
        te_idx += 1;
    }

    let mut fe_idx = 0;
    while fe_idx < w.free_edges.len() {
        let eid = w.free_edges[fe_idx] as usize;
        if eid >= n_edges {
            return Err(SimplicialReject::IndexOutOfRange);
        }
        if scratch.edges[eid] != 0 {
            return Err(SimplicialReject::IncompleteHandleBasis);
        }
        scratch.edges[eid] = 1;
        fe_idx += 1;
    }

    if w.deduction_faces.len() > n_edges {
        return Err(SimplicialReject::IncompleteHandleBasis);
    }
    let mut df_idx = 0;
    while df_idx < w.deduction_faces.len() {
        let fid = w.deduction_faces[df_idx] as usize;
        if fid >= n_faces {
            return Err(SimplicialReject::IndexOutOfRange);
        }
        let f = mesh.faces[fid];
        let e0 = f.edges[0] as usize;
        let e1 = f.edges[1] as usize;
        let e2 = f.edges[2] as usize;
        let known_count = scratch.edges[e0] + scratch.edges[e1] + scratch.edges[e2];
        if known_count != 2 {
            return Err(SimplicialReject::IncompleteHandleBasis);
        }
        scratch.edges[e0] = 1;
        scratch.edges[e1] = 1;
        scratch.edges[e2] = 1;
        df_idx += 1;
    }

    let mut e_check = 0;
    while e_check < n_edges {
        if scratch.edges[e_check] == 0 {
            return Err(SimplicialReject::IncompleteHandleBasis);
        }
        e_check += 1;
    }

    // Steps 2 & 3: Verify longitude 1-cycles (partial_1 G_i == 0), closed cohomology
    // generators (D_1 h_j == 0), and identity pairing G_i(h_j) == delta_{ij}.
    tri!(verify_handle_basis_duality(
        mesh,
        wall.longitudes,
        handles,
        w.cohomology_generators,
        scratch.vertices,
    ));

    // Step 4: Verify cut rim incidence in O(E + nnz(F) + nnz(L)): every edge with nonzero
    // net rim coefficient lies on partial(mesh), and partial_2 F_h == L_h on every touched edge.
    clear_i128(scratch.edges, n_edges);
    let mut bi_mark = 0;
    while bi_mark < wall.boundary.len() {
        let tri_cell = wall.boundary[bi_mark];
        scratch.edges[tri_cell.edges[0] as usize] = BDRY_EDGE_BASE;
        scratch.edges[tri_cell.edges[1] as usize] = BDRY_EDGE_BASE;
        scratch.edges[tri_cell.edges[2] as usize] = BDRY_EDGE_BASE;
        bi_mark += 1;
    }
    let mut h_sup = 0;
    while h_sup < handles {
        let r_start = wall.rims.offsets[h_sup] as usize;
        let r_end = wall.rims.offsets[h_sup + 1] as usize;
        let mut ri = r_start;
        while ri < r_end {
            let term = wall.rims.terms[ri];
            if term.coeff < -CHAIN_COEFF_LIMIT || term.coeff > CHAIN_COEFF_LIMIT {
                return Err(SimplicialReject::MagnitudeExceeded);
            }
            let eid = term.index as usize;
            if eid >= n_edges {
                return Err(SimplicialReject::IndexOutOfRange);
            }
            scratch.edges[eid] = tri!(add(scratch.edges[eid], term.coeff as i128));
            ri += 1;
        }
        let mut ri_check = r_start;
        while ri_check < r_end {
            let eid = wall.rims.terms[ri_check].index as usize;
            let val = scratch.edges[eid];
            if val < BDRY_EDGE_THRESHOLD && val != 0 {
                return Err(SimplicialReject::RimIncidenceMismatch);
            }
            scratch.edges[eid] = if val >= BDRY_EDGE_THRESHOLD {
                BDRY_EDGE_BASE
            } else {
                0
            };
            ri_check += 1;
        }
        h_sup += 1;
    }

    clear_i128(scratch.edges, n_edges);
    let mut h_rim = 0;
    while h_rim < handles {
        let c_start = wall.cuts.offsets[h_rim] as usize;
        let c_end = wall.cuts.offsets[h_rim + 1] as usize;
        let r_start = wall.rims.offsets[h_rim] as usize;
        let r_end = wall.rims.offsets[h_rim + 1] as usize;
        let mut ci = c_start;
        while ci < c_end {
            let term = wall.cuts.terms[ci];
            if term.coeff < -CHAIN_COEFF_LIMIT || term.coeff > CHAIN_COEFF_LIMIT {
                return Err(SimplicialReject::MagnitudeExceeded);
            }
            let fid = term.index as usize;
            if fid >= n_faces {
                return Err(SimplicialReject::IndexOutOfRange);
            }
            let f = mesh.faces[fid];
            let coeff = term.coeff as i128;
            let e0 = f.edges[0] as usize;
            let e1 = f.edges[1] as usize;
            let e2 = f.edges[2] as usize;
            scratch.edges[e0] = tri!(add(scratch.edges[e0], coeff));
            scratch.edges[e1] = tri!(sub(scratch.edges[e1], coeff));
            scratch.edges[e2] = tri!(add(scratch.edges[e2], coeff));
            ci += 1;
        }
        let mut ri2 = r_start;
        while ri2 < r_end {
            let term = wall.rims.terms[ri2];
            let eid = term.index as usize;
            scratch.edges[eid] = tri!(sub(scratch.edges[eid], term.coeff as i128));
            ri2 += 1;
        }
        let mut ci_check = c_start;
        while ci_check < c_end {
            let fid = wall.cuts.terms[ci_check].index as usize;
            let f = mesh.faces[fid];
            if scratch.edges[f.edges[0] as usize] != 0
                || scratch.edges[f.edges[1] as usize] != 0
                || scratch.edges[f.edges[2] as usize] != 0
            {
                return Err(SimplicialReject::RimIncidenceMismatch);
            }
            ci_check += 1;
        }
        let mut ri_check = r_start;
        while ri_check < r_end {
            let eid = wall.rims.terms[ri_check].index as usize;
            if scratch.edges[eid] != 0 {
                return Err(SimplicialReject::RimIncidenceMismatch);
            }
            ri_check += 1;
        }
        h_rim += 1;
    }

    // Step 5: Verify interior cut duality 12 Q^T h_j - 12 F_j - D_2^T u_j == 0 strictly on
    // interior faces by packing each interior face's unique (+1, -1) incident tetrahedron pair
    // and evaluating the exact difference `u_pos - u_neg` before combining with Whitney/cut terms.
    let mut j_cut = 0;
    while j_cut < handles {
        clear_i128(scratch.faces, n_faces);
        let mut bi_flag = 0;
        while bi_flag < wall.boundary.len() {
            scratch.faces[wall.boundary[bi_flag].face as usize] = BDRY_FACE_PACK_BIT;
            bi_flag += 1;
        }

        let mut ti = 0;
        while ti < n_tets {
            let tet = &mesh.tets[ti];
            let pos = tet.orient;
            let neg = -pos;
            pack_interior_face_tet(scratch.faces, tet.faces[0] as usize, ti, neg);
            pack_interior_face_tet(scratch.faces, tet.faces[1] as usize, ti, pos);
            pack_interior_face_tet(scratch.faces, tet.faces[2] as usize, ti, neg);
            pack_interior_face_tet(scratch.faces, tet.faces[3] as usize, ti, pos);
            ti += 1;
        }

        let h_base = j_cut * n_edges;
        let hj = &w.cohomology_generators[h_base..(h_base + n_edges)];
        let u_base = j_cut * n_tets;
        let uj = &w.cut_dual_potentials[u_base..(u_base + n_tets)];

        let mut fi_eval = 0;
        while fi_eval < n_faces {
            let packed = scratch.faces[fi_eval];
            if (packed & BDRY_FACE_PACK_BIT) != 0 {
                scratch.faces[fi_eval] = 0;
            } else if packed != 0 {
                let t_pos = ((packed & POS_INCIDENT_MASK) - 1) as usize;
                let t_neg = (((packed >> 32) & POS_INCIDENT_MASK) - 1) as usize;
                let du = tri!(sub(uj[t_pos], uj[t_neg]));
                let q_pos = tri!(tet_face_q12(&mesh.tets[t_pos], fi_eval as u32, hj));
                let q_neg = tri!(tet_face_q12(&mesh.tets[t_neg], fi_eval as u32, hj));
                scratch.faces[fi_eval] = tri!(sub(tri!(add(q_pos, q_neg)), du));
            }
            fi_eval += 1;
        }

        let c_start = wall.cuts.offsets[j_cut] as usize;
        let c_end = wall.cuts.offsets[j_cut + 1] as usize;
        let mut ci = c_start;
        while ci < c_end {
            let term = wall.cuts.terms[ci];
            if !is_sorted_boundary_face(wall.boundary, term.index) {
                let fid = term.index as usize;
                scratch.faces[fid] =
                    tri!(sub(scratch.faces[fid], tri!(mul(12, term.coeff as i128))));
            }
            ci += 1;
        }

        let mut fi = 0;
        while fi < n_faces {
            if scratch.faces[fi] != 0 {
                return Err(SimplicialReject::CutDualityMismatch);
            }
            fi += 1;
        }
        j_cut += 1;
    }

    Ok(handles)
}
