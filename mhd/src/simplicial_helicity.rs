//! Streaming cubical-to-Kuhn Whitney helicity auditing and unstructured/bounded
//! simplicial `i128` helicity replay.
//!
//! All core checks live in [`kernel`], written in a pure safe `#![no_std]` subset
//! compatible with Charon/Aeneas extraction (explicit `while` loops, zero closures,
//! zero integer divisions, flat CSR chains, total overflow rejection).
//! [`KuhnPairingWorkspace`] and [`SimplicialReplayWorkspace`] own reusable scratch
//! buffers so repeated verification calls perform zero heap allocations.

pub mod kernel;

#[cfg(test)]
mod tests;

use std::{error::Error, fmt};

/// Maximum aggregate byte size of synthesized cohomology generators and dual potentials
/// permitted by [`synthesize_handle_witness`] (`128 MiB`).
pub const MAX_SYNTHESIS_WITNESS_BYTES: usize = 128 << 20;

fn try_vec_filled<T: Clone>(len: usize, value: T) -> Result<Vec<T>, SimplicialHelicityError> {
    let mut out = Vec::new();
    out.try_reserve_exact(len)
        .map_err(|_| SimplicialHelicityError::Allocation)?;
    out.resize(len, value);
    Ok(out)
}

fn try_vec_with_capacity<T>(cap: usize) -> Result<Vec<T>, SimplicialHelicityError> {
    let mut out = Vec::new();
    out.try_reserve_exact(cap)
        .map_err(|_| SimplicialHelicityError::Allocation)?;
    Ok(out)
}

pub use kernel::{
    BoundaryTriangle, BoundedStepLedger, BoundedWall, CHAIN_COEFF_LIMIT, COCHAIN_LIMIT, ChainCsr,
    ChainTerm, ClosedStepLedger, ClosedStepPolicy, CupStepLedger, GRID_COCHAIN_LIMIT,
    HandleBasisWitness, KuhnAuditMode, KuhnBridgeSummary, MAX_BOUNDARY_FACES, MAX_CHAIN_TERMS,
    MAX_EDGES, MAX_FACES, MAX_GRID_EXTENT, MAX_GRID_SITES, MAX_HANDLE_WORK, MAX_HANDLES, MAX_TETS,
    MAX_VERTICES, RelativeStepLedger, SimplicialFace, SimplicialHelicities, SimplicialMesh,
    SimplicialReject, SimplicialScratch, SimplicialState, SimplicialTet,
    accumulate_kuhn_pairing_72, audit_kuhn_bridge, eval_boundary_skew6, eval_helicities,
    eval_pairing12, validate_mesh, verify_bounded_step, verify_closed_step, verify_cup_step,
    verify_curl, verify_divergence_free, verify_relative_snapshot, verify_relative_step,
};

/// Domain error returned by workspace allocation, witness synthesis, or simplicial verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimplicialHelicityError {
    /// Requested periodic grid extents were zero or exceeded static Tier-1 caps.
    InvalidGridExtents([usize; 3]),
    /// Requested simplicial workspace dimensions exceeded static Tier-1 caps.
    InvalidMeshCapacity {
        /// Requested vertex capacity.
        vertices: usize,
        /// Requested edge capacity.
        edges: usize,
        /// Requested face capacity.
        faces: usize,
    },
    /// Fallible scratch allocation failed.
    Allocation,
    /// Greedy table-order edge selection in [`synthesize_handle_witness`] exhausted the
    /// handle budget without covering all edges. For torsion-free meshes that admit a
    /// `+-1` triangle-deduction order under another free-edge choice, a witness can still
    /// be constructed directly in [`OwnedHandleWitness`]; meshes with `H_1` torsion (such
    /// as a punctured `RP^3`) or no `+-1` deduction order are unsupported by this witness format.
    GreedySynthesisExhausted,
    /// Tier-1 kernel rejected the supplied cochains, mesh, or topological witness.
    Rejected(SimplicialReject),
}

impl fmt::Display for SimplicialHelicityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidGridExtents(ext) => {
                write!(
                    f,
                    "grid extents {ext:?} must have 1..={MAX_GRID_EXTENT} per axis and at most {MAX_GRID_SITES} sites"
                )
            }
            Self::InvalidMeshCapacity {
                vertices,
                edges,
                faces,
            } => {
                write!(
                    f,
                    "mesh scratch dimensions ({vertices}, {edges}, {faces}) exceed Tier-1 caps ({MAX_VERTICES}, {MAX_EDGES}, {MAX_FACES})"
                )
            }
            Self::Allocation => f.write_str("simplicial helicity workspace allocation failed"),
            Self::GreedySynthesisExhausted => f.write_str(
                "greedy table-order handle witness synthesis exhausted the handle budget",
            ),
            Self::Rejected(code) => write!(f, "simplicial helicity check rejected: {code:?}"),
        }
    }
}

impl Error for SimplicialHelicityError {}

impl From<SimplicialReject> for SimplicialHelicityError {
    fn from(value: SimplicialReject) -> Self {
        Self::Rejected(value)
    }
}

/// Reusable `7`-channel per-site scratch buffer (`112 * sites` bytes) for
/// zero-allocation periodic Kuhn Whitney pairing audits (`72 * Q_tet P_2 (flux - guide)`).
#[derive(Clone, Debug)]
pub struct KuhnPairingWorkspace {
    extents: [usize; 3],
    channels_72: Vec<[i128; 7]>,
}

impl KuhnPairingWorkspace {
    /// Allocate a reusable 7-channel periodic Kuhn pairing buffer for `extents`.
    pub fn new(extents: [usize; 3]) -> Result<Self, SimplicialHelicityError> {
        let [nx, ny, nz] = extents;
        if nx == 0
            || ny == 0
            || nz == 0
            || nx > MAX_GRID_EXTENT
            || ny > MAX_GRID_EXTENT
            || nz > MAX_GRID_EXTENT
        {
            return Err(SimplicialHelicityError::InvalidGridExtents(extents));
        }
        let sites = nx
            .checked_mul(ny)
            .and_then(|plane| plane.checked_mul(nz))
            .filter(|&s| s <= MAX_GRID_SITES)
            .ok_or(SimplicialHelicityError::InvalidGridExtents(extents))?;
        let mut channels_72 = Vec::new();
        channels_72
            .try_reserve_exact(sites)
            .map_err(|_| SimplicialHelicityError::Allocation)?;
        channels_72.resize(sites, [0; 7]);
        Ok(Self {
            extents,
            channels_72,
        })
    }

    /// Periodic grid extents `(nx, ny, nz)` bound to this workspace.
    pub const fn extents(&self) -> [usize; 3] {
        self.extents
    }

    /// Most recently accumulated `72 * Q_tet P_2 (flux - guide)` values in x-fastest order.
    pub fn channels_72(&self) -> &[[i128; 7]] {
        &self.channels_72
    }

    /// Accumulate all 7 periodic Kuhn edge channels without allocating.
    pub fn accumulate(
        &mut self,
        guide: [i64; 3],
        flux: &[[i64; 3]],
    ) -> Result<&[[i128; 7]], SimplicialHelicityError> {
        accumulate_kuhn_pairing_72(self.extents, guide, flux, &mut self.channels_72)?;
        Ok(&self.channels_72)
    }
}

/// Reusable vertex, edge, and face `i128` scratch buffers for zero-allocation
/// unstructured and bounded simplicial helicity verification.
#[derive(Clone, Debug)]
pub struct SimplicialReplayWorkspace {
    vertices: Vec<i128>,
    edges: Vec<i128>,
    faces: Vec<i128>,
}

impl SimplicialReplayWorkspace {
    /// Allocate reusable scratch buffers sized for `(vertices, edges, faces)`.
    pub fn new(
        vertices: usize,
        edges: usize,
        faces: usize,
    ) -> Result<Self, SimplicialHelicityError> {
        if vertices > MAX_VERTICES || edges > MAX_EDGES || faces > MAX_FACES {
            return Err(SimplicialHelicityError::InvalidMeshCapacity {
                vertices,
                edges,
                faces,
            });
        }
        let mut v = Vec::new();
        v.try_reserve_exact(vertices)
            .map_err(|_| SimplicialHelicityError::Allocation)?;
        v.resize(vertices, 0);

        let mut e = Vec::new();
        e.try_reserve_exact(edges)
            .map_err(|_| SimplicialHelicityError::Allocation)?;
        e.resize(edges, 0);

        let mut f = Vec::new();
        f.try_reserve_exact(faces)
            .map_err(|_| SimplicialHelicityError::Allocation)?;
        f.resize(faces, 0);

        Ok(Self {
            vertices: v,
            edges: e,
            faces: f,
        })
    }

    /// Borrow the underlying Tier-1 [`SimplicialScratch`] slices.
    pub fn as_scratch(&mut self) -> SimplicialScratch<'_> {
        SimplicialScratch {
            vertices: &mut self.vertices,
            edges: &mut self.edges,
            faces: &mut self.faces,
        }
    }

    /// Verify a closed-manifold midpoint step without allocating.
    pub fn verify_closed_step(
        &mut self,
        mesh: &SimplicialMesh<'_>,
        old: SimplicialState<'_>,
        new: SimplicialState<'_>,
        emf: &[i64],
        gauge: &[i64],
        policy: ClosedStepPolicy,
    ) -> Result<ClosedStepLedger, SimplicialHelicityError> {
        Ok(verify_closed_step(
            mesh,
            old,
            new,
            emf,
            gauge,
            policy,
            &mut self.faces,
        )?)
    }

    /// Verify a bounded-manifold midpoint step without allocating.
    pub fn verify_bounded_step(
        &mut self,
        mesh: &SimplicialMesh<'_>,
        boundary: &[BoundaryTriangle],
        old: SimplicialState<'_>,
        new: SimplicialState<'_>,
    ) -> Result<BoundedStepLedger, SimplicialHelicityError> {
        Ok(verify_bounded_step(
            mesh,
            boundary,
            old,
            new,
            &mut self.faces,
        )?)
    }

    /// Verify a cut-corrected relative helicity snapshot without allocating.
    pub fn verify_relative_snapshot(
        &mut self,
        mesh: &SimplicialMesh<'_>,
        wall: &BoundedWall<'_>,
        target: SimplicialState<'_>,
        reference: SimplicialState<'_>,
    ) -> Result<i128, SimplicialHelicityError> {
        let mut scratch = self.as_scratch();
        Ok(verify_relative_snapshot(
            mesh,
            wall,
            target,
            reference,
            &mut scratch,
        )?)
    }

    /// Verify a 5-term cut-corrected relative helicity midpoint step without allocating.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_relative_step(
        &mut self,
        mesh: &SimplicialMesh<'_>,
        wall: &BoundedWall<'_>,
        old_target: SimplicialState<'_>,
        old_ref: SimplicialState<'_>,
        new_target: SimplicialState<'_>,
        new_ref: SimplicialState<'_>,
        emf_target: &[i64],
        emf_ref: &[i64],
    ) -> Result<RelativeStepLedger, SimplicialHelicityError> {
        let mut scratch = self.as_scratch();
        Ok(verify_relative_step(
            mesh,
            wall,
            old_target,
            old_ref,
            new_target,
            new_ref,
            emf_target,
            emf_ref,
            &mut scratch,
        )?)
    }
}

/// Owned host-side storage for a synthesized [`HandleBasisWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedHandleWitness {
    /// Component roots.
    pub roots: Vec<u32>,
    /// Spanning forest edges in BFS order.
    pub tree_edges: Vec<u32>,
    /// Free edges generating `ker(D_1) / im(D_0)`.
    pub free_edges: Vec<u32>,
    /// Triangle-deduction face sequence.
    pub deduction_faces: Vec<u32>,
    /// Flattened `k * n_edges` closed cohomology generators.
    pub cohomology_generators: Vec<i64>,
    /// Flattened `k * n_tets` integer dual 3-cochain potentials `u_j`.
    pub cut_dual_potentials: Vec<i128>,
}

impl OwnedHandleWitness {
    /// Borrow as a Tier-1 [`HandleBasisWitness`].
    pub fn as_witness(&self) -> HandleBasisWitness<'_> {
        HandleBasisWitness {
            roots: &self.roots,
            tree_edges: &self.tree_edges,
            free_edges: &self.free_edges,
            deduction_faces: &self.deduction_faces,
            cohomology_generators: &self.cohomology_generators,
            cut_dual_potentials: &self.cut_dual_potentials,
        }
    }
}

fn validate_host_csr(
    csr: ChainCsr<'_>,
    handles: usize,
    index_limit: usize,
) -> Result<(), SimplicialHelicityError> {
    if csr.offsets.len() != handles + 1 {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::InvalidCsr,
        ));
    }
    if csr.terms.len() > MAX_CHAIN_TERMS {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ));
    }
    if csr.offsets[0] != 0 || (csr.offsets[handles] as usize) != csr.terms.len() {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::InvalidCsr,
        ));
    }
    for i in 0..handles {
        if csr.offsets[i] > csr.offsets[i + 1] {
            return Err(SimplicialHelicityError::Rejected(
                SimplicialReject::InvalidCsr,
            ));
        }
    }
    for term in csr.terms {
        if (term.index as usize) >= index_limit {
            return Err(SimplicialHelicityError::Rejected(
                SimplicialReject::IndexOutOfRange,
            ));
        }
        if !(-CHAIN_COEFF_LIMIT..=CHAIN_COEFF_LIMIT).contains(&term.coeff) {
            return Err(SimplicialHelicityError::Rejected(
                SimplicialReject::MagnitudeExceeded,
            ));
        }
    }
    Ok(())
}

/// Synthesize a Tier-1 [`OwnedHandleWitness`] (rooted spanning forest, greedy triangle
/// deduction, and dual-tet BFS integer potentials `u_j`) from a mesh, sorted boundary,
/// CSR longitude cycles, CSR cut surfaces, and closed cohomology generators `h_0..h_{k-1}`.
///
/// The Tier-1 completeness witness requires the mesh to admit a `+-1` spanning-forest and
/// triangle-deduction order from `k` free edges (meshes with torsion in `H_1(M; Z)`, such
/// as a punctured `RP^3`, or triangulations lacking a `+-1` deduction order are unsupported).
/// Because greedy free-edge selection depends on edge table ordering, this helper returns
/// [`SimplicialHelicityError::GreedySynthesisExhausted`] if it exhausts the handle budget
/// before covering all edges; when a mesh admits a `+-1` deduction order under another
/// free-edge choice, callers may construct [`OwnedHandleWitness`] or [`HandleBasisWitness`]
/// directly and submit it to [`verify_relative_snapshot`] or [`verify_relative_step`].
/// The synthesized witness carries no trust of its own.
pub fn synthesize_handle_witness(
    mesh: &SimplicialMesh<'_>,
    boundary: &[BoundaryTriangle],
    longitudes: ChainCsr<'_>,
    cuts: ChainCsr<'_>,
    cohomology_generators: &[i64],
) -> Result<OwnedHandleWitness, SimplicialHelicityError> {
    validate_mesh(mesh)?;
    if boundary.len() > MAX_BOUNDARY_FACES {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ));
    }
    let n_verts = mesh.n_vertices;
    let n_edges = mesh.edges.len();
    let n_faces = mesh.faces.len();
    let n_tets = mesh.tets.len();

    if longitudes.offsets.is_empty() {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::InvalidCsr,
        ));
    }
    let handles = longitudes.offsets.len() - 1;
    if handles > MAX_HANDLES {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ));
    }
    validate_host_csr(longitudes, handles, n_edges)?;
    validate_host_csr(cuts, handles, n_faces)?;
    let handle_work = longitudes
        .terms
        .len()
        .checked_add(n_edges)
        .and_then(|v| v.checked_add(n_faces))
        .and_then(|v| v.checked_add(n_tets))
        .and_then(|v| handles.checked_mul(v))
        .ok_or(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ))?;
    if handle_work > MAX_HANDLE_WORK {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ));
    }
    let expected_gen_len =
        handles
            .checked_mul(n_edges)
            .ok_or(SimplicialHelicityError::Rejected(
                SimplicialReject::CapacityExceeded,
            ))?;
    let expected_pot_len = handles
        .checked_mul(n_tets)
        .ok_or(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ))?;
    let witness_bytes = expected_gen_len
        .checked_mul(size_of::<i64>())
        .and_then(|gen_bytes| {
            expected_pot_len
                .checked_mul(size_of::<i128>())
                .and_then(|pot_bytes| gen_bytes.checked_add(pot_bytes))
        })
        .ok_or(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ))?;
    if witness_bytes > MAX_SYNTHESIS_WITNESS_BYTES {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded,
        ));
    }
    if cohomology_generators.len() != expected_gen_len {
        return Err(SimplicialHelicityError::Rejected(
            SimplicialReject::DimensionMismatch,
        ));
    }
    for &val in cohomology_generators {
        if !(-COCHAIN_LIMIT..=COCHAIN_LIMIT).contains(&val) {
            return Err(SimplicialHelicityError::Rejected(
                SimplicialReject::MagnitudeExceeded,
            ));
        }
    }

    let mut bdry_scratch = try_vec_filled(n_faces, 0_i128)?;
    kernel::validate_exact_boundary(mesh, boundary, &mut bdry_scratch)?;
    drop(bdry_scratch);

    if handles > 0 {
        let mut vert_scratch = try_vec_filled(n_verts, 0_i128)?;
        kernel::verify_handle_basis_duality(
            mesh,
            longitudes,
            handles,
            cohomology_generators,
            &mut vert_scratch,
        )?;
        drop(vert_scratch);
    }

    // 1. Rooted BFS spanning forest of (V, E) using flat fallible CSR adjacency.
    // Scoped so vertex adjacency, cursor, visited, and queue buffers drop before Phase 2.
    let (roots, tree_edges, mut known_edge) = {
        let mut vert_deg = try_vec_filled(n_verts + 1, 0_usize)?;
        for &[u, v] in mesh.edges {
            vert_deg[u as usize + 1] += 1;
            vert_deg[v as usize + 1] += 1;
        }
        for i in 0..n_verts {
            vert_deg[i + 1] += vert_deg[i];
        }
        let mut vert_cursor = try_vec_with_capacity(n_verts)?;
        vert_cursor.extend_from_slice(&vert_deg[..n_verts]);
        let mut adj_flat = try_vec_filled(vert_deg[n_verts], (0_usize, 0_u32))?;
        for (eid, &[u, v]) in mesh.edges.iter().enumerate() {
            let ui = u as usize;
            let vi = v as usize;
            adj_flat[vert_cursor[ui]] = (vi, eid as u32);
            vert_cursor[ui] += 1;
            adj_flat[vert_cursor[vi]] = (ui, eid as u32);
            vert_cursor[vi] += 1;
        }

        let mut visited = try_vec_filled(n_verts, false)?;
        let mut known_edge = try_vec_filled(n_edges, false)?;
        let mut roots = try_vec_with_capacity(n_verts)?;
        let mut tree_edges = try_vec_with_capacity(n_verts)?;
        let mut v_queue = try_vec_with_capacity(n_verts)?;
        let mut v_head = 0_usize;
        for start in 0..n_verts {
            if visited[start] {
                continue;
            }
            visited[start] = true;
            roots.push(start as u32);
            v_queue.push(start);
            while v_head < v_queue.len() {
                let u = v_queue[v_head];
                v_head += 1;
                for &(v, eid) in &adj_flat[vert_deg[u]..vert_deg[u + 1]] {
                    if !visited[v] {
                        visited[v] = true;
                        tree_edges.push(eid);
                        known_edge[eid as usize] = true;
                        v_queue.push(v);
                    }
                }
            }
        }
        (roots, tree_edges, known_edge)
    };

    // 2. Greedy triangle-by-triangle deduction using flat fallible CSR edge-to-face adjacency.
    // Scoped so edge-to-face adjacency, cursors, flags, and queues drop before Phase 3.
    let (free_edges, deduction_faces) = {
        let mut edge_deg = try_vec_filled(n_edges + 1, 0_usize)?;
        for f in mesh.faces {
            edge_deg[f.edges[0] as usize + 1] += 1;
            edge_deg[f.edges[1] as usize + 1] += 1;
            edge_deg[f.edges[2] as usize + 1] += 1;
        }
        for i in 0..n_edges {
            edge_deg[i + 1] += edge_deg[i];
        }
        let mut edge_cursor = try_vec_with_capacity(n_edges)?;
        edge_cursor.extend_from_slice(&edge_deg[..n_edges]);
        let mut edge_faces_flat = try_vec_filled(edge_deg[n_edges], 0_usize)?;
        for (fid, f) in mesh.faces.iter().enumerate() {
            for &eid in &f.edges {
                let ei = eid as usize;
                edge_faces_flat[edge_cursor[ei]] = fid;
                edge_cursor[ei] += 1;
            }
        }

        let mut deduction_faces = try_vec_with_capacity(n_edges)?;
        let mut free_edges = try_vec_with_capacity(handles)?;
        let mut face_used = try_vec_filled(n_faces, false)?;
        let mut face_queued = try_vec_filled(n_faces, false)?;
        let mut f_queue = try_vec_with_capacity(n_faces)?;

        let propagate = |known: &mut [bool],
                         used: &mut [bool],
                         queued: &mut [bool],
                         out_faces: &mut Vec<u32>,
                         queue: &mut Vec<usize>| {
            queue.clear();
            queued.fill(false);
            for (fid, f) in mesh.faces.iter().enumerate() {
                if !used[fid] {
                    let cnt = (known[f.edges[0] as usize] as u8)
                        + (known[f.edges[1] as usize] as u8)
                        + (known[f.edges[2] as usize] as u8);
                    if cnt == 2 {
                        queued[fid] = true;
                        queue.push(fid);
                    }
                }
            }
            let mut head = 0_usize;
            while head < queue.len() {
                let fid = queue[head];
                head += 1;
                if used[fid] {
                    continue;
                }
                let f = mesh.faces[fid];
                let e = [
                    f.edges[0] as usize,
                    f.edges[1] as usize,
                    f.edges[2] as usize,
                ];
                let cnt = (known[e[0]] as u8) + (known[e[1]] as u8) + (known[e[2]] as u8);
                if cnt == 2 {
                    used[fid] = true;
                    out_faces.push(fid as u32);
                    let new_edge = if !known[e[0]] {
                        e[0]
                    } else if !known[e[1]] {
                        e[1]
                    } else {
                        e[2]
                    };
                    known[new_edge] = true;
                    for &nf in &edge_faces_flat[edge_deg[new_edge]..edge_deg[new_edge + 1]] {
                        if !used[nf] && !queued[nf] {
                            let nf_e = mesh.faces[nf].edges;
                            let ncnt = (known[nf_e[0] as usize] as u8)
                                + (known[nf_e[1] as usize] as u8)
                                + (known[nf_e[2] as usize] as u8);
                            if ncnt == 2 {
                                queued[nf] = true;
                                queue.push(nf);
                            }
                        }
                    }
                }
            }
        };

        propagate(
            &mut known_edge,
            &mut face_used,
            &mut face_queued,
            &mut deduction_faces,
            &mut f_queue,
        );
        for eid in 0..n_edges {
            if !known_edge[eid] {
                if free_edges.len() == handles {
                    return Err(SimplicialHelicityError::GreedySynthesisExhausted);
                }
                free_edges.push(eid as u32);
                known_edge[eid] = true;
                propagate(
                    &mut known_edge,
                    &mut face_used,
                    &mut face_queued,
                    &mut deduction_faces,
                    &mut f_queue,
                );
            }
        }
        if free_edges.len() != handles {
            return Err(SimplicialHelicityError::Rejected(
                SimplicialReject::InvalidHandleBasis,
            ));
        }
        (free_edges, deduction_faces)
    };

    if handles == 0 {
        return Ok(OwnedHandleWitness {
            roots,
            tree_edges,
            free_edges,
            deduction_faces,
            cohomology_generators: Vec::new(),
            cut_dual_potentials: Vec::new(),
        });
    }

    // 3. Dual-tetrahedron BFS for exact integer cut-duality potentials u_j.
    let mut is_bdry_face = try_vec_filled(n_faces, false)?;
    for tri in boundary {
        is_bdry_face[tri.face as usize] = true;
    }

    // Flat CSR map from each face to its incident (tet_idx, outward_sign) pairs.
    let mut face_deg = try_vec_filled(n_faces + 1, 0_usize)?;
    for tet in mesh.tets {
        for &fid in &tet.faces {
            face_deg[fid as usize + 1] += 1;
        }
    }
    for i in 0..n_faces {
        face_deg[i + 1] += face_deg[i];
    }
    let mut face_cursor = try_vec_with_capacity(n_faces)?;
    face_cursor.extend_from_slice(&face_deg[..n_faces]);
    let mut face_tets_flat = try_vec_filled(face_deg[n_faces], (0_usize, 0_i128))?;
    for (ti, tet) in mesh.tets.iter().enumerate() {
        let s = i128::from(tet.orient);
        let signs = [-s, s, -s, s];
        for (slot, &fid) in tet.faces.iter().enumerate() {
            let fi = fid as usize;
            face_tets_flat[face_cursor[fi]] = (ti, signs[slot]);
            face_cursor[fi] += 1;
        }
    }

    let mut dual_deg = try_vec_filled(n_tets + 1, 0_usize)?;
    for fid in 0..n_faces {
        let inc = &face_tets_flat[face_deg[fid]..face_deg[fid + 1]];
        if is_bdry_face[fid] || inc.len() != 2 {
            continue;
        }
        let (ta, sa) = inc[0];
        let (tb, sb) = inc[1];
        if sa + sb == 0 {
            dual_deg[ta + 1] += 1;
            dual_deg[tb + 1] += 1;
        }
    }
    for i in 0..n_tets {
        dual_deg[i + 1] += dual_deg[i];
    }
    let mut dual_cursor = try_vec_with_capacity(n_tets)?;
    dual_cursor.extend_from_slice(&dual_deg[..n_tets]);
    let mut dual_adj_flat = try_vec_filled(dual_deg[n_tets], (0_usize, 0_usize, 0_i128))?;
    for fid in 0..n_faces {
        let inc = &face_tets_flat[face_deg[fid]..face_deg[fid + 1]];
        if is_bdry_face[fid] || inc.len() != 2 {
            continue;
        }
        let (ta, sa) = inc[0];
        let (tb, sb) = inc[1];
        if sa + sb == 0 {
            dual_adj_flat[dual_cursor[ta]] = (tb, fid, sa);
            dual_cursor[ta] += 1;
            dual_adj_flat[dual_cursor[tb]] = (ta, fid, sb);
            dual_cursor[tb] += 1;
        }
    }

    let mut cut_dual_potentials = try_vec_with_capacity(expected_pot_len)?;
    let mut rhs = try_vec_filled(n_faces, 0_i128)?;
    let mut u = try_vec_filled(n_tets, 0_i128)?;
    let mut seen = try_vec_filled(n_tets, false)?;
    let mut t_queue = try_vec_with_capacity(n_tets)?;

    for j in 0..handles {
        let hj = &cohomology_generators[(j * n_edges)..((j + 1) * n_edges)];
        rhs.fill(0);
        for tet in mesh.tets {
            let s = i128::from(tet.orient);
            let hv = [
                i128::from(hj[tet.edges[0] as usize]),
                i128::from(hj[tet.edges[1] as usize]),
                i128::from(hj[tet.edges[2] as usize]),
                i128::from(hj[tet.edges[3] as usize]),
                i128::from(hj[tet.edges[4] as usize]),
                i128::from(hj[tet.edges[5] as usize]),
            ];
            let deltas = [
                s * (hv[2] + hv[4] + hv[5]),
                s * (-hv[1] - hv[3] + hv[5]),
                s * (hv[0] - hv[3] - hv[4]),
                s * (hv[0] + hv[1] + hv[2]),
            ];
            for (slot, &fid) in tet.faces.iter().enumerate() {
                rhs[fid as usize] = rhs[fid as usize].checked_add(deltas[slot]).ok_or(
                    SimplicialHelicityError::Rejected(SimplicialReject::Overflow),
                )?;
            }
        }
        let c_start = cuts.offsets[j] as usize;
        let c_end = cuts.offsets[j + 1] as usize;
        for term in &cuts.terms[c_start..c_end] {
            rhs[term.index as usize] = rhs[term.index as usize]
                .checked_sub(12 * i128::from(term.coeff))
                .ok_or(SimplicialHelicityError::Rejected(
                    SimplicialReject::Overflow,
                ))?;
        }

        u.fill(0);
        seen.fill(false);
        t_queue.clear();
        let mut t_head = 0_usize;
        for root in 0..n_tets {
            if seen[root] {
                continue;
            }
            seen[root] = true;
            u[root] = 0;
            t_queue.push(root);
            while t_head < t_queue.len() {
                let ta = t_queue[t_head];
                t_head += 1;
                for &(tb, fid, sa) in &dual_adj_flat[dual_deg[ta]..dual_deg[ta + 1]] {
                    if !seen[tb] {
                        seen[tb] = true;
                        u[tb] = u[ta].checked_sub(sa * rhs[fid]).ok_or(
                            SimplicialHelicityError::Rejected(SimplicialReject::Overflow),
                        )?;
                        t_queue.push(tb);
                    }
                }
            }
        }

        // Verify the dual equation D_2^T u_j == 12 Q^T h_j - 12 F_j on EVERY interior face
        // (covering non-tree dual cycles and any non-manifold/unused faces) before returning.
        for (fid, &expected_rhs) in rhs.iter().enumerate() {
            if is_bdry_face[fid] {
                continue;
            }
            let mut du = 0_i128;
            for &(ti, s) in &face_tets_flat[face_deg[fid]..face_deg[fid + 1]] {
                let term = s
                    .checked_mul(u[ti])
                    .ok_or(SimplicialHelicityError::Rejected(
                        SimplicialReject::Overflow,
                    ))?;
                du = du
                    .checked_add(term)
                    .ok_or(SimplicialHelicityError::Rejected(
                        SimplicialReject::Overflow,
                    ))?;
            }
            if du != expected_rhs {
                return Err(SimplicialHelicityError::Rejected(
                    SimplicialReject::CutDualityMismatch,
                ));
            }
        }

        cut_dual_potentials.extend_from_slice(&u);
    }

    let mut owned_gens = try_vec_with_capacity(expected_gen_len)?;
    owned_gens.extend_from_slice(cohomology_generators);

    Ok(OwnedHandleWitness {
        roots,
        tree_edges,
        free_edges,
        deduction_faces,
        cohomology_generators: owned_gens,
        cut_dual_potentials,
    })
}
