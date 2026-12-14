//! Pure safe Charon/Aeneas-compatible Tier-1 kernels for streaming cubical-to-Kuhn
//! Whitney helicity auditing and unstructured/bounded simplicial `i128` helicity replay.
//!
//! All loops are explicit `while` loops, all error propagation expands to explicit `match`
//! without closures or `Try`/`?` trait desugaring, and no integer division or panicking
//! arithmetic appears anywhere in this module.

// Keep Option/Result control flow and integer abs_diff explicit for Charon/Aeneas extraction.
#![allow(clippy::question_mark, clippy::manual_abs_diff)]

/// Maximum per-axis extent for periodic x-fastest cubical-to-Kuhn grids (`2^10`).
pub const MAX_GRID_EXTENT: usize = 1 << 10;
/// Maximum total site count for periodic x-fastest cubical-to-Kuhn grids (`2^20`).
pub const MAX_GRID_SITES: usize = 1 << 20;
/// Strict amplitude cap on periodic cubical cochain entries (`2^42`).
pub const GRID_COCHAIN_LIMIT: i64 = 1_i64 << 42;

/// Maximum vertex count in an unstructured simplicial mesh (`2^21`).
pub const MAX_VERTICES: usize = 1 << 21;
/// Maximum tetrahedron count in an unstructured simplicial mesh (`2^20`).
pub const MAX_TETS: usize = 1 << 20;
/// Maximum edge count in an unstructured simplicial mesh (`2^22`).
pub const MAX_EDGES: usize = 1 << 22;
/// Maximum face count in an unstructured simplicial mesh (`2^22`).
pub const MAX_FACES: usize = 1 << 22;
/// Maximum boundary triangle count in a bounded simplicial mesh (`2^20`).
pub const MAX_BOUNDARY_FACES: usize = 1 << 20;
/// Maximum cohomology handle count (`2^12`).
pub const MAX_HANDLES: usize = 1 << 12;
/// Maximum CSR chain terms per table (applied separately to longitudes, cuts, and rims) (`2^20`).
pub const MAX_CHAIN_TERMS: usize = 1 << 20;
/// Maximum aggregate per-handle verification work (`handles * (longitudes_terms + edges + faces + tets)`, `2^24`).
pub const MAX_HANDLE_WORK: usize = 1 << 24;
/// Strict amplitude cap on unstructured simplicial cochain entries (`2^45`).
pub const COCHAIN_LIMIT: i64 = 1_i64 << 45;
/// Strict amplitude cap on integer homology/cut chain coefficients (`2^20`).
pub const CHAIN_COEFF_LIMIT: i32 = 1_i32 << 20;

/// Explicit `match`-based error propagation avoiding `core::ops::Try` / `FromResidual`
/// trait desugaring for Charon/Aeneas extraction.
macro_rules! tri {
    ($expr:expr) => {
        match $expr {
            Ok(val) => val,
            Err(err) => return Err(err),
        }
    };
}

mod kuhn;
mod ledger;
mod mesh_validation;

pub use kuhn::{accumulate_kuhn_pairing_72, audit_kuhn_bridge};
pub use ledger::{
    eval_boundary_skew6, eval_helicities, eval_pairing12, verify_bounded_step, verify_closed_step,
    verify_cup_step, verify_curl, verify_divergence_free, verify_relative_snapshot,
    verify_relative_step,
};
pub use mesh_validation::validate_mesh;
pub(crate) use mesh_validation::{validate_exact_boundary, verify_handle_basis_duality};

/// Total rejection code returned by simplicial and Kuhn-bridge Tier-1 kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimplicialReject {
    /// Grid extent was zero or exceeded [`MAX_GRID_EXTENT`], or total sites exceeded [`MAX_GRID_SITES`].
    InvalidGridExtents,
    /// Mesh or handle size exceeded its static Tier-1 cap.
    CapacityExceeded,
    /// Input slice length did not match expected grid, mesh, witness, or CSR dimensions.
    DimensionMismatch,
    /// Caller-supplied scratch slice was smaller than required by the mesh.
    ScratchTooSmall,
    /// CSR offset array was malformed (non-zero start, non-monotone, or end mismatch).
    InvalidCsr,
    /// Element index referenced an out-of-range vertex, edge, face, or site.
    IndexOutOfRange,
    /// Edges, faces, or tetrahedra were duplicated or not strictly sorted by canonical vertex tuple.
    UnsortedOrDuplicateSimplex,
    /// Edge endpoints did not satisfy `u < v` or face edges did not form an ascending triangle.
    FaceIncidenceMismatch,
    /// Tetrahedron local face edge tuples disagreed with its referenced global faces.
    TetIncidenceMismatch,
    /// Closed-manifold verification received a mesh with nonempty induced boundary.
    MeshNotClosed,
    /// A face had more than one incident tetrahedron of the same outward sign (non-manifold).
    NonManifoldFace,
    /// Supplied boundary triangles were unsorted, duplicated, omitted, extra, or misoriented.
    BoundaryIncidenceMismatch,
    /// Simplex or boundary triangle orientation was not in `{-1, +1}`.
    InvalidOrientation,
    /// Spanning forest and triangle-deduction witness failed to cover all edges (`b_1 <= k`).
    IncompleteHandleBasis,
    /// Longitude 1-cycles or cohomology generators failed `d_1 G = 0`, `D h = 0`, or `G_i(h_j) = delta_ij`.
    InvalidHandleBasis,
    /// Cut boundary `partial F_i` disagreed with rim `L_i` or used a non-boundary edge.
    RimIncidenceMismatch,
    /// Cut duality witness `12 Q^T h_j - 12 F_j = D_2^T u_j` failed on an interior face.
    CutDualityMismatch,
    /// Cochain entry or chain coefficient exceeded its static amplitude cap.
    MagnitudeExceeded,
    /// Checked `i128` arithmetic overflowed.
    Overflow,
    /// Discrete curl relation `b = D a` (or `b - guide = D alpha`) failed.
    CurlMismatch,
    /// Discrete divergence-free constraint `D2 b = 0` failed.
    DivergenceMismatch,
    /// Boundary normal trace agreement `b|_bdry = b_ref|_bdry` failed.
    BoundaryTraceMismatch,
    /// Discrete Faraday or potential update relation failed.
    UpdateMismatch,
    /// Exact integer helicity step ledger or neutrality condition failed.
    LedgerMismatch,
}

/// Verification gate applied by [`audit_kuhn_bridge`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KuhnAuditMode {
    /// Require `flux - guide == D_cube alpha` on every cell (implying `div(flux) == 0`)
    /// and cross-check `kuhn_pairing_432 == 4 * kuhn_whitney_108`.
    ExactPotential,
    /// Require `div(flux) == 0` on every cell without tying `flux` to `D_cube alpha`.
    DivergenceFreePairing,
    /// Evaluate native and prolonged Kuhn pairings with no curl or divergence gate.
    UnconstrainedPairing,
}

/// Exact integer summary produced by streaming cubical-to-Kuhn prolongation over a
/// periodic x-fastest grid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KuhnBridgeSummary {
    /// Exact native cubical tensor helicity numerator `8 * H_{c,tensor}(alpha, flux - guide)`.
    pub native_eighths: i128,
    /// Exact prolonged Kuhn Whitney self-helicity numerator `108 * H_{w,tet}(P_1 alpha)`.
    pub kuhn_whitney_108: i128,
    /// Exact prolonged Kuhn mixed Whitney pairing numerator `432 * P_{tet}(P_1 alpha, P_2 (flux - guide))`.
    pub kuhn_pairing_432: i128,
    /// Maximum cell magnitude of the interior body-diagonal pairing `|72 * (Q_tet P_2 (flux - guide))_{body}|`.
    pub body_diag_linf_72: i128,
    /// Sum of cell magnitudes of the interior body-diagonal pairing `|72 * (Q_tet P_2 (flux - guide))_{body}|`.
    pub body_diag_l1_72: i128,
    /// Number of cells with nonzero interior body-diagonal Whitney load.
    pub body_diag_nonzero_cells: usize,
}

/// Oriented triangle in an unstructured simplicial mesh with ascending edge indices `(01, 02, 12)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimplicialFace {
    /// Global indices of the three ascending edges `(01, 02, 12)`.
    pub edges: [u32; 3],
}

/// Oriented tetrahedron `[v0, v1, v2, v3]` (`v0 < v1 < v2 < v3`) in an unstructured mesh.
///
/// Local edge slots are ordered `(01, 02, 03, 12, 13, 23)` and local face slots are
/// ordered `(012, 013, 023, 123)`. `orient` must be `+1` or `-1` in the fundamental 3-chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimplicialTet {
    /// Global indices of the six ascending edges `(01, 02, 03, 12, 13, 23)`.
    pub edges: [u32; 6],
    /// Global indices of the four ascending faces `(012, 013, 023, 123)`.
    pub faces: [u32; 4],
    /// Orientation sign (`+1` or `-1`) in the fundamental 3-chain.
    pub orient: i8,
}

/// Oriented outer boundary triangle of a bounded simplicial 3-complex.
///
/// `edges` lists the three ascending edges `(01, 02, 12)` of `face`, and `orient` is
/// the outward boundary sign (`+1` or `-1`; on a positively oriented `[0,1,2,3]`,
/// faces `(012, 013, 023, 123)` have outward signs `(-1, +1, -1, +1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryTriangle {
    /// Global face index on the boundary.
    pub face: u32,
    /// Global indices of the three ascending edges `(01, 02, 12)`.
    pub edges: [u32; 3],
    /// Outward boundary orientation sign (`+1` or `-1`).
    pub orient: i8,
}

/// Single `(index, coeff)` term in a flat CSR integer 1-chain or 2-chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainTerm {
    /// Global edge or face index.
    pub index: u32,
    /// Integer multiplicity of the simplex in the chain.
    pub coeff: i32,
}

/// Flat CSR storage for a sequence of integer homology/cut chains (zero nested slices).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainCsr<'a> {
    /// Row offsets of length `count + 1`, with `offsets[0] == 0` and `offsets[count] == terms.len()`.
    pub offsets: &'a [u32],
    /// Flattened `(index, coeff)` terms.
    pub terms: &'a [ChainTerm],
}

/// Borrowed descriptor of an unstructured oriented simplicial 3-complex.
///
/// Edge, face, and tetrahedron tables must be strictly sorted in lexicographic order of
/// their ascending canonical vertex tuples (forbidding duplicate simplices).
/// - All unstructured entry points run [`validate_mesh`] (canonical uniqueness and full
///   edge/face/tetrahedron incidence).
/// - The scratch-backed replay APIs ([`verify_closed_step`], [`verify_bounded_step`],
///   [`verify_relative_snapshot`], [`verify_relative_step`]) additionally verify oriented
///   3-pseudomanifold face degrees (at most one `+1` and one `-1` incident tetrahedron per
///   face) and exact empty or matched induced boundary; vertex/edge-link manifoldness is an
///   explicit caller precondition.
/// - Cell-local evaluators ([`verify_curl`], [`verify_divergence_free`], [`eval_helicities`],
///   [`eval_pairing12`], [`verify_cup_step`]) operate on arbitrary canonical oriented
///   tetrahedron chains without enforcing face-degree limits.
#[derive(Clone, Copy, Debug)]
pub struct SimplicialMesh<'a> {
    /// Number of global vertices.
    pub n_vertices: usize,
    /// Global edge table in ascending vertex order `[u, v]` (`u < v < n_vertices`).
    pub edges: &'a [[u32; 2]],
    /// Global face table in ascending vertex order.
    pub faces: &'a [SimplicialFace],
    /// Global tetrahedron table.
    pub tets: &'a [SimplicialTet],
}

/// Pure integer algebraic-topology witness certifying completeness (`b_1 == k`),
/// longitude/cohomology duality (`G_i(h_j) = delta_{ij}`), and interior cut duality
/// (`12 Q^T h_j - 12 F_j = D_2^T u_j`) for a `k`-handle bounded simplicial domain.
///
/// The `b_1 <= k` completeness check uses `+-1` spanning-forest and triangle-by-triangle
/// edge deductions. Domains must admit such a deduction order from `k` free edges (covering
/// standard torsion-free bounded 3-domains such as balls, solid tori, and handlebodies);
/// meshes with torsion in `H_1(M; Z)` (for example a punctured `RP^3`) or triangulations
/// lacking a `+-1` triangle-deduction order are outside this witness format.
#[derive(Clone, Copy, Debug)]
pub struct HandleBasisWitness<'a> {
    /// Component root vertices starting the spanning forest.
    pub roots: &'a [u32],
    /// Spanning forest edges in rooted expansion order (each connecting one visited vertex to one unvisited vertex).
    pub tree_edges: &'a [u32],
    /// Exactly `k` free non-tree edges generating the quotient `ker(D_1) / im(D_0)`.
    pub free_edges: &'a [u32],
    /// Sequence of face indices deducing all remaining edges from `tree_edges` and `free_edges` (`b_1 <= k`).
    pub deduction_faces: &'a [u32],
    /// Flattened `k * n_edges` closed integer 1-cochains `h_0..h_{k-1}` satisfying `D_1 h_j = 0` and `G_i(h_j) = delta_{ij}`.
    pub cohomology_generators: &'a [i64],
    /// Flattened `k * n_tets` integer dual 3-cochain potentials `u_0..u_{k-1}` certifying `12 Q^T h_j - 12 F_j = D_2^T u_j` on interior faces.
    pub cut_dual_potentials: &'a [i128],
}

/// Borrowed bounded-domain wall, cohomology-handle CSR chains, and basis-completeness witness.
#[derive(Clone, Copy, Debug)]
pub struct BoundedWall<'a> {
    /// Outwardly oriented boundary triangles, strictly sorted by `face`.
    pub boundary: &'a [BoundaryTriangle],
    /// Cohomology longitude 1-cycles `G_i` (edge-indexed, `k` chains).
    pub longitudes: ChainCsr<'a>,
    /// Cohomology cut-surface 2-chains `F_i` (face-indexed, `k` chains).
    pub cuts: ChainCsr<'a>,
    /// Boundary rim 1-chains `L_i = partial F_i` (edge-indexed, `k` chains).
    pub rims: ChainCsr<'a>,
    /// Exact integer witness certifying `b_1 == k`, longitude/generator duality, and cut duality.
    pub witness: HandleBasisWitness<'a>,
}

/// Reusable caller-supplied `i128` scratch buffers for zero-allocation simplicial verification.
#[derive(Debug)]
pub struct SimplicialScratch<'a> {
    /// Vertex scratch of length at least `mesh.n_vertices`.
    pub vertices: &'a mut [i128],
    /// Edge scratch of length at least `mesh.edges.len()`.
    pub edges: &'a mut [i128],
    /// Face scratch of length at least `mesh.faces.len()`.
    pub faces: &'a mut [i128],
}

/// Borrowed `(potential, flux)` simplicial cochain state.
#[derive(Clone, Copy, Debug)]
pub struct SimplicialState<'a> {
    /// Edge 1-cochain `a`.
    pub a: &'a [i64],
    /// Face 2-cochain `b`.
    pub b: &'a [i64],
}

/// Snapshot self-helicities returned by [`eval_helicities`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimplicialHelicities {
    /// Exact Whitney self-helicity numerator `3 * H_w(a)`.
    pub whitney3: i128,
    /// Exact Alexander-Whitney cup self-helicity `H_c(a, b)`.
    pub cup: i128,
}

/// Neutrality requirement for closed-manifold midpoint step verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosedStepPolicy {
    /// Require the exact balance `4 * (3 H_w(a1) - 3 H_w(a0)) + 12 P(emf, b0 + b1) == 0`.
    BalanceOnly,
    /// Require both exact balance and exact helicity neutrality `12 P(emf, b0 + b1) == 0`.
    RequireNeutral,
}

/// Exact integer ledger returned by [`verify_closed_step`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosedStepLedger {
    /// Initial Whitney self-helicity numerator `3 * H_w(a0)`.
    pub whitney3_before: i128,
    /// Final Whitney self-helicity numerator `3 * H_w(a1)`.
    pub whitney3_after: i128,
    /// Integrated midpoint work numerator `12 * P(emf, b0 + b1)`.
    pub work12: i128,
}

/// Exact integer ledger returned by [`verify_bounded_step`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundedStepLedger {
    /// Initial Whitney self-helicity numerator `3 * H_w(a0)`.
    pub whitney3_before: i128,
    /// Final Whitney self-helicity numerator `3 * H_w(a1)`.
    pub whitney3_after: i128,
    /// Interior pairing numerator `12 * P(a1 - a0, b0 + b1)`.
    pub interior12: i128,
    /// Boundary skew numerator `6 * U_bdry(a0 + a1, a1 - a0)`.
    pub boundary6: i128,
}

/// Exact 5-term cut-corrected relative midpoint ledger returned by [`verify_relative_step`].
///
/// All five `terms24` are scaled by `24`, satisfying `sum(terms24) == 2 * (relative12_after - relative12_before)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelativeStepLedger {
    /// Initial cut-corrected relative helicity numerator `12 * H_R^#(old)`.
    pub relative12_before: i128,
    /// Final cut-corrected relative helicity numerator `12 * H_R^#(new)`.
    pub relative12_after: i128,
    /// Five exact ledger terms in `1/24` units:
    /// `[target_volume, ref_volume, boundary_skew, handle_voltage_flux, handle_period_rim]`.
    pub terms24: [i128; 5],
}

/// Exact polarized Alexander-Whitney cup midpoint ledger returned by [`verify_cup_step`].
///
/// Satisfies `2 * (cup_after - cup_before) == left_term2 + right_term2`, where
/// `left_term2 = C(a1 - a0, b0 + b1)` and `right_term2 = C(a0 + a1, b1 - b0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CupStepLedger {
    /// Initial cup helicity `H_c(a0, b0)`.
    pub cup_before: i128,
    /// Final cup helicity `H_c(a1, b1)`.
    pub cup_after: i128,
    /// Left polarized term `C(a1 - a0, b0 + b1)`.
    pub left_term2: i128,
    /// Right polarized term `C(a0 + a1, b1 - b0)`.
    pub right_term2: i128,
}

#[inline]
fn add(a: i128, b: i128) -> Result<i128, SimplicialReject> {
    let Some(v) = a.checked_add(b) else {
        return Err(SimplicialReject::Overflow);
    };
    Ok(v)
}

#[inline]
fn sub(a: i128, b: i128) -> Result<i128, SimplicialReject> {
    let Some(v) = a.checked_sub(b) else {
        return Err(SimplicialReject::Overflow);
    };
    Ok(v)
}

#[inline]
fn mul(a: i128, b: i128) -> Result<i128, SimplicialReject> {
    let Some(v) = a.checked_mul(b) else {
        return Err(SimplicialReject::Overflow);
    };
    Ok(v)
}

#[inline]
fn abs_i128(x: i128) -> Result<i128, SimplicialReject> {
    if x >= 0 {
        Ok(x)
    } else {
        let Some(v) = x.checked_neg() else {
            return Err(SimplicialReject::Overflow);
        };
        Ok(v)
    }
}

#[inline]
fn apply_orient(val: i128, orient: i8) -> Result<i128, SimplicialReject> {
    if orient == 1 {
        Ok(val)
    } else if orient == -1 {
        let Some(v) = val.checked_neg() else {
            return Err(SimplicialReject::Overflow);
        };
        Ok(v)
    } else {
        Err(SimplicialReject::InvalidOrientation)
    }
}

#[inline]
fn check_i64_cap(val: i64, limit: i64) -> Result<i128, SimplicialReject> {
    if val < -limit || val > limit {
        return Err(SimplicialReject::MagnitudeExceeded);
    }
    Ok(val as i128)
}

#[inline]
fn load_i64_capped(slice: &[i64], index: u32, limit: i64) -> Result<i128, SimplicialReject> {
    let idx = index as usize;
    if idx >= slice.len() {
        return Err(SimplicialReject::IndexOutOfRange);
    }
    check_i64_cap(slice[idx], limit)
}

fn validate_cochain_slice(
    slice: &[i64],
    expected_len: usize,
    limit: i64,
) -> Result<(), SimplicialReject> {
    if slice.len() != expected_len {
        return Err(SimplicialReject::DimensionMismatch);
    }
    let mut i = 0;
    while i < expected_len {
        let _ = tri!(check_i64_cap(slice[i], limit));
        i += 1;
    }
    Ok(())
}

#[inline]
fn gather_tet_edges(tet: &SimplicialTet, a: &[i64]) -> Result<[i128; 6], SimplicialReject> {
    Ok([
        tri!(load_i64_capped(a, tet.edges[0], COCHAIN_LIMIT)),
        tri!(load_i64_capped(a, tet.edges[1], COCHAIN_LIMIT)),
        tri!(load_i64_capped(a, tet.edges[2], COCHAIN_LIMIT)),
        tri!(load_i64_capped(a, tet.edges[3], COCHAIN_LIMIT)),
        tri!(load_i64_capped(a, tet.edges[4], COCHAIN_LIMIT)),
        tri!(load_i64_capped(a, tet.edges[5], COCHAIN_LIMIT)),
    ])
}
