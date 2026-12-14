//! Safe Tier-1 boundary API for graph-order preservation, nonlocal
//! conducting-subshock entropy cuts, closed-domain 2T total-entropy replay,
//! and exact 1D positive-mass conducting-wall closures.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed
//! domain errors and sealed receipts borrowing their verified inputs.

use core::fmt;

pub mod kernel;

pub use crate::outward_log::kernel::LogPrecision;
pub use kernel::{
    CUT_PARAM_CAP, CertReject, CurvedWedgeGateParams, CurvedWedgeVerdict, ENTROPY_STATE_CAP,
    EOS_SIGNED_CAP, EntropyStepVerdict, GraphBoundaryMode, GraphOrderSummary, I256, MAX_CUT_EDGES,
    MAX_CUT_NODES, MAX_ENTROPY_CELLS, MAX_ORDER_EDGES, MAX_ORDER_NODES, MAX_WALL_NODES,
    MAX_WEIGHT_CAP, NativeSlabWallAudit, NonlocalCutParams, NonlocalCutSummary, NonlocalCutVerdict,
    OrientedHeatEdge, PairwiseThermalStepParams, SonicObstructionParams, SonicObstructionVerdict,
    TwoTempCellState, TwoTempEntropySummary, WALL_FIELD_CAP, WallWorkSummary, WeightedGraphEdge,
    audit_1d_native_slab_wall_defect, verify_homogeneous_chain_monotone,
    verify_profile_order_from_residual_barrier,
};

/// Typed domain error returned by `graph_wall_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertError {
    /// Input slice length or dimension was invalid, empty, or exceeded a static work cap.
    Shape,
    /// A positivity, nonnegativity, or magnitude precondition failed.
    Domain,
    /// An undirected edge list was unsorted, duplicated, self-looping, or out of bounds.
    BadEdgeOrder,
    /// Graph failed Metzler cumulative-tail order preservation or monotone weight decay.
    OrderViolated,
    /// Residual-barrier gap failed to certify monotone profile order.
    BarrierGapInsufficient,
    /// Closed-domain total mass conservation or cross-multiplied EOS identity failed.
    ConservationFailed,
    /// Conducting-wall boundary, force, magnetic rate, or energy-work identity failed.
    WallIdentityFailed,
    /// Fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<CertReject> for CertError {
    fn from(reason: CertReject) -> Self {
        match reason {
            CertReject::Shape => Self::Shape,
            CertReject::Domain => Self::Domain,
            CertReject::BadEdgeOrder => Self::BadEdgeOrder,
            CertReject::OrderViolated => Self::OrderViolated,
            CertReject::BarrierGapInsufficient => Self::BarrierGapInsufficient,
            CertReject::ConservationFailed => Self::ConservationFailed,
            CertReject::WallIdentityFailed => Self::WallIdentityFailed,
            CertReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for CertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape => f.write_str("invalid input length or exceeded static work cap"),
            Self::Domain => f.write_str("positivity, nonnegativity, or magnitude bound failed"),
            Self::BadEdgeOrder => f.write_str("edge list unsorted, duplicated, or out of range"),
            Self::OrderViolated => f.write_str("graph failed Metzler cumulative-tail order check"),
            Self::BarrierGapInsufficient => {
                f.write_str("profile difference below 2*eps residual-barrier order gap")
            }
            Self::ConservationFailed => {
                f.write_str("closed-domain mass/energy conservation or cross-multiplied EOS failed")
            }
            Self::WallIdentityFailed => {
                f.write_str("1D conducting-wall boundary, force, rate, or work identity failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for CertError {}

/// Sealed receipt certifying that a weighted undirected graph satisfies the Metzler
/// all-step (`forall tau > 0`) 1D order-preservation criterion for the backward-Euler map
/// `(I - tau Q)^{-1}` (and semigroup `exp(tau Q)`), bound to the verified slices.
///
/// Here `Q` is the row-zero-sum generator with off-diagonal entries `Q_{ij} = g_{ij} / C_i`
/// (`i != j`) and `Q_{ii} = -sum_{j != i} Q_{ij}` on evolving nodes, and zero rows at endpoints
/// `0` and `n - 1` under [`GraphBoundaryMode::FixedDirichletEndpoints`]. This receipt does not
/// certify explicit forward Euler `I + tau Q`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraphOrderReceipt<'a> {
    capacities: &'a [u64],
    edges: &'a [WeightedGraphEdge],
    summary: GraphOrderSummary,
}

impl<'a> GraphOrderReceipt<'a> {
    /// Positive nodal capacities bound to this receipt.
    pub const fn capacities(&self) -> &'a [u64] {
        self.capacities
    }

    /// Canonical sorted undirected conductance edges bound to this receipt.
    pub const fn edges(&self) -> &'a [WeightedGraphEdge] {
        self.edges
    }

    /// Verified node, edge, boundary, and tail-inequality counts.
    pub const fn summary(&self) -> GraphOrderSummary {
        self.summary
    }
}

/// Sealed receipt recording an evaluated nonlocal conducting-subshock cut,
/// bound to the verified crossing-edge flux slice.
///
/// Holding this receipt proves domain and canonical edge-order checks passed and binds the exact
/// cut summary. Conditionally on all premises of [`verify_nonlocal_subshock_cut`] (independently
/// establishing `|T_e(i) - T_*| <= eps` for every in-layer endpoint `i in [layer_start, layer_end]`
/// of a nonzero edge leaving or entering the layer, supplying every nonzero edge crossing either
/// cut including layer-bypassing edges, confirming that the advective electron entropy deficit
/// equals `m R_e ln(r_sub)`, and binding `params` to that same physical state),
/// `self.summary().verdict == NonlocalCutVerdict::Certified` establishes the supplied
/// remainder-adjusted entropy cut inequality; callers must check `verdict` before accepting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonlocalCutReceipt<'a> {
    params: NonlocalCutParams,
    edges: &'a [OrientedHeatEdge],
    summary: NonlocalCutSummary,
}

impl<'a> NonlocalCutReceipt<'a> {
    /// Verified cut parameters.
    pub const fn params(&self) -> NonlocalCutParams {
        self.params
    }

    /// Canonical sorted oriented heat-flux edges bound to this receipt.
    pub const fn edges(&self) -> &'a [OrientedHeatEdge] {
        self.edges
    }

    /// Verified verdict, cut fluxes `[q]`, and crossing `|H|` sum.
    pub const fn summary(&self) -> NonlocalCutSummary {
        self.summary
    }
}

/// Sealed receipt recording an evaluated fixed-mesh closed-domain 2T step (pairwise equal cell
/// volumes, positivity, exact mass and total-energy conservation, cross-multiplied EOS/kinetic
/// balance, and outward total-entropy enclosure), bound to both states.
///
/// Holding this receipt proves all fixed-volume, conservation, and EOS preconditions passed, but
/// does not imply entropy non-decrease on its own; callers must inspect
/// `self.summary().verdict == EntropyStepVerdict::Certified` before accepting the step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoTempEntropyReceipt<'a> {
    old_cells: &'a [TwoTempCellState],
    new_cells: &'a [TwoTempCellState],
    precision: LogPrecision,
    summary: TwoTempEntropySummary,
}

impl<'a> TwoTempEntropyReceipt<'a> {
    /// Verified pre-step cell states.
    pub const fn old_cells(&self) -> &'a [TwoTempCellState] {
        self.old_cells
    }

    /// Verified post-step cell states.
    pub const fn new_cells(&self) -> &'a [TwoTempCellState] {
        self.new_cells
    }

    /// Outward log precision used for the total-entropy enclosure.
    pub const fn precision(&self) -> LogPrecision {
        self.precision
    }

    /// Verified verdict, conserved mass, and outward `2 * Delta S_tot * 2^p` enclosure.
    pub const fn summary(&self) -> TwoTempEntropySummary {
        self.summary
    }
}

/// Sealed receipt certifying exact 1D positive-mass conducting-wall pressure and zero net
/// kinetic+magnetic work, bound to all four verified profile slices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WallWorkReceipt<'a> {
    b: &'a [i64],
    u: &'a [i64],
    force: &'a [i128],
    b_dot: &'a [i128],
    summary: WallWorkSummary,
}

impl<'a> WallWorkReceipt<'a> {
    /// Tangential magnetic field profile bound to this receipt.
    pub const fn magnetic_field(&self) -> &'a [i64] {
        self.b
    }

    /// Velocity profile bound to this receipt.
    pub const fn velocity(&self) -> &'a [i64] {
        self.u
    }

    /// Scaled Lorentz force slice bound to this receipt.
    pub const fn force(&self) -> &'a [i128] {
        self.force
    }

    /// Scaled magnetic time-derivative slice bound to this receipt.
    pub const fn b_dot(&self) -> &'a [i128] {
        self.b_dot
    }

    /// Verified wall-pressure difference and opposing kinetic/magnetic powers.
    pub const fn summary(&self) -> WallWorkSummary {
        self.summary
    }
}

/// Certify all-step (`forall tau > 0`) 1D order preservation of the backward-Euler map
/// `(I - tau Q)^{-1}` (and semigroup `exp(tau Q)`) via the Metzler
/// cumulative-tail criterion.
///
/// Here `Q` is defined by `Q_{ij} = g_{ij} / C_i` (`i != j`), `Q_{ii} = -sum_{j != i} Q_{ij}` on
/// evolving nodes, and zero endpoint rows (`Q_{0,*} = 0`, `Q_{n-1,*} = 0`) under
/// [`GraphBoundaryMode::FixedDirichletEndpoints`]. Does not apply to explicit forward Euler
/// `I + tau Q`. Callers must supply the complete canonical sorted nonzero undirected edge set for
/// the graph with nodal `capacities`.
pub fn verify_graph_all_step_monotone<'a>(
    capacities: &'a [u64],
    edges: &'a [WeightedGraphEdge],
    boundary: GraphBoundaryMode,
) -> Result<GraphOrderReceipt<'a>, CertError> {
    let summary = kernel::verify_graph_all_step_monotone(capacities, edges, boundary)?;
    Ok(GraphOrderReceipt {
        capacities,
        edges,
        summary,
    })
}

/// Evaluate a strictly compressive (`r_sub_num > r_sub_den`) nonlocal conducting-subshock
/// entropy cut with approximate-trace remainder
/// `|R_I| <= [eps / (T_* (T_* - eps))] * sum_{cross} |H_{uv}|`.
///
/// Callers must independently establish `|T_e(i) - T_*| <= eps` for **every** in-layer endpoint
/// `i in [layer_start, layer_end]` of a nonzero edge leaving or entering the layer, supply every
/// nonzero oriented heat-flux edge crossing either cut boundary (`u < layer_start <= v` or
/// `u <= layer_end < v`, including layer-bypassing edges with `u < layer_start` and
/// `v > layer_end`), verify the advective jump form `m R_e ln(r_sub)` (e.g., equal electron
/// temperatures across the subshock in the monatomic model), and bind `params` to that same
/// physical state. Under those premises,
/// `NonlocalCutVerdict::Certified` establishes the supplied remainder-adjusted entropy inequality.
/// Returns `Ok(receipt)` for all three verdicts (`Certified`, `Refuted`, `Inconclusive`); callers
/// must check `receipt.summary().verdict == NonlocalCutVerdict::Certified` before accepting.
pub fn verify_nonlocal_subshock_cut<'a>(
    params: NonlocalCutParams,
    edges: &'a [OrientedHeatEdge],
) -> Result<NonlocalCutReceipt<'a>, CertError> {
    let summary = kernel::verify_nonlocal_subshock_cut(params, edges)?;
    Ok(NonlocalCutReceipt {
        params,
        edges,
        summary,
    })
}

/// Evaluate closed-domain 2T monatomic endpoint positivity, fixed-mesh pairwise volume equality,
/// exact mass and total-energy conservation, cross-multiplied EOS/kinetic balance, and outward
/// total-entropy enclosure.
///
/// Requires `old_cells[i].volume == new_cells[i].volume` for every cell `i`; mismatched volumes
/// return `Err(CertError::Shape)`. Returns `Ok(receipt)` for all three verdicts (`Certified`,
/// `Refuted`, `Inconclusive`) once shape, domain, conservation, and EOS checks pass; callers must
/// inspect `receipt.summary().verdict == EntropyStepVerdict::Certified` before accepting entropy
/// non-decrease.
pub fn verify_2t_closed_entropy_step<'a>(
    old_cells: &'a [TwoTempCellState],
    new_cells: &'a [TwoTempCellState],
    precision: LogPrecision,
) -> Result<TwoTempEntropyReceipt<'a>, CertError> {
    let summary = kernel::verify_2t_closed_entropy_step(old_cells, new_cells, precision)?;
    Ok(TwoTempEntropyReceipt {
        old_cells,
        new_cells,
        precision,
        summary,
    })
}

/// Certify exact 1D staggered dual-velocity conducting-wall pressure and zero kinetic+magnetic work.
pub fn verify_1d_wall_staggered_work<'a>(
    b: &'a [i64],
    u: &'a [i64],
    force_scaled2: &'a [i128],
    b_dot_scaled2: &'a [i128],
) -> Result<WallWorkReceipt<'a>, CertError> {
    let summary = kernel::verify_1d_wall_staggered_work(b, u, force_scaled2, b_dot_scaled2)?;
    Ok(WallWorkReceipt {
        b,
        u,
        force: force_scaled2,
        b_dot: b_dot_scaled2,
        summary,
    })
}

/// Certify exact 1D positive-mass diagonal-SBP split-form conducting-wall pressure and zero work.
pub fn verify_1d_wall_sbp_work<'a>(
    b: &'a [i64],
    u: &'a [i64],
    force_scaled4: &'a [i128],
    b_dot_scaled4: &'a [i128],
) -> Result<WallWorkReceipt<'a>, CertError> {
    let summary = kernel::verify_1d_wall_sbp_work(b, u, force_scaled4, b_dot_scaled4)?;
    Ok(WallWorkReceipt {
        b,
        u,
        force: force_scaled4,
        b_dot: b_dot_scaled4,
        summary,
    })
}

/// Classify a rational 2T shock parameter tuple `(a, alpha, J, d)` under the all-`lambda`
/// exact three-regime all-`lambda` sonic-obstruction trichotomy in division-free `U512`.
///
/// **Caller premises**: Certifies the algebraic quadratic sign condition for
/// `C_{a,alpha}(u) > (1 - a) d^2 / 2` across `u in [J/2, 5J/8]` (or its small-`a` collapse for
/// every physical shock `d < 3J/4`). Concluding nonexistence of smooth 2T profiles for all
/// `lambda > 0` requires the nonlocal-2T shock normalization.
pub fn verify_2t_sonic_obstruction_all_lambda(
    params: SonicObstructionParams,
) -> Result<SonicObstructionVerdict, CertError> {
    Ok(kernel::verify_2t_sonic_obstruction_all_lambda(params)?)
}

/// Evaluate the exact real-root discriminant gate (`5 a theta^2 >= 6 p u^2`) for the curved-wedge
/// curved-wedge lower boundary `G(u, z) = u^2 + (10/3) a T z = 0` (`T = theta + p z`).
pub fn verify_curved_wedge_real_root_gate(
    params: CurvedWedgeGateParams,
) -> Result<CurvedWedgeVerdict, CertError> {
    Ok(kernel::verify_curved_wedge_real_root_gate(params)?)
}

/// Verify the two-cell positive thermal/exchange split step conservation, exact monatomic
/// 2T EOS consistency (`2 * e_new == 3 * rho * T_new`), and overflow-free pairwise conductive +
/// relaxation entropy dissipation signs.
///
/// **Caller premises**: Certifies exact energy conservation across the pair, strict positivity,
/// exact fixed-density monatomic 2T EOS consistency on post-step temperatures, and overflow-free
/// sign compatibility of the conductive flux and implicit-Euler ion-electron relaxation.
pub fn verify_2t_pairwise_thermal_entropy_step(
    params: PairwiseThermalStepParams,
) -> Result<(), CertError> {
    Ok(kernel::verify_2t_pairwise_thermal_entropy_step(params)?)
}

#[cfg(test)]
mod tests;
