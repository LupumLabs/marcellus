//! Antisymmetric downhill flux-form thermal backward-Euler replay, M-matrix residual
//! barriers, and logarithm-free `U256` discrete Boltzmann entropy margin verification.

use super::{
    COEFF_LIMIT, HEAT_LIMIT, MAX_EDGES, MAX_ENTROPY_FRAC_BITS, MAX_NODES, STATE_LIMIT,
    ThermalReject, U256, abs_i128_u128,
};

/// One canonical undirected simple edge for antisymmetric flux-form thermal BE replay.
///
/// Edges must be supplied in strictly increasing lexicographic order `(i, j)` with `i < j`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThermalFluxEdge {
    /// Lower endpoint index (`i < j`).
    pub i: usize,
    /// Upper endpoint index (`j < n`).
    pub j: usize,
    /// Nonnegative symmetric edge conductance `g_{ij} < 2^32`.
    pub conductance: u64,
    /// Witnessed signed integer heat transfer `H_{ij}` from `i` to `j` (`|H_{ij}| < 2^76`).
    pub heat: i128,
    /// Nonnegative constitutive fidelity tolerance `tol_{ij} < 2^76`.
    pub tol: u128,
}

/// One canonical undirected simple edge for M-matrix residual barrier and entropy replay.
///
/// Edges must be supplied in strictly increasing lexicographic order `(i, j)` with `i < j`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThermalGraphEdge {
    /// Lower endpoint index (`i < j`).
    pub i: usize,
    /// Upper endpoint index (`j < n`).
    pub j: usize,
    /// Nonnegative symmetric edge conductance `g_{ij} < 2^32`.
    pub conductance: u64,
}

fn validate_nodal_state(
    capacities: &[u64],
    input: &[u64],
    output: &[u64],
    balance: &mut [i128],
) -> Result<(), ThermalReject> {
    let n = capacities.len();
    if n == 0 {
        return Err(ThermalReject::EmptyProblem);
    }
    if n > MAX_NODES {
        return Err(ThermalReject::NodeCapExceeded);
    }
    if input.len() != n || output.len() != n {
        return Err(ThermalReject::SliceLengthMismatch);
    }
    if balance.len() < n {
        return Err(ThermalReject::ScratchTooSmall);
    }
    let mut i = 0;
    while i < n {
        let c = capacities[i];
        let y = input[i];
        let x = output[i];
        if c == 0 {
            return Err(ThermalReject::NonPositiveCapacity(i));
        }
        if c >= COEFF_LIMIT {
            return Err(ThermalReject::CapacityCapExceeded(i));
        }
        if y == 0 {
            return Err(ThermalReject::NonPositiveInput(i));
        }
        if y >= STATE_LIMIT {
            return Err(ThermalReject::StateCapExceeded(i));
        }
        if x == 0 {
            return Err(ThermalReject::NonPositiveOutput(i));
        }
        if x >= STATE_LIMIT {
            return Err(ThermalReject::StateCapExceeded(i));
        }
        let diff = (x as i128) - (y as i128);
        let Some(term) = (c as i128).checked_mul(diff) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        balance[i] = term;
        i += 1;
    }
    Ok(())
}

/// Verify an antisymmetric downhill flux-form thermal BE witness in `O(V + E)` integer
/// operations with zero divisions, zero heap allocations, and canonical simple-edge checks.
///
/// Acceptance checks exact nodal balance `c_i (x_i - y_i) + sum_j H_{ij} = 0`, downhill
/// flow `(x_i - x_j) H_{ij} >= 0`, `g_{ij} = 0 => H_{ij} = 0`, and constitutive fidelity
/// `|H_{ij} - g_{ij}(x_i - x_j)| <= tol_{ij}` over strictly sorted simple edges. Together
/// these mathematical conditions imply exact discrete minimum/maximum principles, strict
/// positivity, exact energy conservation, and exact discrete Boltzmann entropy non-decrease
/// `Delta S >= 0`. Formal Charon/Aeneas extraction of this Rust kernel is tracked separately.
pub fn verify_thermal_flux(
    capacities: &[u64],
    input: &[u64],
    output: &[u64],
    edges: &[ThermalFluxEdge],
    balance: &mut [i128],
) -> Result<(), ThermalReject> {
    if edges.len() > MAX_EDGES {
        return Err(ThermalReject::EdgeCapExceeded);
    }
    if let Err(err) = validate_nodal_state(capacities, input, output, balance) {
        return Err(err);
    }
    let n = capacities.len();
    let mut prev_i = 0_usize;
    let mut prev_j = 0_usize;
    let mut has_prev = false;
    let mut idx = 0;
    while idx < edges.len() {
        let edge = edges[idx];
        if edge.i >= edge.j {
            return Err(ThermalReject::InvalidEdgeOrder(idx));
        }
        if edge.j >= n {
            return Err(ThermalReject::InvalidNodeIndex(idx));
        }
        if has_prev && (edge.i < prev_i || (edge.i == prev_i && edge.j <= prev_j)) {
            return Err(ThermalReject::DuplicateOrUnsortedEdge(idx));
        }
        prev_i = edge.i;
        prev_j = edge.j;
        has_prev = true;

        if edge.conductance >= COEFF_LIMIT {
            return Err(ThermalReject::ConductanceCapExceeded(idx));
        }
        let Some(heat_abs) = abs_i128_u128(edge.heat) else {
            return Err(ThermalReject::HeatCapExceeded(idx));
        };
        if heat_abs >= (HEAT_LIMIT as u128) {
            return Err(ThermalReject::HeatCapExceeded(idx));
        }
        if edge.tol >= (HEAT_LIMIT as u128) {
            return Err(ThermalReject::ToleranceCapExceeded(idx));
        }
        if edge.conductance == 0 && edge.heat != 0 {
            return Err(ThermalReject::ZeroConductanceNonzeroHeat(idx));
        }
        let dx = (output[edge.i] as i128) - (output[edge.j] as i128);
        let Some(downhill) = dx.checked_mul(edge.heat) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        if downhill < 0 {
            return Err(ThermalReject::UphillHeatFlow(idx));
        }
        let Some(ideal_heat) = (edge.conductance as i128).checked_mul(dx) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(constitutive_err) = edge.heat.checked_sub(ideal_heat) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(constitutive_abs) = abs_i128_u128(constitutive_err) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        if constitutive_abs > edge.tol {
            return Err(ThermalReject::ConstitutiveToleranceExceeded(idx));
        }
        let Some(bi) = balance[edge.i].checked_add(edge.heat) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(bj) = balance[edge.j].checked_sub(edge.heat) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        balance[edge.i] = bi;
        balance[edge.j] = bj;
        idx += 1;
    }
    let mut i = 0;
    while i < n {
        if balance[i] != 0 {
            return Err(ThermalReject::BalanceViolation(i));
        }
        i += 1;
    }
    Ok(())
}

fn accumulate_graph_residuals(
    capacities: &[u64],
    input: &[u64],
    candidate: &[u64],
    edges: &[ThermalGraphEdge],
    balance: &mut [i128],
) -> Result<(), ThermalReject> {
    if edges.len() > MAX_EDGES {
        return Err(ThermalReject::EdgeCapExceeded);
    }
    if let Err(err) = validate_nodal_state(capacities, input, candidate, balance) {
        return Err(err);
    }
    let n = capacities.len();
    let mut prev_i = 0_usize;
    let mut prev_j = 0_usize;
    let mut has_prev = false;
    let mut idx = 0;
    while idx < edges.len() {
        let edge = edges[idx];
        if edge.i >= edge.j {
            return Err(ThermalReject::InvalidEdgeOrder(idx));
        }
        if edge.j >= n {
            return Err(ThermalReject::InvalidNodeIndex(idx));
        }
        if has_prev && (edge.i < prev_i || (edge.i == prev_i && edge.j <= prev_j)) {
            return Err(ThermalReject::DuplicateOrUnsortedEdge(idx));
        }
        prev_i = edge.i;
        prev_j = edge.j;
        has_prev = true;

        if edge.conductance >= COEFF_LIMIT {
            return Err(ThermalReject::ConductanceCapExceeded(idx));
        }
        let dx = (candidate[edge.i] as i128) - (candidate[edge.j] as i128);
        let Some(flux) = (edge.conductance as i128).checked_mul(dx) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(bi) = balance[edge.i].checked_add(flux) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(bj) = balance[edge.j].checked_sub(flux) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        balance[edge.i] = bi;
        balance[edge.j] = bj;
        idx += 1;
    }
    Ok(())
}

/// Verify the scalar M-matrix `epsilon`-residual barrier
/// `|r_i| * eps_den <= eps_num * c_i` for all nodes `i`, using exact `U256` cross-products.
///
/// Because `B = diag(c) + L_g` is a symmetric M-matrix with `B * 1 = c`, acceptance of
/// `|r_i| <= (eps_num / eps_den) * c_i` mathematically implies the pointwise error bound
/// `|x_exact_i - candidate_i| <= eps_num / eps_den` for every node `i`. Formal Charon/Aeneas
/// extraction of this Rust kernel is tracked separately.
pub fn verify_thermal_scalar_barrier(
    capacities: &[u64],
    input: &[u64],
    candidate: &[u64],
    edges: &[ThermalGraphEdge],
    eps_num: u64,
    eps_den: u64,
    balance: &mut [i128],
) -> Result<(), ThermalReject> {
    if eps_den == 0 {
        return Err(ThermalReject::ZeroBarrierDenominator);
    }
    if let Err(err) = accumulate_graph_residuals(capacities, input, candidate, edges, balance) {
        return Err(err);
    }
    let n = capacities.len();
    let mut i = 0;
    while i < n {
        let Some(res_abs) = abs_i128_u128(balance[i]) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let lhs = U256::mul_u128(res_abs, eps_den as u128);
        let rhs = U256::mul_u128(eps_num as u128, capacities[i] as u128);
        if !lhs.le(rhs) {
            return Err(ThermalReject::BarrierViolation(i));
        }
        i += 1;
    }
    Ok(())
}

/// Verify a logarithm-free, division-free `U256` discrete Boltzmann entropy margin
/// certificate for a candidate state `candidate` with possibly nonzero graph residual `r`.
///
/// Checks `t_i * (2 x_i max(x_i, y_i)) <= 2^frac_bits * c_i * (x_i - y_i)^2` (from the
/// quadratic Bregman bound `(u - 1)^2 / (2 max(1, u)) <= u - 1 - log u`),
/// `s_e * (x_i x_j) <= 2^frac_bits * g_e * (x_i - x_j)^2`, and for every node with
/// `r_i < 0`, `2^frac_bits * |r_i| <= u_i * x_i`. Returns the certified nonnegative margin
/// `(sum_i t_i + sum_e s_e) - sum_i u_i` scaled by `2^frac_bits`, which implies
/// `Delta S = P_time + P_space + sum_i r_i / x_i >= 0`. Formal Charon/Aeneas extraction of
/// this Rust kernel is tracked separately.
#[allow(clippy::too_many_arguments)]
pub fn verify_thermal_entropy_u256(
    capacities: &[u64],
    input: &[u64],
    candidate: &[u64],
    edges: &[ThermalGraphEdge],
    frac_bits: u32,
    temporal_lowers: &[u128],
    spatial_lowers: &[u128],
    residual_uppers: &[u128],
    balance: &mut [i128],
) -> Result<u128, ThermalReject> {
    if frac_bits > MAX_ENTROPY_FRAC_BITS {
        return Err(ThermalReject::InvalidPrecision);
    }
    let n = capacities.len();
    if temporal_lowers.len() != n
        || residual_uppers.len() != n
        || spatial_lowers.len() != edges.len()
    {
        return Err(ThermalReject::SliceLengthMismatch);
    }
    if let Err(err) = accumulate_graph_residuals(capacities, input, candidate, edges, balance) {
        return Err(err);
    }

    let mut total_lower = 0_u128;
    let mut total_upper = 0_u128;

    let mut i = 0;
    while i < n {
        let c = capacities[i] as u128;
        let y = input[i] as u128;
        let x = candidate[i] as u128;
        let diff = if x >= y { x - y } else { y - x };
        let max_xy = if x >= y { x } else { y };
        let Some(den_xy) = x.checked_mul(max_xy) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(den) = den_xy.checked_mul(2) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let lhs = U256::mul_u128(temporal_lowers[i], den);
        let Some(diff_sq) = diff.checked_mul(diff) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let rhs_raw = U256::mul_u128(c, diff_sq);
        let Some(rhs) = rhs_raw.checked_shl_small(frac_bits) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        if !lhs.le(rhs) {
            return Err(ThermalReject::TemporalEntropyWitnessInvalid(i));
        }

        let res = balance[i];
        if res < 0 {
            let Some(res_abs) = abs_i128_u128(res) else {
                return Err(ThermalReject::ArithmeticLimit);
            };
            let Some(lhs_r) = U256::from_u128(res_abs).checked_shl_small(frac_bits) else {
                return Err(ThermalReject::ArithmeticLimit);
            };
            let rhs_r = U256::mul_u128(residual_uppers[i], x);
            if !lhs_r.le(rhs_r) {
                return Err(ThermalReject::ResidualEntropyWitnessInvalid(i));
            }
        }
        let Some(next_lower) = total_lower.checked_add(temporal_lowers[i]) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(next_upper) = total_upper.checked_add(residual_uppers[i]) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        total_lower = next_lower;
        total_upper = next_upper;
        i += 1;
    }

    let mut idx = 0;
    while idx < edges.len() {
        let edge = edges[idx];
        let xi = candidate[edge.i] as u128;
        let xj = candidate[edge.j] as u128;
        let diff = if xi >= xj { xi - xj } else { xj - xi };
        let Some(den) = xi.checked_mul(xj) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let lhs = U256::mul_u128(spatial_lowers[idx], den);
        let Some(diff_sq) = diff.checked_mul(diff) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let rhs_raw = U256::mul_u128(edge.conductance as u128, diff_sq);
        let Some(rhs) = rhs_raw.checked_shl_small(frac_bits) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        if !lhs.le(rhs) {
            return Err(ThermalReject::SpatialEntropyWitnessInvalid(idx));
        }
        let Some(next_lower) = total_lower.checked_add(spatial_lowers[idx]) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        total_lower = next_lower;
        idx += 1;
    }

    if total_lower < total_upper {
        return Err(ThermalReject::EntropyMarginViolation);
    }
    Ok(total_lower - total_upper)
}
