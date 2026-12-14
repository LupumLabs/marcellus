//! Graph all-step order (Metzler cumulative tails) and `2 * eps` profile barrier kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::{CertReject, MAX_ORDER_EDGES, MAX_ORDER_NODES, MAX_WALL_NODES, MAX_WEIGHT_CAP};

/// Boundary convention for 1D graph-order verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphBoundaryMode {
    /// Closed insulated chain (Neumann): all nodes `0..n` evolve.
    ClosedNeumann,
    /// Fixed-endpoint Dirichlet reservoirs: nodes `0` and `n - 1` have zero generator rows.
    FixedDirichletEndpoints,
}

/// Undirected nonnegative conductance edge `(u, v, weight)` (`u < v`, `weight <= MAX_WEIGHT_CAP`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedGraphEdge {
    u: usize,
    v: usize,
    weight: u64,
}

impl WeightedGraphEdge {
    /// Construct a validated canonical undirected edge with `u < v` and `weight <= MAX_WEIGHT_CAP`.
    pub const fn new(u: usize, v: usize, weight: u64) -> Option<Self> {
        if u >= v || weight > MAX_WEIGHT_CAP {
            None
        } else {
            Some(Self { u, v, weight })
        }
    }

    /// Lower node index `u < v`.
    pub const fn u(self) -> usize {
        self.u
    }

    /// Upper node index `v > u`.
    pub const fn v(self) -> usize {
        self.v
    }

    /// Nonnegative symmetric conductance weight `g_{uv}`.
    pub const fn weight(self) -> u64 {
        self.weight
    }
}

/// Diagnostics returned when a weighted graph passes the Metzler cumulative-tail test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraphOrderSummary {
    /// Node count `n`.
    pub nodes: usize,
    /// Undirected edge count `|E|`.
    pub edges: usize,
    /// Boundary convention verified.
    pub boundary: GraphBoundaryMode,
    /// Total off-diagonal tail inequalities verified (`(n - 1) * (n - 2)`).
    pub checked_tail_inequalities: usize,
}

/// Verify the exact necessary-and-sufficient Metzler cumulative-tail criterion
/// for all-step (`forall tau > 0`) 1D order preservation of the backward-Euler map
/// `x^{n+1} = (I - tau Q)^{-1} x^n` (and semigroup `exp(tau Q)`) on a symmetric weighted graph.
///
/// Here `Q` is the row-zero-sum generator with off-diagonal entries `Q_{ij} = g_{ij} / C_i`
/// (`i != j`) and `Q_{ii} = -sum_{j != i} Q_{ij}` on evolving nodes (`0..n` for
/// [`GraphBoundaryMode::ClosedNeumann`], or `1..n - 1` with zero rows `Q_{0,*} = 0` and
/// `Q_{n-1,*} = 0` for [`GraphBoundaryMode::FixedDirichletEndpoints`]). This guarantee covers
/// backward Euler `(I - tau Q)^{-1}` for all `tau > 0`, not explicit forward Euler `I + tau Q`.
///
/// Requires `2 <= capacities.len() <= MAX_ORDER_NODES`, `1 <= capacities[i] <= MAX_WEIGHT_CAP`,
/// and `edges` strictly sorted in lexicographic `(u, v)` order (`u < v < n`, no duplicates).
/// Callers must supply the complete nonzero undirected edge set for the graph with `capacities`
/// (omitting edges can alter tail sums and reverse the result).
/// Uses division-free cross-multiplied `u128` comparisons in `O(MAX_ORDER_NODES)` stack scratch.
pub const fn verify_graph_all_step_monotone(
    capacities: &[u64],
    edges: &[WeightedGraphEdge],
    boundary: GraphBoundaryMode,
) -> Result<GraphOrderSummary, CertReject> {
    let n = capacities.len();
    if n < 2 || n > MAX_ORDER_NODES || edges.len() > MAX_ORDER_EDGES {
        return Err(CertReject::Shape);
    }
    let mut idx = 0_usize;
    while idx < n {
        let c = capacities[idx];
        if c == 0 || c > MAX_WEIGHT_CAP {
            return Err(CertReject::Domain);
        }
        idx += 1;
    }

    // Validate canonical strictly sorted simple undirected edge list.
    let mut e_idx = 0_usize;
    while e_idx < edges.len() {
        let e = edges[e_idx];
        if e.u >= e.v || e.v >= n || e.weight > MAX_WEIGHT_CAP {
            return Err(CertReject::BadEdgeOrder);
        }
        if e_idx > 0 {
            let prev = edges[e_idx - 1];
            let strictly_after = prev.u < e.u || (prev.u == e.u && prev.v < e.v);
            if !strictly_after {
                return Err(CertReject::BadEdgeOrder);
            }
        }
        e_idx += 1;
    }

    // Check every adjacent node pair (i, i + 1) for i in 0..n - 1.
    // Reuses two stack row buffers of size MAX_ORDER_NODES (4 KiB total).
    let mut row_i = [0_u64; MAX_ORDER_NODES];
    let mut row_next = [0_u64; MAX_ORDER_NODES];

    // Fill row 0 once.
    let mut k_e = 0_usize;
    while k_e < edges.len() {
        let e = edges[k_e];
        if e.u == 0 {
            row_i[e.v] = e.weight;
        }
        k_e += 1;
    }

    let mut checked = 0_usize;
    let mut i = 0_usize;
    while i + 1 < n {
        // Fill row (i + 1).
        let next_node = i + 1;
        let mut r = 0_usize;
        while r < n {
            row_next[r] = 0;
            r += 1;
        }
        let mut ke = 0_usize;
        while ke < edges.len() {
            let e = edges[ke];
            if e.u == next_node {
                row_next[e.v] = e.weight;
            } else if e.v == next_node {
                row_next[e.u] = e.weight;
            }
            ke += 1;
        }

        let i_frozen = matches!(boundary, GraphBoundaryMode::FixedDirichletEndpoints) && i == 0;
        let next_frozen =
            matches!(boundary, GraphBoundaryMode::FixedDirichletEndpoints) && next_node + 1 == n;
        let c_i = capacities[i] as u128;
        let c_next = capacities[next_node] as u128;

        // Lower-tail checks: for k in 0..i, require
        //   sum_{j <= k} Q(i, j) >= sum_{j <= k} Q(i + 1, j).
        let mut pref_i = 0_u128;
        let mut pref_next = 0_u128;
        let mut k = 0_usize;
        while k < i {
            if !i_frozen {
                pref_i += row_i[k] as u128;
            }
            if !next_frozen {
                pref_next += row_next[k] as u128;
            }
            // Cross-multiplied: c_next * pref_i >= c_i * pref_next.
            if c_next * pref_i < c_i * pref_next {
                return Err(CertReject::OrderViolated);
            }
            checked += 1;
            k += 1;
        }

        // Upper-tail checks: for k in (i + 1)..(n - 1), require
        //   sum_{j > k} Q(i + 1, j) >= sum_{j > k} Q(i, j).
        let mut suff_i = 0_u128;
        let mut suff_next = 0_u128;
        let mut kk = n - 1;
        while kk > i + 1 {
            if !i_frozen {
                suff_i += row_i[kk] as u128;
            }
            if !next_frozen {
                suff_next += row_next[kk] as u128;
            }
            // Cross-multiplied for k = kk - 1 (> i): c_i * suff_next >= c_next * suff_i.
            if c_i * suff_next < c_next * suff_i {
                return Err(CertReject::OrderViolated);
            }
            checked += 1;
            kk -= 1;
        }

        // Shift row_next into row_i for the next adjacent pair.
        let mut cp = 0_usize;
        while cp < n {
            row_i[cp] = row_next[cp];
            cp += 1;
        }
        i += 1;
    }

    Ok(GraphOrderSummary {
        nodes: n,
        edges: edges.len(),
        boundary,
        checked_tail_inequalities: checked,
    })
}

/// Verify the exact homogeneous clipped-chain all-step monotonicity condition
/// `g_1 >= g_2 >= ... >= g_s >= 0` in `O(s)` time (`weights_by_distance[d - 1] = g_d`).
///
/// Conditionally certifies all-step (`forall tau > 0`) 1D order preservation of the backward-Euler
/// map `(I - tau Q)^{-1}` when the caller's graph is a unit-capacity homogeneous clipped chain on
/// `nodes` vertices with distance conductances `weights_by_distance[d - 1]` (`1 <= s < nodes`,
/// `s <= MAX_ORDER_EDGES`). This condition is also necessary whenever `nodes >= s + 1` (closed
/// chain) or `nodes >= s + 2` (fixed endpoints).
pub const fn verify_homogeneous_chain_monotone(
    nodes: usize,
    weights_by_distance: &[u64],
) -> Result<usize, CertReject> {
    let radius = weights_by_distance.len();
    if nodes < 2 || radius == 0 || radius >= nodes || radius > MAX_ORDER_EDGES {
        return Err(CertReject::Shape);
    }
    let mut d = 0_usize;
    while d < radius {
        let w = weights_by_distance[d];
        if w > MAX_WEIGHT_CAP {
            return Err(CertReject::Domain);
        }
        if d > 0 && w > weights_by_distance[d - 1] {
            return Err(CertReject::OrderViolated);
        }
        d += 1;
    }
    Ok(radius)
}

/// Verify the `2 * eps` pairwise gap condition `x_tilde[i + 1] >= x_tilde[i]` and
/// `min_capacity_den * (x_tilde[i + 1] - x_tilde[i]) >= 2 * max_residual_num` in exact
/// overflow-free `u128` arithmetic without division.
///
/// Success (`Ok(n - 1)`) establishes monotone order `x[0] <= x[1] <= ... <= x[n - 1]` of the
/// exact backward-Euler solution **conditionally** on an independently verified `L_inf` error
/// bound `||x - x_tilde||_inf <= max_residual_num / min_capacity_den` for that same backward-Euler
/// system and approximate profile `x_tilde`. This helper inspects only the supplied profile and
/// scalar bound and does not solve or inspect the underlying matrix system.
pub const fn verify_profile_order_from_residual_barrier(
    x_tilde: &[i64],
    max_residual_num: u64,
    min_capacity_den: u64,
) -> Result<usize, CertReject> {
    let n = x_tilde.len();
    if n < 2 || n > MAX_WALL_NODES {
        return Err(CertReject::Shape);
    }
    if min_capacity_den == 0 {
        return Err(CertReject::Domain);
    }
    let two_eps_num = (max_residual_num as u128) * 2;
    let den = min_capacity_den as u128;
    let mut i = 0_usize;
    while i + 1 < n {
        if x_tilde[i + 1] < x_tilde[i] {
            return Err(CertReject::BarrierGapInsufficient);
        }
        // Nonnegative gap in [0, u64::MAX]; product with den <= (2^64 - 1)^2 < 2^128.
        let diff = ((x_tilde[i + 1] as i128) - (x_tilde[i] as i128)) as u128;
        let lhs = diff * den;
        if lhs < two_eps_num {
            return Err(CertReject::BarrierGapInsufficient);
        }
        i += 1;
    }
    Ok(n - 1)
}
