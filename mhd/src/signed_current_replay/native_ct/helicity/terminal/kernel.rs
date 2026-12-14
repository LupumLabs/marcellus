//! Bounded signed helicity arithmetic shared with the Lean extraction.

/// Certified outward helicity radii for one trajectory.
///
/// Write `W(t)` for the decoded native helicity of the submitted cochains,
/// `R(t)` for the retained numerical helicity, `F(t)` for the full numerical
/// helicity, and `H(t)` for the target trajectory's native helicity. The
/// endpoint quantities refer to the same exact timestamps `t0` and `t1`
/// on the query's physical clock. For a full-grid evaluation take `R = F`.
/// Each radius is an outward upper bound in multiples of `1 / (8 * s²)`,
/// where `s` is the common cochain denominator. The proof contract is
/// `Mhd.HallTerminalReplay.Coverage` in `proofs/Mhd/Replay/HallTerminalReplay.lean`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Bounds {
    /// Upper bound on `|R(t0) - W(t0)|`.
    pub initial_endpoint: u64,
    /// Upper bound on `|R(t1) - W(t1)|`.
    pub terminal_endpoint: u64,
    /// Upper bound on `|(H(t1) - H(t0)) - (F(t1) - F(t0))|`.
    pub time_discretization: u64,
    /// Upper bound on `|F(t0) - R(t0)|`.
    pub initial_omitted_modes: u64,
    /// Upper bound on `|F(t1) - R(t1)|`.
    pub terminal_omitted_modes: u64,
}

/// Relation of a closed signed enclosure to the closed tolerance band.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The band contains the entire enclosure, including equality at its edges.
    Contained,
    /// The enclosure is strictly to one side of the band.
    Disjoint,
    /// The enclosure meets the band and extends outside it.
    Unresolved,
}

/// Exact signed center, outward endpoints and tolerance verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedInterval {
    /// Fine increment minus coarse increment in the common helicity units.
    pub center: i128,
    /// Included lower endpoint.
    pub lower: i128,
    /// Included upper endpoint.
    pub upper: i128,
    /// Relation to the query's closed absolute tolerance band.
    pub verdict: Verdict,
}

/// Running signed sum and outward quadrature allowance on one native path.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StreamSum {
    /// Sum of the admitted signed slab words in the common helicity units.
    pub center: i128,
    /// Sum of their certified quadrature radii in the same units.
    pub quadrature: u64,
}

fn radius(bounds: Bounds) -> i128 {
    bounds.initial_endpoint as i128
        + bounds.terminal_endpoint as i128
        + bounds.time_discretization as i128
        + bounds.initial_omitted_modes as i128
        + bounds.terminal_omitted_modes as i128
}

fn classify(lower: i128, upper: i128, tolerance: u64) -> Verdict {
    let upper_limit = tolerance as i128;
    let lower_limit = -upper_limit;
    if lower_limit <= lower && upper <= upper_limit {
        Verdict::Contained
    } else if upper < lower_limit || upper_limit < lower {
        Verdict::Disjoint
    } else {
        Verdict::Unresolved
    }
}

#[allow(clippy::question_mark)] // Keep Option's control flow explicit for extraction.
fn enclose_increments(
    fine: i128,
    coarse: i128,
    radius: i128,
    tolerance: u64,
) -> Option<SignedInterval> {
    let Some(center) = fine.checked_sub(coarse) else {
        return None;
    };
    let Some(lower) = center.checked_sub(radius) else {
        return None;
    };
    let Some(upper) = center.checked_add(radius) else {
        return None;
    };
    Some(SignedInterval {
        center,
        lower,
        upper,
        verdict: classify(lower, upper, tolerance),
    })
}

#[allow(clippy::question_mark)] // Keep Option's control flow explicit for extraction.
pub(super) fn enclose(
    fine_before: i128,
    fine_after: i128,
    coarse_before: i128,
    coarse_after: i128,
    fine_bounds: Bounds,
    coarse_bounds: Bounds,
    tolerance: u64,
) -> Option<SignedInterval> {
    let Some(fine) = fine_after.checked_sub(fine_before) else {
        return None;
    };
    let Some(coarse) = coarse_after.checked_sub(coarse_before) else {
        return None;
    };
    // At most ten unsigned 64-bit words contribute to the radius.
    enclose_increments(
        fine,
        coarse,
        radius(fine_bounds) + radius(coarse_bounds),
        tolerance,
    )
}

#[allow(clippy::question_mark)] // Keep Option's control flow explicit for extraction.
pub(super) fn accumulate_stream(
    sum: StreamSum,
    contribution: i128,
    quadrature: u64,
) -> Option<StreamSum> {
    let Some(center) = sum.center.checked_add(contribution) else {
        return None;
    };
    let Some(quadrature) = sum.quadrature.checked_add(quadrature) else {
        return None;
    };
    Some(StreamSum { center, quadrature })
}

pub(super) fn enclose_stream(
    fine: StreamSum,
    coarse: StreamSum,
    fine_omitted: u64,
    coarse_omitted: u64,
    tolerance: u64,
) -> Option<SignedInterval> {
    // Each per-path quadrature sum already fits in one u64.
    let radius = fine.quadrature as i128
        + coarse.quadrature as i128
        + fine_omitted as i128
        + coarse_omitted as i128;
    enclose_increments(fine.center, coarse.center, radius, tolerance)
}
