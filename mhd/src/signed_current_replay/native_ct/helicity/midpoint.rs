use std::{array, ops::Add};

use super::{
    Checkpoint, Duration, Endpoint, EndpointLedger, Error, Grid, Input, curl_row, ledger,
    require_rows, verify_checkpoint,
};

#[cfg(test)]
mod tests;

/// The supplied endpoints and signed edge electromotive force of one Hall step.
#[derive(Clone, Copy, Debug)]
pub struct MidpointReceipt<'a> {
    /// Checkpoint before the step, with history at the caller's fixed origin.
    pub before: Checkpoint<'a>,
    /// Checkpoint after the step, with history at the same origin.
    pub after: Checkpoint<'a>,
    /// Integrated EMF numerators on the positive edges, in x-fastest order.
    /// Each entry has denominator `2048 V³`, where `V` is the cell volume.
    pub emf_numerators: &'a [[i128; 3]],
}

/// The endpoint helicities and signed guide exchange of a verified Hall step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MidpointLedger {
    /// Verified ledger before the step.
    pub before: EndpointLedger,
    /// Verified ledger after the step.
    pub after: EndpointLedger,
    /// The contribution `2 τ W(E, h)` to fluctuation helicity, in eighths.
    pub guide_exchange_eighths: i128,
}

/// Verify an exact native midpoint step with a single fixed signed guide.
///
/// The authoritative coefficient is one signed integral sample per cell. The
/// replay verifies the full Hall EMF before using it for Faraday and the
/// flux-weighted history update. Work is linear in the checked site count,
/// with at most three dense scratch buffers and 96 scratch bytes per site.
pub fn verify_midpoint(
    grid: Grid,
    guide: [i16; 3],
    coefficient: &[i16],
    duration: Duration,
    receipt: MidpointReceipt<'_>,
) -> Result<MidpointLedger, Error> {
    let sites = grid.site_count();
    require_rows(Input::Coefficient, sites, coefficient.len())?;
    require_rows(Input::Emf, sites, receipt.emf_numerators.len())?;
    let checkpoint_guide = guide.map(i64::from);
    let before = verify_checkpoint(grid, checkpoint_guide, receipt.before, Endpoint::Before)?;
    let after = verify_checkpoint(grid, checkpoint_guide, receipt.after, Endpoint::After)?;

    let emf = verify_stored_emf(grid, coefficient, receipt)?;
    verify_faraday(
        grid,
        duration,
        [receipt.before.flux, receipt.after.flux],
        &emf,
    )?;
    let guide_wedge = guide_wedge_eighths(&emf, guide);
    let guide_exchange_eighths = ledger::midpoint_delta(
        before.helicity_eighths,
        after.helicity_eighths,
        receipt.before.history.sixteenths(),
        receipt.after.history.sixteenths(),
        guide_wedge,
        emf.denominator / emf.volume,
        duration.numerator(),
        duration.denominator(),
    )?;
    if after.anchored_eighths != before.anchored_eighths {
        return Err(Error::HistoryMismatch);
    }
    Ok(MidpointLedger {
        before,
        after,
        guide_exchange_eighths,
    })
}

fn dense_rows<T>(sites: usize, row: impl Fn(usize) -> T) -> Result<Vec<T>, Error> {
    let mut rows = Vec::new();
    rows.try_reserve_exact(sites)
        .map_err(|_| Error::Allocation { sites })?;
    for site in 0..sites {
        rows.push(row(site));
    }
    Ok(rows)
}

#[derive(Clone, Copy)]
enum Direction {
    Forward,
    Backward,
}

fn transverse_sum<T>(grid: Grid, field: &[[T; 3]], site: usize, direction: Direction) -> [T; 3]
where
    T: Copy + Add<Output = T>,
{
    let neighbors = |q| {
        let (minus, plus) = grid.neighbors(q);
        match direction {
            Direction::Forward => plus,
            Direction::Backward => minus,
        }
    };
    let adjacent = neighbors(site);
    array::from_fn(|axis| {
        let j = (axis + 1) % 3;
        let k = (axis + 2) % 3;
        // Repeated wrapped corners keep their multiplicity on short axes.
        field[site][axis]
            + field[adjacent[j]][axis]
            + field[adjacent[k]][axis]
            + field[neighbors(adjacent[j])[k]][axis]
    })
}

// All rows equal the bounded Hall assembly before any supplied value is
// used in arithmetic.
struct VerifiedEmf<'a> {
    numerators: &'a [[i128; 3]],
    denominator: i128,
    volume: i128,
}

fn verify_stored_emf<'a>(
    grid: Grid,
    coefficient: &[i16],
    receipt: MidpointReceipt<'a>,
) -> Result<VerifiedEmf<'a>, Error> {
    let sites = grid.site_count();
    let length = grid.axis_lengths().map(i64::from);
    let volume = length.into_iter().map(i128::from).product();
    let hodge = length.map(|h| h * h);
    let midpoint_sum = |site: usize| -> [i64; 3] {
        let before = receipt.before.flux[site];
        let after = receipt.after.flux[site];
        array::from_fn(|axis| i64::from(before[axis]) + i64::from(after[axis]))
    };

    // The midpoint sum omits the factor 1/2. Current density at an edge
    // is h_i times this backward curl of h_k² M_k, over 2 V². Defer the
    // component factor h_i until the Hall product is integrated.
    let current = dense_rows(sites, |site| {
        let ([xm, ym, zm], _) = grid.neighbors(site);
        let weighted = |q| {
            let sum = midpoint_sum(q);
            array::from_fn(|axis| hodge[axis] * sum[axis])
        };
        curl_row(weighted(site), weighted(xm), weighted(ym), weighted(zm)).map(|value| -value)
    })?;

    // F averages the two normal faces, giving denominator 4 V and the
    // same deferred factor h_i. The adjoint edge gather gives P over 16 V.
    let pairing = {
        let face_gather = dense_rows(sites, |site| {
            let (_, plus) = grid.neighbors(site);
            let center = midpoint_sum(site);
            array::from_fn(|axis| center[axis] + midpoint_sum(plus[axis])[axis])
        })?;
        dense_rows(sites, |site| {
            transverse_sum(grid, &face_gather, site, Direction::Backward)
        })?
    };

    // The forward gathers give denominators 8 V² and 64 V. Before the
    // deferred lengths, their numerators are bounded by 2^36 and 2^21. The
    // coefficient and two products keep each cell numerator below 2^73.
    let cell_emf = dense_rows(sites, |site| {
        let j = transverse_sum(grid, &current, site, Direction::Forward).map(i128::from);
        let b = transverse_sum(grid, &pairing, site, Direction::Forward).map(i128::from);
        let k = i128::from(coefficient[site]);
        [
            k * (j[1] * b[2] - j[2] * b[1]),
            k * (j[2] * b[0] - j[0] * b[2]),
            k * (j[0] * b[1] - j[1] * b[0]),
        ]
    })?;

    for (site, supplied) in receipt.emf_numerators.iter().enumerate() {
        // After the adjoint scatter, h_i integrates the edge and combines
        // with the deferred factors h_j and h_k to give V. The numerator
        // divided by V is below 2^75 and the full numerator below 2^99.
        let edge = transverse_sum(grid, &cell_emf, site, Direction::Backward);
        let expected = edge.map(|component| volume * component);
        if *supplied != expected {
            return Err(Error::EmfMismatch { site });
        }
    }
    Ok(VerifiedEmf {
        numerators: receipt.emf_numerators,
        denominator: grid.emf_denominator(),
        volume,
    })
}

fn verify_faraday(
    grid: Grid,
    duration: Duration,
    [before, after]: [&[[i16; 3]]; 2],
    emf: &VerifiedEmf<'_>,
) -> Result<(), Error> {
    let values = emf.numerators;
    for site in 0..grid.site_count() {
        let (_, plus) = grid.neighbors(site);
        let center = values[site];
        for axis in 0..3 {
            let j = (axis + 1) % 3;
            let k = (axis + 2) % 3;
            // Every supplied numerator has already passed assembly, so the
            // oriented circulation of four edges is below 2^101.
            let curl = (values[plus[j]][k] - center[k]) - (values[plus[k]][j] - center[j]);
            let matches = ledger::faraday_component(
                before[site][axis],
                after[site][axis],
                curl,
                emf.denominator,
                duration.numerator(),
                duration.denominator(),
            )
            .ok_or(Error::ArithmeticLimit)?;
            if !matches {
                return Err(Error::FaradayMismatch { site });
            }
        }
    }
    Ok(())
}

fn guide_wedge_eighths(emf: &VerifiedEmf<'_>, guide: [i16; 3]) -> i128 {
    let [gx, gy, gz] = guide.map(i128::from);
    let mut wedge = 0;
    for &[ex, ey, ez] in emf.numerators {
        // A constant integrated guide pairs with the sum of oriented edge
        // numerators. Each numerator contains h_i h_j h_k = V, from edge
        // integration and the current and pairing of the other two axes.
        // Cancel V against the denominator before forming the sum. Each
        // quotient is below 2^75, so with 4096 sites the wedge in eighths
        // stays below 2^107 and the crossed exchange product fits in i128.
        wedge += (ex / emf.volume) * gx + (ey / emf.volume) * gy + (ez / emf.volume) * gz;
    }
    8 * wedge
}
