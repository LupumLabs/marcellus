//! Compare two positive materials on the connected chains of a centered Hall line.
//!
//! This spatial diagnostic is independent of midpoint acceptance. The caller
//! supplies exact resistance data for both media. Samples alone cannot identify
//! a continuum reference or certify a wave trajectory.

/// One centered link, stored at the material site between its endpoints.
///
/// Use one positive resistance unit for the entire slice. Entries may
/// represent 2d/k at spacing d, integrated reciprocal material, or the
/// stiffness correction from [`corrected_links`]. Neither is a conductivity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    /// Integrated resistance of the discretized medium, in common units.
    pub discrete: u32,
    /// Integrated resistance of the comparison medium, in the same units.
    pub reference: u32,
}

/// Differences in input units, anchored at the starting node of one chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Discrepancy {
    /// Maximum absolute prefix difference including the complete circuit.
    pub peak: u128,
    /// Signed total resistance difference, discrete minus reference.
    pub total: i128,
}

/// Connected components of the add-two stencil.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Chains {
    /// Two circuits of one physical period each.
    Even {
        /// Starts at node zero and visits odd material sites.
        even: Discrepancy,
        /// Starts at node one and visits even material sites.
        odd: Discrepancy,
    },
    /// One circuit of two physical periods starting at node zero.
    Odd(Discrepancy),
}

/// Outside the positive, nondegenerate chain model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResistanceError {
    /// Fewer than three sites, so both endpoints of a link coincide.
    ShortPeriod,
    /// At least one resistance vanishes at this material site.
    Zero(usize),
}

impl core::fmt::Display for ResistanceError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ShortPeriod => f.write_str("centered resistance requires at least three sites"),
            Self::Zero(site) => write!(f, "zero link resistance at material site {site}"),
        }
    }
}

impl std::error::Error for ResistanceError {}

fn next(i: usize, n: usize) -> usize {
    if i + 1 == n { 0 } else { i + 1 }
}

fn magnitude(x: i128) -> u128 {
    if x < 0 { (-x) as u128 } else { x as u128 }
}

fn scan(line: &[Link], start: usize, count: usize) -> Result<Discrepancy, ResistanceError> {
    let mut node = start;
    let mut total = 0_i128;
    let mut peak = 0_u128;
    let mut i = 0;
    while i < count {
        let center = next(node, line.len());
        let link = line[center];
        if link.discrete == 0 || link.reference == 0 {
            return Err(ResistanceError::Zero(center));
        }
        // At most usize::MAX differences of u32 words, strictly below 2^96 in magnitude.
        total += link.discrete as i128 - link.reference as i128;
        let magnitude = magnitude(total);
        if peak < magnitude {
            peak = magnitude;
        }
        node = next(center, line.len());
        i += 1;
    }
    Ok(Discrepancy { peak, total })
}

/// Supply links in physical site order. Prefixes follow each chain from
/// j to j+2 through site j+1 modulo n, using O(n) work and O(1) scratch.
///
/// Multiply `2 * peak + abs(total)` by the resistance unit. For the two
/// discrete periodic inverse problems on each chain, this bounds
/// the absolute difference of inverse pairings for integrated mean-zero
/// loads of unit ℓ¹ norm on that chain. A continuum comparison additionally
/// needs material evidence, interpolation and mass error bounds.
///
/// # Errors
/// Rejects periods shorter than three and zero entries in either medium.
pub fn compare(line: &[Link]) -> Result<Chains, ResistanceError> {
    let n = line.len();
    if n < 3 {
        return Err(ResistanceError::ShortPeriod);
    }
    if n % 2 == 1 {
        Ok(Chains::Odd(scan(line, 0, n)?))
    } else {
        let even = scan(line, 0, n / 2)?;
        let odd = scan(line, 1, n / 2)?;
        Ok(Chains::Even { even, odd })
    }
}

/// Reciprocal material integrated against the two linear endpoint hats.
///
/// With s increasing from 0 to 1 on the forward link, supply the exact
/// integrals of (1-s)/k and s/k against physical length, respectively.
/// Both weights span the whole link and share one unit across the line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HatMoments {
    left: u32,
    right: u32,
}

/// Validate one pair of [`HatMoments`]. Each weight must be positive and
/// fit in 31 bits so any adjacent pair fits a [`Link`] without rounding.
pub fn hat_moments(left: u32, right: u32) -> Option<HatMoments> {
    if left == 0 || right == 0 || left > 0x7fff_ffff || right > 0x7fff_ffff {
        return None;
    }
    Some(HatMoments { left, right })
}

/// Invalid shape for [`corrected_links`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MomentError {
    /// The two endpoints of a centered link must be distinct.
    ShortPeriod,
    /// Each material site needs one output link.
    LengthMismatch,
}

impl core::fmt::Display for MomentError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ShortPeriod => f.write_str("centered resistance requires at least three sites"),
            Self::LengthMismatch => f.write_str("expected one output link per material site"),
        }
    }
}

impl std::error::Error for MomentError {}

/// Assemble a corrected discrete resistance and the raw reference for [`compare`].
///
/// Both slices use material-site order. At site j, the reference is the
/// sum of both hats. The discrete link combines the right hat at j with
/// the left at j+2 modulo the period. Each chain total is preserved.
/// Individual stiffnesses can change. The caller supplies material
/// provenance. This diagnostic leaves the midpoint solver unchanged.
///
/// # Errors
/// Periods below three or unequal slice lengths leave `out` unchanged.
pub fn corrected_links(line: &[HatMoments], out: &mut [Link]) -> Result<(), MomentError> {
    let n = line.len();
    if n < 3 {
        return Err(MomentError::ShortPeriod);
    }
    if out.len() != n {
        return Err(MomentError::LengthMismatch);
    }
    let mut i = 0;
    while i < n {
        let here = line[i];
        let following = line[next(next(i, n), n)];
        out[i] = Link {
            discrete: here.right + following.left,
            reference: here.left + here.right,
        };
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod layer_tests;
