//! Word kernels for native residue arithmetic and round classification.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RoundBranch {
    Positive,
    Negative,
    Midpoint,
    Seam,
}

pub(super) fn quotient_step(modulus: u64, remainder: u64) -> Option<(u64, u64)> {
    if remainder >= modulus {
        return None;
    }
    let complement = modulus - remainder;
    if complement <= remainder {
        Some((1, remainder - complement))
    } else {
        Some((0, remainder + remainder))
    }
}

pub(super) fn add_modulo(modulus: u64, left: u64, right: u64) -> Option<u64> {
    if left >= modulus || right >= modulus {
        return None;
    }
    let complement = modulus - right;
    if complement <= left {
        Some(left - complement)
    } else {
        Some(left + right)
    }
}

pub(super) fn multiply_modulo(modulus: u64, left: u64, right: u64) -> Option<u64> {
    if left >= modulus || right >= modulus {
        return None;
    }
    let product = (left as u128) * (right as u128);
    // Reduction gives a value below the original u64 modulus.
    Some((product % (modulus as u128)) as u64)
}

pub(super) fn classify(grid: u64, anchor: u64, width: u64) -> Option<RoundBranch> {
    if grid < 2 || grid % 2 == 1 || anchor >= grid || width == 0 || width > grid / 8 {
        return None;
    }
    let half = grid / 2;
    if anchor < half {
        if width <= half - anchor {
            Some(RoundBranch::Positive)
        } else {
            Some(RoundBranch::Midpoint)
        }
    } else if width <= grid - anchor {
        Some(RoundBranch::Negative)
    } else {
        Some(RoundBranch::Seam)
    }
}
