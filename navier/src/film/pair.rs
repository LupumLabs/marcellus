use super::{Drop, Refusal, RefusalReason, Work, near};

/// A started merge retains its debit even when the summed volume cannot fit.
pub(super) fn inspect(
    mut left: Drop,
    right: Drop,
    radius: u16,
    merge_allowance: u32,
    mut work: Work,
) -> Result<(Drop, Option<Drop>, Work), Refusal> {
    work.pair_checks += 1;
    if !near(left, right, radius) {
        return Ok((left, Some(right), work));
    }
    if work.merges == merge_allowance {
        return Err(Refusal {
            reason: RefusalReason::Merges,
            work,
        });
    }
    work.merges += 1;
    let Some(volume) = left.volume_nl.checked_add(right.volume_nl) else {
        return Err(Refusal {
            reason: RefusalReason::VolumeOverflow,
            work,
        });
    };
    left.volume_nl = volume;
    left.born = left.born.min(right.born);
    Ok((left, None, work))
}
