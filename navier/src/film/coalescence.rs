use super::{Drop, Refusal, Work, pair};

/// Own the candidate so a refused traversal cannot return partial slot changes.
pub(super) fn evaluate<const N: usize>(
    mut drops: [Option<Drop>; N],
    radius: u16,
    merge_allowance: u32,
    arrivals: u32,
    moves: u32,
) -> Result<([Option<Drop>; N], Work), Refusal> {
    let mut work = Work {
        arrivals,
        moves,
        merges: 0,
        pair_checks: 0,
    };
    let mut left_index = 0;
    let mut right_index = 1;
    // One loop retains lexicographic order and checked lowering of early refusals.
    while left_index < N {
        if right_index < N {
            if let (Some(left), Some(right)) = (drops[left_index], drops[right_index]) {
                let (left, right, charged) =
                    pair::inspect(left, right, radius, merge_allowance, work)?;
                work = charged;
                drops[left_index] = Some(left);
                drops[right_index] = right;
            }
            right_index += 1;
        } else {
            left_index += 1;
            right_index = left_index + 1;
        }
    }
    Ok((drops, work))
}
