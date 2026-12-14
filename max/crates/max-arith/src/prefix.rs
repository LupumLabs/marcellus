//! Exact truthful search on binary words with all prefix queries available.
//!
//! Fold a trie bottom up. Cache each fork's action to reconstruct the first
//! optimal question, then recompute only the affected path after a reply.

/// Structural errors in a compressed prefix tree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrefixError {
    /// A height above 63 can require more slots than fit in a `u64`.
    HeightLimit,
    /// Siblings must describe the same number of remaining digits.
    UnequalHeights,
}

/// The next part of an optimal prefix query. Ties go left.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrefixStep {
    /// At most one candidate remains.
    Done,
    /// Ask for the child obtained by appending this bit.
    Ask(bool),
    /// Append this bit and follow the child's action without spending a probe.
    Descend(bool),
}

/// Exact summary of a truthful subtree. Children may have holes anywhere.
/// The demand lies in `0..=2^height` and fits in `k` probes iff it is at most `2^k`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrefixDemand {
    height: u32,
    slots: u64,
    probes: u32,
}

impl PrefixDemand {
    /// One leaf at height zero, or an entire empty or full subtree.
    /// For a full non-leaf the optimal action is `PrefixStep::Ask(false)`.
    pub fn uniform(height: u32, live: bool) -> Result<Self, PrefixError> {
        if height > 63 {
            return Err(PrefixError::HeightLimit);
        }
        Ok(Self {
            height,
            slots: if live { 1 << height } else { 0 },
            probes: if live { height } else { 0 },
        })
    }

    /// Combine the zero and one children. Returns the parent and its action.
    /// A descent preserves the optimal probe budget. At most 63 iterations
    /// per scan, with constant space and no allocation.
    pub fn join(self, right: Self) -> Result<(Self, PrefixStep), PrefixError> {
        if self.height != right.height {
            return Err(PrefixError::UnequalHeights);
        }
        if self.height == 63 {
            return Err(PrefixError::HeightLimit);
        }

        // The sum suffices here. Ancestors need the merged demand.
        let (probes, capacity) = budget(self.slots + right.slots);
        let parent = Self {
            height: self.height + 1,
            slots: merge(capacity, self.slots, right.slots),
            probes,
        };
        let bit = self.slots < right.slots;
        let larger = if bit { right.slots } else { self.slots };
        let step = if probes == 0 {
            PrefixStep::Done
        } else if larger <= capacity / 2 {
            PrefixStep::Ask(bit)
        } else {
            PrefixStep::Descend(bit)
        };
        Ok((parent, step))
    }

    /// Number of binary digits below this prefix.
    pub const fn height(self) -> u32 {
        self.height
    }

    /// Minimum reservation along the path of negative replies.
    pub const fn slots(self) -> u64 {
        self.slots
    }

    /// Minimum worst-case number of prefix probes, with truthful replies.
    pub const fn probes(self) -> u32 {
        self.probes
    }
}

// The child heights are at most 62, so their sum fits in 2^63 slots.
fn budget(total: u64) -> (u32, u64) {
    let mut probes = 0;
    let mut capacity = 1;
    while capacity < total {
        capacity *= 2;
        probes += 1;
    }
    (probes, capacity)
}

// At each level keep left + right <= capacity. Reserve the top slot
// when the two demands cannot both fit in the lower slots.
fn merge(mut capacity: u64, mut left: u64, mut right: u64) -> u64 {
    let mut reserved = 0;
    while capacity > 1 {
        capacity /= 2;
        if left + right > capacity {
            reserved += capacity;
            if left >= capacity {
                left -= capacity;
            } else if right >= capacity {
                right -= capacity;
            } else {
                return reserved + if left < right { left } else { right };
            }
        }
    }
    reserved + (left + right)
}

#[cfg(test)]
mod tests {
    use super::{PrefixDemand, PrefixError, PrefixStep};

    fn block(height: u32, live: bool) -> PrefixDemand {
        PrefixDemand::uniform(height, live).unwrap()
    }

    #[test]
    fn compressed_extremes_and_invalid_heights() {
        let full = block(63, true);
        let empty = block(63, false);
        let child = block(62, true);
        assert_eq!(child.join(child), Ok((full, PrefixStep::Ask(false))));
        assert_eq!(full.slots(), 1 << 63);
        assert_eq!(full.probes(), 63);
        assert_eq!(empty.probes(), 0);
        assert_eq!(empty.join(full), Err(PrefixError::HeightLimit));
        assert_eq!(full.join(child), Err(PrefixError::UnequalHeights));
        for height in [64, u32::MAX] {
            for live in [true, false] {
                assert_eq!(
                    PrefixDemand::uniform(height, live),
                    Err(PrefixError::HeightLimit)
                );
            }
        }

        let mut sparse = block(0, true);
        for height in 0..63 {
            let (parent, step) = block(height, false).join(sparse).unwrap();
            assert_eq!(step, PrefixStep::Done);
            sparse = parent;
        }
        assert_eq!(sparse.height(), 63);
        assert_eq!(sparse.slots(), 1);
        assert_eq!(sparse.probes(), 0);
    }

    // Expand only these small test tries. A set bit marks a live leaf.
    fn plan(height: u32, live: usize) -> (PrefixDemand, PrefixStep) {
        if height == 0 {
            return (block(0, live != 0), PrefixStep::Done);
        }
        let half = 1 << (height - 1);
        let left = plan(height - 1, live & ((1 << half) - 1)).0;
        let right = plan(height - 1, live >> half).0;
        left.join(right).unwrap()
    }

    #[test]
    fn equal_counts_and_costs_can_need_different_reservations() {
        let compact = plan(3, 0b0001_1111).0;
        let spread = plan(3, 0b0011_0111).0;
        assert_eq!((compact.slots(), compact.probes()), (5, 3));
        assert_eq!((spread.slots(), spread.probes()), (6, 3));
        let inside = plan(3, 7).0;
        let (a, step) = inside.join(compact).unwrap();
        assert_eq!(a.probes(), 3);
        assert_eq!(step, PrefixStep::Descend(true));
        let (b, step) = inside.join(spread).unwrap();
        assert_eq!(b.probes(), 4);
        assert_eq!(step, PrefixStep::Ask(true));
    }

    fn first_mask(mut height: u32, mut live: usize) -> usize {
        let mut start = 0;
        loop {
            let (_, step) = plan(height, live);
            let width = 1 << (height - 1);
            let mask = (1 << width) - 1;
            match step {
                PrefixStep::Done => panic!("unresolved support"),
                PrefixStep::Ask(bit) => return mask << (start + usize::from(bit) * width),
                PrefixStep::Descend(bit) => {
                    let offset = usize::from(bit) * width;
                    live = (live >> offset) & mask;
                    start += offset;
                    height -= 1;
                }
            }
        }
    }

    #[test]
    fn every_truthful_support_through_height_four() {
        // Independent minimax over every aligned prefix. Both proper subsets
        // have smaller masks, so their costs are already known.
        let mut cost = [0u8; 1 << 16];
        for height in 0..=4 {
            let leaves = 1 << height;
            for live in 0usize..1 << leaves {
                let (summary, step) = plan(height, live);
                assert_eq!(summary.height(), height);
                if live.count_ones() <= 1 {
                    assert_eq!(step, PrefixStep::Done);
                    assert_eq!(summary.probes(), 0);
                    continue;
                }
                let mut best = u8::MAX;
                for level in 0..height {
                    let width = 1 << level;
                    for start in (0..leaves).step_by(width) {
                        let yes = live & (((1 << width) - 1) << start);
                        if yes != 0 && yes != live {
                            best = best.min(1 + cost[yes].max(cost[live ^ yes]));
                        }
                    }
                }
                cost[live] = best;
                assert_eq!(summary.probes(), u32::from(best));
                let yes = live & first_mask(height, live);
                let no = live ^ yes;
                assert!(yes != 0 && no != 0);
                assert!(cost[yes] < best && cost[no] < best);
                assert_eq!(
                    summary.slots() - plan(height, no).0.slots(),
                    1 << (best - 1)
                );
            }
        }
    }
}
