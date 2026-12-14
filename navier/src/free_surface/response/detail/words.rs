//! Bounded bit copies. Real polynomial decomposition is separate from bitwise addition.

use super::super::MAX_VERTICAL;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerticalWordSplit {
    pub retained: [u64; MAX_VERTICAL],
    pub discarded: [u64; MAX_VERTICAL],
}

/// Copies active original words, including signed zero. All other slots are +0.
/// The two sectors call this helper independently, so mixed order changes work.
pub fn split_vertical_words(
    source: [u64; MAX_VERTICAL],
    source_count: usize,
    target_count: usize,
) -> Option<VerticalWordSplit> {
    if source_count > MAX_VERTICAL || target_count > MAX_VERTICAL {
        return None;
    }
    let mut retained = [0; MAX_VERTICAL];
    let mut discarded = [0; MAX_VERTICAL];
    let mut index = 0;
    while index < MAX_VERTICAL {
        if index < source_count {
            if index < target_count {
                retained[index] = source[index];
            } else {
                discarded[index] = source[index];
            }
        }
        index += 1;
    }
    Some(VerticalWordSplit {
        retained,
        discarded,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_counts_copy_each_original_word_to_exactly_its_active_destination() {
        let source = [0, 1 << 63, 1, 7, u64::MAX, 11, 13, 17];
        for old in 0..=MAX_VERTICAL {
            for new in 0..=MAX_VERTICAL {
                let split = split_vertical_words(source, old, new).unwrap();
                for (i, word) in source.into_iter().enumerate() {
                    assert_eq!(split.retained[i], if i < old.min(new) { word } else { 0 });
                    assert_eq!(
                        split.discarded[i],
                        if new <= i && i < old { word } else { 0 }
                    );
                }
            }
        }
        assert!(split_vertical_words(source, 9, 8).is_none());
        assert!(split_vertical_words(source, 8, 9).is_none());
    }
}
