use std::num::NonZeroUsize;

use crate::vae::WaveformBatch;

pub(super) fn equal_shape_group_end(
    data: &[WaveformBatch],
    start: usize,
    batch_size: NonZeroUsize,
) -> usize {
    debug_assert!(start < data.len());
    let first = &data[start];
    let limit = start.saturating_add(batch_size.get()).min(data.len());
    let mut end = start + 1;
    while end < limit
        && data[end].channels() == first.channels()
        && data[end].frames() == first.frames()
    {
        end += 1;
    }
    end
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn groups_are_adjacent_equal_shaped_and_bounded() {
        let data =
            [8, 8, 16, 16, 16, 8].map(|frames| WaveformBatch::mono(vec![0.0; frames]).unwrap());
        let two = NonZeroUsize::new(2).unwrap();
        let four = NonZeroUsize::new(4).unwrap();

        assert_eq!(equal_shape_group_end(&data, 0, four), 2);
        assert_eq!(equal_shape_group_end(&data, 2, two), 4);
        assert_eq!(equal_shape_group_end(&data, 4, four), 5);
        assert_eq!(equal_shape_group_end(&data, 5, four), 6);
    }
}
