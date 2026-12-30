use std::num::NonZeroUsize;

#[cfg(test)]
use helena::Error;
use helena::Result;

pub(super) fn load_capped_audio<T>(
    candidate_count: usize,
    max_windows: Option<NonZeroUsize>,
    mut load_chunk: impl FnMut(usize, usize) -> Result<Vec<(usize, T)>>,
) -> Result<Vec<T>> {
    let target_items = max_windows
        .map(|limit| limit.get().min(candidate_count))
        .unwrap_or(candidate_count);
    let mut selected = Vec::with_capacity(target_items);
    let mut start = 0usize;
    while start < candidate_count && selected.len() < target_items {
        let remaining = target_items - selected.len();
        let end = start.saturating_add(remaining).min(candidate_count);
        let loaded = load_chunk(start, end)?;
        for (windows, value) in loaded {
            if windows > 0 {
                selected.push(value);
            }
        }
        start = end;
    }
    Ok(selected)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nonzero(value: usize) -> NonZeroUsize {
        NonZeroUsize::new(value).unwrap()
    }

    #[test]
    fn capped_audio_skips_zero_window_candidates_and_loads_more() {
        let mut calls = Vec::new();
        let selected = load_capped_audio(4, Some(nonzero(2)), |start, end| {
            calls.push((start, end));
            Ok((start..end)
                .map(|index| {
                    let windows = usize::from(index != 0);
                    (windows, index)
                })
                .collect())
        })
        .unwrap();

        assert_eq!(selected, vec![1, 2]);
        assert_eq!(calls, vec![(0, 2), (2, 3)]);
    }

    #[test]
    fn capped_audio_never_loads_past_candidate_count() {
        let mut calls = Vec::new();
        let selected = load_capped_audio(2, Some(nonzero(4)), |start, end| {
            calls.push((start, end));
            Ok((start..end).map(|index| (1, index)).collect())
        })
        .unwrap();

        assert_eq!(selected, vec![0, 1]);
        assert_eq!(calls, vec![(0, 2)]);
    }

    #[test]
    fn capped_audio_propagates_loader_errors() {
        let error = load_capped_audio::<usize>(2, Some(nonzero(1)), |_start, _end| {
            Err(Error::validation("loader failed"))
        })
        .unwrap_err();

        assert!(matches!(error, Error::Validation(_)));
    }
}
