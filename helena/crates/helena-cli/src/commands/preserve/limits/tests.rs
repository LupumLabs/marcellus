use std::num::NonZeroUsize;

use super::{PreserveControlDim, PreserveItemCount, PreserveNeighbors};

fn nonzero(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

#[test]
fn item_count_requires_comparable_items() {
    let error = PreserveItemCount::new(1).unwrap_err();

    assert!(error.to_string().contains("at least two manifest items"));
    assert_eq!(PreserveItemCount::new(2).unwrap().get(), 2);
}

#[test]
fn default_neighbors_clamp_below_item_count() {
    assert_eq!(
        PreserveNeighbors::resolve(None, PreserveItemCount::new(3).unwrap())
            .unwrap()
            .get(),
        2
    );
    assert_eq!(
        PreserveNeighbors::resolve(None, PreserveItemCount::new(8).unwrap())
            .unwrap()
            .get(),
        5
    );
}

#[test]
fn requested_neighbors_must_leave_an_outside_item() {
    let item_count = PreserveItemCount::new(3).unwrap();

    assert_eq!(
        PreserveNeighbors::resolve(Some(nonzero(2)), item_count)
            .unwrap()
            .get(),
        2
    );
    let error = PreserveNeighbors::resolve(Some(nonzero(3)), item_count).unwrap_err();

    assert!(error.to_string().contains("less than the item count 3"));
}

#[test]
fn control_dim_must_index_conditioning_width() {
    assert_eq!(PreserveControlDim::new(1, 2).unwrap().get(), 1);

    let error = PreserveControlDim::new(2, 2).unwrap_err();

    assert!(error.to_string().contains("out of range for cond_dim 2"));
}
