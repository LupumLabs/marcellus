use std::num::NonZeroU64;

use super::resolve_heldout_latent_fit_steps;

#[test]
fn heldout_latent_fit_steps_default_to_joint_training_steps() {
    let max_steps = NonZeroU64::new(7).unwrap();

    assert_eq!(resolve_heldout_latent_fit_steps(None, max_steps), max_steps);
}

#[test]
fn heldout_latent_fit_steps_keep_explicit_request() {
    let requested = NonZeroU64::new(3).unwrap();
    let max_steps = NonZeroU64::new(7).unwrap();

    assert_eq!(
        resolve_heldout_latent_fit_steps(Some(requested), max_steps),
        requested
    );
}
