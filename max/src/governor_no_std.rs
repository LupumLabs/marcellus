//! Freestanding capture root for the governors shipped by Max.
#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod governor;

pub use governor::{Action, CoupledGovernor, Governor, Impulse};

/// Capture the public initial condition through the standard trait.
pub fn at_rest() -> CoupledGovernor {
    CoupledGovernor::default()
}

/// Select the concrete trait implementation for extraction.
pub fn step(state: &mut CoupledGovernor, error: Impulse) -> Action {
    state.step(error)
}

/// Select the freestanding bounded controller's constructor.
pub fn bounded(
    limit: i16,
    deadband: i16,
    rise: i16,
    fall: i16,
) -> Option<governor::BoundedGovernor> {
    governor::BoundedGovernor::new(limit, deadband, rise, fall)
}

/// Select its concrete step.
pub fn bounded_step(state: &mut governor::BoundedGovernor, error: Impulse) -> Action {
    state.step(error)
}

/// Observe the retained bias independently of the action.
pub fn bounded_bias(state: &governor::BoundedGovernor) -> i16 {
    state.bias()
}
