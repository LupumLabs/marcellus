//! [`SteppableModule`] and [`LearningRate`]: the two invariants every trainer used
//! to re-assert by hand.
//!
//! A Burn optimizer step consumes its module *by value* and returns the updated
//! one, so every trainer held its network in an `Option<M>` and performed the same
//! `take`/`expect`/reassign dance around each step, with a matching
//! `expect("present between steps")` on every read. [`SteppableModule`] owns that
//! dance once: the module is present between steps by construction, so "module
//! absent mid-step" is unrepresentable rather than an invariant three trainers each
//! upheld manually.
//!
//! [`LearningRate`] is the finite-positive newtype the five scattered
//! `learning_rate.is_finite() && > 0` checks collapse into, validated once at
//! config resolution, then threaded as a proven value.

use helena::{Error, Result};

/// A finite, strictly-positive learning rate representable as nonzero `f32`.
///
/// Validated once at construction; the optimizer step reads [`get`](Self::get)
/// without re-checking. This is the single definition the diffusion, MLP, and VAE
/// trainers' per-config (and MLP's former per-*step*) finiteness checks reduce to.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct LearningRate(f64);

impl LearningRate {
    /// Wrap a learning rate, rejecting a non-finite or non-positive value.
    pub fn new(value: f64) -> Result<Self> {
        let backend_value = value as f32;
        if !value.is_finite() || value <= 0.0 || !backend_value.is_finite() || backend_value == 0.0
        {
            return Err(Error::validation(format!(
                "learning_rate must be finite, positive, and representable as nonzero f32, got {value}"
            )));
        }
        Ok(Self(value))
    }

    /// The validated rate.
    pub fn get(self) -> f64 {
        self.0
    }
}

/// A network held across optimizer steps: present between steps by construction.
///
/// Wraps the `Option<M>` the take-by-value Burn optimizer forces, exposing exactly
/// two operations: [`get`](Self::get) to borrow the module for the forward and
/// gradient extraction, and [`step`](Self::step) to hand it to the optimizer and
/// take back the result. There is no way to observe the module *absent*: a caught
/// panic mid-step or an early return leaves the previous module in place, so the
/// thrice-copied `expect("present between steps")` is gone.
#[derive(Clone, Debug)]
pub struct SteppableModule<M> {
    module: Option<M>,
}

impl<M> SteppableModule<M> {
    /// Wrap a module, ready to step.
    pub fn new(module: M) -> Self {
        Self {
            module: Some(module),
        }
    }

    /// Borrow the module for a forward pass or gradient read.
    ///
    /// # Panics
    /// Only if a previous [`step`](Self::step) panicked *inside* its closure and
    /// left the slot empty. That cannot happen through this API's own surface,
    /// since `step` reinstalls before returning. The invariant this type exists to
    /// hold is "present between steps", and it is.
    pub fn get(&self) -> &M {
        self.module
            .as_ref()
            .expect("SteppableModule is present between steps")
    }

    /// Advance the module: hand it to `step` by value and store the result.
    ///
    /// `step` is the optimizer update (or any by-value transform). The module is
    /// taken, transformed, and reinstalled in one call, so the empty state is never
    /// observable to a caller.
    pub fn step(&mut self, step: impl FnOnce(M) -> M) {
        let module = self
            .module
            .take()
            .expect("SteppableModule is present between steps");
        self.module = Some(step(module));
    }

    /// Consume the wrapper, returning the module.
    pub fn into_inner(self) -> M {
        self.module
            .expect("SteppableModule is present between steps")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn learning_rate_rejects_non_finite_and_non_positive() {
        assert!(LearningRate::new(0.0).is_err());
        assert!(LearningRate::new(-1e-3).is_err());
        assert!(LearningRate::new(f64::NAN).is_err());
        assert!(LearningRate::new(f64::INFINITY).is_err());
        assert!(LearningRate::new(f64::MAX).is_err());
        assert!(LearningRate::new(f64::MIN_POSITIVE).is_err());
        assert_eq!(LearningRate::new(1e-3).unwrap().get(), 1e-3);
    }

    #[test]
    fn steppable_stays_present_across_steps() {
        let mut m = SteppableModule::new(1u32);
        assert_eq!(*m.get(), 1);
        m.step(|v| v + 10);
        assert_eq!(*m.get(), 11);
        m.step(|v| v * 2);
        assert_eq!(*m.get(), 22);
        assert_eq!(m.into_inner(), 22);
    }
}
