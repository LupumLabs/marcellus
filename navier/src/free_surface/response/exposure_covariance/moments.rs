//! Bounded-integer producer of moment evidence for one acquisition.
//!
//! The field is the one `ExposureIdentity` fixes. Every table before the
//! final contraction is mask-free. On the centred rectangle each window mean
//! is a centre phase times a product of sincs: [sinc] encloses the window
//! factors, [centre] the centre phases through the Q48 evaluator, and
//! [space] the window means of the unit slope shapes and their products.
//! [time] encloses the elapsed-time means of the slope amplitudes and their
//! products from exactly decoded heights, durations and local times, and
//! [contract] contracts both under the mask into the moment words. All of it
//! runs on the [outward] interval primitives. The kernels are written for
//! Aeneas capture: integer words, fixed arrays, the slice of cell words,
//! plain structs and enums, counted `while` loops without early exits, no
//! floats. From the root `contract::produce`, Charon and Aeneas translate
//! them without refusals and the emitted Lean elaborates with no external
//! definitions. `moment_witness` lies outside that root.

mod centre;
mod contract;
mod outward;
mod sinc;
mod space;
mod time;

use super::{ExposureEvidence, ExposureIdentity, ExposureWitness, ExposureWord};

/// Refusals of the moment producer. A refusal publishes no evidence and
/// asserts nothing about the acquisition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureMomentRefusal {
    /// The requested denominator exceeds `2^62`.
    FractionalBits,
    /// The lineage holds no cell or more than 256, or a cell whose stage count
    /// is neither one nor two.
    Lineage,
    /// The `k0` parameter word is not positive and finite.
    Wavenumber,
    /// A direction word is not finite.
    Direction,
    /// A shutter time is not a multiple of `2^-62` in `[0, 1]`, or a one-cell
    /// shutter closes before it opens.
    LocalTime,
    /// This cell's duration word is not positive and finite.
    Duration { cell: usize },
    /// On the largest power-of-two step that divides every duration, some
    /// duration's integer numerator reaches `2^57`.
    DurationGrid,
    /// A height word of this cell that the field reads is not finite.
    Height { cell: usize },
    /// In this cell a slope amplitude `k0 (d . n) h` reaches `2^12` in its Q50
    /// enclosure, or one of its axis terms `k0 d_a n_a h` reaches `2^74`.
    Amplitude { cell: usize },
    /// The shutter exposes no elapsed time.
    Weight,
    /// A produced word leaves `|w| < 2^62` at the requested denominator;
    /// `RetainedVariance` names the bound `v_hi`.
    Range(ExposureWord),
}

impl ExposureIdentity {
    /// The `Moments` witness for exactly this acquisition, over
    /// `2^fractional_bits`.
    ///
    /// The evidence encloses `E r`, `E s`, `E[r s]` and `E[s^2]` of the field
    /// this identity fixes, with the lineage's own `k0` parameter word, and
    /// bounds `Var r` above by `E[r^2]_hi - min (E r)^2` over the `E r`
    /// enclosure. Every word is
    /// rounded outward; none is rounded to nearest. The witness carries a copy
    /// of this identity, so the kernel decides it only for claims on the same
    /// words. That the words enclose the field is tested against an
    /// independent high-precision evaluation, not yet proved.
    ///
    /// Inputs decode exactly or are refused: local times must be multiples of
    /// `2^-62`, and on the largest power-of-two step that divides every
    /// duration each duration's numerator must be below `2^57`. Each slope amplitude `k0 (d . n) h` is enclosed at `2^-50` as
    /// the sum of its axis terms `k0 d_a n_a h`; the amplitude must stay below
    /// `2^12` and each axis term below `2^74`, even when the terms cancel.
    ///
    /// # Errors
    ///
    /// In order: the denominator; the lineage's shape; the `k0` and direction
    /// words; the shutter times; the durations; zero elapsed time; the first
    /// cell with a nonfinite height, an amplitude at `2^12` or an axis term at
    /// `2^74`; then the first produced word out of range.
    pub fn moment_witness(
        &self,
        fractional_bits: u32,
    ) -> Result<ExposureWitness, ExposureMomentRefusal> {
        let evidence = contract::evidence(self, fractional_bits)?;
        Ok(ExposureWitness::new(
            self.clone(),
            ExposureEvidence::Moments(evidence),
        ))
    }
}

#[cfg(test)]
mod reference;
#[cfg(test)]
mod tests;
