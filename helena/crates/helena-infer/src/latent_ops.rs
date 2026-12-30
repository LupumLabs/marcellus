//! Latent manipulation primitives (PRD §10.3).
//!
//! These let users interpolate between continuous latent points, scale a latent
//! (the conditioning-strength lever, PRD FR-033), and inject controlled,
//! *reproducible* noise (PRD FR-031, NFR-012) before re-running generation.
//!
//! Everything here operates on [`FrameSeq`], the continuous latent payload:
//! finiteness and rank-2-ness are the payload type's invariants, so the old
//! scattered NaN scans and shape re-derivations are gone. The seeded
//! [`StdRng`] path is preserved verbatim, so a `seed` reproduces a perturbation
//! bit for bit.

use helena::{Error, FrameSeq, Result};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

/// Linearly interpolate between two continuous latents: `a + (b - a) * t`.
///
/// `t` is typically in `[0, 1]`. Returns [`Error::Shape`] if the two sequences
/// differ in frame count or width.
pub fn interpolate(a: &FrameSeq, b: &FrameSeq, t: f32) -> Result<FrameSeq> {
    if a.frames() != b.frames() || a.dim() != b.dim() {
        return Err(Error::shape(
            vec![a.frames(), a.dim()],
            vec![b.frames(), b.dim()],
        ));
    }
    let values: Vec<f32> = a
        .values()
        .iter()
        .zip(b.values())
        .map(|(x, y)| x + (y - x) * t)
        .collect();
    FrameSeq::new(a.frames(), a.dim(), values)
}

/// Scale a continuous latent by `factor` — the conditioning-strength control
/// (PRD FR-033).
///
/// A finite `factor` preserves the [`FrameSeq`] finiteness invariant, so this is
/// infallible for finite inputs; a non-finite product would be rejected by the
/// [`FrameSeq`] constructor.
pub fn scale(seq: &FrameSeq, factor: f32) -> Result<FrameSeq> {
    let values: Vec<f32> = seq.values().iter().map(|x| x * factor).collect();
    FrameSeq::new(seq.frames(), seq.dim(), values)
}

/// Add seeded noise drawn uniformly from `[-scale, scale)` to a continuous
/// latent (PRD §10.3).
///
/// Seeded via `StdRng::seed_from_u64`, so the same `seed` reproduces the same
/// perturbation — the basis for reproducible stochastic generation (PRD FR-032,
/// NFR-012). A `scale` of `0.0` is a no-op. Returns [`Error::Validation`] if
/// `scale` is negative or non-finite (an empty `[-s, s)` range).
pub fn add_noise(seq: &FrameSeq, seed: u64, scale: f32) -> Result<FrameSeq> {
    if scale == 0.0 {
        return Ok(seq.clone());
    }
    if !scale.is_finite() || scale < 0.0 {
        return Err(Error::validation(format!(
            "noise scale must be finite and non-negative, got {scale}"
        )));
    }
    let mut rng = StdRng::seed_from_u64(seed);
    let values: Vec<f32> = seq
        .values()
        .iter()
        .map(|x| x + rng.random_range(-scale..scale))
        .collect();
    FrameSeq::new(seq.frames(), seq.dim(), values)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seq(frames: usize, dim: usize, values: Vec<f32>) -> FrameSeq {
        FrameSeq::new(frames, dim, values).unwrap()
    }

    #[test]
    fn interpolates_midpoint() {
        let a = seq(1, 2, vec![0.0, 0.0]);
        let b = seq(1, 2, vec![2.0, 4.0]);
        let mid = interpolate(&a, &b, 0.5).unwrap();
        assert_eq!(mid.values(), &[1.0, 2.0]);
    }

    #[test]
    fn interpolate_rejects_shape_mismatch() {
        let a = seq(1, 1, vec![0.0]);
        let b = seq(1, 2, vec![0.0, 1.0]);
        assert!(matches!(interpolate(&a, &b, 0.5), Err(Error::Shape { .. })));
    }

    #[test]
    fn scales_values() {
        let t = seq(1, 2, vec![1.0, -2.0]);
        assert_eq!(scale(&t, 3.0).unwrap().values(), &[3.0, -6.0]);
    }

    #[test]
    fn noise_is_seed_deterministic() {
        let t = seq(1, 3, vec![0.0, 0.0, 0.0]);
        let a = add_noise(&t, 42, 0.1).unwrap();
        let b = add_noise(&t, 42, 0.1).unwrap();
        let c = add_noise(&t, 7, 0.1).unwrap();
        assert_eq!(a.values(), b.values());
        assert_ne!(a.values(), c.values());
        assert!(a.values().iter().all(|&x| x.abs() <= 0.1));
    }

    #[test]
    fn zero_noise_is_identity_and_negative_is_rejected() {
        let t = seq(2, 1, vec![0.5, -0.5]);
        assert_eq!(add_noise(&t, 1, 0.0).unwrap(), t);
        assert!(add_noise(&t, 1, -0.1).is_err());
    }
}
