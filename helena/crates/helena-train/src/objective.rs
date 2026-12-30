//! Named, weighted loss terms (PRD §15).
//!
//! [`LossTerms::total`] checks scalar shape, dtype and placement before
//! differentiable weighting. [`LossTerms::scalars`] reports each unweighted
//! value as f64 and propagates readback errors.

use std::collections::BTreeMap;

use burn::tensor::{Device, Tensor};
use helena::{Error, Result};

/// The stable name of one loss term, as it appears in run metrics (FR-051).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermName(pub &'static str);

impl TermName {
    /// The underlying metric name.
    pub const fn as_str(self) -> &'static str {
        self.0
    }
}

impl std::fmt::Display for TermName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl From<TermName> for String {
    fn from(name: TermName) -> String {
        name.0.to_string()
    }
}

/// One named, weighted loss term: `weight · value` contributes to the total, and
/// `value` (unweighted) is what the run logs under `name`.
///
/// The value is a scalar `[1]` tensor on the training backend, still attached to
/// the autodiff graph. The weighting and summing in [`LossTerms::total`] stay
/// differentiable. The reported scalar is read back detached in
/// [`LossTerms::scalars`].
pub struct LossTerm {
    /// The metric name this term reports under.
    pub name: TermName,
    /// The multiplier applied to `value` in the total.
    pub weight: f64,
    /// The unweighted term value, a `[1]` tensor.
    pub value: Tensor<1>,
}

impl LossTerm {
    /// Build a named, weighted term.
    pub fn new(name: TermName, weight: f64, value: Tensor<1>) -> Self {
        Self {
            name,
            weight,
            value,
        }
    }

    fn validate_scalar(&self) -> Result<()> {
        if self.value.dims() != [1] {
            return Err(Error::validation(format!(
                "loss term {} must be scalar, got {:?}",
                self.name,
                self.value.dims()
            )));
        }
        Ok(())
    }

    /// The term's weighted contribution to the total, `weight · value`.
    fn weighted(&self) -> Tensor<1> {
        self.value.clone().mul_scalar(self.weight)
    }
}

/// An ordered set of loss terms anchored to a single device.
pub struct LossTerms {
    terms: Vec<LossTerm>,
    device: Device,
}

impl LossTerms {
    /// An empty objective on `device`. The device anchors the zero total when no
    /// term contributes (so [`total`](Self::total) is well defined even before any
    /// term is registered).
    pub fn new(device: &Device) -> Self {
        Self {
            terms: Vec::new(),
            device: device.clone(),
        }
    }

    /// Register one term. The single edit site for adding a term to the objective.
    pub fn push(&mut self, term: LossTerm) {
        self.terms.push(term);
    }

    /// Register a term by its parts, the builder-style convenience for a term
    /// constructed inline. Returns `self` for chaining.
    pub fn with(mut self, name: TermName, weight: f64, value: Tensor<1>) -> Self {
        self.push(LossTerm::new(name, weight, value));
        self
    }

    /// The weighted sum of every term, `Σ weightᵢ · valueᵢ`, differentiable w.r.t.
    /// every term's value (call `backward()` on it to train).
    ///
    /// Every term must be a scalar with the same floating-point dtype and
    /// execution context. An empty objective totals to zero on the anchor device.
    pub fn total(&self) -> Result<Tensor<1>> {
        let Some(first) = self.terms.first() else {
            return Ok(Tensor::zeros([1], &self.device));
        };
        let dtype = first.value.dtype();
        if !dtype.is_float() {
            return Err(Error::validation(
                "loss terms require a floating-point dtype",
            ));
        }
        for term in &self.terms {
            term.validate_scalar()?;
            helena_model::validate_tensor_placement(&term.value, &self.device, dtype, term.name)?;
        }
        let mut total = Tensor::<1>::zeros([1], (&self.device, dtype));
        for term in &self.terms {
            total = total + term.weighted();
        }
        Ok(total)
    }

    /// Read each unweighted scalar directly into f64 for run metrics.
    ///
    /// Each read synchronizes the backend. The last term with a given name wins.
    pub fn scalars(&self) -> Result<BTreeMap<String, f64>> {
        self.terms
            .iter()
            .map(|term| {
                term.validate_scalar()?;
                let value = term.value.clone().try_into_scalar::<f64>().map_err(|e| {
                    Error::validation(format!("cannot read scalar loss term {}: {e}", term.name))
                })?;
                Ok((term.name.into(), value))
            })
            .collect()
    }

    /// The registered terms, in construction order.
    pub fn terms(&self) -> &[LossTerm] {
        &self.terms
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use burn::tensor::TensorData;

    const A: TermName = TermName("a");
    const C: TermName = TermName("c");

    fn scalar(value: f32) -> Tensor<1> {
        Tensor::from_data(
            TensorData::new(vec![value], [1]),
            &helena_model::cpu_device(),
        )
    }

    #[test]
    fn total_is_the_weighted_sum() {
        let device = helena_model::cpu_device();
        let terms = LossTerms::new(&device)
            .with(A, 2.0, scalar(3.0))
            .with(C, 0.5, scalar(4.0));
        // 2·3 + 0.5·4 = 8.
        assert!((terms.total().unwrap().into_scalar::<f32>() - 8.0).abs() < 1e-6);
    }

    #[test]
    fn scalars_are_unweighted_and_named() {
        let device = helena_model::cpu_device();
        let terms = LossTerms::new(&device)
            .with(A, 2.0, scalar(3.0))
            .with(C, 0.5, scalar(4.0));
        let scalars = terms.scalars().unwrap();
        // The map reports the raw (unweighted) values under each term's name.
        assert_eq!(scalars["a"], 3.0);
        assert_eq!(scalars["c"], 4.0);
    }

    #[test]
    fn f64_term_preserves_bits_beyond_f32_precision() {
        let device = helena_model::cpu_device();
        let exact = 16_777_217.0f64;
        let value = Tensor::from_data([exact], (&device, burn::tensor::DType::F64));
        let terms = LossTerms::new(&device).with(A, 2.0, value);
        assert_eq!(terms.scalars().unwrap()["a"], exact);
        assert_eq!(terms.total().unwrap().into_scalar::<f64>(), 2.0 * exact);
    }

    #[test]
    fn total_rejects_broadcasts_and_mixed_execution_contexts() {
        let device = helena_model::cpu_device();
        let vector = LossTerms::new(&device).with(A, 1.0, Tensor::ones([2], &device));
        assert!(matches!(vector.total(), Err(Error::Validation(_))));
        assert!(matches!(vector.scalars(), Err(Error::Validation(_))));
        for wrong in [
            scalar(2.0).autodiff(),
            scalar(2.0).cast(burn::tensor::DType::F64),
        ] {
            let terms = LossTerms::new(&device)
                .with(A, 1.0, scalar(1.0))
                .with(C, 1.0, wrong);
            assert!(matches!(terms.total(), Err(Error::Validation(_))));
        }
    }

    #[test]
    fn empty_objective_totals_to_zero() {
        let device = helena_model::cpu_device();
        let terms = LossTerms::new(&device);
        assert_eq!(terms.total().unwrap().into_scalar::<f32>(), 0.0);
        assert!(terms.scalars().unwrap().is_empty());
    }

    #[test]
    fn a_disabled_term_still_reports_but_does_not_move_the_total() {
        let device = helena_model::cpu_device();
        let terms = LossTerms::new(&device)
            .with(A, 1.0, scalar(5.0))
            .with(C, 0.0, scalar(9.0));
        assert!((terms.total().unwrap().into_scalar::<f32>() - 5.0).abs() < 1e-6);
        assert_eq!(terms.scalars().unwrap()["c"], 9.0);
    }
}
