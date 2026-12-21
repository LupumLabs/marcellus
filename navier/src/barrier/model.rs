use num_bigint::BigInt;
use num_rational::BigRational as Rat;

use crate::binary64::Nonnegative;

use super::{
    Budget, InputError, ReleaseInterval, Role, Scalar,
    arithmetic::{Arithmetic, integer},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Boundary {
    Controlled(Scalar),
    Closed,
}

/// Normalization fixes initial radius to one and amount to 4*pi*a0^3*c_sat.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Parameters {
    pub epsilon: Scalar,
    pub kappa: Scalar,
    pub outer_radius: Scalar,
    pub minimum_radius: Scalar,
    pub boundary: Boundary,
}

/// Caller-declared uncertainty in the physical amount, with exact endpoints.
/// Admission checks feasibility, not the provenance of the claimed bounds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AmountBounds {
    lower: Rat,
    upper: Rat,
}

impl AmountBounds {
    pub fn new(lower: Scalar, upper: Scalar) -> Result<Self, InputError> {
        Self::admit(lower.exact(), upper.exact())
    }

    pub fn exact(amount: Scalar) -> Result<Self, InputError> {
        Self::new(amount, amount)
    }

    /// Decodes the stored endpoints exactly, including subnormals and signed zero.
    /// This does not infer an error allowance from a rounded point observation.
    pub fn from_stored_bounds(lower: f64, upper: f64) -> Result<Self, InputError> {
        fn decode(value: f64) -> Result<Rat, InputError> {
            let word =
                Nonnegative::from_bits(value.to_bits()).map_err(|_| InputError::AmountBounds)?;
            let (significand, shift) = word.parts();
            let significand = BigInt::from(significand);
            Ok(if shift >= 1074 {
                Rat::from_integer(significand << (shift - 1074))
            } else {
                Rat::new(significand, BigInt::from(1) << (1074 - shift))
            })
        }
        Self::admit(decode(lower)?, decode(upper)?)
    }

    pub(super) fn admit(lower: Rat, upper: Rat) -> Result<Self, InputError> {
        if lower < integer(0) || upper < lower {
            return Err(InputError::AmountBounds);
        }
        Ok(Self { lower, upper })
    }

    pub fn lower(&self) -> &Rat {
        &self.lower
    }

    pub fn upper(&self) -> &Rat {
        &self.upper
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Observation {
    pub outer_radius: Scalar,
    pub amount: AmountBounds,
}

#[derive(Debug, Clone)]
pub(super) struct Segment {
    pub start: Rat,
    pub end: Rat,
    pub value: Rat,
    pub slope: Rat,
}

/// All bounded measurable preparations satisfying the independent shell bounds.
#[derive(Debug, Clone)]
pub struct Problem {
    parameters: Parameters,
    observations: Vec<Observation>,
    pub(super) eps: Rat,
    pub(super) kappa: Rat,
    pub(super) outer: Rat,
    pub(super) floor: Rat,
    pub(super) x: Rat,
    pub(super) inverse_eps: Rat,
    pub(super) d: Rat,
    closed_lower: Rat,
    closed_upper: Rat,
    capacity_release: Rat,
    near: Vec<Segment>,
    far: Vec<Segment>,
}

impl Problem {
    pub fn new(parameters: Parameters, observations: Vec<Observation>) -> Result<Self, InputError> {
        let p = parameters;
        if p.epsilon <= Scalar::ZERO
            || p.epsilon >= Scalar::ONE
            || p.kappa <= Scalar::ZERO
            || p.outer_radius <= Scalar::ONE
            || p.minimum_radius <= Scalar::ZERO
            || p.minimum_radius >= Scalar::ONE
            || matches!(p.boundary, Boundary::Controlled(c) if c < Scalar::ZERO || c > Scalar::ONE)
        {
            return Err(InputError::Parameters);
        }
        if !(1..=64).contains(&observations.len())
            || observations.last().map(|o| o.outer_radius) != Some(p.outer_radius)
        {
            return Err(InputError::Observations);
        }
        let mut radius = Scalar::ONE;
        for observation in &observations {
            if observation.outer_radius <= radius {
                return Err(InputError::Observations);
            }
            radius = observation.outer_radius;
        }
        Self::admit(parameters, observations).map_err(|error| match error {
            Admission::Capacity => InputError::Observations,
            Admission::Arithmetic => InputError::Arithmetic,
        })
    }

    fn admit(parameters: Parameters, observations: Vec<Observation>) -> Result<Self, Admission> {
        let mut budget = Budget::admission();
        let mut a = Arithmetic(&mut budget);
        let eps = parameters.epsilon.exact();
        let inverse_eps = a.div(&integer(1), &eps)?;
        let d = a.sub(&inverse_eps, &integer(1))?;
        let mut start = a.div(&integer(1), &integer(3))?;
        let mut total = integer(0);
        let mut near = Vec::with_capacity(observations.len() * 2);
        let mut far = Vec::with_capacity(observations.len() * 2);
        let mut near_value = integer(0);
        let mut far_value = integer(0);
        for observation in &observations {
            let cube = a.pow(&observation.outer_radius.exact(), 3)?;
            let end = a.div(&cube, &integer(3))?;
            let volume = a.sub(&end, &start)?;
            let amount = &observation.amount;
            if amount.upper > volume {
                return Err(Admission::Capacity);
            }
            total = a.add(&total, &amount.lower)?;
            let near_split = a.add(&start, &amount.upper)?;
            let far_split = a.sub(&end, &amount.lower)?;
            segment(&mut near, &start, &near_split, &mut near_value, &d, &mut a)?;
            segment(
                &mut near,
                &near_split,
                &end,
                &mut near_value,
                &inverse_eps,
                &mut a,
            )?;
            segment(
                &mut far,
                &start,
                &far_split,
                &mut far_value,
                &inverse_eps,
                &mut a,
            )?;
            segment(&mut far, &far_split, &end, &mut far_value, &d, &mut a)?;
            start = end;
        }
        let x = start;
        let b0 = a.div(&integer(1), &integer(3))?;
        let volume = a.sub(&x, &b0)?;
        let deficit = a.sub(&volume, &total)?;
        let one_minus_eps = a.sub(&integer(1), &eps)?;
        let capacity_release = a.div(&deficit, &one_minus_eps)?;
        Ok(Self {
            parameters,
            observations,
            eps,
            kappa: parameters.kappa.exact(),
            outer: parameters.outer_radius.exact(),
            floor: parameters.minimum_radius.exact(),
            x,
            inverse_eps,
            d,
            closed_lower: near_value,
            closed_upper: far_value,
            capacity_release,
            near,
            far,
        })
    }

    pub fn parameters(&self) -> Parameters {
        self.parameters
    }
    pub fn observations(&self) -> &[Observation] {
        &self.observations
    }

    pub fn fallback(&self, horizon: Scalar) -> Result<ReleaseInterval, InputError> {
        if horizon <= Scalar::ZERO {
            return Err(InputError::CommonHorizon);
        }
        self.fallback_at(&horizon.exact())
    }

    pub(super) fn fallback_at(&self, horizon: &Rat) -> Result<ReleaseInterval, InputError> {
        let mut budget = Budget::admission();
        let mut a = Arithmetic(&mut budget);
        let rate = a
            .mul(&self.eps, &self.kappa)
            .map_err(|_| InputError::Arithmetic)?;
        let loss = a.mul(&rate, horizon).map_err(|_| InputError::Arithmetic)?;
        let radius = a
            .sub(&integer(1), &loss)
            .map_err(|_| InputError::Arithmetic)?;
        if radius < self.floor {
            return Err(InputError::CommonHorizon);
        }
        let upper = self
            .release_at(&radius, &mut a)
            .map_err(|_| InputError::Arithmetic)?;
        let upper = if self.parameters.boundary == Boundary::Closed {
            upper.min(self.capacity_release.clone())
        } else {
            upper
        };
        Ok(ReleaseInterval {
            lower: integer(0),
            upper,
        })
    }

    pub(super) fn initial(&self, role: Role) -> &[Segment] {
        match role {
            Role::UpperDeficit => &self.far,
            Role::LowerDeficit => &self.near,
        }
    }

    pub(super) fn closed_value(&self, role: Role) -> &Rat {
        match role {
            Role::UpperDeficit => &self.closed_upper,
            Role::LowerDeficit => &self.closed_lower,
        }
    }

    pub(super) fn release_at(
        &self,
        radius: &Rat,
        a: &mut Arithmetic<'_>,
    ) -> Result<Rat, super::CheckError> {
        let cube = a.pow(radius, 3)?;
        let lost = a.sub(&integer(1), &cube)?;
        let divisor = a.mul(&integer(3), &self.eps)?;
        a.div(&lost, &divisor)
    }
}

enum Admission {
    Capacity,
    Arithmetic,
}

impl From<super::CheckError> for Admission {
    fn from(_: super::CheckError) -> Self {
        Self::Arithmetic
    }
}

fn segment(
    output: &mut Vec<Segment>,
    start: &Rat,
    end: &Rat,
    value: &mut Rat,
    slope: &Rat,
    a: &mut Arithmetic<'_>,
) -> Result<(), super::CheckError> {
    if start == end {
        return Ok(());
    }
    output.push(Segment {
        start: start.clone(),
        end: end.clone(),
        value: value.clone(),
        slope: slope.clone(),
    });
    let length = a.sub(end, start)?;
    let increment = a.mul(slope, &length)?;
    *value = a.add(value, &increment)?;
    Ok(())
}
