//! The fixed-probe checker; public diagnostic formatting stays at its boundary.

use super::{Fault, FixedProbeBudget, FixedProbeReading, Quantity};
use crate::{
    binary64::Finite,
    hybrid::{AmountThreshold, EpisodePacketStatus, ReferenceEpisode},
    reference::{
        Register,
        observation::{classify, probe, upper::UpperBound},
    },
};

fn arithmetic(quantity: Quantity) -> Fault {
    Fault::Arithmetic { quantity }
}

fn bound(bits: u64, quantity: Quantity) -> Result<UpperBound, Fault> {
    UpperBound::from_bits(bits).map_err(|_| arithmetic(quantity))
}

fn add(a: UpperBound, b: UpperBound) -> Result<UpperBound, Fault> {
    a.add(b).map_err(|_| arithmetic(Quantity::Sum))
}

fn mul(a: UpperBound, b: UpperBound) -> Result<UpperBound, Fault> {
    a.multiply(b).map_err(|_| arithmetic(Quantity::Product))
}

fn div(a: UpperBound, b: UpperBound) -> Result<UpperBound, Fault> {
    a.divide(b).map_err(|_| arithmetic(Quantity::Quotient))
}

fn sqrt(a: UpperBound) -> Result<UpperBound, Fault> {
    a.sqrt().map_err(|_| arithmetic(Quantity::SquareRoot))
}

fn natural(value: u64) -> Result<UpperBound, Fault> {
    UpperBound::from_u64(value).map_err(|_| arithmetic(Quantity::Integer))
}

fn predecessor(value: UpperBound) -> UpperBound {
    value.predecessor()
}

#[derive(Clone, Copy)]
struct Interval {
    lower: UpperBound,
    upper: UpperBound,
}

impl Interval {
    fn point(value: UpperBound) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    fn times(self, factor: UpperBound) -> Result<Self, Fault> {
        Ok(Self {
            lower: predecessor(mul(self.lower, factor)?),
            upper: mul(self.upper, factor)?,
        })
    }

    fn over(self, divisor: UpperBound) -> Result<Self, Fault> {
        Ok(Self {
            lower: predecessor(div(self.lower, divisor)?),
            upper: div(self.upper, divisor)?,
        })
    }

    fn plus(self, other: Self) -> Result<Self, Fault> {
        Ok(Self {
            lower: predecessor(add(self.lower, other.lower)?),
            upper: add(self.upper, other.upper)?,
        })
    }

    fn distance(self, word: UpperBound) -> Result<UpperBound, Fault> {
        let lower = word
            .abs_difference(self.lower)
            .map_err(|_| arithmetic(Quantity::RateDiscrepancy))?;
        let upper = word
            .abs_difference(self.upper)
            .map_err(|_| arithmetic(Quantity::RateDiscrepancy))?;
        Ok(if lower.bits() > upper.bits() {
            lower
        } else {
            upper
        })
    }
}

fn rate_error(
    length: UpperBound,
    diffusion: UpperBound,
    velocity_bits: u64,
    cells: usize,
    stored: [u64; 2],
) -> Result<UpperBound, Fault> {
    let n = natural(cells as u64)?;
    // Divide by the original length twice; forming a rounded h^2 would change
    // the nominal operator or introduce a spurious zero denominator.
    let diff = Interval::point(diffusion)
        .over(length)?
        .times(n)?
        .over(length)?
        .times(n)?;
    let drift = Interval::point(bound(velocity_bits & !(1 << 63), Quantity::Velocity)?)
        .over(length)?
        .times(n)?;
    let zero = Interval::point(UpperBound::ZERO);
    let (right, left) = if velocity_bits >> 63 == 0 {
        (diff.plus(drift)?, diff.plus(zero)?)
    } else {
        (diff.plus(zero)?, diff.plus(drift)?)
    };
    add(
        right.distance(bound(stored[0], Quantity::RightRate)?)?,
        left.distance(bound(stored[1], Quantity::LeftRate)?)?,
    )
}

fn elapsed_upper(value: &Register<34>) -> Result<UpperBound, Fault> {
    let mut limbs = [0; 66];
    for source in 0..34 {
        let word = value.limbs()[source];
        // Convert 2^-1074 time units to the encoder's 2^-2148 lattice.
        let shift = 1074;
        let destination = source + shift / 64;
        limbs[destination] |= word << (shift % 64);
        limbs[destination + 1] |= word >> (64 - shift % 64);
    }
    UpperBound::from_product_units(&Register::from_limbs(limbs))
        .map_err(|_| arithmetic(Quantity::ElapsedTime))
}

fn mass(words: &[u64]) -> Result<UpperBound, Fault> {
    let mut total = UpperBound::ZERO;
    for &word in words {
        total = add(total, bound(word, Quantity::InitialAmount)?)?;
    }
    Ok(total)
}

fn uniform(field: &[u64]) -> bool {
    let mut cell = 1;
    let mut same = true;
    while cell < field.len() && same {
        same = field[cell] == field[0];
        cell += 1;
    }
    same
}

/// Outward population mass times age, in mol*s, for operator perturbation.
struct OperatorExposure {
    weighted_age: UpperBound,
}

impl OperatorExposure {
    fn from_initial(stock: UpperBound, age: UpperBound, uniform: bool) -> Result<Self, Fault> {
        Ok(Self {
            weighted_age: if uniform {
                UpperBound::ZERO
            } else {
                mul(stock, age)?
            },
        })
    }

    fn include_release(self, stock: UpperBound, age: UpperBound) -> Result<Self, Fault> {
        Ok(Self {
            weighted_age: add(self.weighted_age, mul(stock, age)?)?,
        })
    }

    fn charge(self, rate_error: UpperBound) -> Result<UpperBound, Fault> {
        mul(mul(natural(2)?, rate_error)?, self.weighted_age)
    }
}

fn direct_comparison(
    age: UpperBound,
    h: UpperBound,
    inverse_h: UpperBound,
    d: UpperBound,
    v: UpperBound,
    k: UpperBound,
) -> Result<UpperBound, Fault> {
    let two_d = mul(natural(2)?, d)?;
    let va = mul(v, age)?;
    let total_jump = mul(add(mul(two_d, inverse_h)?, v)?, age)?;
    let martingale = add(va, sqrt(mul(add(two_d, mul(h, v)?)?, age)?)?)?;
    let displacement = add(
        add(total_jump.min(martingale), va)?,
        sqrt(mul(two_d, age)?)?,
    )?;
    Ok(mul(k, displacement)?.min(UpperBound::ONE))
}

fn uniform_comparison(
    age: UpperBound,
    h: UpperBound,
    d: UpperBound,
    v: UpperBound,
    k: UpperBound,
) -> Result<UpperBound, Fault> {
    // At constant drift, P2 = 1 and P4 = 2.
    let first = mul(
        add(
            add(natural(2)?, sqrt(natural(2)?)?)?,
            div(UpperBound::ONE, natural(3)?)?,
        )?,
        h,
    )?;
    let second = div(mul(mul(natural(2)?, v)?, mul(h, h)?)?, d)?;
    let third = mul(mul(h, v)?, sqrt(div(age, mul(natural(2)?, d)?)?)?)?;
    Ok(mul(k, add(add(first, second)?, third)?)?.min(UpperBound::ONE))
}

struct RingComparison {
    spacing: UpperBound,
    inverse_spacing: UpperBound,
    diffusion: UpperBound,
    speed: UpperBound,
    lipschitz: UpperBound,
}

#[derive(Clone, Copy)]
enum PopulationGeometry {
    OriginBoxes,
    BarycentricAtom,
}

fn spatial(
    stock: UpperBound,
    age: UpperBound,
    comparison: &RingComparison,
    geometry: PopulationGeometry,
) -> Result<UpperBound, Fault> {
    if stock.bits() == 0 {
        return Ok(UpperBound::ZERO);
    }
    let RingComparison {
        spacing: h,
        inverse_spacing: inverse_h,
        diffusion: d,
        speed: v,
        lipschitz: k,
    } = *comparison;
    let release = matches!(geometry, PopulationGeometry::BarycentricAtom);
    let geometry = if release {
        div(mul(natural(3)?, mul(k, h)?)?, natural(4)?)?.min(UpperBound::ONE)
    } else {
        UpperBound::ZERO
    };
    if age.bits() == 0 {
        return mul(stock, geometry);
    }
    let direct = add(geometry, direct_comparison(age, h, inverse_h, d, v, k)?)?;
    let lifted_geometry = div(mul(k, h)?, natural(if release { 4 } else { 2 })?)?;
    let lifted_geometry = if release {
        mul(natural(3)?, lifted_geometry)?
    } else {
        lifted_geometry
    };
    let regularized = add(uniform_comparison(age, h, d, v, k)?, lifted_geometry)?;
    mul(stock, direct.min(regularized).min(UpperBound::ONE))
}

impl ReferenceEpisode {
    pub(super) fn read_seam_tent(
        &self,
        threshold: AmountThreshold,
    ) -> Result<FixedProbeReading<'_>, Fault> {
        let length = bound(self.origin().length_bits(), Quantity::Length)?;
        let diffusion = bound(
            self.simulation.model.diffusivity().to_bits(),
            Quantity::Diffusivity,
        )?;
        if diffusion.bits() == 0 {
            return Err(Fault::Diffusion);
        }
        let v = bound(
            self.origin().velocity_bits() & !(1 << 63),
            Quantity::Velocity,
        )?;
        let cells = self.origin().cells();
        let n = natural(cells as u64)?;
        let h = div(length, n)?;
        let inverse_h = div(n, length)?;
        let k = div(natural(4)?, length)?;
        let comparison = RingComparison {
            spacing: h,
            inverse_spacing: inverse_h,
            diffusion,
            speed: v,
            lipschitz: k,
        };
        let mut field = [0; 64];
        for (cell, value) in self.state().dissolved().iter().enumerate() {
            field[cell] = value.to_bits();
        }
        let evaluation = probe::evaluate(&field[..cells]).map_err(|error| match error {
            probe::ProbeError::Field { cell } => Fault::Field { cell },
            probe::ProbeError::Dimension => arithmetic(Quantity::FieldDimension),
            probe::ProbeError::Arithmetic(error) => match error {
                crate::reference::observation::upper::BoundError::Overflow => {
                    arithmetic(Quantity::ReadoutOverflow)
                }
                _ => arithmetic(Quantity::ReadoutAdmission),
            },
        })?;
        let scalar_error = UpperBound::from_product_units(&evaluation.evaluation)
            .map_err(|_| arithmetic(Quantity::ReadoutDiscrepancy))?;
        let coefficient_error = mul(evaluation.coefficient, evaluation.norm)?;
        let initial_mass = mass(self.origin().field())?;
        let age = elapsed_upper(self.elapsed().numerator())?;
        // A constant population is stationary for both physical and finite flows.
        let initial_uniform = uniform(self.origin().field());
        let initial_spatial = if initial_uniform {
            UpperBound::ZERO
        } else {
            spatial(
                initial_mass,
                age,
                &comparison,
                PopulationGeometry::OriginBoxes,
            )?
        };
        let mut exposure = OperatorExposure::from_initial(initial_mass, age, initial_uniform)?;
        let mut release_spatial = UpperBound::ZERO;
        if let EpisodePacketStatus::Released { elapsed, .. } = self.packet_status() {
            let release_age = self.elapsed().age_since(elapsed).ok_or(Fault::Chronology)?;
            let release_age = elapsed_upper(release_age.numerator())?;
            let (_, stock) = self.origin().packet_bits().ok_or(Fault::Chronology)?;
            let stock = bound(stock, Quantity::ReleaseStock)?;
            release_spatial = spatial(
                stock,
                release_age,
                &comparison,
                PopulationGeometry::BarycentricAtom,
            )?;
            exposure = exposure.include_release(stock, release_age)?;
        }
        let rate_error = rate_error(
            length,
            diffusion,
            self.origin().velocity_bits(),
            cells,
            self.origin().rate_bits(),
        )?;
        let stored_operator = exposure.charge(rate_error)?;
        let budget = FixedProbeBudget {
            evaluation: scalar_error.bits(),
            coefficients: coefficient_error.bits(),
            stored_operator: stored_operator.bits(),
            initial_spatial: initial_spatial.bits(),
            release_spatial: release_spatial.bits(),
        };
        let mut radius = self.radius().numerator().clone();
        probe::add_radius(&mut radius, scalar_error).map_err(|_| Fault::Radius)?;
        probe::add_radius(&mut radius, coefficient_error).map_err(|_| Fault::Radius)?;
        probe::add_radius(&mut radius, stored_operator).map_err(|_| Fault::Radius)?;
        probe::add_radius(&mut radius, initial_spatial).map_err(|_| Fault::Radius)?;
        probe::add_radius(&mut radius, release_spatial).map_err(|_| Fault::Radius)?;
        let center =
            Finite::from_bits(evaluation.value).ok_or(arithmetic(Quantity::ReturnedScalar))?;
        let decision = classify(center, &radius, threshold);
        Ok(FixedProbeReading {
            episode: self,
            coefficients: evaluation.coefficients,
            value: evaluation.value,
            evaluation: evaluation.evaluation,
            budget,
            radius,
            threshold,
            decision,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn maximum() -> UpperBound {
        UpperBound::from_bits(f64::MAX.to_bits()).unwrap()
    }

    #[test]
    fn zero_exposure_preserves_the_inner_doubling_refusal() {
        let exposure = OperatorExposure::from_initial(maximum(), maximum(), true)
            .unwrap_or_else(|_| panic!("uniform exposure is finite"));
        assert_eq!(exposure.weighted_age.bits(), 0);
        assert!(matches!(
            exposure.charge(maximum()),
            Err(Fault::Arithmetic {
                quantity: Quantity::Product
            })
        ));
    }

    #[test]
    fn release_product_overflow_precedes_exposure_sum_overflow() {
        let exposure = OperatorExposure::from_initial(maximum(), UpperBound::ONE, false)
            .unwrap_or_else(|_| panic!("maximum times one is finite"));
        assert!(matches!(
            exposure.include_release(maximum(), UpperBound::from_u64(2).unwrap()),
            Err(Fault::Arithmetic {
                quantity: Quantity::Product
            })
        ));
        let exposure = OperatorExposure::from_initial(maximum(), UpperBound::ONE, false)
            .unwrap_or_else(|_| panic!("maximum times one is finite"));
        assert!(matches!(
            exposure.include_release(maximum(), UpperBound::ONE),
            Err(Fault::Arithmetic {
                quantity: Quantity::Sum
            })
        ));
    }
}
