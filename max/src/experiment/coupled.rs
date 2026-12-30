//! Midpoint currents in two closed, mutually inductive windings.

use super::{
    CircuitEnergy, TransientError,
    estimate::{Estimate, exact, within_tolerance},
    meter::{Meter, meter},
    transient::next_time,
};
use kernel::{Factors, Symmetric};

mod kernel;

/// Two closed resistive loops in fixed orientations. Array entries correspond
/// to windings 0 and 1 in all inputs and observations.
#[derive(Clone, Copy, Debug)]
pub struct CoupledLoops {
    resistance: [f64; 2],
    inductance: [f64; 2],
    mutual: f64,
    magnetic: Factors<Estimate>,
}

/// Applied midpoint voltages in V, positive along each winding.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct LoopDrive {
    /// Prescribed electrical sources.
    pub source: [f64; 2],
    /// Motional EMFs. A voltage opposing the current extracts work.
    pub motion: [f64; 2],
}

/// One accepted interval with separate winding and energy measurements.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoupledStep {
    step: u64,
    time: f64,
    midpoint: [f64; 2],
    end: [f64; 2],
    induced: [f64; 2],
    source_work: f64,
    mechanical_work: f64,
    heat: [f64; 2],
    energy: CircuitEnergy,
}

impl CoupledStep {
    /// Absolute step at the end of the interval.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// End time in seconds.
    pub const fn time(&self) -> f64 {
        self.time
    }

    /// Midpoint currents in A.
    pub const fn midpoint(&self) -> [f64; 2] {
        self.midpoint
    }

    /// Final currents in A.
    pub const fn end(&self) -> [f64; 2] {
        self.end
    }

    /// Faraday voltages in V from the computed rates of change of current.
    pub const fn induced(&self) -> [f64; 2] {
        self.induced
    }

    /// Work in J delivered by the electrical sources.
    pub const fn source_work(&self) -> f64 {
        self.source_work
    }

    /// Mechanical work in J delivered to the surroundings.
    pub const fn mechanical_work(&self) -> f64 {
        self.mechanical_work
    }

    /// Joule heat in J in each winding.
    pub const fn heat(&self) -> [f64; 2] {
        self.heat
    }

    /// Magnetic energy, net input and total heat in J.
    pub const fn energy(&self) -> CircuitEnergy {
        self.energy
    }
}

/// Two-winding trajectory with fixed geometry, resistance and time step.
#[derive(Clone, Debug)]
pub struct CoupledRun {
    circuit: CoupledLoops,
    loaded: Factors<Estimate>,
    dt: f64,
    steps: u64,
    current: [f64; 2],
    energy: f64,
}

fn checked(matrix: Symmetric<Estimate>) -> Result<Factors<Estimate>, TransientError> {
    let a = kernel::factor(matrix);
    // Keep at least half a significand when subtracting M²/L. Otherwise
    // the opposing mode can lose its decay time to rounding.
    if !a.first.value.is_normal()
        || !a.second.value.is_normal()
        || a.second.value < f64::EPSILON.sqrt() * matrix.second.value
        || (matrix.mutual.value != 0.0 && !a.ratio.value.is_normal())
    {
        return Err(TransientError::Coefficients);
    }
    Ok(a)
}

fn currents(values: [f64; 2]) -> Result<[f64; 2], TransientError> {
    for i in values {
        if !i.is_finite() {
            return Err(TransientError::Current(i));
        }
    }
    Ok(values)
}

fn stored(f: Factors<Estimate>, [i, j]: [f64; 2]) -> Result<f64, TransientError> {
    let factors = Factors {
        first: Meter::from(f.first),
        ratio: Meter::from(f.ratio),
        second: Meter::from(f.second),
    };
    kernel::energy(factors, meter(i), meter(j)).joules()
}

impl PartialEq for CoupledLoops {
    fn eq(&self, other: &Self) -> bool {
        self.resistance == other.resistance
            && self.inductance == other.inductance
            && self.mutual == other.mutual
    }
}

fn matrix([first, second]: [f64; 2], mutual: f64) -> Symmetric<Estimate> {
    Symmetric {
        first: exact(first),
        second: exact(second),
        mutual: exact(mutual),
    }
}

impl CoupledLoops {
    /// Bind positive resistances in ohms and a reciprocal inductance matrix in H.
    ///
    /// The product of self inductances must be normal and strictly exceed the
    /// squared mutual inductance after rounding. The second pivot must retain
    /// at least `sqrt(f64::EPSILON)` of the original diagonal entry.
    pub fn new(
        resistance: [f64; 2],
        inductance: [f64; 2],
        mutual: f64,
    ) -> Result<Self, TransientError> {
        for r in resistance {
            if !r.is_finite() || r <= 0.0 {
                return Err(TransientError::WindingResistance(r));
            }
        }
        for l in inductance {
            if !l.is_finite() || l <= 0.0 {
                return Err(TransientError::Inductance(l));
            }
        }
        let product = inductance[0] * inductance[1];
        if !product.is_normal() {
            return Err(TransientError::Coefficients);
        }
        // A strict comparison of rounded products implies the exact one.
        if !mutual.is_finite() || mutual * mutual >= product {
            return Err(TransientError::Mutual(mutual));
        }
        let magnetic = checked(matrix(inductance, mutual))?;
        Ok(Self {
            resistance,
            inductance,
            mutual,
            magnetic,
        })
    }

    /// Positive winding resistances in ohms.
    pub const fn resistance(&self) -> [f64; 2] {
        self.resistance
    }

    /// Positive self inductances in H.
    pub const fn inductance(&self) -> [f64; 2] {
        self.inductance
    }

    /// Signed reciprocal mutual inductance in H.
    pub const fn mutual(&self) -> f64 {
        self.mutual
    }

    /// Start from signed currents in A with time step `dt` in seconds.
    ///
    /// The loaded matrix must meet the same pivot and resolution conditions.
    /// The half step must be exact and normal. Reject unresolved pivots,
    /// nonzero coupling ratios outside the normal range and nonfinite energy.
    /// Nonzero products and quotients in energy meters must be normal.
    pub fn start(self, dt: f64, initial: [f64; 2]) -> Result<CoupledRun, TransientError> {
        if !dt.is_finite() || dt <= 0.0 {
            return Err(TransientError::TimeStep(dt));
        }
        let h = dt / 2.0;
        // A half-step just below MIN_POSITIVE can round up to normal.
        if !h.is_normal() || h + h != dt {
            return Err(TransientError::Coefficients);
        }
        let l = matrix(self.inductance, self.mutual);
        let loaded = checked(kernel::load(l, self.resistance.map(exact).into(), exact(h)))?;
        let energy = stored(self.magnetic, currents(initial)?)?;
        Ok(CoupledRun {
            circuit: self,
            loaded,
            dt,
            steps: 0,
            current: initial,
            energy,
        })
    }
}

impl CoupledRun {
    /// Time step in seconds.
    pub fn dt(&self) -> f64 {
        self.dt
    }

    /// Number of committed intervals.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// Present winding currents in A.
    pub fn currents(&self) -> [f64; 2] {
        self.current
    }

    /// Present magnetic energy in J.
    pub fn energy(&self) -> f64 {
        self.energy
    }

    fn winding(
        &self,
        n: usize,
        drive: LoopDrive,
        rate: Estimate,
        other: Estimate,
    ) -> (Meter, Meter, Meter) {
        let h = self.dt / 2.0;
        let l = self.circuit.inductance[n];
        let r = self.circuit.resistance[n];
        let applied = (meter(drive.source[n]), meter(drive.motion[n]));
        let (mid, end, induced) = kernel::advance(
            meter(self.current[n]),
            meter(h),
            (Meter::from(rate), Meter::from(other)),
            (meter(l), meter(self.circuit.mutual)),
            applied,
            meter(r),
            h * r >= l,
        );
        // Faraday terms can nearly cancel in the opposing mode. Ohm's
        // law bounds the same voltage without subtracting the two rates.
        let ohm = meter(r) * mid - (applied.0 + applied.1);
        (mid, end, induced.tighten(ohm))
    }

    /// Advance both windings or leave the entire run unchanged on error.
    /// Nonzero products and quotients in the rate solve, current updates
    /// and induced voltages must be normal. Each midpoint current, induced
    /// voltage and work or heat reading must resolve to within
    /// `sqrt(f64::EPSILON)` of its magnitude, starting from the stored state.
    /// End currents use the larger of the two endpoint magnitudes. The
    /// residual uses the largest absolute energy term. Uncertain cancellation
    /// can cause a conservative refusal, including at an exact zero.
    pub fn step(&mut self, drive: LoopDrive) -> Result<CoupledStep, TransientError> {
        let (step, time) = next_time(self.steps, self.dt)?;
        for v in drive.source.into_iter().chain(drive.motion) {
            if !v.is_finite() {
                return Err(TransientError::Voltage(v));
            }
        }
        let old = self.current.map(exact);
        let rates = kernel::rates(
            self.loaded,
            self.circuit.resistance.map(exact).into(),
            old.into(),
            drive.source.map(exact).into(),
            drive.motion.map(exact).into(),
        );
        let (x, y) = (rates.first, rates.second);
        let m = self.circuit.mutual;
        let (i, p, left_emf) = self.winding(0, drive, x, y);
        let (j, q, right_emf) = self.winding(1, drive, y, x);
        let midpoint = currents([i.reading()?, j.reading()?])?;
        // End currents can cross zero. Measure their error on the scale
        // of the interval, but require each metered midpoint on its own scale.
        let end = currents([
            p.reading_at(self.current[0])?,
            q.reading_at(self.current[1])?,
        ])?;
        let (w, z) = (left_emf.reading()?, right_emf.reading()?);
        for v in [w, z] {
            if !v.is_finite() {
                return Err(TransientError::Voltage(v));
            }
        }
        // Large time steps can amplify subnormal rates in either winding.
        let resolved =
            |input: Estimate, output: Estimate| input.value == 0.0 || output.value.is_normal();
        if !resolved(old[0], rates.ohmic.0)
            || !resolved(old[1], rates.ohmic.1)
            || !resolved(rates.first_rhs, rates.direct)
            || !resolved(rates.second_rhs, y)
            || (m != 0.0
                && (!resolved(rates.first_rhs, rates.elimination) || !resolved(y, rates.feedback)))
            || x.value.is_subnormal()
        {
            return Err(TransientError::Resolution);
        }
        let after = stored(self.circuit.magnetic, end)?;
        let (electrical, mechanical, left, right) = kernel::exchange(
            meter(self.dt),
            self.circuit.resistance.map(meter).into(),
            (i, j),
            drive.source.map(meter).into(),
            drive.motion.map(meter).into(),
        );
        // Keep both bounds through subtraction. A joule can disappear
        // between two resolved work readings and still pass the balance check.
        let energy = CircuitEnergy::checked(
            self.energy,
            after,
            (electrical - mechanical).joules()?,
            (left + right).joules()?,
        )?;
        let source_work = electrical.joules()?;
        let mechanical_work = mechanical.joules()?;
        let heat = [left.joules()?, right.joules()?];

        let scale = energy
            .before()
            .max(after)
            .max(energy.heat())
            .max(energy.work().abs());
        if !within_tolerance(energy.residual(), scale) {
            return Err(TransientError::Resolution);
        }

        self.current = end;
        self.steps = step;
        self.energy = after;
        Ok(CoupledStep {
            step,
            time,
            midpoint,
            end,
            induced: [w, z],
            source_work,
            mechanical_work,
            heat,
            energy,
        })
    }
}
