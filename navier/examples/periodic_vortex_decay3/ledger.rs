use super::{Error, finite};
use navier::cartesian::{MomentumTransport3Receipt, MomentumTransport3Work};

/// Native compensated accumulation; neither a real-arithmetic certificate nor
/// a change to the library's arithmetic or energy normalization.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub(crate) struct Sum {
    value: f64,
    correction: f64,
}

impl Sum {
    pub(crate) fn add(&mut self, value: f64) -> Result<(), Error> {
        let next = finite(self.value + value, "sum")?;
        let correction = if self.value.abs() >= value.abs() {
            (self.value - next) + value
        } else {
            (value - next) + self.value
        };
        self.correction = finite(self.correction + correction, "sum correction")?;
        self.value = next;
        self.get()?;
        Ok(())
    }
    pub(crate) fn get(self) -> Result<f64, Error> {
        finite(self.value + self.correction, "sum output")
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Limits {
    pub(crate) continuity: f64,
    pub(crate) closure: f64,
    pub(crate) absolute_defect: f64,
    pub(crate) absolute_correction: f64,
    pub(crate) numerical_growth: f64,
    pub(crate) numerical_loss: f64,
}

impl Limits {
    pub(crate) fn from_energy(energy: f64) -> Self {
        Self {
            continuity: 1e-10 * energy,
            closure: 1e-9 * energy,
            absolute_defect: 1e-8 * energy,
            absolute_correction: 1e-8 * energy,
            numerical_growth: 1e-10 * energy,
            numerical_loss: 0.5 * energy,
        }
    }
    fn validate(self) -> Result<(), Error> {
        if [
            self.continuity,
            self.closure,
            self.absolute_defect,
            self.absolute_correction,
            self.numerical_growth,
            self.numerical_loss,
        ]
        .into_iter()
        .all(|x| x.is_finite() && x >= 0.0)
        {
            Ok(())
        } else {
            Err(Error::Limits)
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub(crate) struct Totals {
    pub(crate) upwind: f64,
    pub(crate) forward_euler: f64,
    pub(crate) backward_euler: f64,
    pub(crate) physical: f64,
    pub(crate) divergence: f64,
    pub(crate) predictor_residual: f64,
    pub(crate) stokes_residual: f64,
    pub(crate) pressure: f64,
    pub(crate) external: f64,
    pub(crate) defect: f64,
    pub(crate) absolute_defect: f64,
    pub(crate) absolute_correction: f64,
    pub(crate) numerical: f64,
    pub(crate) correction: f64,
    pub(crate) closure: f64,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Ledger {
    pub(crate) initial_energy: f64,
    pub(crate) energy: f64,
    pub(crate) time: f64,
    pub(crate) steps: u64,
    pub(crate) operations: u64,
    pub(crate) peak_workspace: usize,
    pub(crate) maximum_cfl: f64,
    pub(crate) maximum_momentum: f64,
    pub(crate) maximum_divergence: f64,
    pub(crate) maximum_drift: f64,
    pub(crate) maximum_source_energy_discrepancy: f64,
    pub(crate) last_work: MomentumTransport3Work,
    sums: [Sum; 12],
    pub(crate) totals: Totals,
}

impl Ledger {
    pub(crate) fn new(energy: f64) -> Result<Self, Error> {
        if !energy.is_finite() || energy <= 0.0 {
            return Err(Error::InitialEnergy);
        }
        let zero = MomentumTransport3Work {
            source_energy: energy,
            predictor_energy: energy,
            energy,
            advection_energy_change: 0.0,
            upwind_dissipation: 0.0,
            divergence_work: 0.0,
            forward_euler_correction: 0.0,
            predictor_residual_work: 0.0,
            advection_defect: 0.0,
            temporal_dissipation: 0.0,
            viscous_dissipation: 0.0,
            external_work: 0.0,
            stokes_residual_work: 0.0,
            pressure_work: 0.0,
            defect: 0.0,
        };
        Ok(Self {
            initial_energy: energy,
            energy,
            time: 0.0,
            steps: 0,
            operations: 0,
            peak_workspace: 0,
            maximum_cfl: 0.0,
            maximum_momentum: 0.0,
            maximum_divergence: 0.0,
            maximum_drift: 0.0,
            maximum_source_energy_discrepancy: 0.0,
            last_work: zero,
            sums: [Sum::default(); 12],
            totals: Totals::default(),
        })
    }

    /// Pure prospective value: callers may install it only after its matching
    /// preparation commits. Every failure leaves the original ledger intact.
    pub(crate) fn append(
        self,
        receipt: &MomentumTransport3Receipt<'_>,
        limits: Limits,
    ) -> Result<Self, Error> {
        limits.validate()?;
        if receipt.step() != self.steps.checked_add(1).ok_or(Error::Count)?
            || receipt.source_time().to_bits() != self.time.to_bits()
        {
            return Err(Error::Continuity("step/time"));
        }
        let w = receipt.diagnostics().work();
        let discrepancy = (w.source_energy - self.energy).abs();
        gate("source energy continuity", discrepancy, limits.continuity)?;
        if receipt
            .external_force()
            .as_slice()
            .iter()
            .any(|x| *x != 0.0)
            || w.external_work != 0.0
        {
            return Err(Error::ExternalForce);
        }
        let mut next = self;
        for (sum, value) in next.sums.iter_mut().zip([
            w.upwind_dissipation,
            w.forward_euler_correction,
            w.temporal_dissipation,
            finite(
                receipt.timestep() * w.viscous_dissipation,
                "integrated physical loss",
            )?,
            w.divergence_work,
            w.predictor_residual_work,
            w.stokes_residual_work,
            w.pressure_work,
            w.external_work,
            w.defect,
            w.defect.abs(),
            finite(
                w.divergence_work.abs()
                    + w.predictor_residual_work.abs()
                    + w.stokes_residual_work.abs()
                    + w.pressure_work.abs(),
                "absolute correction",
            )?,
        ]) {
            sum.add(value)?;
        }
        let mut values = [0.0; 12];
        for (out, sum) in values.iter_mut().zip(next.sums) {
            *out = sum.get()?;
        }
        let numerical = finite(values[0] - values[1] + values[2], "numerical damping")?;
        let correction = finite(
            values[4] - values[5] - values[6] - values[7],
            "signed correction",
        )?;
        let mut closure = Sum::default();
        for x in [
            w.energy,
            -self.initial_energy,
            numerical,
            values[3],
            correction,
            -values[8],
            -values[9],
        ] {
            closure.add(x)?;
        }
        let closure = closure.get()?;
        gate("trajectory closure", closure.abs(), limits.closure)?;
        gate(
            "absolute accumulated defect",
            values[10],
            limits.absolute_defect,
        )?;
        gate(
            "absolute accumulated correction",
            values[11],
            limits.absolute_correction,
        )?;
        gate(
            "numerical growth",
            (-numerical).max(0.0),
            limits.numerical_growth,
        )?;
        gate("numerical loss", numerical.max(0.0), limits.numerical_loss)?;
        next.totals = Totals {
            upwind: values[0],
            forward_euler: values[1],
            backward_euler: values[2],
            physical: values[3],
            divergence: values[4],
            predictor_residual: values[5],
            stokes_residual: values[6],
            pressure: values[7],
            external: values[8],
            defect: values[9],
            absolute_defect: values[10],
            absolute_correction: values[11],
            numerical,
            correction,
            closure,
        };
        next.energy = w.energy;
        next.time = receipt.endpoint_time();
        next.steps = receipt.step();
        next.last_work = w;
        next.operations = self
            .operations
            .checked_add(receipt.operations())
            .ok_or(Error::Count)?;
        next.peak_workspace = self.peak_workspace.max(receipt.workspace_values());
        next.maximum_cfl = self.maximum_cfl.max(receipt.maximum_cfl());
        next.maximum_momentum = self
            .maximum_momentum
            .max(super::maximum(receipt.diagnostics().momentum_residual()));
        next.maximum_divergence = self
            .maximum_divergence
            .max(receipt.diagnostics().linear().maximum_divergence());
        next.maximum_drift = self
            .maximum_drift
            .max(super::maximum(&receipt.diagnostics().momentum_drift()));
        next.maximum_source_energy_discrepancy =
            self.maximum_source_energy_discrepancy.max(discrepancy);
        Ok(next)
    }
}

fn gate(quantity: &'static str, actual: f64, limit: f64) -> Result<(), Error> {
    if !actual.is_finite() {
        return Err(Error::Arithmetic(quantity));
    }
    if actual > limit {
        Err(Error::LedgerLimit {
            quantity,
            actual,
            limit,
        })
    } else {
        Ok(())
    }
}
