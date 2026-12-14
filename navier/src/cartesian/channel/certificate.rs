//! A bounded exact-rational checker for one nominal coupled channel step.
//!
//! Binary64 samples denote exact dyadics. Coefficients are reconstructed from
//! the original lengths, viscosity and timestep, independently of stored rates.
//! Bounds concern velocity and kinematic pressure RMS for the actual retained
//! inputs. Checking never installs a candidate or advances physical history.

use std::cmp::Ordering;

use num_rational::BigRational as Q;

use super::{Channel2, ChannelVelocity};
use crate::cartesian::Axis;

mod arithmetic;
use arithmetic::{Arithmetic, integer, scratch};

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ChannelCheckError {
    #[error("channel step fields have different channel owners")]
    Owner,
    #[error("channel step field has an incompatible shape")]
    Shape,
    #[error("channel timestep or RMS tolerance is invalid")]
    Parameter,
    #[error("channel checker dimension or scratch-entry limit exceeded")]
    StorageLimit,
    #[error("channel checker integer limit exceeded before arithmetic")]
    IntegerLimit,
    #[error("channel checker rational-operation allowance exhausted")]
    Work,
    #[error("channel checker encountered a nonfinite input")]
    Nonfinite,
    #[error("channel checker scratch allocation failed")]
    Allocation,
    #[error("channel checker arithmetic invariant failed")]
    Arithmetic,
}

/// Predeclared dimension, resident rational-entry and transient integer limits.
/// These bound representation and work; they are not allocator/RSS or CPU limits.
#[derive(Debug, Clone, Copy)]
pub struct ChannelCheckLimits {
    pub cells: usize,
    pub faces: usize,
    pub rational_entries: usize,
    pub integer_bits: u64,
}

/// Charges one unit per decode, rational arithmetic operation or comparison.
/// Integer cost also depends on the admitted bit limit. No solver is called.
#[derive(Debug)]
pub struct ChannelCheckBudget {
    remaining: u64,
}

impl ChannelCheckBudget {
    pub fn new(operations: u64) -> Self {
        Self {
            remaining: operations,
        }
    }
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
    fn charge(&mut self) -> Result<(), ChannelCheckError> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(ChannelCheckError::Work)?;
        Ok(())
    }
}

/// The actual immutable one- or two-step source history, in existing face order.
#[derive(Debug, Clone, Copy)]
pub enum ChannelHistory<'a> {
    BackwardEuler {
        previous: &'a ChannelVelocity<'a>,
    },
    Bdf2 {
        previous: &'a ChannelVelocity<'a>,
        older: &'a ChannelVelocity<'a>,
    },
}

/// Immutable inputs for one exact nominal finite-model coupled channel step.
///
/// Finite binary64 words denote exact dyadics. The reference uses the channel's
/// original lengths and viscosity, the supplied timestep, and precisely the
/// retained BE/BDF2 history and force. Nominal spacings and diffusion coefficients
/// are recomputed; rounded stored rates do not define this reference.
/// Kinematic endpoint pressure is cell ordered, in m²/s², rather than a
/// projection potential. Its mean is charged without centering the input.
///
/// Borrowing and channel-owner checks bind the actual inputs; they do not
/// authenticate their physical provenance, history initialization or time spacing.
/// See [ChannelCheckConclusion] for decision meaning and [ChannelStepCertificate]
/// for the coercivity and implementation-correspondence limits. Checking has no
/// application or installation effect and does not advance history.
///
/// # Example
///
/// Select tolerances and resource limits before checking, handle all numerical
/// conclusions, and report a refused optional witness even when scalar checking
/// completed. The application retains responsibility for any state transition.
///
/// ```
/// use navier::cartesian::{
///     Channel2, ChannelCheckBudget, ChannelCheckConclusion, ChannelCheckLimits,
///     ChannelHistory, ChannelStep, GridLimits,
/// };
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// let velocity_rms = 1e-6; // m/s
/// let pressure_rms = 1e-6; // m²/s²
/// let limits = ChannelCheckLimits {
///     cells: 3, faces: 3, rational_entries: 188, integer_bits: 4096,
/// };
/// let mut budget = ChannelCheckBudget::new(10_000);
/// let channel = Channel2::new(
///     [3, 1], [1.0, 1.0], 0.25, GridLimits { cells: 3, faces: 3 },
/// )?;
/// let candidate = channel.velocity(vec![0.0; 3])?;
/// let previous = channel.velocity(vec![0.0; 3])?;
/// let pressure = [0.0; 3];
/// let force = [0.0; 3];
/// let target = ChannelStep::new(
///     &candidate, &pressure, ChannelHistory::BackwardEuler { previous: &previous },
///     &force, 0.5,
/// )?;
/// let inverse_guess = [0.0; 3]; // untrusted optional H-inverse witness
/// let receipt = target.check(
///     velocity_rms, pressure_rms, limits, &mut budget, Some(&inverse_guess),
/// )?;
/// if let Some(reason) = receipt.witness_refusal() {
///     eprintln!(
///         "Witness refused ({reason}); scalar decision retained; {} operations spent",
///         receipt.operations(),
///     );
/// }
/// match receipt.conclusion() {
///     ChannelCheckConclusion::Accepted => println!("Nominal finite-step bounds met"),
///     ChannelCheckConclusion::Inconclusive => println!("Sufficient bounds did not close"),
///     ChannelCheckConclusion::ProvedPressureMeanViolation => {
///         println!("Pressure mean alone exceeds the ordinary-pressure tolerance");
///     }
/// }
/// # Ok(())
/// # }
/// ```
#[derive(Debug)]
pub struct ChannelStep<'a> {
    velocity: &'a ChannelVelocity<'a>,
    pressure: &'a [f64],
    history: ChannelHistory<'a>,
    force: &'a [f64],
    timestep: f64,
}

/// Completed numerical decision for a [ChannelStepCertificate]'s nominal target.
///
/// This standalone enum carries no input binding or evidence. Obtain it from
/// [ChannelStepCertificate::conclusion] and retain that receipt. See [ChannelStep]
/// for an example that handles the decision and optional witness refusal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelCheckConclusion {
    /// Checked sufficient gates bound both ordinary velocity and endpoint
    /// kinematic-pressure RMS error against the exact nominal finite-model step.
    /// The reference pressure has zero mean; the candidate's mean is included.
    ///
    /// Bounds are internally derived from exact residuals and, when completed,
    /// an independently checked momentum witness. Their error interpretation
    /// requires the stated uniform channel model's H and zero-mean Schur
    /// coercivity bounds; see [ChannelStepCertificate]. The general concrete-grid
    /// correspondence and whole-checker Rust/Lean correspondence are not proved.
    /// This is no continuum or global temporal-accuracy certificate and has no
    /// application or installation effect.
    Accepted,
    /// At least one sufficient upper-bound gate failed. This does not prove that
    /// the actual nominal error exceeds either tolerance or that a candidate is
    /// physically invalid. Source/arithmetic refusal is a separate `Err` from
    /// [ChannelStep::check]; optional witness refusal can retain a scalar decision.
    Inconclusive,
    /// The exact retained pressure mean m satisfies m² > pressure_tolerance².
    /// Ordinary endpoint-pressure RMS error to any zero-mean reference therefore
    /// strictly exceeds that tolerance, independently of the momentum defect.
    /// This disproves that ordinary-pressure tolerance claim, not a claim about
    /// projected pressure, continuum accuracy or the physical input provenance.
    /// The input pressure and its gauge are unchanged.
    ProvedPressureMeanViolation,
}

/// Privately constructed evidence for a completed exact nominal [ChannelStep].
///
/// All retained scalars and vectors have exact rational meanings. Energies use
/// RMS denominator N = cells for both velocity and pressure, including all stored
/// U and V faces. With nominal H = αI + K and S = G* H⁻¹ G on zero-mean pressure,
/// the scalar bounds are A² = (r·r/N)/h₀ and B² = (d·d/N)/s₀. The checker derives
/// h₀ and s₀ from the channel geometry and temporal coefficient; no caller-supplied
/// error magnitude is trusted. A completed [ChannelMomentumWitness] can reduce A².
///
/// # Assurance limits
///
/// Interpreting the sufficient gates as ordinary finite-model RMS error bounds
/// requires H ≥ h₀I and S ≥ s₀I on the stated uniform channel's zero-mean pressure
/// space, plus the complete-pair residual bound. Conditional algebra is proved in
/// Lean; the general concrete-grid coercivity correspondence and whole-checker
/// Rust/Lean correspondence remain separate obligations.
/// This receipt does not certify continuum accuracy, temporal truncation error
/// or global trajectory accuracy, and has no application or installation effect.
///
/// The borrowed [Self::target] binds the actual candidate, history and forcing;
/// it does not authenticate physical provenance or certify earlier history.
/// Construction is private, and no method installs a candidate or advances
/// history. [Self::witness_refusal] retains a completed scalar result together
/// with the optional refusal; already spent work is not refunded. See
/// [ChannelCheckConclusion] for all outcomes and [ChannelStep] for a usage example.
#[derive(Debug)]
pub struct ChannelStepCertificate<'a> {
    target: &'a ChannelStep<'a>,
    evidence: ChannelStepEvidence,
}

/// Owned numerical evidence for one completed nominal channel check.
///
/// This data alone carries no target binding or installation authority. A
/// [ChannelStepCertificate] binds it to borrowed inputs; complete-step owners
/// retain it alongside their immutable candidate, source and forcing. Its error
/// interpretation has the conditional finite-model scope and correspondence
/// limits documented on [ChannelStepCertificate]. Construction is private.
#[derive(Debug)]
pub struct ChannelStepEvidence {
    conclusion: ChannelCheckConclusion,
    momentum_residual: Vec<Q>,
    divergence: Vec<Q>,
    pressure_mean: Q,
    h_lower: Q,
    s_lower: Q,
    momentum_energy_upper: Q,
    divergence_energy_upper: Q,
    velocity_tolerance: Q,
    pressure_tolerance: Q,
    witness: Option<ChannelMomentumWitness>,
    witness_refusal: Option<ChannelCheckError>,
    operations: u64,
    rational_entry_bound: usize,
}

/// Completed independent check of an untrusted nominal H-inverse guess x.
///
/// For the parent [ChannelStepCertificate]'s exact residual r and N = cells,
/// [Self::functional] is the signed F = (2r·x - x·Hx)/N, [Self::tail_upper] is
/// R = ‖r - Hx‖²/(Nh₀), and [Self::energy_upper] is the complete F + R.
/// The checker evaluates Hx itself; no solver-reported magnitude is trusted and
/// a negative F is not clipped. Only a completed nonnegative F + R is considered;
/// the parent uses its minimum with the scalar momentum bound. B² is unchanged.
///
/// The upper-bound interpretation requires the nominal H ≥ h₀I coercivity
/// premise described in [ChannelStepCertificate]. General concrete-grid and
/// whole-checker Rust/Lean correspondence are not proved. This witness does not
/// certify continuum or global temporal accuracy and has no application or
/// installation effect. An optional refusal yields no witness object, retains
/// the scalar decision in [ChannelStepCertificate::witness_refusal], and leaves
/// already spent work charged. See [ChannelStep] for a decision-handling example.
#[derive(Debug)]
pub struct ChannelMomentumWitness {
    values: Vec<Q>,
    functional: Q,
    tail_upper: Q,
    energy_upper: Q,
    operations: u64,
}

impl ChannelStepCertificate<'_> {
    /// The immutable target binds the actual candidate, history and forcing.
    /// It does not authenticate physical provenance or certify earlier history.
    pub fn target(&self) -> &ChannelStep<'_> {
        self.target
    }
    /// The completed finite-model decision; it has no installation effect.
    /// Retain this receipt for its bound target and [ChannelCheckConclusion] scope.
    pub fn conclusion(&self) -> ChannelCheckConclusion {
        self.evidence.conclusion()
    }
    pub fn momentum_residual(&self) -> &[Q] {
        self.evidence.momentum_residual()
    }
    pub fn divergence(&self) -> &[Q] {
        self.evidence.divergence()
    }
    pub fn pressure_mean(&self) -> &Q {
        self.evidence.pressure_mean()
    }
    pub fn h_lower(&self) -> &Q {
        self.evidence.h_lower()
    }
    pub fn s_lower(&self) -> &Q {
        self.evidence.s_lower()
    }
    /// Effective A²: the scalar bound or the smaller completed witness bound.
    /// Its error interpretation has the coercivity premises of this receipt.
    pub fn momentum_energy_upper(&self) -> &Q {
        self.evidence.momentum_energy_upper()
    }
    /// Internally derived B² = (d·d/N)/s₀ for the zero-mean Schur error bound.
    pub fn divergence_energy_upper(&self) -> &Q {
        self.evidence.divergence_energy_upper()
    }
    pub fn velocity_tolerance(&self) -> &Q {
        self.evidence.velocity_tolerance()
    }
    pub fn pressure_tolerance(&self) -> &Q {
        self.evidence.pressure_tolerance()
    }
    pub fn witness(&self) -> Option<&ChannelMomentumWitness> {
        self.evidence.witness()
    }
    /// Optional witness refusal after scalar checking completed. The scalar
    /// decision and evidence remain available; already spent work stays charged.
    /// This is distinct from source/scalar refusal returned by [ChannelStep::check].
    pub fn witness_refusal(&self) -> Option<&ChannelCheckError> {
        self.evidence.witness_refusal()
    }
    /// Total charged operations, including an optional attempt that was refused.
    pub fn operations(&self) -> u64 {
        self.evidence.operations()
    }
    pub fn rational_entry_bound(&self) -> usize {
        self.evidence.rational_entry_bound()
    }

    pub(super) fn into_evidence(self) -> ChannelStepEvidence {
        self.evidence
    }
}

impl ChannelStepEvidence {
    pub fn conclusion(&self) -> ChannelCheckConclusion {
        self.conclusion
    }
    pub fn momentum_residual(&self) -> &[Q] {
        &self.momentum_residual
    }
    pub fn divergence(&self) -> &[Q] {
        &self.divergence
    }
    pub fn pressure_mean(&self) -> &Q {
        &self.pressure_mean
    }
    pub fn h_lower(&self) -> &Q {
        &self.h_lower
    }
    pub fn s_lower(&self) -> &Q {
        &self.s_lower
    }
    /// Effective A², with the coercivity premises of [ChannelStepCertificate].
    pub fn momentum_energy_upper(&self) -> &Q {
        &self.momentum_energy_upper
    }
    /// Internally derived B², with the premises of [ChannelStepCertificate].
    pub fn divergence_energy_upper(&self) -> &Q {
        &self.divergence_energy_upper
    }
    pub fn velocity_tolerance(&self) -> &Q {
        &self.velocity_tolerance
    }
    pub fn pressure_tolerance(&self) -> &Q {
        &self.pressure_tolerance
    }
    pub fn witness(&self) -> Option<&ChannelMomentumWitness> {
        self.witness.as_ref()
    }
    pub fn witness_refusal(&self) -> Option<&ChannelCheckError> {
        self.witness_refusal.as_ref()
    }
    /// Includes work charged by an optional witness attempt that was refused.
    pub fn operations(&self) -> u64 {
        self.operations
    }
    pub fn rational_entry_bound(&self) -> usize {
        self.rational_entry_bound
    }
}

impl ChannelMomentumWitness {
    pub fn values(&self) -> &[Q] {
        &self.values
    }
    /// Signed F; this value alone is not an upper bound.
    pub fn functional(&self) -> &Q {
        &self.functional
    }
    /// Independently checked R, conditional on the nominal H coercivity bound.
    pub fn tail_upper(&self) -> &Q {
        &self.tail_upper
    }
    /// Completed nonnegative F + R before the parent minimizes with its baseline.
    pub fn energy_upper(&self) -> &Q {
        &self.energy_upper
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
}

impl<'a> ChannelStep<'a> {
    /// Bind immutable inputs, requiring matching channel owners and field shapes
    /// and a positive finite timestep in seconds. Force is face ordered in m/s².
    /// Pressure/force word finiteness is checked by [Self::check]. Input binding
    /// does not authenticate physical provenance or the BE/BDF2 history spacing.
    pub fn new(
        velocity: &'a ChannelVelocity<'a>,
        pressure: &'a [f64],
        history: ChannelHistory<'a>,
        force: &'a [f64],
        timestep: f64,
    ) -> Result<Self, ChannelCheckError> {
        let channel = velocity.channel();
        let previous = match history {
            ChannelHistory::BackwardEuler { previous } => previous,
            ChannelHistory::Bdf2 { previous, older } => {
                if !std::ptr::eq(channel, older.channel()) {
                    return Err(ChannelCheckError::Owner);
                }
                previous
            }
        };
        if !std::ptr::eq(channel, previous.channel()) {
            return Err(ChannelCheckError::Owner);
        }
        if pressure.len() != channel.grid().cells() || force.len() != velocity.as_slice().len() {
            return Err(ChannelCheckError::Shape);
        }
        if !timestep.is_finite() || timestep <= 0.0 {
            return Err(ChannelCheckError::Parameter);
        }
        Ok(Self {
            velocity,
            pressure,
            history,
            force,
            timestep,
        })
    }

    pub fn velocity(&self) -> &ChannelVelocity<'a> {
        self.velocity
    }
    pub fn pressure(&self) -> &[f64] {
        self.pressure
    }
    pub fn history(&self) -> ChannelHistory<'a> {
        self.history
    }
    pub fn force(&self) -> &[f64] {
        self.force
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }

    /// Independently check the exact nominal finite-model stencil, scalar bounds
    /// and optionally one untrusted H-inverse vector. Select nonnegative finite
    /// tolerances before this call, in m/s and m²/s² RMS. No input is installed.
    ///
    /// [ChannelCheckConclusion::Accepted] has the finite-model coercivity premises
    /// and correspondence limits stated on [ChannelStepCertificate]; it does not
    /// certify continuum or global temporal accuracy. Failure of a sufficient
    /// upper-bound gate is [ChannelCheckConclusion::Inconclusive], not proved bad.
    /// See [ChannelStep] for a complete example.
    ///
    /// # Refusals and work
    ///
    /// Source/scalar refusal returns `Err` without a partial receipt. An optional
    /// witness refusal preserves the completed scalar receipt and is recorded by
    /// [ChannelStepCertificate::witness_refusal]. In either case already charged
    /// work remains spent. [ChannelCheckLimits] bounds representation size and
    /// [ChannelCheckBudget] counts operations, without an RSS or CPU-time promise;
    /// BigInt internal allocator failure is not a recoverable checker refusal.
    pub fn check(
        &self,
        velocity_rms: f64,
        pressure_rms: f64,
        limits: ChannelCheckLimits,
        budget: &mut ChannelCheckBudget,
        momentum_witness: Option<&[f64]>,
    ) -> Result<ChannelStepCertificate<'_>, ChannelCheckError> {
        if [velocity_rms, pressure_rms]
            .into_iter()
            .any(|x| !x.is_finite() || x < 0.0)
        {
            return Err(ChannelCheckError::Parameter);
        }
        let channel = self.velocity.channel();
        let cells = channel.grid().cells();
        let faces = self.velocity.as_slice().len();
        // Covers all live arrays, scalar registers and arithmetic temporaries;
        // immutable borrowed binary64 inputs are additional source storage.
        let entries = faces
            .checked_mul(16)
            .and_then(|x| cells.checked_mul(4).and_then(|y| x.checked_add(y)))
            .and_then(|x| x.checked_add(128))
            .ok_or(ChannelCheckError::StorageLimit)?;
        if cells > limits.cells || faces > limits.faces || entries > limits.rational_entries {
            return Err(ChannelCheckError::StorageLimit);
        }
        if !(64..=32768).contains(&limits.integer_bits) {
            return Err(ChannelCheckError::IntegerLimit);
        }
        let before = budget.remaining();
        let mut a = Arithmetic {
            budget,
            bits: limits.integer_bits,
        };
        let st = Stencil::new(channel, self.timestep, self.history, &mut a)?;
        let u = a.words(self.velocity.as_slice())?;
        let p = a.words(self.pressure)?;
        let f = a.words(self.force)?;
        let (previous, older) = match self.history {
            ChannelHistory::BackwardEuler { previous } => (previous, None),
            ChannelHistory::Bdf2 { previous, older } => (previous, Some(older)),
        };
        let un = a.words(previous.as_slice())?;
        let old = older.map(|x| a.words(x.as_slice())).transpose()?;
        let ku = st.diffusion(&u, &mut a)?;
        let mut r = scratch(faces)?;
        let mut d = scratch(cells)?;
        d.resize(cells, integer(0));
        for (i, face) in channel.grid().faces().enumerate() {
            let delta = a.sub(&u[i], &un[i])?;
            let mass = if let Some(old) = &old {
                let first = a.mul(&integer(3), &delta)?;
                let second = a.sub(&un[i], &old[i])?;
                let numerator = a.sub(&first, &second)?;
                a.div(&numerator, &st.two_k)?
            } else {
                a.div(&delta, &st.k)?
            };
            let pd = a.sub(&p[face.head()], &p[face.tail()])?;
            let coefficient = &st.inverse[face.axis().index()];
            let gp = a.mul(&pd, coefficient)?;
            let viscous_mass = a.add(&mass, &ku[i])?;
            let momentum = a.add(&viscous_mass, &gp)?;
            r.push(a.sub(&momentum, &f[i])?);
            let flux = a.mul(&u[i], coefficient)?;
            d[face.tail()] = a.add(&d[face.tail()], &flux)?;
            d[face.head()] = a.sub(&d[face.head()], &flux)?;
        }
        let sum_d = a.sum(&d)?;
        if a.cmp(&sum_d, &integer(0))? != Ordering::Equal {
            return Err(ChannelCheckError::Arithmetic);
        }
        let count = integer(cells);
        let sum_p = a.sum(&p)?;
        let mean = a.div(&sum_p, &count)?;
        let rr = a.dot(&r, &r)?;
        let dd = a.dot(&d, &d)?;
        let rr = a.div(&rr, &count)?;
        let dd = a.div(&dd, &count)?;
        let mut a2 = a.div(&rr, &st.h0)?;
        let b2 = a.div(&dd, &st.s)?;
        let eu = a.word(velocity_rms)?;
        let ep = a.word(pressure_rms)?;
        let mut conclusion = decide([&a2, &b2], &mean, [&st.h0, &st.s], [&eu, &ep], &mut a)?;
        let mut witness_refusal = None;
        let witness = if let Some(x) = momentum_witness {
            match (|| {
                if x.len() != faces {
                    return Err(ChannelCheckError::Shape);
                }
                let start = a.budget.remaining();
                let x = a.words(x)?;
                let mut hx = st.diffusion(&x, &mut a)?;
                let mut tail = integer(0);
                for ((hx, x), residual) in hx.iter_mut().zip(&x).zip(&r) {
                    let mass = a.mul(&st.alpha, x)?;
                    *hx = a.add(hx, &mass)?;
                    let remainder = a.sub(residual, hx)?;
                    let square = a.mul(&remainder, &remainder)?;
                    tail = a.add(&tail, &square)?;
                }
                let tail = a.div(&tail, &count)?;
                let tail = a.div(&tail, &st.h0)?;
                let linear = a.dot(&r, &x)?;
                let linear = a.mul(&integer(2), &linear)?;
                let energy = a.dot(&x, &hx)?;
                let functional = a.sub(&linear, &energy)?;
                let functional = a.div(&functional, &count)?;
                let upper = a.add(&functional, &tail)?;
                if a.cmp(&upper, &integer(0))? == Ordering::Less {
                    return Err(ChannelCheckError::Arithmetic);
                }
                let best = if a.cmp(&upper, &a2)? == Ordering::Less {
                    &upper
                } else {
                    &a2
                };
                let decision = decide([best, &b2], &mean, [&st.h0, &st.s], [&eu, &ep], &mut a)?;
                Ok((
                    best.clone(),
                    decision,
                    ChannelMomentumWitness {
                        values: x,
                        functional,
                        tail_upper: tail,
                        energy_upper: upper,
                        operations: start - a.budget.remaining(),
                    },
                ))
            })() {
                Ok((best, decision, witness)) => {
                    a2 = best;
                    conclusion = decision;
                    Some(witness)
                }
                Err(error) => {
                    witness_refusal = Some(error);
                    None
                }
            }
        } else {
            None
        };
        Ok(ChannelStepCertificate {
            target: self,
            evidence: ChannelStepEvidence {
                conclusion,
                momentum_residual: r,
                divergence: d,
                pressure_mean: mean,
                h_lower: st.h0,
                s_lower: st.s,
                momentum_energy_upper: a2,
                divergence_energy_upper: b2,
                velocity_tolerance: eu,
                pressure_tolerance: ep,
                witness,
                witness_refusal,
                operations: before - a.budget.remaining(),
                rational_entry_bound: entries,
            },
        })
    }
}

fn decide(
    energies: [&Q; 2],
    mean: &Q,
    lower: [&Q; 2],
    tolerances: [&Q; 2],
    a: &mut Arithmetic<'_>,
) -> Result<ChannelCheckConclusion, ChannelCheckError> {
    let [a2, b2] = energies;
    let [h, s] = lower;
    let [eu, ep] = tolerances;
    let eu2 = a.mul(eu, eu)?;
    let ep2 = a.mul(ep, ep)?;
    let mean2 = a.mul(mean, mean)?;
    let sum_energy = a.add(a2, b2)?;
    let velocity_rhs = a.mul(h, &eu2)?;
    let velocity_ok = a.cmp(&sum_energy, &velocity_rhs)? != Ordering::Greater;
    let mean_violation = a.cmp(&mean2, &ep2)? == Ordering::Greater;
    let remaining_pressure = a.sub(&ep2, &mean2)?;
    let pressure_rhs = a.mul(s, &remaining_pressure)?;
    let margin = a.sub(&pressure_rhs, &sum_energy)?;
    let nonnegative = a.cmp(&margin, &integer(0))? != Ordering::Less;
    let pressure_ok = if nonnegative {
        let square = a.mul(&margin, &margin)?;
        let cross = a.mul(a2, b2)?;
        let cross = a.mul(&integer(4), &cross)?;
        a.cmp(&cross, &square)? != Ordering::Greater
    } else {
        false
    };
    Ok(if mean_violation {
        ChannelCheckConclusion::ProvedPressureMeanViolation
    } else if velocity_ok && pressure_ok {
        ChannelCheckConclusion::Accepted
    } else {
        ChannelCheckConclusion::Inconclusive
    })
}

struct Stencil<'a> {
    channel: &'a Channel2,
    inverse: [Q; 2],
    rates: [Q; 2],
    alpha: Q,
    k: Q,
    two_k: Q,
    h0: Q,
    s: Q,
}

impl<'a> Stencil<'a> {
    fn new(
        channel: &'a Channel2,
        timestep: f64,
        history: ChannelHistory<'_>,
        a: &mut Arithmetic<'_>,
    ) -> Result<Self, ChannelCheckError> {
        let [nx, ny] = channel.grid().shape();
        let [l, h] = channel.lengths();
        let l = a.word(l)?;
        let h = a.word(h)?;
        let nu = a.word(channel.viscosity())?;
        let k = a.word(timestep)?;
        let two_k = a.mul(&integer(2), &k)?;
        let alpha = match history {
            ChannelHistory::BackwardEuler { .. } => a.div(&integer(1), &k)?,
            ChannelHistory::Bdf2 { .. } => a.div(&integer(3), &two_k)?,
        };
        let inverse = [a.div(&integer(nx), &l)?, a.div(&integer(ny), &h)?];
        let mut rates = [integer(0), integer(0)];
        for (rate, spacing) in rates.iter_mut().zip(&inverse) {
            let square = a.mul(spacing, spacing)?;
            *rate = a.mul(&nu, &square)?;
        }
        let h2 = a.mul(&h, &h)?;
        let l2 = a.mul(&l, &l)?;
        let wall = a.mul(&integer(4), &nu)?;
        let wall = a.div(&wall, &h2)?;
        let h0 = a.add(&alpha, &wall)?;
        let rates_sum = a.add(&rates[0], &rates[1])?;
        let rates_max = a.mul(&integer(4), &rates_sum)?;
        let hmax = a.add(&alpha, &rates_max)?;
        let mut lambda = a.div(&integer(16), &l2)?;
        if ny > 1 {
            let transverse = a.div(&integer(4), &h2)?;
            if a.cmp(&transverse, &lambda)? == Ordering::Less {
                lambda = transverse;
            }
        }
        let s = a.div(&lambda, &hmax)?;
        Ok(Self {
            channel,
            inverse,
            rates,
            alpha,
            k,
            two_k,
            h0,
            s,
        })
    }

    fn diffusion(&self, u: &[Q], a: &mut Arithmetic<'_>) -> Result<Vec<Q>, ChannelCheckError> {
        let [nx, ny] = self.channel.grid().shape();
        let mut out = scratch(u.len())?;
        for (index, face) in self.channel.grid().faces().enumerate() {
            let x = face.tail() % nx;
            let y = face.tail() / nx;
            let axis = face.axis();
            let rows = ny - usize::from(axis == Axis::Y);
            let at = |x, y| self.channel.index(axis, x, y);
            let left_x = if x == 0 { nx - 1 } else { x - 1 };
            let right_x = if x + 1 == nx { 0 } else { x + 1 };
            let left = a.sub(&u[index], &u[at(left_x, y)])?;
            let right = a.sub(&u[index], &u[at(right_x, y)])?;
            let xx = a.add(&left, &right)?;
            let ghost = if axis == Axis::X {
                a.sub(&integer(0), &u[index])?
            } else {
                integer(0)
            };
            let below = if y == 0 { &ghost } else { &u[at(x, y - 1)] };
            let above = if y + 1 == rows {
                &ghost
            } else {
                &u[at(x, y + 1)]
            };
            let lower = a.sub(&u[index], below)?;
            let upper = a.sub(&u[index], above)?;
            let yy = a.add(&lower, &upper)?;
            let xx = a.mul(&self.rates[0], &xx)?;
            let yy = a.mul(&self.rates[1], &yy)?;
            out.push(a.add(&xx, &yy)?);
        }
        Ok(out)
    }
}
