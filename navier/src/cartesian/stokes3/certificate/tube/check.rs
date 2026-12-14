//! Integration of the admitted tube and its gates.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::identity::ProblemId;
use super::super::verdict::SupplierEvidence;
use super::envelope::{self, CellForcing, CellRates, EnvelopeState};
use super::exponential::Exponential;
use super::{ConversionConstants, SuppliedConversion, TubeInputs, TubeSource, at_most, integer};
use std::cmp::Ordering;

/// One propagated cell with its guard's finite form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TailEnvelopeCell {
    guard: CertificateRational,
    lambda: CertificateRational,
    l2: [Dyadic; 2],
    base: Dyadic,
    child: Dyadic,
    quasi_static: Dyadic,
    slack: CertificateRational,
}

impl TailEnvelopeCell {
    /// `R_c`.
    pub fn guard(&self) -> &CertificateRational {
        &self.guard
    }
    /// `lambda_c = nu L_0^2 - S_c L_0 - H_c > 0`.
    pub fn lambda(&self) -> &CertificateRational {
        &self.lambda
    }
    /// Uppers of `D(t_c)` and `D(t_(c+1))`.
    pub fn l2(&self) -> [Dyadic; 2] {
        self.l2
    }
    /// Upper of `W(t_c)`.
    pub fn base(&self) -> Dyadic {
        self.base
    }
    /// Upper of `Y(t_c)`.
    pub fn child(&self) -> Dyadic {
        self.child
    }
    /// Upper of `F_(c, max)/lambda_c`.
    pub fn quasi_static(&self) -> Dyadic {
        self.quasi_static
    }
    /// `R_c - upper(C(L_0) max(D_c, D_(c+1)) + max(W(t_c), F_(c, max)/lambda_c))`,
    /// exact; the guard holds when it is positive.
    pub fn slack(&self) -> &CertificateRational {
        &self.slack
    }
}

/// What the envelopes certify about the data.
#[derive(Debug, Clone, PartialEq, Eq)]
#[expect(
    clippy::large_enum_variant,
    reason = "both variants are exact rationals"
)]
pub enum TubeRegion {
    /// One datum and one forcing at `(r_0, gamma)`.
    Point {
        l2: CertificateRational,
        forcing: CertificateRational,
    },
    /// `{(r, gamma) : gamma <= forcing_cap, r + slope gamma <= radius}`,
    /// run at `(radius, 0)`, residual at `forcing_cap`.
    Ball {
        radius: CertificateRational,
        forcing_cap: CertificateRational,
        slope: CertificateRational,
    },
}

/// The handoff quantities at `b`, all exact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandoffReport {
    l2: [Dyadic; 2],
    base: [Dyadic; 2],
    child: [Dyadic; 2],
    x_z: CertificateRational,
    d_z: CertificateRational,
    e_z: CertificateRational,
    threshold: CertificateRational,
    entry: CertificateRational,
    tail: Option<CertificateRational>,
    trap: CertificateRational,
    residual: CertificateRational,
}

impl HandoffReport {
    /// `[lower, upper]` of `D(b)`.
    pub fn l2(&self) -> [Dyadic; 2] {
        self.l2
    }
    /// `[lower, upper]` of `W(b)`.
    pub fn base(&self) -> [Dyadic; 2] {
        self.base
    }
    /// `[lower, upper]` of `Y_N(b)`.
    pub fn child(&self) -> [Dyadic; 2] {
        self.child
    }
    /// `x_z = C(N) delta_z`.
    pub fn x_z(&self) -> &CertificateRational {
        &self.x_z
    }
    /// The recorded `d_z`, or `upper(Y(b)) + j_tail`.
    pub fn d_z(&self) -> &CertificateRational {
        &self.d_z
    }
    /// `E_z = eta_1/(nu N^2) + E_res`.
    pub fn e_z(&self) -> &CertificateRational {
        &self.e_z
    }
    /// `R_z - J (2 S_z R_z + R_z^2)`.
    pub fn threshold(&self) -> &CertificateRational {
        &self.threshold
    }
    /// `delta_z - j - upper(D(b))`.
    pub fn entry_slack(&self) -> &CertificateRational {
        &self.entry
    }
    /// `d_z - upper(Y(b)) - j_tail` for a recorded `d_z`.
    pub fn tail_slack(&self) -> Option<&CertificateRational> {
        self.tail.as_ref()
    }
    /// `threshold - x_z - d_z - E_z`.
    pub fn trap_slack(&self) -> &CertificateRational {
        &self.trap
    }
    /// `alpha delta_z - eps_z - gamma`.
    pub fn residual_slack(&self) -> &CertificateRational {
        &self.residual
    }
}

/// A gate of the tube.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TubeGate {
    Residual,
    Guard { cell: usize },
    Entry,
    Tail,
    Trap,
}

/// The propagated envelopes and every slack, accepted or not. Built only by
/// [`TubeInputs::evaluate`]; boxed, since the operands are large.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TubeReport(Box<Report>);

#[derive(Debug, Clone, PartialEq, Eq)]
struct Report {
    problem: ProblemId,
    source: TubeSource,
    region: TubeRegion,
    conversion: SuppliedConversion,
    computed: ConversionConstants,
    cells: Vec<TailEnvelopeCell>,
    tightest: usize,
    handoff: HandoffReport,
}

impl TubeReport {
    pub fn problem(&self) -> &ProblemId {
        &self.0.problem
    }
    pub fn source(&self) -> &TubeSource {
        &self.0.source
    }
    pub fn region(&self) -> &TubeRegion {
        &self.0.region
    }
    /// The constants the envelopes used.
    pub fn conversion(&self) -> &SuppliedConversion {
        &self.0.conversion
    }
    /// Their computed uppers.
    pub fn computed(&self) -> &ConversionConstants {
        &self.0.computed
    }
    pub fn cells(&self) -> &[TailEnvelopeCell] {
        &self.0.cells
    }
    /// The first cell of least guard slack.
    pub fn tightest(&self) -> usize {
        self.0.tightest
    }
    pub fn handoff(&self) -> &HandoffReport {
        &self.0.handoff
    }

    /// The gate of least slack: residual, guard, entry, trap, first on ties.
    /// The tail is excluded, as it is zero by construction without a
    /// recorded `d_z`.
    pub fn binding(&self) -> Result<TubeGate, CertificateRefusal> {
        let (h, tightest) = (&self.0.handoff, self.0.tightest);
        let candidates = [
            (TubeGate::Residual, &h.residual),
            (
                TubeGate::Guard { cell: tightest },
                &self.0.cells[tightest].slack,
            ),
            (TubeGate::Entry, &h.entry),
            (TubeGate::Trap, &h.trap),
        ];
        let mut best = candidates[0];
        for candidate in &candidates[1..] {
            if candidate.1.compare(best.1)? == Ordering::Less {
                best = *candidate;
            }
        }
        Ok(best.0)
    }

    /// Refusals, in order: the residual (`TubeResidual`), the first cell whose
    /// guard slack is not positive (`TubeGuard`), the entry (`TubeEntry`), a
    /// recorded `d_z` below `Y(b) + j_tail` (`TubeTail`), the trap
    /// (`TubeTrap`).
    pub fn certify(self) -> Result<TubeCertificate, CertificateRefusal> {
        let zero = CertificateRational::zero();
        let h = &self.0.handoff;
        if h.residual.is_negative() {
            return Err(CertificateRefusal::TubeResidual);
        }
        for (cell, record) in self.0.cells.iter().enumerate() {
            if at_most(&record.slack, &zero)? {
                return Err(CertificateRefusal::TubeGuard { cell });
            }
        }
        if h.entry.is_negative() {
            return Err(CertificateRefusal::TubeEntry);
        }
        if h.tail
            .as_ref()
            .is_some_and(CertificateRational::is_negative)
        {
            return Err(CertificateRefusal::TubeTail);
        }
        if at_most(&h.trap, &zero)? {
            return Err(CertificateRefusal::TubeTrap);
        }
        let binding = self.binding()?;
        Ok(TubeCertificate {
            report: self,
            binding,
        })
    }
}

/// A tube whose every gate holds. Sealed: built only by
/// [`TubeReport::certify`] or [`check_tube`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TubeCertificate {
    report: TubeReport,
    binding: TubeGate,
}

impl TubeCertificate {
    pub fn report(&self) -> &TubeReport {
        &self.report
    }
    pub fn problem(&self) -> &ProblemId {
        &self.report.0.problem
    }
    pub fn region(&self) -> &TubeRegion {
        &self.report.0.region
    }
    /// The guard slack of `cell`, positive.
    pub fn guard_slack(&self, cell: usize) -> Option<&CertificateRational> {
        self.report.0.cells.get(cell).map(|c| &c.slack)
    }
    pub fn tightest(&self) -> usize {
        self.report.0.tightest
    }
    /// `[lower, upper]` of `Y_N(b)`.
    pub fn child_tail(&self) -> [Dyadic; 2] {
        self.report.0.handoff.child
    }
    pub fn d_z(&self) -> &CertificateRational {
        &self.report.0.handoff.d_z
    }
    pub fn trap_slack(&self) -> &CertificateRational {
        &self.report.0.handoff.trap
    }
    pub fn entry_slack(&self) -> &CertificateRational {
        &self.report.0.handoff.entry
    }
    pub fn residual_slack(&self) -> &CertificateRational {
        &self.report.0.handoff.residual
    }
    pub fn binding(&self) -> TubeGate {
        self.binding
    }
    /// `Conditional`: Theorem M′ and Theorem G are not authored, and the
    /// reference, the centre and `j` are premises.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

/// [`TubeInputs::evaluate`], then [`TubeReport::certify`].
pub fn check_tube(inputs: &TubeInputs) -> Result<TubeCertificate, CertificateRefusal> {
    inputs.evaluate()?.certify()
}

fn enclose(value: &CertificateRational) -> Result<Enclosure, CertificateRefusal> {
    Enclosure::from_rational(value)
}

fn pair(value: Enclosure) -> [Dyadic; 2] {
    [value.lower(), value.upper()]
}

/// The exact per-cell scalars, checked before integration.
#[derive(Clone)]
struct CellScalars {
    lambda: CertificateRational,
    load: CertificateRational,
    source: CertificateRational,
    child_level: CertificateRational,
    child_l2: CertificateRational,
    defect: CertificateRational,
}

/// The cell-independent enclosures of the run.
struct RunConstants {
    exponential: Exponential,
    mu: CertificateRational,
    inverse_rate: Enclosure,
    base_conversion: Enclosure,
    child_drift: Enclosure,
    child_square: Enclosure,
    child_tail: Enclosure,
}

/// The propagated cells, the first tightest and the state at `b`.
struct Run {
    cells: Vec<TailEnvelopeCell>,
    tightest: usize,
    end: EnvelopeState,
}

impl TubeInputs {
    /// Checks every cell's rate and cutoff conditions, then propagates the
    /// envelopes and forms every slack. Refusals before integration, in cell
    /// order: `lambda_c <= 0` (`TubeRate`), `2 nu L_0 < S_c + R_c` or
    /// `2 nu N < S_c + R_c` (`TubeCutoff`); then a forcing rate equal to a
    /// solved rate (`TubeResonance`) or exhausted arithmetic (`Capacity`).
    pub fn evaluate(&self) -> Result<TubeReport, CertificateRefusal> {
        let t = &*self.0;
        let p = &t.parameters;
        // The envelopes' gamma and the residual gate's.
        let (gamma, region) = match &p.ball {
            None => (
                p.forcing.l2.clone(),
                TubeRegion::Point {
                    l2: p.initial.l2.clone(),
                    forcing: p.forcing.l2.clone(),
                },
            ),
            Some(ball) => (
                CertificateRational::zero(),
                TubeRegion::Ball {
                    radius: p.initial.l2.clone(),
                    forcing_cap: p.forcing.l2.clone(),
                    slope: ball.slope.clone(),
                },
            ),
        };
        let scalars = self.scalars(&gamma)?;
        let run = self.propagate(&scalars, &self.run_constants()?)?;
        let handoff = self.handoff(run.end, &p.forcing.l2)?;
        Ok(TubeReport(Box::new(Report {
            problem: t.problem.clone(),
            source: t.source.clone(),
            region,
            conversion: p.conversion.clone(),
            computed: t.computed.clone(),
            cells: run.cells,
            tightest: run.tightest,
            handoff,
        })))
    }

    fn scalars(&self, gamma: &CertificateRational) -> Result<Vec<CellScalars>, CertificateRefusal> {
        let t = &*self.0;
        let p = &t.parameters;
        let nu = &t.viscosity;
        let l0 = integer(p.base_cutoff);
        let n = integer(p.child_cutoff);
        let two_nu = nu.add(nu)?;
        let viscous = nu.multiply(&l0.square()?)?;
        let reaches = [two_nu.multiply(&l0)?, two_nu.multiply(&n)?];
        let guards = p.guards.values();
        let mut scalars: Vec<CellScalars> = Vec::with_capacity(t.cells.len());
        for (cell, (input, guard)) in t.cells.iter().zip(guards).enumerate() {
            if cell > 0 && t.cells[cell - 1] == *input && guards[cell - 1] == *guard {
                let copy = scalars[cell - 1].clone();
                scalars.push(copy);
                continue;
            }
            let load = input.velocity.multiply(&l0)?.add(&input.derivative)?;
            let lambda = viscous.subtract(&load)?;
            if lambda.is_negative() || lambda.is_zero() {
                return Err(CertificateRefusal::TubeRate { cell });
            }
            let reach = input.velocity.add(guard)?;
            for limit in &reaches {
                if !at_most(&reach, limit)? {
                    return Err(CertificateRefusal::TubeCutoff { cell });
                }
            }
            let child_level = input
                .velocity
                .multiply(&n)?
                .add(&input.derivative)?
                .add(&n.multiply(guard)?)?;
            scalars.push(CellScalars {
                lambda,
                load,
                source: l0.multiply(&guard.square()?)?.add(&t.tails[0])?,
                child_level,
                child_l2: n.multiply(guard)?.multiply(&p.conversion.band)?,
                defect: input.defect.add(gamma)?,
            });
        }
        Ok(scalars)
    }

    fn run_constants(&self) -> Result<RunConstants, CertificateRefusal> {
        let t = &*self.0;
        let p = &t.parameters;
        let n = integer(p.child_cutoff);
        let half_n = n.multiply(&p.conversion.half)?.half()?;
        let inverse = p
            .rate
            .reciprocal()
            .unwrap_or_else(|| unreachable!("a is checked positive"));
        Ok(RunConstants {
            exponential: Exponential::new()?,
            mu: t.viscosity.multiply(&n.square()?)?,
            inverse_rate: enclose(&inverse)?,
            base_conversion: enclose(&p.conversion.base)?,
            child_drift: enclose(&half_n)?,
            child_square: enclose(&half_n.multiply(&p.conversion.band)?)?,
            child_tail: enclose(&t.tails[1])?,
        })
    }

    fn propagate(
        &self,
        scalars: &[CellScalars],
        k: &RunConstants,
    ) -> Result<Run, CertificateRefusal> {
        let t = &*self.0;
        let p = &t.parameters;
        let mut state = EnvelopeState {
            l2: enclose(&p.initial.l2)?,
            base: enclose(&p.initial.tails[0])?,
            child: enclose(&p.initial.tails[1])?,
        };
        let mut rates: Option<CellRates> = None;
        let mut cells: Vec<TailEnvelopeCell> = Vec::with_capacity(scalars.len());
        let mut tightest = 0;
        for (cell, (scalar, guard)) in scalars.iter().zip(p.guards.values()).enumerate() {
            let rates = match rates {
                Some(ref r) if *r.lambda() == scalar.lambda => r,
                _ => rates.insert(CellRates::new(
                    &k.exponential,
                    &p.rate,
                    &scalar.lambda,
                    &k.mu,
                    &t.width,
                )?),
            };
            let forcing = CellForcing {
                defect: enclose(&scalar.defect)?,
                coupling: enclose(&scalar.load)?.multiply(k.base_conversion)?,
                source: enclose(&scalar.source)?,
                child_level: enclose(&scalar.child_level)?,
                child_drift: k.child_drift,
                child_l2: enclose(&scalar.child_l2)?,
                child_square: k.child_square,
                child_tail: k.child_tail,
            };
            let step = envelope::step(
                rates,
                k.inverse_rate,
                k.base_conversion,
                &forcing,
                state,
                cell,
            )?;
            let slack = guard.subtract(&step.guard_load.to_rational()?)?;
            if cells
                .get(tightest)
                .map(|best| slack.compare(&best.slack))
                .transpose()?
                == Some(Ordering::Less)
            {
                tightest = cell;
            }
            cells.push(TailEnvelopeCell {
                guard: guard.clone(),
                lambda: scalar.lambda.clone(),
                l2: [state.l2.upper(), step.next.l2.upper()],
                base: state.base.upper(),
                child: state.child.upper(),
                quasi_static: step.quasi_static,
                slack,
            });
            state = step.next;
        }
        Ok(Run {
            cells,
            tightest,
            end: state,
        })
    }

    /// The handoff at `b`; `gamma` is the residual gate's (`gamma_max` for a
    /// ball).
    fn handoff(
        &self,
        end: EnvelopeState,
        gamma: &CertificateRational,
    ) -> Result<HandoffReport, CertificateRefusal> {
        let t = &*self.0;
        let h = &t.parameters.handoff;
        let nu = &t.viscosity;
        let n = integer(t.parameters.child_cutoff);
        let residual = h
            .alpha
            .multiply(&h.delta_z)?
            .subtract(&h.eps_z)?
            .subtract(gamma)?;
        let entry = h
            .delta_z
            .subtract(&h.j)?
            .subtract(&end.l2.upper().to_rational()?)?;
        let child = end.child.upper().to_rational()?.add(&h.j_tail)?;
        let (d_z, tail) = match &h.d_z {
            Some(d_z) => (d_z.clone(), Some(d_z.subtract(&child)?)),
            None => (child, None),
        };
        let x_z = t.parameters.conversion.child.multiply(&h.delta_z)?;
        let inverse_mu = nu
            .multiply(&n.square()?)?
            .reciprocal()
            .unwrap_or_else(|| unreachable!("nu and N are positive"));
        let e_z = t.tails[1].multiply(&inverse_mu)?.add(&h.e_res)?;
        // `J = 5/(4 nu N)`.
        let inverse = nu
            .multiply(&n)?
            .reciprocal()
            .unwrap_or_else(|| unreachable!("nu and N are positive"));
        let j = CertificateRational::new(5, 4)?.multiply(&inverse)?;
        let product = h.s_z.multiply(&h.r_z)?;
        let spread = product.add(&product)?.add(&h.r_z.square()?)?;
        let threshold = h.r_z.subtract(&j.multiply(&spread)?)?;
        let trap = threshold.subtract(&x_z)?.subtract(&d_z)?.subtract(&e_z)?;
        Ok(HandoffReport {
            l2: pair(end.l2),
            base: pair(end.base),
            child: pair(end.child),
            x_z,
            d_z,
            e_z,
            threshold,
            entry,
            tail,
            trap,
            residual,
        })
    }
}
