//! Exact exponential-polynomial closed forms of the envelopes on one cell.
//!
//! On a cell, in the local time `s in [0, h]`, every envelope is a
//! combination of the six exponentials `e^(-r s)` with
//! `r in {0, a, 2a, lambda_c, lambda_c + a, nu N^2}`: `D` lives on
//! `{0, a}`, `W` on `{0, a, lambda_c}`, the products `D W` and `D^2` add
//! `2a` and `lambda_c + a`, and `Y` adds `nu N^2`. The solution of
//! `X' = -mu X + sum_k b_k e^(-r_k s)`, `X(0) = x`, is
//!
//! ```text
//! X(s) = (x - sum_k b_k/(mu - r_k)) e^(-mu s) + sum_k b_k/(mu - r_k) e^(-r_k s),
//! ```
//!
//! with each `1/(mu - r_k)` an exact rational enclosed outward and each
//! `e^(-r h)` an outward [`Exponential`] enclosure. A forcing term at a rate
//! equal to `mu` would need `s e^(-mu s)` and is refused (`TubeResonance`).
//! Coefficients are [`Enclosure`]s, so the node values enclose the exact
//! envelope at the cell's end for every operand they enclose.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::exponential::Exponential;

/// Index of `e^(-r s)` in an [`ExpSum`].
const ZERO: usize = 0;
const A: usize = 1;
const TWO_A: usize = 2;
const LAMBDA: usize = 3;
const LAMBDA_A: usize = 4;
const MU: usize = 5;
const RATES: usize = 6;

/// `sum_k c_k e^(-r_k s)` over the six cell rates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ExpSum([Enclosure; RATES]);

impl ExpSum {
    const ZERO: Self = Self([Enclosure::ZERO; RATES]);

    fn at(index: usize, value: Enclosure) -> Self {
        let mut out = Self::ZERO;
        out.0[index] = value;
        out
    }

    fn sum(self, other: Self) -> Result<Self, CertificateRefusal> {
        let mut out = self;
        for (slot, value) in out.0.iter_mut().zip(other.0) {
            *slot = slot.sum(value)?;
        }
        Ok(out)
    }

    fn scale(self, factor: Enclosure) -> Result<Self, CertificateRefusal> {
        let mut out = self;
        for slot in &mut out.0 {
            *slot = slot.multiply(factor)?;
        }
        Ok(out)
    }

    /// `self(h)` from the enclosed `e^(-r_k h)`.
    fn evaluate(self, decays: &[Enclosure; RATES]) -> Result<Enclosure, CertificateRefusal> {
        let mut out = Enclosure::ZERO;
        for (c, e) in self.0.into_iter().zip(decays) {
            if c != Enclosure::ZERO {
                out = out.sum(c.multiply(*e)?)?;
            }
        }
        Ok(out)
    }

    /// `d self` for `d` on `{0, a}` and `self` on `{0, a, lambda}`.
    fn times_decay(self, d: Self) -> Result<Self, CertificateRefusal> {
        debug_assert!(d.0[TWO_A..] == [Enclosure::ZERO; RATES - TWO_A]);
        debug_assert!(
            [TWO_A, LAMBDA_A, MU]
                .iter()
                .all(|k| self.0[*k] == Enclosure::ZERO)
        );
        let shifted = [(ZERO, A), (A, TWO_A), (LAMBDA, LAMBDA_A)];
        let mut out = self.scale(d.0[ZERO])?;
        for (from, to) in shifted {
            out.0[to] = out.0[to].sum(self.0[from].multiply(d.0[A])?)?;
        }
        Ok(out)
    }

    /// The solution of `X' = -r_target X + self` with `X(0) = start`.
    fn solve(
        self,
        target: usize,
        start: Enclosure,
        gaps: &[Option<Enclosure>; RATES],
        cell: usize,
    ) -> Result<Self, CertificateRefusal> {
        debug_assert!(self.0[target] == Enclosure::ZERO);
        let mut out = Self::ZERO;
        let mut lead = start;
        for (k, b) in self.0.into_iter().enumerate() {
            if b == Enclosure::ZERO {
                continue;
            }
            let gap = gaps[k].ok_or(CertificateRefusal::TubeResonance { cell })?;
            let c = b.multiply(gap)?;
            out.0[k] = c;
            lead = lead.subtract(c)?;
        }
        out.0[target] = lead;
        Ok(out)
    }
}

/// The exact rates of one cell, their decays at `h` and the gaps
/// `1/(lambda - r_k)`, `1/(mu - r_k)`; `None` where the rates coincide.
#[derive(Debug, Clone)]
pub(super) struct CellRates {
    lambda: CertificateRational,
    decays: [Enclosure; RATES],
    base_gaps: [Option<Enclosure>; RATES],
    child_gaps: [Option<Enclosure>; RATES],
    inverse_lambda: Enclosure,
}

fn gaps(
    rates: &[CertificateRational; RATES],
    target: usize,
) -> Result<[Option<Enclosure>; RATES], CertificateRefusal> {
    let mut out = [None; RATES];
    for (slot, rate) in out.iter_mut().zip(rates) {
        if let Some(inverse) = rates[target].subtract(rate)?.reciprocal() {
            *slot = Some(Enclosure::from_rational(&inverse)?);
        }
    }
    Ok(out)
}

impl CellRates {
    /// `lambda > 0` and `a, mu > 0` exact; `h > 0`.
    pub(super) fn new(
        exponential: &Exponential,
        a: &CertificateRational,
        lambda: &CertificateRational,
        mu: &CertificateRational,
        width: &CertificateRational,
    ) -> Result<Self, CertificateRefusal> {
        let rates = [
            CertificateRational::zero(),
            a.clone(),
            a.add(a)?,
            lambda.clone(),
            lambda.add(a)?,
            mu.clone(),
        ];
        let mut decays = [Enclosure::ZERO; RATES];
        for (slot, rate) in decays.iter_mut().zip(&rates) {
            *slot = exponential.decay_at(rate, width)?;
        }
        let inverse = lambda
            .reciprocal()
            .unwrap_or_else(|| unreachable!("lambda is checked positive"));
        Ok(Self {
            lambda: lambda.clone(),
            decays,
            base_gaps: gaps(&rates, LAMBDA)?,
            child_gaps: gaps(&rates, MU)?,
            inverse_lambda: Enclosure::from_rational(&inverse)?,
        })
    }

    pub(super) fn lambda(&self) -> &CertificateRational {
        &self.lambda
    }
}

/// The envelope values at one node: the `L^2` error `D`, the base tail `W`
/// above `L_0` and the child tail `Y` above `N`. A second `L^2` channel
/// would be a further field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct EnvelopeState {
    pub(super) l2: Enclosure,
    pub(super) base: Enclosure,
    pub(super) child: Enclosure,
}

/// The enclosed coefficients of one cell's envelope equations:
///
/// ```text
/// D' = -a D + f,                         f = eps_c + gamma
/// W' = -lambda W + p D + q,              p = (S L_0 + H) C(L_0),  q = L_0 R^2 + eta_0
/// Y' = -mu Y + (k0 + kd D) W + kr D + kdd D^2 + eta_1,
/// ```
///
/// `k0 = S N + H + N R`, `kd = N C(N/2)/2`, `kr = N R C((N/2, L_0])`,
/// `kdd = N C(N/2) C((N/2, L_0])/2`.
#[derive(Debug, Clone, Copy)]
pub(super) struct CellForcing {
    pub(super) defect: Enclosure,
    pub(super) coupling: Enclosure,
    pub(super) source: Enclosure,
    pub(super) child_level: Enclosure,
    pub(super) child_drift: Enclosure,
    pub(super) child_l2: Enclosure,
    pub(super) child_square: Enclosure,
    pub(super) child_tail: Enclosure,
}

/// One propagated cell: the next state and the guard's finite form.
#[derive(Debug, Clone, Copy)]
pub(super) struct CellStep {
    pub(super) next: EnvelopeState,
    /// `F_(c, max)/lambda_c`, upper.
    pub(super) quasi_static: Dyadic,
    /// `C(L_0) max(D_c, D_(c+1)) + max(W(t_c), F_(c, max)/lambda_c)`, upper.
    pub(super) guard_load: Dyadic,
}

/// Propagates `state` across one cell by the closed forms.
pub(super) fn step(
    rates: &CellRates,
    inverse_rate: Enclosure,
    base_conversion: Enclosure,
    forcing: &CellForcing,
    state: EnvelopeState,
    cell: usize,
) -> Result<CellStep, CertificateRefusal> {
    let level = forcing.defect.multiply(inverse_rate)?;
    let d = ExpSum::at(ZERO, level).sum(ExpSum::at(A, state.l2.subtract(level)?))?;
    let l2 = d.evaluate(&rates.decays)?;
    let base_forcing = d
        .scale(forcing.coupling)?
        .sum(ExpSum::at(ZERO, forcing.source))?;
    let w = base_forcing.solve(LAMBDA, state.base, &rates.base_gaps, cell)?;
    let base = w.evaluate(&rates.decays)?;
    let dw = w.times_decay(d)?;
    let dd = d.times_decay(d)?;
    let child_forcing = w
        .scale(forcing.child_level)?
        .sum(dw.scale(forcing.child_drift)?)?
        .sum(d.scale(forcing.child_l2)?)?
        .sum(dd.scale(forcing.child_square)?)?
        .sum(ExpSum::at(ZERO, forcing.child_tail))?;
    let y = child_forcing.solve(MU, state.child, &rates.child_gaps, cell)?;
    let child = y.evaluate(&rates.decays)?;
    let l2_peak = state.l2.upper().max(l2.upper());
    let peak = Enclosure::point(l2_peak);
    let quasi_static = peak
        .multiply(Enclosure::point(forcing.coupling.upper()))?
        .sum(Enclosure::point(forcing.source.upper()))?
        .multiply(rates.inverse_lambda)?
        .upper();
    let guard_load = Enclosure::point(base_conversion.upper())
        .multiply(peak)?
        .sum(Enclosure::point(state.base.upper().max(quasi_static)))?
        .upper();
    Ok(CellStep {
        next: EnvelopeState { l2, base, child },
        quasi_static,
        guard_load,
    })
}
