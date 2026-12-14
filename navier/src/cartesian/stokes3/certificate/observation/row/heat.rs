//! Heat-damped traction bounds for a checked continuation.
//!
//! `HeatTerminal.terminal_le` sums the nonlinear first-moment bounds on
//! the continuation substeps and the modewise defect bounds on the Hermite
//! cells. The nonlinear term ranges over the whole spectrum. The defect
//! sum doubles the positive representatives, using equal magnitudes at
//! conjugate frequencies. `HeatReal.exists_through_original_rows` binds the
//! two partitions to the actual real reference. The normal bound uses the
//! frozen projected row with diagonal pressure added at the terminal node.

use super::super::super::continuation::ContinuationChain;
use super::super::super::reference::ModeDefectLedger;
use super::super::super::verdict::admitted;
use super::{
    CertificateRational, CertificateRefusal, Dyadic, Enclosure, FRACTION, FieldClass, ROOT_BITS,
    ReferencedChain, RowSupCertificate, SharpSurface3, TAIL_BITS, TerminalProblem3,
    kernel::{HeatRows, bin_decay, signed_key},
    mixed, pi_fixed, round_outward, sinc_fixed, sum, times, vector_radius,
};
use crate::cartesian::ExactRational3;
use std::cmp::Ordering;
use std::sync::OnceLock;

/// Caps the repeated peak evaluations independently of the ledger budget.
const MAX_SUBSTEPS: usize = 1 << 12;
const DECAY_ORDER: usize = 24;

/// Called after the base bridge has bound the problem, patch and rows.
/// Only capacity or width refusals in this optional calculation use the
/// base radius. Binding refusals still propagate.
pub(super) fn tighten_radius(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
    bound: &ReferencedChain,
    components: &[CertificateRational; 3],
    normal_row: &RowSupCertificate,
    static_tangent: &CertificateRational,
    base: CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    let Some(ledger) = bound.residual().mode_defects() else {
        return Ok(base);
    };
    let chain = bound.chain();
    let reference = bound.reference();
    if problem.field_class() != FieldClass::Real
        || chain.records().len() > MAX_SUBSTEPS
        || chain.records()[0].operands().incoming != reference.initial_error()
        || base.is_zero()
    {
        return Ok(base);
    }
    let normal = &components[surface.axis().index()];
    let tangent =
        match tangential_upper(problem, surface, bound, ledger).and_then(Dyadic::to_rational) {
            Ok(tangent) => Some(tangent),
            Err(CertificateRefusal::Capacity | CertificateRefusal::OperandWidth) => None,
            Err(refusal) => return Err(refusal),
        };
    let base = if let Some(tangent) = &tangent {
        select_radius(base, component_radius(normal, tangent))?
    } else {
        base
    };
    let Some(normal_heat) = &normal_row.heat else {
        return Ok(base);
    };
    let candidate = (|| {
        let normal = normal_upper(problem, surface, bound, ledger, normal_row, normal_heat)?;
        let axis = surface.axis();
        if normal.compare(&components[axis.index()])? != Ordering::Less {
            return Ok(base.clone());
        }
        let mut tightened = components.clone();
        tightened[axis.index()] = normal.clone();
        let candidate = select_radius(
            base.clone(),
            vector_radius(&tightened, axis, static_tangent),
        )?;
        if let Some(tangent) = &tangent {
            select_radius(candidate, component_radius(&normal, tangent))
        } else {
            Ok(candidate)
        }
    })();
    select_radius(base, candidate)
}

fn component_radius(
    normal: &CertificateRational,
    tangent: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    let square = normal.square()?.add(&tangent.square()?)?;
    round_outward(&square.sqrt_upper_dyadic(ROOT_BITS)?)
}

fn select_radius(
    base: CertificateRational,
    candidate: Result<CertificateRational, CertificateRefusal>,
) -> Result<CertificateRational, CertificateRefusal> {
    match candidate {
        // Both radii fit the operand width, so comparison uses at most 512 bits.
        Ok(heated) if heated.compare(&base) == Ok(Ordering::Less) => Ok(heated),
        Ok(_) => Ok(base),
        Err(CertificateRefusal::Capacity | CertificateRefusal::OperandWidth) => Ok(base),
        Err(refusal) => Err(refusal),
    }
}

fn tangential_upper(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
    bound: &ReferencedChain,
    ledger: &ModeDefectLedger,
) -> Result<Dyadic, CertificateRefusal> {
    let nu = CertificateRational::exact(problem.viscosity());
    let area_nu = upper(&surface.area().multiply(&nu)?)?;
    let defect = defect_upper(surface, bound, ledger, Enclosure::from_rational(&nu)?)?;
    let nonlinear = nonlinear_moment(bound.chain(), problem.viscosity())?;
    times(area_nu, sum(defect, nonlinear)?)
}

fn normal_upper(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
    bound: &ReferencedChain,
    ledger: &ModeDefectLedger,
    row: &RowSupCertificate,
    heat: &HeatRows,
) -> Result<CertificateRational, CertificateRefusal> {
    let nu = Enclosure::from_rational(&CertificateRational::exact(problem.viscosity()))?;
    let area = surface.area();
    let nonlinear = normal_nonlinear(bound.chain(), row, heat, nu, area)?;
    let nonlinear = if let Some(mixed) = &row.mixed
        && mixed.fits(bound.chain().records().len())
    {
        mixed::optional(mixed_nonlinear(bound, row, heat, mixed, nu, area))?
            .map_or(nonlinear, |candidate| nonlinear.min(candidate))
    } else {
        nonlinear
    };
    let defect = normal_defect(bound, ledger, heat, nu)?;
    let linear = times(upper(area)?, sum(nonlinear, defect)?)?.to_rational()?;
    let quadratic = area
        .multiply(&bound.chain().terminal_radius().square()?)?
        .half()?;
    Ok(linear.add(&quadratic)?)
}

/// Binned box maxima and one analytic outside-box bound. The stored box rows
/// are normalized by area. The tail already includes area.
fn normal_nonlinear(
    chain: &ContinuationChain,
    row: &RowSupCertificate,
    heat: &HeatRows,
    nu: Enclosure,
    area: &CertificateRational,
) -> Result<Dyadic, CertificateRefusal> {
    let cutoff = Enclosure::from_rational(&row.cutoff)?;
    let inverse_area = area.reciprocal().ok_or(CertificateRefusal::Capacity)?;
    let tail = upper(&row.tail.multiply(&inverse_area)?)?;
    // Outside the box, q >= K and both q^p exp(-rho q) decrease there
    // for p in {0, 1}, since rho K >= 1.
    let tail_first = times(tail, cutoff.upper())?;
    let tail_rate = lower_rate(nu, cutoff)?;
    let mut bins = [[Dyadic::ZERO; 2]; HeatRows::COUNT];
    for (index, &[plain, first]) in heat.bins.iter().enumerate() {
        bins[index] = [row_word(plain)?, row_word(first)?];
    }
    let terminal = terminal(chain);
    let mut bound = Dyadic::ZERO;
    for (record, end) in chain.records().iter().zip(&chain.times()[1..]) {
        let operands = record.operands();
        let error = if operands.outgoing.compare(&operands.barrier)? == Ordering::Greater {
            &operands.barrier
        } else {
            &operands.outgoing
        };
        if error.is_zero() {
            continue;
        }
        let lag = Enclosure::from_rational(&lag_at(terminal, end)?)?.lower();
        let a = lag_word(nu, lag)?;
        let decay = decay_at(tail_rate, lag)?;
        let mut plain = times(tail, decay)?;
        let mut first = times(tail_first, decay)?;
        for (bin, &[value, derivative]) in bins.iter().enumerate() {
            if value.is_zero() {
                continue;
            }
            let decay = row_word(bin_decay(a, bin))?;
            plain = plain.max(times(value, decay)?);
            first = first.max(times(derivative, decay)?);
        }
        let r = upper(error)?;
        let v = upper(&operands.velocity)?;
        let d = upper(&operands.derivative)?;
        let source = sum(times(sum(v, r)?, first)?, times(d, plain)?)?;
        bound = sum(bound, times(upper(&operands.width)?, times(r, source)?)?)?;
    }
    Ok(bound)
}

fn mixed_nonlinear(
    bound: &ReferencedChain,
    row: &RowSupCertificate,
    heat: &HeatRows,
    mixed: &mixed::Rows,
    nu: Enclosure,
    area: &CertificateRational,
) -> Result<Dyadic, CertificateRefusal> {
    let cutoff = Enclosure::from_rational(&row.cutoff)?;
    let inverse_area = area.reciprocal().ok_or(CertificateRefusal::Capacity)?;
    let plain = upper(&row.tail.multiply(&inverse_area)?)?;
    let tail = [plain, times(plain, cutoff.upper())?];
    let rate = lower_rate(nu, cutoff)?;
    let mut bins = [[Dyadic::ZERO; 2]; HeatRows::COUNT];
    for (index, &[plain, first]) in heat.bins.iter().enumerate() {
        bins[index] = [row_word(plain)?, row_word(first)?];
    }
    let chain = bound.chain();
    let width = bound.reference().width();
    let mut cell = 0;
    let mut cell_end = width.clone();
    let mut total = Dyadic::ZERO;
    for (record, time_pair) in chain.records().iter().zip(chain.times().windows(2)) {
        if time_pair[0] == cell_end {
            cell += 1;
            cell_end = cell_end.add(width)?;
        }
        if time_pair[1].compare(&cell_end)? == Ordering::Greater {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        let operands = record.operands();
        let error = if operands.outgoing.compare(&operands.barrier)? == Ordering::Greater {
            &operands.barrier
        } else {
            &operands.outgoing
        };
        if error.is_zero() {
            continue;
        }
        let step = mixed::Step::new(nu, terminal(chain), &time_pair[1], tail, rate)?;
        let mut maxima = step.tail;
        for (&[plain, first], &decay) in bins.iter().zip(&step.damping) {
            if !plain.is_zero() {
                maxima[0] = maxima[0].max(times(plain, decay)?);
                maxima[1] = maxima[1].max(times(first, decay)?);
            }
        }
        let r = upper(error)?;
        let self_cost = times(r, maxima[1])?;
        let source = sum(mixed.coefficient(cell, &step, maxima)?, self_cost)?;
        total = sum(total, times(upper(&operands.width)?, times(r, source)?)?)?;
    }
    Ok(total)
}

/// Defect contribution of the exact frozen normal row, normalized by area.
fn normal_defect(
    bound: &ReferencedChain,
    ledger: &ModeDefectLedger,
    heat: &HeatRows,
    nu: Enclosure,
) -> Result<Dyadic, CertificateRefusal> {
    let reference = bound.reference();
    let width = Enclosure::from_rational(reference.width())?;
    if heat.defects.len() != ledger.frequencies().len() {
        return Err(CertificateRefusal::ReferenceMismatch);
    }
    let mut factors = Vec::new();
    factors
        .try_reserve_exact(ledger.frequencies().len())
        .map_err(|_| CertificateRefusal::Capacity)?;
    for mode in ledger.frequencies() {
        let key = signed_key(mode.frequency);
        let index = heat
            .defects
            .binary_search_by_key(&key, |entry| entry.0)
            .map_err(|_| CertificateRefusal::ReferenceMismatch)?;
        let row = heat.defects[index].1;
        let rate = lower_rate(nu, Enclosure::point(mode.radius[0]))?;
        let x = Enclosure::point(rate).multiply(width)?.lower();
        let symbol = times(
            row_word(row.upper)?,
            times(width.upper(), heat_average_upper(x)?)?,
        )?;
        // The row norm still uses the exact mode. Only the long-lag decay is
        // shared, using a lower radius on its four-metre-inverse bin.
        factors.push((row.bin(), symbol));
    }
    let terminal = terminal(bound.chain());
    let mut defect = Dyadic::ZERO;
    let mut end = CertificateRational::zero();
    for cell in 0..reference.cells().len() {
        end = end.add(reference.width())?;
        let lag = Enclosure::from_rational(&lag_at(terminal, &end)?)?.lower();
        let a = lag_word(nu, lag)?;
        let modes = ledger
            .cell(cell)
            .ok_or(CertificateRefusal::ReferenceShape)?;
        let mut totals = [Dyadic::ZERO; HeatRows::COUNT];
        for ((_, residual), &(bin, symbol)) in modes.zip(&factors) {
            totals[bin] = sum(totals[bin], times(residual, symbol)?)?;
        }
        for (bin, total) in totals.into_iter().enumerate() {
            if total.is_zero() {
                continue;
            }
            let pair = Enclosure::point(total).shifted(1)?.upper();
            defect = sum(defect, times(pair, row_word(bin_decay(a, bin))?)?)?;
        }
    }
    if &end != terminal {
        return Err(CertificateRefusal::PartitionEnd);
    }
    Ok(defect)
}

/// Lower `nu * lag` on the Q48 grid. At q >= 4, values above two already
/// attain the exponential cap. The zero bin always keeps decay one.
pub(super) fn lag_word(nu: Enclosure, lag: Dyadic) -> Result<i128, CertificateRefusal> {
    let a = nu.multiply(Enclosure::point(lag))?.lower();
    Ok(super::fixed(&a.min(Enclosure::integer(2)?.lower()).to_rational()?)?[0])
}

fn lower_rate(nu: Enclosure, radius: Enclosure) -> Result<Dyadic, CertificateRefusal> {
    Ok(nu.multiply(radius.multiply(radius)?)?.lower())
}

pub(super) fn row_word(raw: i128) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::integer(raw)?
        .shifted(-(FRACTION as i32))?
        .upper())
}

/// The defect contribution before multiplication by patch area and viscosity.
fn defect_upper(
    surface: &SharpSurface3,
    bound: &ReferencedChain,
    ledger: &ModeDefectLedger,
    nu: Enclosure,
) -> Result<Dyadic, CertificateRefusal> {
    let reference = bound.reference();
    let terminal = terminal(bound.chain());
    let pi = pi_fixed()?;
    let axis = surface.axis().index();
    let spans = surface.patch().spans();
    let width = Enclosure::from_rational(reference.width())?;
    let mut factors = Vec::new();
    factors
        .try_reserve_exact(ledger.frequencies().len())
        .map_err(|_| CertificateRefusal::Capacity)?;
    for mode in ledger.frequencies() {
        let [lo, hi] = mode.radius;
        let rate = lower_rate(nu, Enclosure::point(lo))?;
        let x = Enclosure::point(rate).multiply(width)?.lower();
        // The cell-average factor decreases in x. Use the lower rate and
        // width there, and the upper width in the prefactor.
        let mut symbol = times(hi, times(width.upper(), heat_average_upper(x)?)?)?;
        for (t, span) in spans.into_iter().enumerate() {
            let sinc = sinc_fixed(mode.frequency[(axis + 1 + t) % 3], span, pi)?;
            let magnitude = sinc[0].unsigned_abs().max(sinc[1].unsigned_abs());
            let magnitude = CertificateRational::new(i128::from(magnitude), 1 << FRACTION)?;
            symbol = times(symbol, upper(&magnitude)?)?;
        }
        factors.push((rate, symbol));
    }

    let mut defect = Dyadic::ZERO;
    let mut end = CertificateRational::zero();
    for cell in 0..reference.cells().len() {
        end = end.add(reference.width())?;
        let lag = Enclosure::from_rational(&lag_at(terminal, &end)?)?.lower();
        // Each row uses the ledger's immutable frequency catalogue, so it
        // has exactly one magnitude per entry in factors.
        let modes = ledger
            .cell(cell)
            .ok_or(CertificateRefusal::ReferenceShape)?;
        for ((_, residual), &(rate, symbol)) in modes.zip(&factors) {
            defect = sum(defect, defect_term(rate, symbol, lag, residual)?)?;
        }
    }
    if &end != terminal {
        return Err(CertificateRefusal::PartitionEnd);
    }
    Ok(defect)
}

fn defect_term(
    lower_rate: Dyadic,
    average_symbol: Dyadic,
    lower_lag: Dyadic,
    residual: Dyadic,
) -> Result<Dyadic, CertificateRefusal> {
    if residual.is_zero() || average_symbol.is_zero() {
        return Ok(Dyadic::ZERO);
    }
    let pair = Enclosure::point(residual).shifted(1)?.upper();
    times(
        times(pair, average_symbol)?,
        decay_at(lower_rate, lower_lag)?,
    )
}

pub(super) fn decay_at(
    lower_rate: Dyadic,
    lower_lag: Dyadic,
) -> Result<Dyadic, CertificateRefusal> {
    let exponent = Enclosure::point(lower_rate)
        .multiply(Enclosure::point(lower_lag))?
        .lower();
    decay_upper(exponent)
}

/// The nonlinear first moment is independent of the patch. The uniform
/// allowance on a closed substep is `min(b, r_out)` by the excursion lemma.
fn nonlinear_moment(
    chain: &ContinuationChain,
    viscosity: ExactRational3,
) -> Result<Dyadic, CertificateRefusal> {
    let mut moment = Dyadic::ZERO;
    let nu = CertificateRational::exact(viscosity);
    let rho = chain.analytic_radius();
    let terminal = terminal(chain);
    for (record, end) in chain.records().iter().zip(&chain.times()[1..]) {
        let o = record.operands();
        let r = if o.outgoing.compare(&o.barrier)? == Ordering::Greater {
            &o.barrier
        } else {
            &o.outgoing
        };
        if r.is_zero() {
            continue;
        }
        let lag = bounded_lag(lag_at(terminal, end)?)?;
        let a = nu.multiply(&lag)?;
        let first = heat_weight_upper(Power::One, rho, &a)?;
        let second = heat_weight_upper(Power::Two, rho, &a)?;
        let (v, d, r) = (upper(&o.velocity)?, upper(&o.derivative)?, upper(r)?);
        let spectrum = sum(times(sum(v, r)?, second)?, times(d, first)?)?;
        moment = sum(moment, times(upper(&o.width)?, times(r, spectrum)?)?)?;
    }
    Ok(moment)
}

fn terminal(chain: &ContinuationChain) -> &CertificateRational {
    &chain.times()[chain.records().len()]
}

pub(super) fn lag_at(
    terminal: &CertificateRational,
    end: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    let lag = terminal.subtract(end)?;
    if lag.is_negative() {
        return Err(CertificateRefusal::PartitionEnd);
    }
    Ok(lag)
}

/// `F_p` decreases with lag. A lag whose exact denominator exceeds the
/// operand width is lowered to the dyadic grid. The admitted partition
/// gives `0 <= lag <= T < 2^127` so the 128-bit shift fits.
fn bounded_lag(lag: CertificateRational) -> Result<CertificateRational, CertificateRefusal> {
    if admitted(&lag).is_ok() {
        return Ok(lag);
    }
    let ceiling = lag.dyadic_ceiling(TAIL_BITS)?;
    let floor = if ceiling == lag {
        ceiling
    } else {
        let unit = CertificateRational::from_dyadic(false, 1, -(TAIL_BITS as i32))?;
        ceiling.subtract(&unit)?
    };
    admitted(&floor)?;
    Ok(floor)
}

#[derive(Clone, Copy)]
enum Power {
    One,
    Two,
}

/// `HeatWeight.le_of_peak_enclosure` bounds
/// `q^p exp(-rho q - a q^2)` by `hi^p D`. The maximum occurs at
/// `2p/(rho + sqrt(rho^2 + 8pa))`; roots on the discriminant's own
/// denominator grid retain relative precision at tiny positive radii.
fn heat_weight_upper(
    power: Power,
    rho: &CertificateRational,
    a: &CertificateRational,
) -> Result<Dyadic, CertificateRefusal> {
    let p = match power {
        Power::One => 1,
        Power::Two => 2,
    };
    let discriminant = rho
        .square()?
        .add(&a.multiply(&CertificateRational::integer(8 * p))?)?;
    let numerator = CertificateRational::integer(2 * p);
    let peak = |root: CertificateRational| -> Result<CertificateRational, CertificateRefusal> {
        let inverse = rho
            .add(&root)?
            .reciprocal()
            .unwrap_or_else(|| unreachable!("the chain radius is positive"));
        Ok(numerator.multiply(&inverse)?)
    };
    let lo = peak(discriminant.sqrt_upper(TAIL_BITS)?)?;
    let hi = peak(discriminant.sqrt_lower(TAIL_BITS)?)?;
    let exponent = rho.multiply(&lo)?.add(&a.multiply(&lo.square()?)?)?;
    let decay = decay_upper(Enclosure::from_rational(&exponent)?.lower())?;
    let hi = match power {
        Power::One => hi,
        Power::Two => hi.square()?,
    };
    times(upper(&hi)?, decay)
}

/// Reciprocal of a Taylor lower bound of exp(x), using bounded directed
/// arithmetic. Clamping the exponent to 32 can only increase the bound.
fn decay_upper(x: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    let one = Enclosure::integer(1)?;
    if x.is_zero() {
        return Ok(one.upper());
    }
    let x = Enclosure::point(x.min(Enclosure::integer(32)?.upper()));
    let mut term = one;
    let mut polynomial = one;
    static INVERSES: OnceLock<[Enclosure; DECAY_ORDER - 1]> = OnceLock::new();
    let inverses = INVERSES.get_or_init(|| {
        std::array::from_fn(|i| {
            let exact = CertificateRational::new(1, i as u128 + 1).unwrap();
            Enclosure::from_rational(&exact).unwrap()
        })
    });
    for &inverse in inverses {
        term = term.multiply(x)?.multiply(inverse)?;
        polynomial = polynomial.sum(term)?;
    }
    let inverse = polynomial
        .lower()
        .to_rational()?
        .reciprocal()
        .unwrap_or_else(|| unreachable!("the Taylor lower bound starts at one"));
    upper(&inverse)
}

fn heat_average_upper(x: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    let x = x.to_rational()?;
    let one = CertificateRational::integer(1);
    let numerator = one.add(&x.half()?)?;
    let inverse = one
        .add(&x)?
        .reciprocal()
        .unwrap_or_else(|| unreachable!("the heat rate and width are nonnegative"));
    upper(&numerator.multiply(&inverse)?)
}

fn upper(x: &CertificateRational) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::from_rational(x)?.upper())
}

#[cfg(test)]
mod tests;

#[cfg(test)]
#[test]
fn tail_heat_uses_its_cutoff_above_the_last_box_bin() {
    use super::super::super::tests::{big, r};
    use num_bigint::BigInt;
    use num_rational::BigRational as R;

    let cutoff = Enclosure::integer(400).unwrap();
    let nu = Enclosure::from_rational(&r(1, 20)).unwrap();
    let rate = lower_rate(nu, cutoff).unwrap();
    let one = R::from_integer(1.into());
    assert_eq!(
        big(&decay_at(rate, Dyadic::ZERO).unwrap().to_rational().unwrap()),
        one
    );
    for (lag, exponent) in [(r(1, 8_000), 1), (r(1, 125), 64)] {
        let lag = Enclosure::from_rational(&lag).unwrap().lower();
        let bound = big(&decay_at(rate, lag).unwrap().to_rational().unwrap());
        let mut term = one.clone();
        let mut polynomial = one.clone();
        for k in 1..=160 {
            term = term * BigInt::from(exponent) / BigInt::from(k);
            polynomial += &term;
        }
        assert!(bound >= polynomial.recip());
        // Using the final box bin for the tail would leave more slack.
        let upper = if exponent == 1 {
            r(37, 100)
        } else {
            r(1, 1 << 40)
        };
        assert!(bound < big(&upper));
    }
}
