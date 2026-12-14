//! Checked arithmetic over admitted topology, probes and scratch.

use super::{Face, Probe, Rational, Source};

fn add_flow(rows: &mut [Rational], tail: usize, head: usize, flow: Rational) -> Option<()> {
    if tail != head {
        rows[tail] = rows[tail].sub(flow)?;
        rows[head] = rows[head].add(flow)?;
    }
    Some(())
}

pub(super) fn source_row(
    face: &Face,
    current: Rational,
    correction: Rational,
    potential: &[Rational],
    balance: &mut [Rational],
    residual: &mut [Rational],
    budget: Rational,
) -> Option<Rational> {
    let difference = correction.sub(current)?;
    add_flow(balance, face.tail, face.head, difference)?;
    let drop = potential[face.head].sub(potential[face.tail])?;
    let error = correction.sub(drop.div(face.resistance)?)?;
    add_flow(residual, face.tail, face.head, error)?;
    budget.add(Rational::product([face.resistance, error, error])?)
}

/// Accumulate a supplied flow at its compressed balance slots before reading material.
pub(super) fn add_probe_flow(
    currents: &[Rational],
    tail: usize,
    head: usize,
    balance: &mut [Rational],
) -> Option<()> {
    let columns = currents.len();
    for (column, &current) in currents.iter().enumerate() {
        if current != Rational::ZERO {
            add_flow(
                balance,
                tail * columns + column,
                head * columns + column,
                current,
            )?;
        }
    }
    Some(())
}

pub(super) fn probe_row(
    endpoints: [usize; 2],
    resistance: Rational,
    probes: &[Probe<'_>],
    flow: Option<&[Rational]>,
    errors: &mut Vec<(usize, Rational)>,
    gram: &mut [Rational],
) -> Option<()> {
    let [tail, head] = endpoints;
    let columns = probes.len();
    errors.clear();
    for (column, probe) in probes.iter().enumerate() {
        let current = flow.map_or(Rational::ZERO, |row| row[column]);
        let from = probe.potential[tail];
        let to = probe.potential[head];
        let error = if from == to {
            current
        } else {
            current.sub(to.sub(from)?.div(resistance)?)?
        };
        if error != Rational::ZERO {
            errors.push((column, error));
        }
    }
    // Accumulate the signed upper triangle over just the nonzero errors.
    for (offset, &(row, error)) in errors.iter().enumerate() {
        for &(column, other) in &errors[offset..] {
            let index = row * columns + column;
            gram[index] = gram[index].add(Rational::product([resistance, error, other])?)?;
        }
    }
    Some(())
}

#[derive(Debug)]
pub(super) struct HeatTerm {
    center: Rational,
    resistance: Rational,
    duration: Rational,
    share: Rational,
}

impl HeatTerm {
    fn heat(&self, current: Rational) -> Option<Rational> {
        Rational::product([self.duration, self.share, self.resistance, current, current])
    }
}

pub(super) fn heat_term(source: &Source<'_>, probe: &Probe<'_>, face: &Face) -> Option<HeatTerm> {
    let work = source
        .residual
        .iter()
        .zip(probe.potential)
        .filter(|&(&load, &trial)| load != Rational::ZERO && trial != Rational::ZERO)
        .try_fold(Rational::ZERO, |sum, (&load, &trial)| {
            sum.add(load.mul(trial)?)
        })?;
    let drop = source.potential[face.head].sub(source.potential[face.tail])?;
    let correction = drop.add(work)?.div(face.resistance)?;
    Some(HeatTerm {
        center: source.current[probe.face].sub(correction)?,
        resistance: face.resistance,
        duration: source.duration,
        share: probe.share,
    })
}

/// The exact joint variance, kept in rate units until the squared duration is needed.
pub(super) enum JointVariance {
    Rate(Rational),
    Energy(Rational),
}

impl JointVariance {
    pub(super) const fn zero() -> Self {
        Self::Rate(Rational::ZERO)
    }
}

/// Accumulate one face's contribution to `budget * v^T * Gram * v`.
/// With `v_i = duration * share_i * center_i`, each face contributes its
/// resistance times the square of the signed error contraction with `v`.
pub(super) fn accumulate_variance(
    total: JointVariance,
    duration: Rational,
    budget: Rational,
    resistance: Rational,
    terms: &[HeatTerm],
    errors: &[(usize, Rational)],
) -> Option<JointVariance> {
    let dot = errors
        .iter()
        .try_fold(Rational::ZERO, |sum, &(column, error)| {
            let term = &terms[column];
            if term.share == Rational::ZERO || term.center == Rational::ZERO {
                return Some(sum);
            }
            sum.add(Rational::product([term.share, term.center, error])?)
        })?;
    if dot == Rational::ZERO {
        return Some(total);
    }

    let energy = match total {
        JointVariance::Rate(rate) => {
            if let Some(sum) =
                Rational::product([budget, resistance, dot, dot]).and_then(|value| rate.add(value))
            {
                return Some(JointVariance::Rate(sum));
            }
            // Scale the exact prefix and the new term by the same squared duration.
            Rational::product([duration, duration, rate])?
        }
        JointVariance::Energy(energy) => energy,
    };
    energy
        .add(Rational::product([
            budget, duration, duration, resistance, dot, dot,
        ])?)
        .map(JointVariance::Energy)
}

pub(super) fn heat_interval(
    budget: Rational,
    terms: &[HeatTerm],
    gram: &[Rational],
    variance: JointVariance,
) -> Option<(Rational, Rational)> {
    if let [term] = terms
        && budget != Rational::ZERO
    {
        if term.share == Rational::ZERO {
            return Some((Rational::ZERO, Rational::ZERO));
        }
        let center = term.center.abs();
        if center == Rational::ZERO {
            let upper = Rational::product_over(
                [term.duration, term.share, budget, gram[0]],
                [term.resistance],
            )?;
            return Some((Rational::ZERO, upper));
        }
        let bounds = |radius| {
            let lower = term.heat(center.sub(radius)?.max(Rational::ZERO))?;
            let upper = term.heat(center.add(radius)?)?;
            Some((lower, upper))
        };
        return Rational::product_over([budget, gram[0]], [term.resistance, term.resistance])
            .and_then(|variance| heat_from_root(variance, bounds))
            .or_else(|| {
                let variance = budget.mul(gram[0])?;
                heat_from_root(variance, |root| bounds(root.div(term.resistance)?))
            });
    }

    let center_heat = terms
        .iter()
        .filter(|term| term.share != Rational::ZERO && term.center != Rational::ZERO)
        .try_fold(Rational::ZERO, |sum, term| sum.add(term.heat(term.center)?))?;
    if budget == Rational::ZERO {
        return Some((center_heat, center_heat));
    }

    let columns = terms.len();
    let trace = |scale| {
        terms
            .iter()
            .enumerate()
            .try_fold(Rational::ZERO, |sum, (row, term)| {
                let diagonal = gram[row * columns + row];
                if term.share == Rational::ZERO || diagonal == Rational::ZERO {
                    return Some(sum);
                }
                sum.add(Rational::product_over(
                    [scale, term.duration, term.share, diagonal],
                    [term.resistance],
                )?)
            })
    };
    // Scaling each diagonal term can cancel factors within an oversized product.
    let trace_heat = trace(Rational::ONE)
        .and_then(|value| budget.mul(value))
        .or_else(|| trace(budget))?;
    let bounds = |variance, scale| {
        heat_from_root(variance, |root| {
            let radius = Rational::product([Rational::integer(2), scale, root])?;
            let lower = center_heat.sub(radius)?.max(Rational::ZERO);
            let upper = center_heat.add(radius)?.add(trace_heat)?;
            Some((lower, upper))
        })
    };
    match variance {
        JointVariance::Rate(rate) => {
            let duration = terms.first()?.duration;
            // Positive duration preserves the outward root bound since
            // duration * sqrt(rate) = sqrt(duration^2 * rate).
            bounds(rate, duration).or_else(|| {
                let energy = Rational::product([duration, duration, rate])?;
                bounds(energy, Rational::ONE)
            })
        }
        JointVariance::Energy(energy) => bounds(energy, Rational::ONE),
    }
}

fn heat_from_root(
    variance: Rational,
    bounds: impl Fn(Rational) -> Option<(Rational, Rational)>,
) -> Option<(Rational, Rational)> {
    // A finer root can fit while its heat endpoints exceed the word capacity.
    variance
        .sqrt_upper()
        .and_then(&bounds)
        .or_else(|| variance.sqrt_upper_coarse().and_then(bounds))
}
