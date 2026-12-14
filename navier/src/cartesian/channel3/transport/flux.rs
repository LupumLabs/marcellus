use super::*;
use crate::reference::triple::{self, Term};
const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

fn boundary(
    op: &ChannelStokes3,
    face: usize,
    direction: Axis3,
    forward: bool,
) -> Result<CenteredBoundary3, Error> {
    op.layout
        .centered_boundary(face, direction, forward)
        .ok_or(Error::Topology {
            face,
            direction,
            forward,
        })
}
fn average(a: f64, b: f64) -> Result<f64, Error> {
    Ok(rounded(
        Scaled::sum(a, b).map(|v| v.mul(Scaled::new(0.5))),
        "centered dual average",
    )?)
}
pub(super) fn speed(u: &[f64], query: CenteredBoundary3) -> Result<f64, Error> {
    match query {
        CenteredBoundary3::Interior {
            advector_minus,
            advector_plus,
            ..
        } => average(u[advector_minus], u[advector_plus]),
        CenteredBoundary3::NormalCut { face, .. } => average(u[face], 0.0),
        CenteredBoundary3::ClosedTangentialWall { .. } => Ok(0.0),
    }
}
pub(super) fn outgoing_advector_words(
    u: &[f64],
    query: CenteredBoundary3,
    forward: bool,
) -> Option<[f64; 2]> {
    let words = match query {
        CenteredBoundary3::Interior {
            advector_minus,
            advector_plus,
            ..
        } => [u[advector_minus], u[advector_plus]],
        CenteredBoundary3::NormalCut { face, .. } => [u[face], 0.0],
        CenteredBoundary3::ClosedTangentialWall { .. } => return None,
    };
    // For finite words, these comparisons select the exact sum's sign.
    let outgoing = if forward {
        words[0] > -words[1]
    } else {
        words[0] < -words[1]
    };
    outgoing.then_some(words)
}
fn flux(u: &[f64], query: CenteredBoundary3) -> Result<Option<Scaled>, Error> {
    let transported = match query {
        CenteredBoundary3::Interior { minus, plus, .. } => average(u[minus], u[plus])?,
        CenteredBoundary3::NormalCut { face, .. } => average(u[face], 0.0)?,
        CenteredBoundary3::ClosedTangentialWall { .. } => return Ok(None),
    };
    Ok(product(&[speed(u, query)?, transported]))
}

pub(super) fn cfl(
    op: &ChannelStokes3,
    u: &[f64],
    dt: f64,
    theta: f64,
    iteration: usize,
    stage: Option<usize>,
    budget: &mut ChannelBudget3,
) -> Result<f64, Error> {
    let mut maximum = 0.0_f64;
    for face in 0..op.face_count() {
        budget.charge(1)?;
        let mut terms = [Term {
            factors: [0; 3],
            subtract: false,
        }; 13];
        let mut reading = Sum::default();
        for axis in AXES {
            let forward = boundary(op, face, axis, true)?;
            let a = speed(u, forward)?.max(0.0);
            let backward = boundary(op, face, axis, false)?;
            let b = (-speed(u, backward)?).max(0.0);
            for (side, (value, query)) in [(a, forward), (b, backward)].into_iter().enumerate() {
                if let Some(words) = outgoing_advector_words(u, query, side == 0) {
                    for (i, word) in words.into_iter().enumerate() {
                        terms[4 * axis.index() + 2 * side + i] = Term {
                            factors: [
                                dt.to_bits(),
                                op.inverse[axis.index()].to_bits(),
                                word.to_bits(),
                            ],
                            subtract: side == 1,
                        };
                    }
                }
                reading.add(product(&[dt, op.inverse[axis.index()], value]));
            }
        }
        // Compare twice the CFL with twice theta, retaining both original words
        // instead of rounding their half-average before the exact comparison.
        terms[12] = Term {
            factors: [theta.to_bits(), 2.0_f64.to_bits(), 1.0_f64.to_bits()],
            subtract: true,
        };
        let exact = triple::evaluate(&terms)?;
        if !exact.negative() && !exact.numerator().is_zero() {
            return Err(Error::Cfl {
                iteration,
                stage,
                face,
                limit: theta,
                reading: reading.read().unwrap_or(f64::INFINITY),
            });
        }
        maximum = maximum.max(reading.read()?);
    }
    Ok(maximum)
}

/// One positively oriented transfer, with frozen advector and transported values.
fn scatter(sums: &mut [Sum], query: CenteredBoundary3, transfer: Option<Scaled>) {
    match query {
        CenteredBoundary3::Interior { minus, plus, .. } => {
            sums[minus].add(transfer);
            sums[plus].add(transfer.map(Scaled::neg));
        }
        CenteredBoundary3::NormalCut { side, face } => sums[face].add(transfer.map(|v| {
            if side == ChannelSide3::Lower {
                v.neg()
            } else {
                v
            }
        })),
        CenteredBoundary3::ClosedTangentialWall { .. } => {}
    }
}
pub(super) fn effective_force(
    op: &ChannelStokes3,
    u: &[f64],
    external: &[f64],
    budget: &mut ChannelBudget3,
) -> Result<Vec<f64>, Error> {
    let mut sums = Vec::new();
    sums.try_reserve_exact(op.face_count())
        .map_err(|_| ChannelError3::Allocation)?;
    sums.resize(op.face_count(), Sum::default());
    for face in 0..op.face_count() {
        for axis in AXES {
            let query = boundary(op, face, axis, true)?;
            if matches!(query, CenteredBoundary3::ClosedTangentialWall { .. }) {
                continue;
            }
            budget.charge(1)?;
            let transfer = flux(u, query)?.map(|v| v.mul(Scaled::new(op.inverse[axis.index()])));
            scatter(&mut sums, query, transfer);
        }
    }
    if op.shape()[1] > 1 {
        for z in 0..op.shape()[2] {
            for x in 0..op.shape()[0] {
                let cell = op
                    .layout
                    .cell_index([x, 0, z])
                    .ok_or(ChannelError3::Dimensions)?;
                let face = op
                    .layout
                    .face_index(cell, Axis3::Y)
                    .ok_or(ChannelError3::Dimensions)?;
                let query = boundary(op, face, Axis3::Y, false)?;
                if !matches!(
                    query,
                    CenteredBoundary3::NormalCut {
                        side: ChannelSide3::Lower,
                        ..
                    }
                ) {
                    return Err(Error::Topology {
                        face,
                        direction: Axis3::Y,
                        forward: false,
                    });
                }
                budget.charge(1)?;
                scatter(
                    &mut sums,
                    query,
                    flux(u, query)?.map(|v| v.mul(Scaled::new(op.inverse[1]))),
                );
            }
        }
    }
    let mut values = zeros(op.face_count())?;
    for (face, value) in values.iter_mut().enumerate() {
        budget.charge(1)?;
        *value = rounded(
            Scaled::total([Scaled::word(external[face]), sums[face].0.map(Scaled::neg)]),
            "centered effective force",
        )?;
    }
    Ok(values)
}

pub(super) struct Row {
    pub(super) convection: Option<Scaled>,
    pub(super) divergence: Option<Scaled>,
    /// Signed RHS transfer rates, already including Vcell*c_y.
    pub(super) cut_reaction: [Option<Scaled>; 2],
}
/// Independently gathers both candidate-side queries; never reads a lagged RHS.
pub(super) fn row(op: &ChannelStokes3, u: &[f64], face: usize) -> Result<Row, Error> {
    let mut c = Sum::default();
    let mut d = Sum::default();
    let mut cut = [None; 2];
    for axis in AXES {
        for forward in [false, true] {
            let query = boundary(op, face, axis, forward)?;
            let orientation = if forward { 1.0 } else { -1.0 };
            let scaled = flux(u, query)?.map(|v| {
                v.mul(Scaled::new(orientation))
                    .mul(Scaled::new(op.inverse[axis.index()]))
            });
            c.add(scaled);
            d.add(product(&[
                orientation,
                op.inverse[axis.index()],
                speed(u, query)?,
            ]));
            if let CenteredBoundary3::NormalCut { side, .. } = query {
                let side = match side {
                    ChannelSide3::Lower => 0,
                    ChannelSide3::Upper => 1,
                };
                cut[side] = scaled.map(|v| v.mul(Scaled::new(-op.volume)));
            }
        }
    }
    Ok(Row {
        convection: c.0,
        divergence: d.0,
        cut_reaction: cut,
    })
}
