//! Carry one exact split endpoint into the next cell of the prescribed ramp.

use super::galerkin::forced::{ExactStage, forced_stages};
use super::{
    EnstrophyChange, Galerkin, SplitEndpoint, SplitVelocity, Velocity, endpoint_time, mean_dot,
    scale_velocity, validate_receipt_join,
};
use crate::comparison::DifferenceInterval;
use crate::stretching::{sign_name, word_ratio};
use crate::{CELLS, order_words};
use navier::free_surface::response::{Receipt, VerticalOrder};
use num_bigint::{BigInt, BigUint, Sign};
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    io::{self, Write},
};

const FRACTIONAL_BITS: u32 = 96;

fn validate_join(first: &Receipt<'_>, following: &Receipt<'_>) -> io::Result<()> {
    validate_receipt_join(first, following).map_err(|_| {
        io::Error::other(
            "continuation requires the first endpoint's exact source, clock, operator and join load",
        )
    })
}

fn add_scaled(velocity: &mut Velocity, source: &Velocity, scale: &Q) {
    for (target, source) in velocity.iter_mut().zip(source) {
        target.add_scaled(source, scale);
    }
}

fn second_kick(
    galerkin: &Galerkin,
    mut carried: ExactStage,
    duration: &Q,
) -> io::Result<[ExactStage; 2]> {
    let SplitVelocity {
        rational,
        inverse_root_two,
    } = &mut carried.velocity;
    let base_rate = galerkin.rate(rational)?;
    let reset = ExactStage {
        velocity: SplitVelocity {
            rational: rational.clone(),
            inverse_root_two: scale_velocity(base_rate.clone(), duration),
        },
        height: carried.height.clone(),
        height_inverse_root_two: from_fn(|_| [Q::ZERO, Q::ZERO]),
    };

    // G(u) is √2 times the projected acceleration. Polarizing it yields the
    // mixed load, which enters the rational velocity part with two 1/√2 factors.
    let radical_rate = galerkin.rate(inverse_root_two)?;
    let mut sum = rational.clone();
    add_scaled(&mut sum, inverse_root_two, &Q::ONE);
    let mut mixed = galerkin.rate(&sum)?;
    let minus_one = -Q::ONE;
    add_scaled(&mut mixed, &base_rate, &minus_one);
    add_scaled(&mut mixed, &radical_rate, &minus_one);
    let half_duration = duration / BigInt::from(2);
    add_scaled(rational, &mixed, &half_duration);
    add_scaled(inverse_root_two, &base_rate, duration);
    add_scaled(inverse_root_two, &radical_rate, &half_duration);
    Ok([carried, reset])
}

fn enstrophy(galerkin: &Galerkin, velocity: &SplitVelocity) -> [Q; 2] {
    let a = galerkin.curl(&velocity.rational);
    let b = galerkin.curl(&velocity.inverse_root_two);
    [
        mean_dot(&a, &a) / BigInt::from(2) + mean_dot(&b, &b) / BigInt::from(4),
        mean_dot(&a, &b),
    ]
}

#[derive(Debug, PartialEq, Eq)]
struct EndpointDifference {
    first_start: u64,
    join: u64,
    end: u64,
    first_duration: u64,
    following_duration: u64,
    height_mean_square: Q,
    enstrophy_delta: EnstrophyChange,
}

impl EndpointDifference {
    fn measure(first: &Receipt<'_>, following: &Receipt<'_>) -> io::Result<Self> {
        validate_join(first, following)?;
        let split = SplitEndpoint::from_receipt(first)?;
        let stages = forced_stages(&split.galerkin, &split.velocity, following)?;
        let following_duration = following.duration().to_bits();
        let [carried, reset] = second_kick(
            &split.galerkin,
            stages.into_iter().last().expect("stiffly accurate stage"),
            &word_ratio(following_duration),
        )?;
        // The exact forced rational graph is shared. The homogeneous graph
        // starts at zero and accumulates only from the carried velocity.
        let height_mean_square = carried
            .height_inverse_root_two
            .iter()
            .flatten()
            .map(|height| height * height)
            .sum::<Q>()
            / BigInt::from(2);
        let [carry_a, carry_b] = enstrophy(&split.galerkin, &carried.velocity);
        let [reset_a, reset_b] = enstrophy(&split.galerkin, &reset.velocity);
        Ok(Self {
            first_start: first.start().to_bits(),
            join: following.start().to_bits(),
            end: endpoint_time(following),
            first_duration: first.duration().to_bits(),
            following_duration,
            height_mean_square,
            enstrophy_delta: EnstrophyChange {
                rational: carry_a - reset_a,
                inverse_root_two: carry_b - reset_b,
            },
        })
    }
}

fn enstrophy_interval(value: &EnstrophyChange) -> DifferenceInterval {
    // floor(2^192 / √2) is the integer square root of 2^383.
    let scale = BigInt::from(1) << (2 * FRACTIONAL_BITS);
    let floor = BigInt::from((BigUint::from(1_u8) << (4 * FRACTIONAL_BITS - 1)).sqrt());
    let mut roots = [
        Q::new(floor.clone(), scale.clone()),
        Q::new(floor + 1, scale),
    ];
    if value.inverse_root_two.numer().sign() == Sign::Minus {
        roots.swap(0, 1);
    }
    let [lower, upper] = roots.map(|root| &value.rational + &value.inverse_root_two * root);
    DifferenceInterval::new(lower, upper)
}

struct ConvectionContinuationRow {
    boundary: usize,
    arms: [EndpointDifference; 2],
}

pub(crate) struct ConvectionContinuationReport {
    orders: [VerticalOrder; 2],
    rows: Vec<ConvectionContinuationRow>,
}

impl ConvectionContinuationReport {
    pub(crate) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 2),
        }
    }

    pub(crate) fn compare(
        &mut self,
        boundary: usize,
        first: [&Receipt<'_>; 2],
        following: [&Receipt<'_>; 2],
    ) -> io::Result<()> {
        let measure = |arm: usize, name| {
            EndpointDifference::measure(first[arm], following[arm])
                .map_err(|error| io::Error::other(format!("{name} continuation ({error})")))
        };
        self.rows.push(ConvectionContinuationRow {
            boundary,
            arms: [measure(0, "candidate")?, measure(1, "control")?],
        });
        Ok(())
    }

    pub(crate) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Two-cell Galerkin convection continuation")?;
        writeln!(
            writer,
            "Each arm starts with its matched forced endpoint. The candidate transfers from order {sp}/{st} to {tp}/{tt}, and the control keeps order {sp}/{st}."
        )?;
        writeln!(
            writer,
            "Carry keeps the first convection update and reset starts the following cell with the linear velocity. The graph is identical at that join. Both paths then take the same scheduled wind step and a convection update at its endpoint."
        )?;
        writeln!(
            writer,
            "Height measures the full-area mean squared endpoint difference. Enstrophy is carry minus reset for the fixed-slab volume mean of |curl u|^2/2. Divide Q{FRACTIONAL_BITS} bounds by 2^{FRACTIONAL_BITS}. Signs are exact."
        )?;
        writeln!(
            writer,
            "boundary,trial,first_cell_start_s,shared_graph_at_s,following_cell_end_s,first_dt_s,following_dt_s,initial_height_mean_square_m2,endpoint_height_mean_square_lo_q96_m2,endpoint_height_mean_square_hi_q96_m2,endpoint_height_mean_square_sign,endpoint_enstrophy_delta_lo_q96_s-2,endpoint_enstrophy_delta_hi_q96_s-2,endpoint_enstrophy_delta_sign"
        )?;
        for row in &self.rows {
            for (arm, result) in ["candidate", "control"].into_iter().zip(&row.arms) {
                let [start, join, end, first_dt, following_dt] = [
                    result.first_start,
                    result.join,
                    result.end,
                    result.first_duration,
                    result.following_duration,
                ]
                .map(f64::from_bits);
                let height = &result.height_mean_square;
                let [height_lo, height_hi] =
                    DifferenceInterval::new(height.clone(), height.clone())
                        .outward_words(FRACTIONAL_BITS);
                let [enstrophy_lo, enstrophy_hi] =
                    enstrophy_interval(&result.enstrophy_delta).outward_words(FRACTIONAL_BITS);
                writeln!(
                    writer,
                    "{},{arm},{start},{join},{end},{first_dt},{following_dt},0,{height_lo},{height_hi},{},{enstrophy_lo},{enstrophy_hi},{}",
                    row.boundary,
                    sign_name(height.numer().sign()),
                    sign_name(result.enstrophy_delta.sign()),
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "continuation_tests.rs"]
mod tests;
