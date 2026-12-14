//! Two cubic wind impulses, with the second integrated on the carried graph.

use super::trajectory::{AffineWind, HeightPath};
use super::wake::WakeEndpoint;
use super::{
    ARMS, ExactMean, FRACTIONAL_BITS, Galerkin, SurfaceProjection, endpoint_time, mass_kick,
    method_name, order_words, reference_kinetic, rows, rows_iter, word_ratio,
};
use crate::projected_convection::galerkin::forced::{
    ExactStage, forced_stages_from_state, homogeneous_stages,
};
use crate::projected_convection::{SplitVelocity, validate_receipt_join};
use crate::stretching::sign_name;
use navier::free_surface::response::{MODES, Receipt, VerticalOrder, WAVES};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::io::{self, Write};

#[cfg(test)]
#[path = "feedback_tests.rs"]
mod tests;

fn validate_join(first: &Receipt<'_>, next: &Receipt<'_>) -> io::Result<()> {
    validate_receipt_join(first, next).map_err(|cause| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("wind impulse feedback receipt join disagrees on {cause:?}"),
        )
    })
}

fn wet_depth(height: &HeightPath, depth: &Q, path: &str) -> io::Result<ExactMean> {
    let lower = height.wet_depth_lower(depth);
    if lower.sign() != Sign::Plus {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("positive water depth is unresolved on the {path} wind impulse path"),
        ));
    }
    Ok(lower)
}

struct ForcedCell<'r, 'o> {
    receipt: &'r Receipt<'o>,
    stages: Vec<ExactStage>,
    height: HeightPath,
}

impl<'r, 'o> ForcedCell<'r, 'o> {
    fn solve(
        receipt: &'r Receipt<'o>,
        galerkin: &Galerkin,
        source: &ExactStage,
    ) -> io::Result<Self> {
        let stages = forced_stages_from_state(galerkin, source, receipt)?;
        let height = HeightPath::solved(receipt, source, &stages);
        Ok(Self {
            receipt,
            stages,
            height,
        })
    }

    fn end(&self) -> &ExactStage {
        self.stages.last().expect("stiffly accurate stage")
    }
}

// Both states are at the same clock and in the same operator's active basis.
// The receipt carries the provenance for checking the next original cell.
struct EndpointPair<'r, 'o> {
    receipt: &'r Receipt<'o>,
    reference: ExactStage,
    feedback: ExactStage,
}

impl<'r, 'o> EndpointPair<'r, 'o> {
    fn difference(&self) -> ExactStage {
        self.feedback.difference(&self.reference)
    }

    fn advance_stages(
        &self,
        galerkin: &Galerkin,
        next: &Receipt<'o>,
    ) -> io::Result<Vec<[ExactStage; 2]>> {
        validate_join(self.receipt, next)?;
        let reference = forced_stages_from_state(galerkin, &self.reference, next)?;
        let difference = homogeneous_stages(galerkin, &self.difference(), next)?;
        // Both solves check the weak residual at every node. Adding the
        // homogeneous stages to the forced stages gives the forced feedback
        // stages since the affine wind on the two paths is identical.
        Ok(reference
            .into_iter()
            .zip(difference)
            .map(|(reference, difference)| {
                let mut feedback = reference.clone();
                feedback.add_scaled(&difference, &Q::ONE);
                [reference, feedback]
            })
            .collect())
    }

    fn advance(&mut self, galerkin: &Galerkin, next: &'r Receipt<'o>) -> io::Result<()> {
        let [reference, feedback] = self
            .advance_stages(galerkin, next)?
            .pop()
            .expect("stiffly accurate stage");
        *self = Self {
            receipt: next,
            reference,
            feedback,
        };
        Ok(())
    }
}

struct TwoKickAdvance<'r, 'o> {
    pair: EndpointPair<'r, 'o>,
    galerkin: Galerkin,
    mass_scale: Q,
    potential_scales: [Q; MODES],
    depth_lower: [ExactMean; 3],
    first_energy: ExactMean,
    first_height_effect: ExactMean,
}

impl<'r, 'o> TwoKickAdvance<'r, 'o> {
    fn new(first: &'r Receipt<'o>, second: &'r Receipt<'o>) -> io::Result<Self> {
        validate_join(first, second)?;
        let operator = first.operator();
        let order = operator.order();
        let parameters = operator.parameters();
        let [h, rho, _, g, gamma, k0] = parameters.bits().map(word_ratio);
        let mass_scale = &rho * &h;
        let galerkin = Galerkin::new(parameters, order);
        let gravity = rho * g;
        let potential_scales = galerkin
            .wave_numbers_squared()
            .map(|square| (&gravity + &gamma * square) / BigInt::from(2));
        let projection = SurfaceProjection::new(order, &galerkin);

        let recorded_height = HeightPath::recorded(first);
        let first_depth = wet_depth(&recorded_height, &h, "first recorded")?;
        let first_impulse = projection.zeroth_impulse(
            &recorded_height,
            &AffineWind::new(first),
            &word_ratio(first.duration().to_bits()),
            &h,
            &k0,
        );
        let first_kick = mass_kick(&galerkin, order, &mass_scale, &first_impulse)?;
        let first_energy = reference_kinetic(&galerkin, &first_kick, &mass_scale);

        // The first receipt endpoint is bitwise the source of the second.
        // Both paths start from those original words, with one velocity kick
        // on the carried path. The coupled solve advances both height limbs.
        let source = ExactStage::from_words(first.endpoint(), order);
        let unperturbed = ForcedCell::solve(second, &galerkin, &source)?;
        let mut carried_source = source;
        carried_source.velocity.add_scaled(&first_kick, &Q::ONE);
        let carried = ForcedCell::solve(second, &galerkin, &carried_source)?;
        let reference_depth = wet_depth(&unperturbed.height, &h, "unperturbed second-cell")?;
        let feedback_depth = wet_depth(&carried.height, &h, "carried second-cell")?;
        let first_height_effect =
            WakeEndpoint::origin_elevation(&carried.end().difference(unperturbed.end()));

        let install = |path: &ForcedCell<'_, '_>| {
            let duration = word_ratio(path.receipt.duration().to_bits());
            let wind = AffineWind::new(path.receipt);
            let impulse = projection.zeroth_impulse(&path.height, &wind, &duration, &h, &k0);
            let kick = mass_kick(&galerkin, order, &mass_scale, &impulse)?;
            // The path determines the impulse only. Both impulses update the
            // carried endpoint, preserving its full height and clock.
            let mut installed = carried.end().clone();
            installed.velocity.add_scaled(&kick, &Q::ONE);
            Ok::<_, io::Error>(installed)
        };
        let pair = EndpointPair {
            receipt: second,
            reference: install(&unperturbed)?,
            feedback: install(&carried)?,
        };
        Ok(Self {
            pair,
            galerkin,
            mass_scale,
            potential_scales,
            depth_lower: [first_depth, reference_depth, feedback_depth],
            first_energy,
            first_height_effect,
        })
    }

    fn sample(&self) -> WakeEndpoint {
        WakeEndpoint::measure(
            self.pair.receipt,
            &self.pair.difference(),
            &self.galerkin,
            &self.mass_scale,
            &self.potential_scales,
        )
    }

    fn advance(&mut self, next: &'r Receipt<'o>) -> io::Result<()> {
        self.pair.advance(&self.galerkin, next)
    }
}

struct Arm {
    order: VerticalOrder,
    first_start: f64,
    first_end: f64,
    depth_lower: [BigInt; 3],
    first_energy: ExactMean,
    first_height_effect: ExactMean,
    second_velocity_difference: SplitVelocity,
    wake: Vec<WakeEndpoint>,
}

impl Arm {
    fn measure<'o>(first: &Receipt<'o>, following: &[Box<Receipt<'o>>]) -> io::Result<Self> {
        let [second, suffix @ ..] = following else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "wind impulse feedback needs a successor for the second impulse",
            ));
        };
        let mut replay = TwoKickAdvance::new(first, second)?;
        let second_velocity_difference = replay.pair.difference().velocity;
        let mut wake = Vec::with_capacity(following.len());
        wake.push(replay.sample());
        for cell in suffix {
            replay.advance(cell)?;
            let next = replay.sample();
            let mut change = next.mechanical_energy.clone();
            change.add_scaled(
                &wake.last().expect("initial sample").mechanical_energy,
                &-Q::ONE,
            );
            if next.mechanical_energy.sign() == Sign::Minus || change.sign() == Sign::Plus {
                return Err(io::Error::other(
                    "wind impulse feedback has invalid suffix perturbation energy",
                ));
            }
            wake.push(next);
        }
        Ok(Self {
            order: first.operator().order(),
            first_start: first.start(),
            first_end: f64::from_bits(endpoint_time(first)),
            depth_lower: replay.depth_lower.map(|value| {
                let [lower, _] = value.outward_words();
                lower
            }),
            first_energy: replay.first_energy,
            first_height_effect: replay.first_height_effect,
            second_velocity_difference,
            wake,
        })
    }

    fn second_end(&self) -> f64 {
        f64::from_bits(self.wake[0].time)
    }
}

pub(crate) struct FeedbackReport {
    boundary: usize,
    arms: [Arm; 2],
}

impl FeedbackReport {
    pub(crate) fn measure<'o>(
        boundary: usize,
        first: [&Receipt<'o>; 2],
        following: [&[Box<Receipt<'o>>]; 2],
    ) -> io::Result<Self> {
        let arm = |i: usize| {
            Arm::measure(first[i], following[i]).map_err(|error| {
                io::Error::new(
                    error.kind(),
                    format!("{} moving-graph wind impulse feedback ({error})", ARMS[i]),
                )
            })
        };
        Ok(Self {
            boundary,
            arms: [arm(0)?, arm(1)?],
        })
    }

    pub(crate) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        writeln!(writer)?;
        writeln!(writer, "Two-kick moving-graph wind impulse feedback")?;
        writeln!(
            writer,
            "Both paths apply the same first cubic graph-minus-lid impulse. The reference integrates the second impulse on the unperturbed forced graph. Feedback integrates it on the graph changed by the first kick. Both second impulses update the same carried endpoint. Each kick changes only velocity and preserves both height phases in every mode."
        )?;
        writeln!(
            writer,
            "The three depth lower bounds certify wetness throughout the first recorded, second unperturbed, and second carried paths. The first-kick height change is carried minus unperturbed at the origin at the end of the second cell."
        )?;
        writeln!(
            writer,
            "Velocity and wake differences are feedback minus reference. Origin elevation is evaluated at (x,y)=(0,0). Perturbation energy is the reference-slab kinetic energy of the velocity difference plus the quadratic gravity and capillary energy of the height difference per projected square metre. Divide outward Q{FRACTIONAL_BITS} bounds by 2^{FRACTIONAL_BITS}."
        )?;
        writeln!(
            writer,
            "boundary,arm,first_cell_start_s,first_kick_time_s,second_kick_time_s,poloidal_order,transverse_order,first_depth_lower_q96_m,reference_depth_lower_q96_m,feedback_depth_lower_q96_m,first_kick_origin_change_lower_q96_m,first_kick_origin_change_upper_q96_m,first_kick_origin_change_sign,first_kick_energy_lower_q96_J_m-2,first_kick_energy_upper_q96_J_m-2"
        )?;
        let boundary = self.boundary;
        for (name, arm) in ARMS.into_iter().zip(&self.arms) {
            let Arm {
                first_start,
                first_end,
                depth_lower: [first, reference, feedback],
                ..
            } = arm;
            let second_end = arm.second_end();
            let [p, t] = order_words(arm.order);
            let [lo, hi] = arm.first_height_effect.outward_words();
            let sign = sign_name(arm.first_height_effect.sign());
            let [energy_lo, energy_hi] = arm.first_energy.outward_words();
            writeln!(
                writer,
                "{boundary},{name},{first_start},{first_end},{second_end},{p},{t},{first},{reference},{feedback},{lo},{hi},{sign},{energy_lo},{energy_hi}"
            )?;
        }
        self.write_velocity(writer)?;
        self.write_wake(writer)
    }

    fn write_velocity(&self, writer: &mut impl Write) -> io::Result<()> {
        writeln!(
            writer,
            "boundary,arm,second_kick_time_s,wave_x,wave_y,sector,shape,phase,unit,velocity_difference_lower_q96,velocity_difference_upper_q96,velocity_difference_sign"
        )?;
        for (name, arm) in ARMS.into_iter().zip(&self.arms) {
            let coordinates = rows(arm.order, |mode, transverse, row, phase| {
                (mode, transverse, row, phase)
            });
            let SplitVelocity {
                rational,
                inverse_root_two,
            } = &arm.second_velocity_difference;
            for ((&(mode, transverse, row, phase), a), b) in rows_iter(&coordinates)
                .zip(rows_iter(rational))
                .zip(rows_iter(inverse_root_two))
            {
                let [x, y] = WAVES[mode];
                let [sector, unit] = if transverse {
                    ["transverse", "m2_s-1"]
                } else {
                    ["poloidal", "m_s-1"]
                };
                let phase = ["cos", "sin"][phase];
                let value = ExactMean::from_parts([a.clone(), b / BigInt::from(2)]);
                let [lo, hi] = value.outward_words();
                let sign = sign_name(value.sign());
                writeln!(
                    writer,
                    "{},{name},{},{x},{y},{sector},{row},{phase},{unit},{lo},{hi},{sign}",
                    self.boundary,
                    arm.second_end(),
                )?;
            }
        }
        Ok(())
    }

    fn write_wake(&self, writer: &mut impl Write) -> io::Result<()> {
        writeln!(
            writer,
            "boundary,arm,second_kick_time_s,elapsed_cells,sample_time_s,method,origin_elevation_lower_q96_m,origin_elevation_upper_q96_m,origin_elevation_sign,perturbation_energy_lower_q96_J_m-2,perturbation_energy_upper_q96_J_m-2"
        )?;
        for (name, arm) in ARMS.into_iter().zip(&self.arms) {
            let second_end = arm.second_end();
            for (elapsed, sample) in arm.wake.iter().enumerate() {
                let time = f64::from_bits(sample.time);
                let method = method_name(sample.method);
                let [lo, hi] = sample.origin_elevation.outward_words();
                let sign = sign_name(sample.origin_elevation.sign());
                let [energy_lo, energy_hi] = sample.mechanical_energy.outward_words();
                writeln!(
                    writer,
                    "{},{name},{second_end},{elapsed},{time},{method},{lo},{hi},{sign},{energy_lo},{energy_hi}",
                    self.boundary,
                )?;
            }
        }
        Ok(())
    }
}
