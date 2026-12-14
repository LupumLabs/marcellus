//! Carry a single impulse through the remaining reference-slab wind cells.

use super::{ARMS, AreaError, ExactMean, FRACTIONAL_BITS, WindImpulseKick, reference_kinetic};
use crate::order_words;
use crate::projected_convection::galerkin::{
    Galerkin,
    forced::{ExactStage, homogeneous_endpoint},
};
use crate::projected_convection::{ReceiptJoinError, endpoint_time, validate_receipt_join};
use crate::stretching::{sign_name, word_ratio};
use navier::free_surface::response::{MODES, Method, Receipt, VerticalOrder};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{
    fmt::{self, Display},
    io::{self, Write},
};

#[cfg(test)]
#[path = "wake_tests.rs"]
mod tests;

const SAMPLE_HEADER: &str = "boundary,arm,source_cell_end_s,elapsed_cells,sample_time_s,method,poloidal_order,transverse_order";

#[derive(Debug)]
pub(super) enum WakeError {
    Join {
        elapsed_cells: usize,
        cause: ReceiptJoinError,
    },
    Solve {
        elapsed_cells: usize,
        cause: io::Error,
    },
    SourceEnergy,
    Energy {
        elapsed_cells: usize,
    },
}

impl Display for WakeError {
    fn fmt(&self, writer: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Join {
                elapsed_cells,
                cause,
            } => {
                let field = match cause {
                    ReceiptJoinError::Operator => "operator",
                    ReceiptJoinError::Time => "clock",
                    ReceiptJoinError::Source => "original endpoint coefficients",
                    ReceiptJoinError::Wind => "wind load",
                };
                write!(
                    writer,
                    "cell {elapsed_cells} disagrees with the previous receipt's {field}"
                )
            }
            Self::Solve {
                elapsed_cells,
                cause,
            } => {
                write!(
                    writer,
                    "exact linear step in cell {elapsed_cells} ({cause})"
                )
            }
            Self::SourceEnergy => write!(
                writer,
                "source perturbation energy disagrees with impulse self-energy"
            ),
            Self::Energy { elapsed_cells } => {
                write!(
                    writer,
                    "cell {elapsed_cells} violates nonnegative, nonincreasing perturbation energy"
                )
            }
        }
    }
}

#[derive(Debug)]
pub(super) struct WakeEndpoint {
    pub(super) time: u64,
    pub(super) method: Method,
    pub(super) origin_elevation: ExactMean,
    pub(super) mechanical_energy: ExactMean,
}

impl WakeEndpoint {
    pub(super) fn origin_elevation(state: &ExactStage) -> ExactMean {
        // At (0, 0), each cosine phase is sqrt(2) and each sine phase vanishes.
        ExactMean::from_parts(
            [&state.height_inverse_root_two, &state.height]
                .map(|limb| limb.iter().map(|phases| &phases[0]).sum()),
        )
    }

    pub(super) fn measure(
        receipt: &Receipt<'_>,
        state: &ExactStage,
        galerkin: &Galerkin,
        mass_scale: &Q,
        potential_scales: &[Q; MODES],
    ) -> Self {
        let mut mechanical_energy = reference_kinetic(galerkin, &state.velocity, mass_scale);
        for ((rational, radical), scale) in state
            .height
            .iter()
            .zip(&state.height_inverse_root_two)
            .zip(potential_scales)
        {
            // The normalized real phases are orthonormal over the horizontal period.
            for (a, b) in rational.iter().zip(radical) {
                let square = ExactMean::from_parts([a * a + (b * b) / BigInt::from(2), a * b]);
                mechanical_energy.add_scaled(&square, scale);
            }
        }
        Self {
            time: endpoint_time(receipt),
            method: receipt.method(),
            origin_elevation: Self::origin_elevation(state),
            mechanical_energy,
        }
    }
}

#[derive(Debug)]
pub(super) struct WindImpulseWake {
    order: VerticalOrder,
    endpoints: Vec<WakeEndpoint>,
    area_error: Option<AreaError>,
}

impl WindImpulseWake {
    pub(super) fn measure(
        kick: WindImpulseKick<'_, '_>,
        following: &[Box<Receipt<'_>>],
    ) -> Result<Self, WakeError> {
        let WindImpulseKick {
            receipt,
            increment,
            self_energy,
            area_error,
        } = kick;
        let operator = receipt.operator();
        let order = operator.order();
        let parameters = operator.parameters();
        let galerkin = Galerkin::new(parameters, order);
        let [h, rho, _, g, gamma, _] = parameters.bits().map(word_ratio);
        let mass_scale = &rho * h;
        let gravity = rho * g;
        let potential_scales = galerkin
            .wave_numbers_squared()
            .map(|square| (&gravity + &gamma * square) / BigInt::from(2));

        // Both trajectories inherit the source receipt's height at the kick.
        let mut state = ExactStage {
            velocity: increment,
            height: Default::default(),
            height_inverse_root_two: Default::default(),
        };
        let read = |cell: &Receipt<'_>, state: &ExactStage| {
            WakeEndpoint::measure(cell, state, &galerkin, &mass_scale, &potential_scales)
        };
        let mut previous = receipt;
        let mut endpoint = read(receipt, &state);
        if endpoint.mechanical_energy != self_energy || self_energy.sign() == Sign::Minus {
            return Err(WakeError::SourceEnergy);
        }
        let mut endpoints = Vec::with_capacity(following.len() + 1);
        for (index, cell) in following.iter().enumerate() {
            let elapsed_cells = index + 1;
            // Check the baseline join independently of the carried perturbation.
            validate_receipt_join(previous, cell).map_err(|cause| WakeError::Join {
                elapsed_cells,
                cause,
            })?;
            state = homogeneous_endpoint(&galerkin, &state, cell).map_err(|cause| {
                WakeError::Solve {
                    elapsed_cells,
                    cause,
                }
            })?;
            let next = read(cell, &state);
            let mut energy_change = next.mechanical_energy.clone();
            energy_change.add_scaled(&endpoint.mechanical_energy, &-Q::ONE);
            if next.mechanical_energy.sign() == Sign::Minus || energy_change.sign() == Sign::Plus {
                return Err(WakeError::Energy { elapsed_cells });
            }
            endpoints.push(endpoint);
            previous = cell;
            endpoint = next;
        }
        endpoints.push(endpoint);
        Ok(Self {
            order,
            endpoints,
            area_error,
        })
    }
}

pub(super) fn write(
    writer: &mut impl Write,
    wakes: &[(usize, [WindImpulseWake; 2])],
) -> io::Result<()> {
    writeln!(writer)?;
    writeln!(writer, "Moving-graph wind impulse wake")?;
    writeln!(
        writer,
        "Each arm applies one whole-cell moving-graph wind impulse at its source endpoint. Later samples carry the coupled height and velocity difference through every remaining recorded wind cell."
    )?;
    writeln!(
        writer,
        "Elapsed cells are counted from the source endpoint. The method is the integrator of the cell ending at the sample."
    )?;
    writeln!(
        writer,
        "Origin elevation is corrected minus uncorrected at (x,y)=(0,0). Perturbation energy is the reference-slab kinetic energy of the velocity difference plus the quadratic gravity and capillary energy of the height difference, per square metre of horizontal area."
    )?;
    writeln!(
        writer,
        "Divide outward Q{FRACTIONAL_BITS} bounds by 2^{FRACTIONAL_BITS}. Elevation signs and endpoint energy comparisons use exact values."
    )?;
    writeln!(
        writer,
        "{SAMPLE_HEADER},origin_elevation_lower_q{FRACTIONAL_BITS}_m,origin_elevation_upper_q{FRACTIONAL_BITS}_m,origin_elevation_sign,perturbation_energy_lower_q{FRACTIONAL_BITS}_J_m-2,perturbation_energy_upper_q{FRACTIONAL_BITS}_J_m-2"
    )?;
    write_samples(writer, wakes, |writer, _, _, endpoint| {
        let [eta_lower, eta_upper] = endpoint.origin_elevation.outward_words();
        let sign = sign_name(endpoint.origin_elevation.sign());
        let [energy_lower, energy_upper] = endpoint.mechanical_energy.outward_words();
        writeln!(
            writer,
            ",{eta_lower},{eta_upper},{sign},{energy_lower},{energy_upper}"
        )
    })
}

pub(super) fn write_true_area(
    writer: &mut impl Write,
    wakes: &[(usize, [WindImpulseWake; 2])],
) -> io::Result<()> {
    writeln!(writer)?;
    writeln!(writer, "True-area moving-graph wind impulse wake")?;
    writeln!(
        writer,
        "Each interval encloses the response to a source impulse with the square-root graph area factor. The prescribed reference trajectory, Cartesian wind, lid impulse and linear suffix are shared with the cubic wake."
    )?;
    writeln!(
        writer,
        "Origin elevation is corrected minus uncorrected at (x,y)=(0,0). The whole-cell remainder in every active test row gives an energy bound and an elevation error radius about the cubic wake. The radius and elevation difference are zero at the source, where the kick changes only velocity."
    )?;
    writeln!(
        writer,
        "Divide outward Q{FRACTIONAL_BITS} words by 2^{FRACTIONAL_BITS} for metres. Signs use the displayed interval when source clearance is proved. When clearance is unresolved, the interval covers the polynomial extension of the test profiles to all depths and the physical sign is unresolved."
    )?;
    writeln!(
        writer,
        "{SAMPLE_HEADER},source_clearance,area_error_upper_q{FRACTIONAL_BITS}_m,true_area_origin_elevation_lower_q{FRACTIONAL_BITS}_m,true_area_origin_elevation_upper_q{FRACTIONAL_BITS}_m,true_area_origin_elevation_sign"
    )?;
    write_samples(writer, wakes, |writer, wake, elapsed_cells, endpoint| {
        let error = wake
            .area_error
            .as_ref()
            .expect("true-area section requires a source radius for each wake");
        let clearance = error.clearance.label();
        let enclosure = error.enclose(&endpoint.origin_elevation, elapsed_cells);
        let [lower, upper] = enclosure.words;
        let sign = enclosure.sign.label();
        writeln!(
            writer,
            ",{clearance},{},{lower},{upper},{sign}",
            enclosure.area_error
        )
    })
}

fn write_samples<W: Write>(
    writer: &mut W,
    wakes: &[(usize, [WindImpulseWake; 2])],
    mut values: impl FnMut(&mut W, &WindImpulseWake, usize, &WakeEndpoint) -> io::Result<()>,
) -> io::Result<()> {
    for (boundary, arms) in wakes {
        for (arm, wake) in ARMS.into_iter().zip(arms) {
            let source_end = f64::from_bits(wake.endpoints[0].time);
            let [poloidal, transverse] = order_words(wake.order);
            for (elapsed_cells, endpoint) in wake.endpoints.iter().enumerate() {
                let time = f64::from_bits(endpoint.time);
                let method = super::method_name(endpoint.method);
                write!(
                    writer,
                    "{boundary},{arm},{source_end},{elapsed_cells},{time},{method},{poloidal},{transverse}"
                )?;
                values(writer, wake, elapsed_cells, endpoint)?;
            }
        }
    }
    Ok(())
}
