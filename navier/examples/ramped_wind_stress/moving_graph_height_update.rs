//! Install a signed graph height update and follow it through one original wind cell.

use super::moving_graph_kinematics::spectrum::{ExactMean, Spectrum, Wave};
use super::moving_graph_kinetic_energy::ARMS;
use super::moving_graph_wind_impulse::method_name;
use super::order_words;
use super::projected_convection::galerkin::{
    Galerkin,
    forced::{ExactStage, forced_stages_from_state, height_step::HeightStep},
};
use super::projected_convection::validate_receipt_join;
use navier::free_surface::response::{MODES, Method, Receipt, VerticalOrder, WAVES};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{
    collections::{BTreeMap, btree_map::Entry},
    io::{self, Write},
};

#[path = "moving_graph_height_update/footprint.rs"]
mod footprint;
#[path = "moving_graph_height_update/footprint_descriptor.rs"]
pub(crate) mod footprint_descriptor;
#[path = "moving_graph_height_update/integration.rs"]
mod integration;
#[cfg(test)]
#[path = "moving_graph_height_update/tests.rs"]
mod tests;

use footprint::Footprint;
use integration::IntegratedHeight;

struct JoinedReceipts<'a, 'o> {
    impulse: &'a Receipt<'o>,
    following: &'a Receipt<'o>,
}

impl<'a, 'o> JoinedReceipts<'a, 'o> {
    fn new(impulse: &'a Receipt<'o>, following: &'a Receipt<'o>) -> io::Result<Self> {
        validate_receipt_join(impulse, following).map_err(|cause| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("height update requires the original receipt join ({cause:?})"),
            )
        })?;
        Ok(Self { impulse, following })
    }
}

/// Amplitudes in the normalized cosine and sine phases. Each is a + b/sqrt(2).
#[derive(Clone, Debug, PartialEq, Eq)]
struct PhasePair {
    rational: [Q; 2],
    inverse_root_two: [Q; 2],
}

impl PhasePair {
    fn from_spectrum(spectrum: &Spectrum, wave: Wave) -> Self {
        let [rational, inverse_root_two] = spectrum.normalized_phases(wave);
        Self {
            rational,
            inverse_root_two,
        }
    }

    fn from_stage(state: &ExactStage, mode: usize) -> Self {
        Self {
            rational: state.height[mode].clone(),
            inverse_root_two: state.height_inverse_root_two[mode].clone(),
        }
    }

    fn scaled(&self, multiplier: &Q) -> Self {
        Self {
            rational: self.rational.each_ref().map(|phase| phase * multiplier),
            inverse_root_two: self
                .inverse_root_two
                .each_ref()
                .map(|phase| phase * multiplier),
        }
    }

    fn is_zero(&self) -> bool {
        self.rational
            .iter()
            .chain(&self.inverse_root_two)
            .all(|phase| *phase == Q::ZERO)
    }

    fn origin(&self) -> ExactMean {
        // At the origin, the normalized cosine is sqrt(2) and the sine is zero.
        ExactMean::from_parts([self.inverse_root_two[0].clone(), self.rational[0].clone()])
    }

    fn mean_square(&self) -> ExactMean {
        let two = BigInt::from(2);
        self.rational
            .iter()
            .zip(&self.inverse_root_two)
            .map(|(a, b)| ExactMean::from_parts([a.pow(2) + b.pow(2) / &two, a * b]))
            .sum()
    }
}

struct HeightBands {
    retained: [PhasePair; MODES],
    generated: Vec<(Wave, PhasePair)>,
}

impl HeightBands {
    fn from_spectrum(spectrum: Spectrum) -> Self {
        let retained = WAVES.map(|wave| PhasePair::from_spectrum(&spectrum, wave));
        let generated = spectrum
            .waves()
            .filter(|wave| {
                let [x, y] = *wave;
                (x > 0 || (x == 0 && y > 0)) && !WAVES.contains(wave)
            })
            .map(|wave| (wave, PhasePair::from_spectrum(&spectrum, wave)))
            .collect();
        Self {
            retained,
            generated,
        }
    }

    fn installed(&self, cell: &Receipt<'_>) -> [ExactStage; 2] {
        let original = ExactStage::from_words(cell.endpoint(), cell.operator().order());
        let mut corrected = original.clone();
        for (mode, pair) in self.retained.iter().enumerate() {
            for phase in 0..2 {
                corrected.height[mode][phase] += &pair.rational[phase];
                corrected.height_inverse_root_two[mode][phase] += &pair.inverse_root_two[phase];
            }
        }
        [original, corrected]
    }

    fn follow(&self, joined: &JoinedReceipts<'_, '_>) -> io::Result<[BandReadings; 2]> {
        let [original, corrected] = self.installed(joined.impulse);
        let operator = joined.following.operator();
        let galerkin = Galerkin::new(operator.parameters(), operator.order());

        // Use the original receipt's joined clock and affine wind for both
        // exact solves. The unperturbed height, wind, and velocity cancel in
        // their difference, while the installed height drives the response.
        let reference_stages = forced_stages_from_state(&galerkin, &original, joined.following)?;
        let corrected_stages = forced_stages_from_state(&galerkin, &corrected, joined.following)?;
        let difference: Vec<_> = corrected_stages
            .iter()
            .zip(&reference_stages)
            .map(|(corrected, reference)| corrected.difference(reference))
            .collect();
        let endpoint = difference
            .last()
            .expect("stiffly accurate method has a stage");
        let mut unit_steps = BTreeMap::new();
        let mut retained = BandReadings::default();
        for (mode, (wave, pair)) in WAVES.into_iter().zip(&self.retained).enumerate() {
            let step = unit_step(&mut unit_steps, wave, &galerkin, joined.following)?;
            if !retained_stages_match(pair, mode, &difference, step) {
                return Err(io::Error::other(format!(
                    "retained forced difference disagrees with the homogeneous response at {wave:?}"
                )));
            }
            retained.add(wave, pair, &PhasePair::from_stage(endpoint, mode), step);
        }
        let mut generated = BandReadings::default();
        for (wave, pair) in &self.generated {
            let step = unit_step(&mut unit_steps, *wave, &galerkin, joined.following)?;
            // The full state of each generated phase is its source amplitude
            // times the unit response, including the induced poloidal velocity.
            let endpoint_height = step
                .stages
                .last()
                .and_then(|stage| stage.last())
                .expect("height row");
            generated.add(*wave, pair, &pair.scaled(endpoint_height), step);
        }
        Ok([retained, generated])
    }
}

fn unit_step<'a>(
    steps: &'a mut BTreeMap<i32, HeightStep>,
    wave @ [x, y]: Wave,
    galerkin: &Galerkin,
    following: &Receipt<'_>,
) -> io::Result<&'a HeightStep> {
    // The poloidal-height block and energy depend on k only through |k|^2.
    // The integrated spectrum has bounded integer coordinates.
    match steps.entry(x * x + y * y) {
        Entry::Occupied(entry) => Ok(entry.into_mut()),
        Entry::Vacant(entry) => Ok(entry.insert(HeightStep::from_cell(galerkin, wave, following)?)),
    }
}

fn retained_stages_match(
    pair: &PhasePair,
    mode: usize,
    actual: &[ExactStage],
    response: &HeightStep,
) -> bool {
    actual.len() == response.stages.len()
        && actual
            .iter()
            .zip(&response.stages)
            .all(|(difference, unit)| {
                let (height, poloidal) = unit.split_last().expect("height row");
                PhasePair::from_stage(difference, mode) == pair.scaled(height)
                    && [
                        (&pair.rational, &difference.velocity.rational[mode]),
                        (
                            &pair.inverse_root_two,
                            &difference.velocity.inverse_root_two[mode],
                        ),
                    ]
                    .into_iter()
                    .all(|(amplitude, velocity)| {
                        velocity.poloidal.len() == poloidal.len()
                            && velocity
                                .poloidal
                                .iter()
                                .zip(poloidal)
                                .all(|(actual, unit)| {
                                    actual == &amplitude.each_ref().map(|phase| phase * unit)
                                })
                            && velocity
                                .transverse
                                .iter()
                                .flatten()
                                .all(|value| *value == Q::ZERO)
                    })
            })
}

#[derive(Default)]
struct BandReadings {
    source_pairs: usize,
    elevations: [ElevationReadings; 2],
}

impl BandReadings {
    fn add(&mut self, wave: Wave, installed: &PhasePair, following: &PhasePair, step: &HeightStep) {
        if installed.is_zero() {
            return;
        }
        self.source_pairs += 1;
        let source_power = installed.mean_square();
        // By Fourier orthogonality, the two phase powers scale the unit
        // mechanical energy with no cross term between phases or waves.
        for (readings, (pair, energy)) in self.elevations.iter_mut().zip([
            (installed, &step.initial_energy),
            (following, &step.endpoint_energy),
        ]) {
            let origin = pair.origin();
            readings.origin.add_scaled(&origin, &Q::ONE);
            readings.footprint.add(wave, &origin);
            readings
                .height_mean_square
                .add_scaled(&pair.mean_square(), &Q::ONE);
            readings.mechanical_energy.add_scaled(&source_power, energy);
        }
    }
}

#[derive(Default)]
struct ElevationReadings {
    origin: ExactMean,
    footprint: Footprint,
    height_mean_square: ExactMean,
    mechanical_energy: ExactMean,
}

impl ElevationReadings {
    fn outward_words(&self) -> [[BigInt; 2]; 4] {
        [
            self.origin.outward_words(),
            self.footprint.outward_words(),
            self.height_mean_square.outward_words(),
            self.mechanical_energy.outward_words(),
        ]
    }
}

struct CellClock {
    start: f64,
    duration: f64,
    method: Method,
    stage_one: f64,
    stage_two: Option<f64>,
}

impl CellClock {
    fn from_receipt(receipt: &Receipt<'_>) -> Self {
        Self {
            start: receipt.start(),
            duration: receipt.duration(),
            method: receipt.method(),
            stage_one: receipt.stage_times()[0],
            stage_two: receipt.stage_times().get(1).copied(),
        }
    }

    fn endpoint(&self) -> f64 {
        self.stage_two.unwrap_or(self.stage_one)
    }

    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        write!(
            writer,
            ",{},{},{},{},",
            self.start,
            self.duration,
            method_name(self.method),
            self.stage_one
        )?;
        if let Some(time) = self.stage_two {
            write!(writer, "{time}")?;
        }
        Ok(())
    }
}

struct ArmReport {
    order: VerticalOrder,
    parameters: [u64; 6],
    clocks: [CellClock; 2],
    dense_degree: usize,
    rate_degree: usize,
    axis_factors: usize,
    wet_depth_lower_q96: [BigInt; 2],
    bands: [BandReadings; 2],
}

impl ArmReport {
    fn measure(first: &Receipt<'_>, following: &Receipt<'_>) -> io::Result<Self> {
        let joined = JoinedReceipts::new(first, following)?;
        let impulse = IntegratedHeight::measure(first)?;
        let bands = HeightBands::from_spectrum(impulse.elevation).follow(&joined)?;
        for band in &bands {
            let [start, end] = &band.elevations;
            let energy_drop = ExactMean::from_parts(std::array::from_fn(|i| {
                &start.mechanical_energy.parts()[i] - &end.mechanical_energy.parts()[i]
            }));
            if energy_drop.sign() == Sign::Minus || end.mechanical_energy.sign() == Sign::Minus {
                return Err(io::Error::other(
                    "height band violates mechanical energy nonincrease",
                ));
            }
        }
        Ok(Self {
            order: first.operator().order(),
            parameters: first.operator().parameters().bits(),
            clocks: [first, following].map(CellClock::from_receipt),
            dense_degree: impulse.dense_degree,
            rate_degree: impulse.rate_degree,
            axis_factors: impulse.axis_factors,
            wet_depth_lower_q96: impulse.wet_depth_lower.outward_words(),
            bands,
        })
    }
}

pub(super) struct HeightUpdateReport {
    boundary: usize,
    before: VerticalOrder,
    arms: Box<[ArmReport; 2]>,
}

impl HeightUpdateReport {
    pub(super) fn measure(
        boundary: usize,
        before: VerticalOrder,
        receipts: [(&Receipt<'_>, &Receipt<'_>); 2],
    ) -> io::Result<Self> {
        let [candidate, hold] = receipts;
        let arm = |name, (first, following)| {
            ArmReport::measure(first, following).map_err(|error| {
                io::Error::new(error.kind(), format!("height update for {name} ({error})"))
            })
        };
        let arms = Box::new([arm(ARMS[0], candidate)?, arm(ARMS[1], hold)?]);
        Ok(Self {
            boundary,
            before,
            arms,
        })
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        writeln!(writer)?;
        writeln!(
            writer,
            "Signed moving-graph height update and one following reference-slab wind cell. Divide Q96 words by 2^96."
        )?;
        writeln!(
            writer,
            "The normalized footprint is a square centered at the origin with quarter-period sides and area fraction 1/16."
        )?;
        writeln!(
            writer,
            "height_update_source,arm,handoff_boundary,before_poloidal_order,before_transverse_order,poloidal_order,transverse_order,impulse_start_s,impulse_duration_s,impulse_method,impulse_stage_1_s,impulse_stage_2_s,following_start_s,following_duration_s,following_method,following_stage_1_s,following_stage_2_s,dense_degree,rate_degree_bound,quadrature_nodes,abs_nx_bound,abs_ny_bound,wet_depth_bound_lower_q96_m,wet_depth_bound_upper_q96_m,h_m,rho_kg_m-3,mu_Pa_s,g_m_s-2,gamma_N_m-1,k0_m-1"
        )?;
        let [old_p, old_t] = order_words(self.before);
        for (name, arm) in ARMS.into_iter().zip(self.arms.iter()) {
            let [p, t] = order_words(arm.order);
            write!(
                writer,
                "height_update_source,{name},{},{old_p},{old_t},{p},{t}",
                self.boundary
            )?;
            for cell in &arm.clocks {
                cell.write(writer)?;
            }
            let [wet_lower, wet_upper] = &arm.wet_depth_lower_q96;
            write!(
                writer,
                ",{},{},{},{},{},{wet_lower},{wet_upper}",
                arm.dense_degree,
                arm.rate_degree,
                arm.rate_degree + 1,
                arm.axis_factors,
                2 * arm.axis_factors
            )?;
            for parameter in arm.parameters.map(f64::from_bits) {
                write!(writer, ",{parameter}")?;
            }
            writeln!(writer)?;
        }
        writeln!(
            writer,
            "height_update_sample,arm,endpoint,endpoint_time_s,band,source_pairs,origin_lower_q96_m,origin_upper_q96_m,footprint_lower_q96_m,footprint_upper_q96_m,height_mean_square_lower_q96_m2,height_mean_square_upper_q96_m2,mechanical_energy_lower_q96_J_m-2,mechanical_energy_upper_q96_J_m-2"
        )?;
        for (name, arm) in ARMS.into_iter().zip(self.arms.iter()) {
            for (i, endpoint) in ["install", "following"].into_iter().enumerate() {
                let time = arm.clocks[i].endpoint();
                for (band_name, band) in ["retained", "generated"].into_iter().zip(&arm.bands) {
                    write!(
                        writer,
                        "height_update_sample,{name},{endpoint},{time},{band_name},{}",
                        band.source_pairs
                    )?;
                    for [lower, upper] in band.elevations[i].outward_words() {
                        write!(writer, ",{lower},{upper}")?;
                    }
                    writeln!(writer)?;
                }
            }
        }
        Ok(())
    }
}
