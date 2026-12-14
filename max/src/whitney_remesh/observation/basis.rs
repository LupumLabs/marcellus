use std::num::NonZeroU64;

use crate::{RationalValue, ellipsoid_curl::Rational};

use super::super::{
    PlanarCoarseField, PlanarFineField, PlanarWhitneyRemap, PlanarWriteError, PlanarWriteWitness,
    VerifiedPlanarWrite, encode, filled,
    geometry::{Cell, Geometry},
    old_value, replay, reserve, word,
};
use super::PlanarLoopObservationError::{
    self, Allocation, Arithmetic, CoarseElectricShape, CoarseMagneticShape, FineField,
    FineMidpointGauss, NotAnnulus, Projection, WaveCurl, WaveMass, WaveShape,
};

const ZERO_WORD: RationalValue = RationalValue {
    numerator: 0,
    denominator: NonZeroU64::MIN,
};

#[derive(Debug)]
pub(super) struct Basis<'mesh> {
    writer: VerifiedPlanarWrite<'mesh>,
    cycle: &'mesh [i8],
    midpoint: MidpointGradient,
    pub(super) wave_energy: Rational,
    pub(super) flux_energy: Rational,
    pub(super) wave_loop: Rational,
}

pub(super) struct Decomposition {
    pub(super) coarse: PlanarCoarseField,
    pub(super) base_charge: Rational,
    pub(super) hidden: [Rational; 2],
}

impl<'mesh> Basis<'mesh> {
    pub(super) fn geometry(&self) -> &'mesh Geometry {
        self.writer.geometry
    }

    pub(super) fn verify(
        remap: &'mesh PlanarWhitneyRemap,
        projected: &[[RationalValue; 2]],
        wave: &[RationalValue],
    ) -> Result<Self, PlanarLoopObservationError> {
        let geometry = &remap.geometry;
        let cycle = geometry.inner_cycle().ok_or(NotAnnulus)?;
        let witness = PlanarWriteWitness {
            projected,
            correction: projected,
        };
        let (writer, _) = remap
            .check_write(usize::MAX, ZERO_WORD, witness)
            .map_err(Projection)?;
        let (wave_energy, flux_energy) = verify_wave(geometry, wave)?;
        let wave_loop =
            cycle_sum(cycle, |edge| old_value(geometry.old[edge], wave)).ok_or(Arithmetic)?;
        let midpoint = MidpointGradient::assemble(geometry, cycle, &writer.correction)?;
        Ok(Self {
            writer,
            cycle,
            midpoint,
            wave_energy,
            flux_energy,
            wave_loop,
        })
    }

    pub(super) fn decompose(
        &self,
        fine: PlanarFineField<'_>,
        midpoint_gauss: RationalValue,
    ) -> Result<Decomposition, PlanarLoopObservationError> {
        let coarse = self
            .writer
            .apply(fine.electric, fine.magnetic)
            .map_err(FineField)?;
        let datum = word(midpoint_gauss);
        let fine_gauss =
            mass_pairing(words(fine.electric), &self.midpoint.fine_load).ok_or(Arithmetic)?;
        if !fine_gauss.same(datum) {
            return Err(FineMidpointGauss);
        }

        let defect = self.midpoint.defect(&coarse.electric, datum)?;
        // The Gauss defect is the stationary amplitude times the residual energy.
        let stationary_charge = self
            .midpoint
            .inverse_residual_energy
            .mul(defect)
            .and_then(|amplitude| amplitude.mul(defect))
            .ok_or(Arithmetic)?;
        let geometry = self.writer.geometry;
        let base_charge = coarse_energy(geometry, &coarse)?
            .add(stationary_charge)
            .ok_or(Arithmetic)?;

        let parent = geometry.split.parent;
        let appended = geometry.coarse.len();
        let half = Rational::from_word(1, 2);
        let fine_curl = cell_curl(&geometry.fine[parent], fine.electric).ok_or(Arithmetic)?;
        let injected_curl = cell_curl(&geometry.coarse[parent], &coarse.electric)
            .and_then(|curl| curl.mul(half))
            .ok_or(Arithmetic)?;
        let electric = fine_curl.sub(injected_curl).ok_or(Arithmetic)?;
        let magnetic = word(fine.magnetic[parent])
            .sub(word(fine.magnetic[appended]))
            .and_then(|difference| difference.mul(half))
            .ok_or(Arithmetic)?;
        Ok(Decomposition {
            coarse,
            base_charge,
            hidden: [electric, magnetic],
        })
    }

    pub(super) fn inject(
        &self,
        coarse: &PlanarCoarseField,
    ) -> Result<(Vec<RationalValue>, Vec<RationalValue>), PlanarLoopObservationError> {
        self.check_coarse_shape(coarse)?;
        let geometry = self.writer.geometry;
        let mut electric = reserve(geometry.fine_edges.len()).ok_or(Allocation)?;
        for &row in &geometry.injection {
            electric.push(inject_row(row, &coarse.electric).ok_or(Arithmetic)?);
        }
        let mut magnetic = reserve(geometry.fine.len()).ok_or(Allocation)?;
        let parent = geometry.split.parent;
        let child_flux = word(coarse.magnetic[parent])
            .mul(Rational::from_word(1, 2))
            .and_then(encode)
            .ok_or(Arithmetic)?;
        magnetic.extend_from_slice(&coarse.magnetic);
        magnetic[parent] = child_flux;
        magnetic.push(child_flux);
        Ok((electric, magnetic))
    }

    pub(super) fn coarse_loop(
        &self,
        electric: &[RationalValue],
    ) -> Result<Rational, PlanarLoopObservationError> {
        if electric.len() != self.cycle.len() {
            return Err(CoarseElectricShape);
        }
        cycle_sum(self.cycle, |edge| Some(word(electric[edge]))).ok_or(Arithmetic)
    }

    pub(super) fn loop_offset(
        &self,
        coarse: &PlanarCoarseField,
        midpoint_gauss: RationalValue,
    ) -> Result<Rational, PlanarLoopObservationError> {
        self.check_coarse_shape(coarse)?;
        self.midpoint
            .defect(&coarse.electric, word(midpoint_gauss))?
            .mul(self.midpoint.inverse_residual_energy)
            .and_then(|amplitude| amplitude.mul(self.midpoint.residual_loop))
            .ok_or(Arithmetic)
    }

    fn check_coarse_shape(
        &self,
        coarse: &PlanarCoarseField,
    ) -> Result<(), PlanarLoopObservationError> {
        if coarse.electric.len() != self.cycle.len() {
            return Err(CoarseElectricShape);
        }
        if coarse.magnetic.len() != self.writer.geometry.coarse.len() {
            return Err(CoarseMagneticShape);
        }
        Ok(())
    }
}

#[derive(Debug)]
struct MidpointGradient {
    fine_load: Vec<[Rational; 1]>,
    coarse_load: Vec<[Rational; 1]>,
    inverse_residual_energy: Rational,
    residual_loop: Rational,
}

impl MidpointGradient {
    fn assemble(
        geometry: &Geometry,
        cycle: &[i8],
        projected: &[[Rational; 2]],
    ) -> Result<Self, PlanarLoopObservationError> {
        let split = geometry.split;
        let mut fine = filled(geometry.fine_edges.len(), [Rational::ZERO]).ok_or(Allocation)?;
        for edge in [split.median, split.tail, split.head] {
            fine[edge] = [Rational::ONE];
        }
        let mut coarse = reserve(projected.len()).ok_or(Allocation)?;
        for &[median, halves] in projected {
            coarse.push([median.add(halves).ok_or(Arithmetic)?]);
        }

        let fine_load = mass_image(&geometry.fine, &fine)?;
        let coarse_load = mass_image(&geometry.coarse, &coarse)?;
        let fine_energy =
            mass_pairing(fine.iter().map(|&[value]| value), &fine_load).ok_or(Arithmetic)?;
        let coarse_energy =
            mass_pairing(coarse.iter().map(|&[value]| value), &coarse_load).ok_or(Arithmetic)?;
        // The gradient and its projected injection are closed. The residual is
        // stationary and orthogonal to every coarse injection.
        let inverse_residual_energy = fine_energy
            .sub(coarse_energy)
            .and_then(Rational::positive_reciprocal)
            .ok_or(Arithmetic)?;
        // The literal loop of the gradient vanishes, and injection carries coarse loops.
        let coarse_loop = cycle_sum(cycle, |edge| Some(coarse[edge][0])).ok_or(Arithmetic)?;
        let residual_loop = Rational::ZERO.sub(coarse_loop).ok_or(Arithmetic)?;
        Ok(Self {
            fine_load,
            coarse_load,
            inverse_residual_energy,
            residual_loop,
        })
    }

    fn defect(
        &self,
        coarse: &[RationalValue],
        datum: Rational,
    ) -> Result<Rational, PlanarLoopObservationError> {
        let coarse_gauss = mass_pairing(words(coarse), &self.coarse_load).ok_or(Arithmetic)?;
        datum.sub(coarse_gauss).ok_or(Arithmetic)
    }
}

fn verify_wave(
    geometry: &Geometry,
    wave: &[RationalValue],
) -> Result<(Rational, Rational), PlanarLoopObservationError> {
    let edge_count = geometry.fine_edges.len();
    if wave.len() != edge_count {
        return Err(WaveShape);
    }
    let parent = geometry.split.parent;
    let appended = geometry.coarse.len();
    for (cell, assembled) in geometry.fine.iter().enumerate() {
        let expected = i64::from(cell == parent) - i64::from(cell == appended);
        let actual = cell_curl(assembled, wave).ok_or(Arithmetic)?;
        if !actual.same(Rational::from_word(expected, 1)) {
            return Err(WaveCurl { cell });
        }
    }

    let electric = word_column(wave)?;
    let wave_load = mass_image(&geometry.fine, &electric)?;
    let wave_energy = mass_pairing(words(wave), &wave_load).ok_or(Arithmetic)?;
    let first = &geometry.fine[parent];
    let last = &geometry.fine[appended];
    let first_weight = magnetic_mass(first).ok_or(Arithmetic)?;
    let last_weight = magnetic_mass(last).ok_or(Arithmetic)?;
    let flux_energy = first_weight.add(last_weight).ok_or(Arithmetic)?;
    let mut pulse_load = filled(edge_count, Rational::ZERO).ok_or(Allocation)?;
    scatter_curl(&mut pulse_load, first, first_weight, 1).ok_or(Arithmetic)?;
    scatter_curl(&mut pulse_load, last, last_weight, -1).ok_or(Arithmetic)?;

    // The pulse pairs trivially with injected coarse curls, which agree on
    // the two equal children. This load identity puts the wave in the
    // projection kernel and makes it orthogonal to all closed fields.
    for (edge, (&[actual], expected)) in wave_load.iter().zip(pulse_load).enumerate() {
        let actual = flux_energy.mul(actual).ok_or(Arithmetic)?;
        let expected = wave_energy.mul(expected).ok_or(Arithmetic)?;
        if !actual.same(expected) {
            return Err(WaveMass { edge });
        }
    }
    Ok((wave_energy, flux_energy))
}

fn coarse_energy(
    geometry: &Geometry,
    coarse: &PlanarCoarseField,
) -> Result<Rational, PlanarLoopObservationError> {
    let electric = word_column(&coarse.electric)?;
    let electric_load = mass_image(&geometry.coarse, &electric)?;
    let mut energy = mass_pairing(words(&coarse.electric), &electric_load).ok_or(Arithmetic)?;
    for (cell, flux) in geometry.coarse.iter().zip(words(&coarse.magnetic)) {
        let term = magnetic_mass(cell)
            .and_then(|weight| weight.mul(flux))
            .and_then(|load| flux.mul(load))
            .ok_or(Arithmetic)?;
        energy = energy.add(term).ok_or(Arithmetic)?;
    }
    Ok(energy)
}

fn magnetic_mass(cell: &Cell) -> Option<Rational> {
    cell.magnetic_weight.mul(cell.area.positive_reciprocal()?)
}

fn cell_curl(cell: &Cell, electric: &[RationalValue]) -> Option<Rational> {
    let mut curl = Rational::ZERO;
    for (edge, sign) in cell.edges.into_iter().zip(cell.signs) {
        curl = add_signed(curl, sign, word(electric[edge]))?;
    }
    Some(curl)
}

fn scatter_curl(
    load: &mut [Rational],
    cell: &Cell,
    weighted_flux: Rational,
    sign: i8,
) -> Option<()> {
    for (edge, incidence) in cell.edges.into_iter().zip(cell.signs) {
        load[edge] = add_signed(load[edge], incidence * sign, weighted_flux)?;
    }
    Some(())
}

fn cycle_sum(cycle: &[i8], mut value: impl FnMut(usize) -> Option<Rational>) -> Option<Rational> {
    let mut sum = Rational::ZERO;
    for (edge, &sign) in cycle.iter().enumerate() {
        if sign != 0 {
            sum = add_signed(sum, sign, value(edge)?)?;
        }
    }
    Some(sum)
}

fn add_signed(sum: Rational, sign: i8, value: Rational) -> Option<Rational> {
    if sign > 0 {
        sum.add(value)
    } else {
        sum.sub(value)
    }
}

fn inject_row(row: [Option<(usize, i8)>; 2], coarse: &[RationalValue]) -> Option<RationalValue> {
    let mut value = Rational::ZERO;
    for (edge, numerator) in row.into_iter().flatten() {
        let weight = Rational::from_word(i64::from(numerator), 2);
        value = value.add(weight.mul(word(coarse[edge]))?)?;
    }
    encode(value)
}

fn words(values: &[RationalValue]) -> impl Iterator<Item = Rational> {
    values.iter().copied().map(word)
}

fn word_column(values: &[RationalValue]) -> Result<Vec<[Rational; 1]>, PlanarLoopObservationError> {
    let mut column = reserve(values.len()).ok_or(Allocation)?;
    column.extend(words(values).map(|value| [value]));
    Ok(column)
}

fn mass_image(
    cells: &[Cell],
    column: &[[Rational; 1]],
) -> Result<Vec<[Rational; 1]>, PlanarLoopObservationError> {
    replay::mass_image(cells, column).map_err(|error| match error {
        PlanarWriteError::Allocation => Allocation,
        PlanarWriteError::Arithmetic => Arithmetic,
        other => Projection(other),
    })
}

fn mass_pairing(
    values: impl Iterator<Item = Rational>,
    image: &[[Rational; 1]],
) -> Option<Rational> {
    let mut sum = Rational::ZERO;
    for (value, &[load]) in values.zip(image) {
        sum = sum.add(value.mul(load)?)?;
    }
    Some(sum)
}
