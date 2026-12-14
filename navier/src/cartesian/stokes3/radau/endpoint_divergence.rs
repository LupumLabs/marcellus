//! Exact endpoint derivative divergence of the stored Radau fields.
use super::*;
use crate::binary64::Nonnegative;
use crate::reference::{Register, triple};
use core::fmt;

/// A signed cell row on the actual prepared Radau transport step.
///
/// If `N = (-1)^negative * numerator * 2^-3222`, this row represents
/// `N / (2 * dt)` in s⁻². The original timestep word is retained by the
/// prepared receipt. This observation grants no installation authority.
///
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedRadauTransport3;
/// fn live_row_blocks_commit<'s, 'a>(prepared: PreparedRadauTransport3<'s, 'a>) {
///     let row = prepared.endpoint_derivative_divergence_row(0).unwrap().unwrap();
///     let _outcome = prepared.commit();
///     let _ = row.numerator();
/// }
/// ```
pub struct RadauEndpointDerivativeDivergence3<'r, 's, 'a> {
    prepared: &'r PreparedRadauTransport3<'s, 'a>,
    cell: usize,
    terms: [triple::Term; 18],
    negative: bool,
    numerator: Register<99>,
}

impl fmt::Debug for RadauEndpointDerivativeDivergence3<'_, '_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RadauEndpointDerivativeDivergence3")
            .field("cell", &self.cell)
            .field("timestep_word", &self.timestep_word())
            .field("negative", &self.negative)
            .field("numerator", &self.numerator)
            .finish_non_exhaustive()
    }
}

impl<'s, 'a> PreparedRadauTransport3<'s, 'a> {
    /// Observe a cell of the same source, one-third stage and endpoint.
    ///
    /// An invalid cell returns `Ok(None)`. Inspection allocates no heap storage
    /// and is independent of the transport admission and its work budget.
    pub fn endpoint_derivative_divergence_row(
        &self,
        cell: usize,
    ) -> Result<Option<RadauEndpointDerivativeDivergence3<'_, 's, 'a>>, triple::Error> {
        let Some(terms) = select_terms(self, cell) else {
            return Ok(None);
        };
        let (negative, numerator) = triple::evaluate_two_nines(&terms)?;
        Ok(Some(RadauEndpointDerivativeDivergence3 {
            prepared: self,
            cell,
            terms,
            negative,
            numerator,
        }))
    }
}

fn face_terms(
    velocity: &[f64],
    front: usize,
    back: usize,
    reciprocal: u64,
    coefficient: u64,
    subtract: bool,
) -> [triple::Term; 2] {
    [
        triple::Term {
            factors: [coefficient, reciprocal, velocity[front].to_bits()],
            subtract,
        },
        triple::Term {
            factors: [coefficient, reciprocal, velocity[back].to_bits()],
            subtract: !subtract,
        },
    ]
}

fn axis_terms(
    prepared: &PreparedRadauTransport3<'_, '_>,
    cell: usize,
    axis: Axis3,
) -> Option<[triple::Term; 6]> {
    let old = &prepared.source.current.velocity;
    let op = old.operator;
    let back_cell = op.grid.neighbor(cell, axis, false)?;
    let front = op.grid.face_index(cell, axis)?;
    let back = op.grid.face_index(back_cell, axis)?;
    let reciprocal = op.inverse_spacing[axis.index()].to_bits();

    let [source_front, source_back] = face_terms(
        old.values.as_slice(),
        front,
        back,
        reciprocal,
        0x4010_0000_0000_0000,
        false,
    );
    let [one_third_front, one_third_back] = face_terms(
        prepared.receipt.one_third.velocity.values.as_slice(),
        front,
        back,
        reciprocal,
        0x4022_0000_0000_0000,
        true,
    );
    let [endpoint_front, endpoint_back] = face_terms(
        prepared.candidate.velocity.values.as_slice(),
        front,
        back,
        reciprocal,
        0x4014_0000_0000_0000,
        false,
    );
    Some([
        source_front,
        source_back,
        one_third_front,
        one_third_back,
        endpoint_front,
        endpoint_back,
    ])
}

fn select_terms(
    prepared: &PreparedRadauTransport3<'_, '_>,
    cell: usize,
) -> Option<[triple::Term; 18]> {
    if cell >= prepared.source.current.velocity.operator.grid.cells() {
        return None;
    }
    let [x0, x1, x2, x3, x4, x5] = axis_terms(prepared, cell, Axis3::X)?;
    let [y0, y1, y2, y3, y4, y5] = axis_terms(prepared, cell, Axis3::Y)?;
    let [z0, z1, z2, z3, z4, z5] = axis_terms(prepared, cell, Axis3::Z)?;
    Some([
        x0, x1, x2, x3, x4, x5, y0, y1, y2, y3, y4, y5, z0, z1, z2, z3, z4, z5,
    ])
}

impl<'r, 's, 'a> RadauEndpointDerivativeDivergence3<'r, 's, 'a> {
    pub fn prepared(&self) -> &'r PreparedRadauTransport3<'s, 'a> {
        self.prepared
    }

    pub fn cell(&self) -> usize {
        self.cell
    }

    /// Terms in X, Y, Z axis order. Within an axis the source, one-third
    /// stage and endpoint each contribute the current face then the backward
    /// face. Each term stores the unsigned tableau coefficient, inverse
    /// spacing and velocity words, with the sign in `subtract`.
    pub fn terms(&self) -> &[triple::Term; 18] {
        &self.terms
    }

    pub fn timestep_word(&self) -> u64 {
        self.prepared.receipt.timestep.to_bits()
    }

    pub fn negative(&self) -> bool {
        self.negative
    }

    pub fn numerator(&self) -> &Register<99> {
        &self.numerator
    }

    /// Check the exact magnitude against a finite nonnegative limit in s⁻².
    /// Equality is admitted, and both signed zeros denote zero.
    pub fn within_absolute_limit(&self, limit: f64) -> Result<bool, Stokes3Error> {
        let limit = Nonnegative::from_bits(limit.to_bits()).map_err(|_| Stokes3Error::Limits)?;
        let Ok(step) = Nonnegative::from_bits(self.timestep_word()) else {
            return Err(Stokes3Error::Time);
        };
        Ok(triple::magnitude_le_doubled_product(
            &self.numerator,
            step,
            limit,
        ))
    }
}
