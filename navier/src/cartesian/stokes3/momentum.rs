//! Borrowed capture of the actual prepared pair's timestep-scaled momentum row.
//!
//! Native `f64::to_bits` capture is the external representation boundary.
//! The captured words define the exact stored-coefficient model; this row
//! grants no acceptance or installation authority.

use super::PreparedStokes3;
use crate::cartesian::grid3::stencil::MomentumStencil3;
use crate::reference::triple;

mod capture;
pub(super) use capture::MomentumFields3;

/// An immutable selected row keeps the actual prepared pair borrowed.
///
/// Its exact evaluation borrows its private term array. No self-borrow is
/// stored, and the prepared value cannot be committed while inspection lives.
///
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedStokes3;
/// fn live_row_blocks_commit<'s, 'a>(prepared: PreparedStokes3<'s, 'a>) {
///     let row = prepared.momentum_row(0).unwrap();
///     let exact = row.evaluate().unwrap();
///     let _outcome = prepared.commit();
///     let _ = exact.numerator();
/// }
/// ```
#[derive(Debug)]
pub struct MomentumRow3<'r, 's, 'a> {
    prepared: &'r PreparedStokes3<'s, 'a>,
    stencil: MomentumStencil3,
    terms: [triple::Term; 17],
}

impl<'s, 'a> PreparedStokes3<'s, 'a> {
    /// Frozen projections carry no row capture or installation authority.
    pub(super) fn momentum_fields(&self) -> MomentumFields3<'_> {
        let operator = self.source.current.velocity.operator;
        MomentumFields3 {
            velocity: &self.candidate.velocity.values,
            source: &self.source.current.velocity.values,
            force: &self.receipt.force.values,
            pressure: &self.candidate.pressure.values,
            timestep: self.receipt.timestep,
            inverse_spacing: &operator.inverse_spacing,
            rates: &operator.rates,
        }
    }

    /// Captures a valid face row from the source, candidate and retained receipt.
    ///
    /// An invalid face returns `None` before field capture. Construction and
    /// evaluation allocate no heap storage and spend no preparation budget.
    pub fn momentum_row(&self, face: usize) -> Option<MomentumRow3<'_, 's, 'a>> {
        let operator = self.source.current.velocity.operator;
        let stencil = operator.grid.momentum_stencil(face)?;
        let fields = self.momentum_fields();
        Some(MomentumRow3 {
            prepared: self,
            stencil,
            terms: fields.words(&stencil).terms(),
        })
    }
}

impl<'r, 's, 'a> MomentumRow3<'r, 's, 'a> {
    pub fn prepared(&self) -> &'r PreparedStokes3<'s, 'a> {
        self.prepared
    }

    pub fn face(&self) -> usize {
        self.stencil.face()
    }

    pub fn terms(&self) -> &[triple::Term; 17] {
        &self.terms
    }

    /// Returns the exact signed numerator on the `2^-3222` lattice.
    pub fn evaluate(&self) -> Result<triple::Row<'_>, triple::Error> {
        triple::evaluate(&self.terms)
    }
}
