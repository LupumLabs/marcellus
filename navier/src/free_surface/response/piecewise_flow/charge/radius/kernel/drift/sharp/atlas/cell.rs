//! One drift cell certified from a checked atlas: no matrix is read. The
//! relaxation of the cell at `(a1, d / t1, k)` comes from Lean `AtlasLookup`
//! at the caller's candidate node `j`, or from Lean `NormFallback` on the
//! cell's own word `a*`:
//!
//! ```text
//! candidate j < 64                                              candidate
//! bracket   z_j d <= a1 t1 <= z_(j+1) d                         lower, upper
//! interp    z_(j+1) d K_j + a1 t1 K_(j+1) + z_j t1 k
//!             <= z_(j+1) t1 k + a1 t1 K_j + z_j d K_(j+1)       interp
//! fallback  4 pi_hi a*^2 + 2 a1^2 >= pi_hi a1^2,  a* <= k       norm, cover
//! ```
//!
//! with the rows of Lean `LayerCellRows` (the words, interval, window and
//! scale of setting.rs, the remote and root rows of tail.rs) and, per mode,
//! the port and rate rows in the caller's form (Lean `SharpModeRowsKinetic`,
//! directly or through `SharpModeRows.kinetic`). Before any row the basis
//! must present the atlas's moment and pi words.
//!
//! The cell's `lambda` word, and on the lookup its `norm` word, are read by
//! no row: they must be `+0`, so that the certified words name no unchecked
//! top. No loop runs over matrix data: besides the bounded power loops of
//! the shared rows, one loop compares the premise words, and the node words
//! are read at `j` and `j + 1` only.
use super::super::setting::{self, Carried, Instant, Setting, nonnegative};
use super::super::{Sharp, SharpBasisV1, SharpCellWordsV1, SharpRateForm, SharpRefusal, tail};
use super::{ATLAS_NODES, RelaxationAtlas, SHIFT};
use crate::free_surface::response::piecewise_flow::charge::ChargeStage;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusStatistics;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{scaled, unit};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, at_least, divided, product,
};

/// The caller's supplier of a cell's relaxation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtlasRelaxationV1 {
    /// Lean `AtlasLookup` between nodes `node` and `node + 1`.
    Lookup { node: usize },
    /// Lean `NormFallback` on the cell's `norm` word, at any `z`.
    Norm,
}

/// Only `evaluate_atlas_cell` constructs this result; it is bound to the
/// atlas and the basis it was checked against, to the words it certifies,
/// and records the relaxation and the rate form it used.
///
/// Conditional on the premises of the atlas and of the basis, at the
/// instantiation of `sharp.rs`, it grants Lean `AtlasKernelRows` on the
/// atlas's node words: `LayerCellRows`, `AtlasLookup` at the node or
/// `NormFallback`, and for both modes `SharpModeRowsKinetic` (directly in
/// the kinetic form, by `SharpModeRows.kinetic` in the curvature form). With
/// the atlas, `relaxation_of_atlas_cell` gives the relaxation at
/// `(a1, d / t1, k)` on `[0, 16]` and `kineticLayerRows_of_kernel` the
/// kinetic layer rows.
///
/// It does NOT grant `SharpCellRows` (no box, no TAIL, no `lambda`), `range`
/// or `growth` (the history's), the profile and moment premises, `slices`,
/// the port premises, or any drift radius step, which radius.rs checks on
/// an atlas history as on any other (Lean `RouteRows.atlas`).
#[derive(Clone, Copy, Debug)]
pub struct AtlasCellAssessment<'b> {
    atlas: &'b RelaxationAtlas,
    basis: &'b SharpBasisV1,
    words: SharpCellWordsV1,
    relaxation: AtlasRelaxationV1,
    form: SharpRateForm,
    statistics: RadiusStatistics,
}

impl<'b> AtlasCellAssessment<'b> {
    /// The atlas the relaxation was read from.
    pub const fn atlas(&self) -> &'b RelaxationAtlas {
        self.atlas
    }

    /// The basis under which the cell was checked.
    pub const fn basis(&self) -> &'b SharpBasisV1 {
        self.basis
    }

    /// The certified words, index and times included; `lambda` is `+0`.
    pub const fn words(&self) -> &SharpCellWordsV1 {
        &self.words
    }

    pub const fn relaxation(&self) -> AtlasRelaxationV1 {
        self.relaxation
    }

    /// The rate rows the cell passed.
    pub const fn form(&self) -> SharpRateForm {
        self.form
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

/// `z_j = j / 8`.
fn parameter(ctx: &mut Context, j: usize) -> Sharp<Ratio> {
    let one = unit(ctx)?;
    let whole = scaled(ctx, &one, j as u64)?;
    Ok(divided(ctx, whole, 1 << SHIFT)?)
}

/// Lean `AtlasLookup` at `node`, after `candidate`: the bracket and the
/// interpolation row.
fn lookup(
    ctx: &mut Context,
    atlas: &RelaxationAtlas,
    setting: &Setting,
    now: &Instant,
    cell: usize,
    node: usize,
) -> Sharp<()> {
    let low = parameter(ctx, node)?;
    let high = parameter(ctx, node + 1)?;
    let reach = product(ctx, &now.scale, &now.end)?;
    let floor = product(ctx, &low, &setting.budget)?;
    if !at_least(ctx, &reach, &floor)? {
        return Err(SharpRefusal::Below { cell, node });
    }
    let ceiling = product(ctx, &high, &setting.budget)?;
    if !at_least(ctx, &ceiling, &reach)? {
        return Err(SharpRefusal::Above { cell, node });
    }
    // The node words were checked positive when the atlas was built.
    let refusal = SharpRefusal::Interpolation { cell, node };
    let below = nonnegative(ctx, atlas.top_word(node), refusal)?;
    let above = nonnegative(ctx, atlas.top_word(node + 1), refusal)?;
    let first = product(ctx, &ceiling, &below)?;
    let second = product(ctx, &reach, &above)?;
    let third = product(ctx, &low, &now.end)?;
    let third = product(ctx, &third, &now.relaxed)?;
    let demand = add(ctx, &first, &second)?;
    let demand = add(ctx, &demand, &third)?;
    let fourth = product(ctx, &high, &now.end)?;
    let fourth = product(ctx, &fourth, &now.relaxed)?;
    let fifth = product(ctx, &reach, &below)?;
    let sixth = product(ctx, &floor, &above)?;
    let supply = add(ctx, &fourth, &fifth)?;
    let supply = add(ctx, &supply, &sixth)?;
    if !at_least(ctx, &supply, &demand)? {
        return Err(refusal);
    }
    Ok(())
}

/// Lean `NormFallback`: the norm row on the cell's `a*` and `a* <= k`.
fn fallback(ctx: &mut Context, setting: &Setting, now: &Instant, cell: usize) -> Sharp<()> {
    tail::norm(ctx, setting, now, cell)?;
    if !at_least(ctx, &now.relaxed, &now.norm)? {
        return Err(SharpRefusal::Cover { cell });
    }
    Ok(())
}

/// Checks one cell on actual words against `atlas`. Refusal order: the
/// premise words of the basis against the atlas (`Unbound`), the candidate,
/// the basis rows, the cell words (`lambda`, and on the lookup `norm`, must
/// be `+0`), interval, window and scale, then the bracket and interpolation
/// rows or the fallback's norm and cover rows, the remote and root rows,
/// and per mode the jet, lift, surface and rate rows of `form`.
///
/// Success is conditional on the premises of the atlas and of `basis`; see
/// `AtlasCellAssessment` for what it grants.
pub fn evaluate_atlas_cell<'b>(
    atlas: &'b RelaxationAtlas,
    basis: &'b SharpBasisV1,
    cell: &SharpCellWordsV1,
    relaxation: AtlasRelaxationV1,
    form: SharpRateForm,
) -> Result<AtlasCellAssessment<'b>, SharpRefusal> {
    let index = cell.index;
    if !atlas.binds(basis) {
        return Err(SharpRefusal::Unbound { cell: index });
    }
    let carried = match relaxation {
        AtlasRelaxationV1::Lookup { node } => {
            if node >= ATLAS_NODES {
                return Err(SharpRefusal::Candidate { cell: index, node });
            }
            Carried::Lookup
        }
        AtlasRelaxationV1::Norm => Carried::Norm,
    };
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let setting = setting::setting(&mut ctx, basis)?;
    let now = setting::instant(&mut ctx, &setting, cell, carried)?;
    match relaxation {
        AtlasRelaxationV1::Lookup { node } => {
            lookup(&mut ctx, atlas, &setting, &now, index, node)?;
        }
        AtlasRelaxationV1::Norm => fallback(&mut ctx, &setting, &now, index)?,
    }
    tail::layer_rows(&mut ctx, &setting, &now, index)?;
    tail::mode_rows(&mut ctx, &setting, &now, 0, index, &cell.modes[0], form)?;
    tail::mode_rows(&mut ctx, &setting, &now, 1, index, &cell.modes[1], form)?;
    Ok(AtlasCellAssessment {
        atlas,
        basis,
        words: *cell,
        relaxation,
        form,
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}
