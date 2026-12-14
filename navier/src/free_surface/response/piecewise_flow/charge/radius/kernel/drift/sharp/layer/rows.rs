//! The rows of the module documentation (layer.rs) on exact quotients, in
//! the field order of Lean `LayerClosedRows`. Subtractions are moved across
//! each inequality, so every check compares two sums of nonnegative exact
//! quotients.
use super::words::{FarBranch, Physical, Roots, StepLayerCandidatesV1, StepRoot};
use super::{Layered, StepLayerRefusal, sharp};
use crate::free_surface::response::piecewise_flow::{DepthDescriptorV1, T9_ELEMENTS};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::DriftLayerWord;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::ports::{
    self, Mode,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::setting::{
    Setting, reciprocal,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{scaled, unit};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, at_least, divided, product, square,
};

/// What the rows read of the cell and the mode: `t1`, the root `sigma`,
/// `q^2` of the mode and its catalogue index.
pub(super) struct Cell<'a> {
    pub(super) end: Ratio,
    pub(super) root: Ratio,
    pub(super) waves: &'a Mode,
    pub(super) mode: usize,
}

/// `ok`, else `refusal`.
fn require(ok: bool, refusal: StepLayerRefusal) -> Layered<()> {
    if !ok {
        return Err(refusal);
    }
    Ok(())
}

/// `left <= right`, else `Closed` of `word`.
fn closed(
    ctx: &mut Context,
    left: &Ratio,
    right: &Ratio,
    mode: usize,
    word: DriftLayerWord,
) -> Layered<()> {
    let holds = at_least(ctx, right, left)?;
    require(holds, StepLayerRefusal::Closed { mode, word })
}

/// Lean `halfRow`, `twoRow`, `inverseRow`, `weightRootRow`:
/// `1 <= 2 r^2`, `2 <= s2^2`, `1 <= ih^2 h`, `weight <= rw^2`. With the
/// roots `+0` or positive, `0 < r` follows from the first.
pub(super) fn root_rows(
    ctx: &mut Context,
    depth: &Ratio,
    weight: &Ratio,
    roots: &Roots,
    mode: usize,
) -> Layered<()> {
    use StepRoot as R;
    let one = unit(ctx)?;
    let half = square(ctx, &roots.half)?;
    let half = scaled(ctx, &half, 2)?;
    let holds = at_least(ctx, &half, &one)?;
    require(
        holds,
        StepLayerRefusal::Root {
            mode,
            root: R::Half,
        },
    )?;
    let two = square(ctx, &roots.two)?;
    let target = scaled(ctx, &one, 2)?;
    let holds = at_least(ctx, &two, &target)?;
    require(holds, StepLayerRefusal::Root { mode, root: R::Two })?;
    let inverse = square(ctx, &roots.inverse)?;
    let inverse = product(ctx, &inverse, depth)?;
    let holds = at_least(ctx, &inverse, &one)?;
    require(
        holds,
        StepLayerRefusal::Root {
            mode,
            root: R::Inverse,
        },
    )?;
    let root = square(ctx, &roots.weight)?;
    let holds = at_least(ctx, &root, weight)?;
    require(
        holds,
        StepLayerRefusal::Root {
            mode,
            root: R::Weight,
        },
    )
}

/// The quotients the rows share: `D = nu t1`, `S^2`, `S^2 D^2`,
/// `X = S^2 D^2 / h^2`, `Y = S^2 D^2 / h^4`, `h^2`, `h^4`, `sigma^2`.
struct Shared {
    layer: Ratio,
    shear_square: Ratio,
    stress: Ratio,
    near: Ratio,
    deep: Ratio,
    depth_square: Ratio,
    depth_fourth: Ratio,
    root_square: Ratio,
}

fn shared(ctx: &mut Context, setting: &Setting, cell: &Cell<'_>) -> Layered<Shared> {
    let layer = product(ctx, &setting.kinematic, &cell.end)?;
    let shear_square = square(ctx, &setting.shear)?;
    let layer_square = square(ctx, &layer)?;
    let stress = product(ctx, &shear_square, &layer_square)?;
    let depth_square = square(ctx, &setting.depth)?;
    let depth_fourth = square(ctx, &depth_square)?;
    Ok(Shared {
        near: product(ctx, &stress, &reciprocal(&depth_square))?,
        deep: product(ctx, &stress, &reciprocal(&depth_fourth))?,
        root_square: square(ctx, &cell.root)?,
        layer,
        shear_square,
        stress,
        depth_square,
        depth_fourth,
    })
}

/// `(4 / pi_lo - 1) X <= word`, as `4 X / pi_lo <= word + X`.
fn speed_form(ctx: &mut Context, setting: &Setting, s: &Shared, word: &Ratio) -> Layered<bool> {
    let demand = product(ctx, &s.near, &reciprocal(&setting.pi_lower))?;
    let demand = scaled(ctx, &demand, 4)?;
    let supply = add(ctx, word, &s.near)?;
    Ok(at_least(ctx, &supply, &demand)?)
}

/// `(3 - 8 / pi_hi) Y <= word`, as `3 Y <= word + 8 Y / pi_hi`.
fn shear_form(ctx: &mut Context, setting: &Setting, s: &Shared, word: &Ratio) -> Layered<bool> {
    let demand = scaled(ctx, &s.deep, 3)?;
    let relief = product(ctx, &s.deep, &reciprocal(&setting.pi_upper))?;
    let relief = scaled(ctx, &relief, 8)?;
    let supply = add(ctx, word, &relief)?;
    Ok(at_least(ctx, &supply, &demand)?)
}

/// Lean `farDepth` and `cubicDecay (2 x2)`: `x2 = (h (1 - s0))^2 / (4 D)`
/// and `1 / (1 + z + z^2 / 2 + z^3 / 6)` at `z = 2 x2`, with
/// `1 - s0 = (2^32 - NODES_Q32[node]) / 2^32` exactly.
fn far_depth(ctx: &mut Context, setting: &Setting, s: &Shared, node: usize) -> Layered<[Ratio; 2]> {
    let one = unit(ctx)?;
    let gap = scaled(ctx, &one, (1 << 32) - DepthDescriptorV1::NODES_Q32[node])?;
    let gap = divided(ctx, gap, 1 << 32)?;
    let reach = product(ctx, &setting.depth, &gap)?;
    let reach = square(ctx, &reach)?;
    let spread = scaled(ctx, &s.layer, 4)?;
    let x2 = product(ctx, &reach, &reciprocal(&spread))?;
    let z = scaled(ctx, &x2, 2)?;
    let z2 = square(ctx, &z)?;
    let z3 = product(ctx, &z2, &z)?;
    let poly = add(ctx, &one, &z)?;
    let half = divided(ctx, z2, 2)?;
    let poly = add(ctx, &poly, &half)?;
    let sixth = divided(ctx, z3, 6)?;
    let poly = add(ctx, &poly, &sixth)?;
    Ok([x2, reciprocal(&poly)])
}

/// The side condition of `branch` at `node`: `Empty` needs `s0 = 0`, `Far`
/// needs `s0 < 1`, else `Branch`.
fn side(node: usize, branch: FarBranch, mode: usize, word: DriftLayerWord) -> Layered<()> {
    let holds = match branch {
        FarBranch::Empty => node == 0,
        FarBranch::Whole => true,
        FarBranch::Far => node < T9_ELEMENTS,
    };
    require(holds, StepLayerRefusal::Branch { mode, word, branch })
}

/// Lean `speedFarRow` on the claimed branch; the far form is
/// `S^2 D^2 c(2 x2) <= speedFar (pi_lo x2^2 h^2)`.
fn speed_far_row(
    ctx: &mut Context,
    setting: &Setting,
    s: &Shared,
    w: &Physical,
    branch: FarBranch,
    mode: usize,
) -> Layered<()> {
    let name = DriftLayerWord::SpeedFar;
    side(w.node, branch, mode, name)?;
    let holds = match branch {
        FarBranch::Empty => true,
        FarBranch::Whole => speed_form(ctx, setting, s, &w.speed_far)?,
        FarBranch::Far => {
            let [x2, decay] = far_depth(ctx, setting, s, w.node)?;
            let demand = product(ctx, &s.stress, &decay)?;
            let supply = product(ctx, &w.speed_far, &setting.pi_lower)?;
            let x4 = square(ctx, &x2)?;
            let supply = product(ctx, &supply, &x4)?;
            let supply = product(ctx, &supply, &s.depth_square)?;
            at_least(ctx, &supply, &demand)?
        }
    };
    require(holds, StepLayerRefusal::Closed { mode, word: name })
}

/// Lean `shearFarRow` on the claimed branch; the far form is
/// `4 S^2 D^2 c(2 x2) <= shearFar (pi_lo h^4)`.
fn shear_far_row(
    ctx: &mut Context,
    setting: &Setting,
    s: &Shared,
    w: &Physical,
    branch: FarBranch,
    mode: usize,
) -> Layered<()> {
    let name = DriftLayerWord::ShearFar;
    side(w.node, branch, mode, name)?;
    let holds = match branch {
        FarBranch::Empty => true,
        FarBranch::Whole => shear_form(ctx, setting, s, &w.shear_far)?,
        FarBranch::Far => {
            let [_, decay] = far_depth(ctx, setting, s, w.node)?;
            let demand = product(ctx, &s.stress, &decay)?;
            let demand = scaled(ctx, &demand, 4)?;
            let supply = product(ctx, &w.shear_far, &setting.pi_lower)?;
            let supply = product(ctx, &supply, &s.depth_fourth)?;
            at_least(ctx, &supply, &demand)?
        }
    };
    require(holds, StepLayerRefusal::Closed { mode, word: name })
}

/// `j = Jp ih / (q^2 h)`, the jet part of the carry.
fn spread(
    ctx: &mut Context,
    setting: &Setting,
    cell: &Cell<'_>,
    jet: &Ratio,
    inverse: &Ratio,
) -> Layered<Ratio> {
    let reach = product(ctx, &cell.waves.wave_square, &setting.depth)?;
    let lead = product(ctx, jet, inverse)?;
    Ok(product(ctx, &lead, &reciprocal(&reach))?)
}

/// Lean `weightRow` to `liftRow`, in field order, after the root rows.
pub(super) fn closed_rows(
    ctx: &mut Context,
    setting: &Setting,
    cell: &Cell<'_>,
    w: &Physical,
    roots: &Roots,
    claims: &StepLayerCandidatesV1,
) -> Layered<()> {
    use DriftLayerWord as W;
    let mode = cell.mode;
    let s = shared(ctx, setting, cell)?;
    let psi = &setting.constants.psi;
    // weight: 4 S^2 D sigma^2 psi r / h.
    let target = product(ctx, &s.shear_square, &s.layer)?;
    let target = product(ctx, &target, &s.root_square)?;
    let target = product(ctx, &target, psi)?;
    let target = product(ctx, &target, &roots.half)?;
    let target = product(ctx, &target, &reciprocal(&setting.depth))?;
    let target = scaled(ctx, &target, 4)?;
    closed(ctx, &target, &w.weight, mode, W::Weight)?;
    let speed = speed_form(ctx, setting, &s, &w.speed)?;
    require(
        speed,
        StepLayerRefusal::Closed {
            mode,
            word: W::Speed,
        },
    )?;
    let shear = shear_form(ctx, setting, &s, &w.shear)?;
    require(
        shear,
        StepLayerRefusal::Closed {
            mode,
            word: W::Shear,
        },
    )?;
    speed_far_row(ctx, setting, &s, w, claims.speed_far, mode)?;
    shear_far_row(ctx, setting, &s, w, claims.shear_far, mode)?;
    // mass: 16 s2 / 15 psi S D sigma ih / h.
    let target = product(ctx, &roots.two, psi)?;
    let target = product(ctx, &target, &setting.shear)?;
    let target = product(ctx, &target, &s.layer)?;
    let target = product(ctx, &target, &cell.root)?;
    let target = product(ctx, &target, &roots.inverse)?;
    let target = product(ctx, &target, &reciprocal(&setting.depth))?;
    let target = scaled(ctx, &target, 16)?;
    let target = divided(ctx, target, 15)?;
    closed(ctx, &target, &w.mass, mode, W::Mass)?;
    // surface: 2 S sigma^2 psi.
    let target = product(ctx, &setting.shear, &s.root_square)?;
    let target = product(ctx, &target, psi)?;
    let target = scaled(ctx, &target, 2)?;
    closed(ctx, &target, &w.surface, mode, W::Surface)?;
    let f = ports::factors(ctx, setting, &cell.root).map_err(sharp)?;
    let jet = ports::jet_majorant(ctx, setting, cell.waves, &f).map_err(sharp)?;
    let j = spread(ctx, setting, cell, &jet, &roots.inverse)?;
    // carry: (2 S D / h + j)^2.
    let base = product(ctx, &setting.shear, &s.layer)?;
    let base = product(ctx, &base, &reciprocal(&setting.depth))?;
    let base = scaled(ctx, &base, 2)?;
    let target = add(ctx, &base, &j)?;
    let target = square(ctx, &target)?;
    closed(ctx, &target, &w.carry, mode, W::Carry)?;
    // cross: (2 + 4 / pi_lo) X + rw j.
    let first = scaled(ctx, &s.near, 2)?;
    let second = product(ctx, &s.near, &reciprocal(&setting.pi_lower))?;
    let second = scaled(ctx, &second, 4)?;
    let third = product(ctx, &roots.weight, &j)?;
    let target = add(ctx, &first, &second)?;
    let target = add(ctx, &target, &third)?;
    closed(ctx, &target, &w.cross, mode, W::Cross)?;
    // lift: Cp ih.
    let lift = ports::lift_majorant(ctx, setting, cell.waves, &f).map_err(sharp)?;
    let target = product(ctx, &lift, &roots.inverse)?;
    closed(ctx, &target, &w.lift, mode, W::Lift)
}
