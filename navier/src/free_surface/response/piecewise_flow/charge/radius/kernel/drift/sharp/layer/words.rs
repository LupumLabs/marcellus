//! Words of a step layer: the caller's layer words at the physical point,
//! decoded once for the closed-form rows and for the allowance, the
//! untrusted root words of Lean `LayerRoots` and the far branches claimed.
use super::super::allowance::level_node;
use super::super::setting::nonnegative;
use super::super::{DriftLayerWord, DriftLayerWordsV1, SharpRefusal};
use super::{Layered, StepLayerRefusal};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::Ratio;

/// The disjunct of a far row (Lean `speedFarRow`, `shearFarRow`) the
/// proposer claims for one far word; the kernel checks that one only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FarBranch {
    /// The first: `s0 = 0`, so the far interval is empty and any `+0` or
    /// positive word bounds it.
    Empty,
    /// The second: the word is above the whole-depth closed form.
    Whole,
    /// The third: `s0 < 1` and the word is above the cubic far form.
    Far,
}

/// The root word a `RootWord` or `Root` refusal names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepRoot {
    Half,
    Two,
    Inverse,
    Weight,
}

/// Untrusted words of one along-wind mode: the root words of Lean
/// `LayerRoots`, binary64 bit patterns of `+0` or positive finite values,
/// and the branch claimed for each far word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepLayerCandidatesV1 {
    /// `r >= 2^(-1/2)`, Lean `half`.
    pub half: u64,
    /// `s2 >= sqrt 2`, Lean `two`.
    pub two: u64,
    /// `ih >= h^(-1/2)`, in m^(-1/2), Lean `inverse`.
    pub inverse: u64,
    /// `rw >= sqrt(weight)` of this mode's weight word, Lean `weight`.
    pub weight: u64,
    /// The disjunct of `speedFarRow`.
    pub speed_far: FarBranch,
    /// The disjunct of `shearFarRow`.
    pub shear_far: FarBranch,
}

/// The layer words of one mode as exact quotients, physical, and the node
/// of the split level.
pub(in super::super) struct Physical {
    pub(in super::super) node: usize,
    pub(in super::super) weight: Ratio,
    pub(in super::super) carry: Ratio,
    pub(in super::super) cross: Ratio,
    pub(in super::super) speed: Ratio,
    pub(in super::super) speed_far: Ratio,
    pub(in super::super) shear: Ratio,
    pub(in super::super) shear_far: Ratio,
    pub(in super::super) mass: Ratio,
    pub(in super::super) lift: Ratio,
    pub(in super::super) surface: Ratio,
}

/// Why layer words do not decode; each caller names its own refusal.
pub(in super::super) enum Fault {
    /// The split level is not a node of the depth mesh.
    Level,
    /// The word is nonfinite or negative (`-0` included).
    Word(DriftLayerWord),
    Arithmetic(RadiusRefusal),
}

/// `+0` or a positive finite word; `Err(None)` for a nonfinite or negative
/// one (`-0` included).
fn decoded(ctx: &mut Context, word: u64) -> Result<Ratio, Option<RadiusRefusal>> {
    nonnegative(ctx, word, SharpRefusal::Design).map_err(|refusal| match refusal {
        SharpRefusal::Arithmetic(inner) => Some(inner),
        _ => None,
    })
}

fn word(ctx: &mut Context, word: u64, name: DriftLayerWord) -> Result<Ratio, Fault> {
    decoded(ctx, word).map_err(|fault| match fault {
        Some(inner) => Fault::Arithmetic(inner),
        None => Fault::Word(name),
    })
}

/// The level node, then the words in field order.
pub(in super::super) fn physical(
    ctx: &mut Context,
    words: &DriftLayerWordsV1,
) -> Result<Physical, Fault> {
    use DriftLayerWord as W;
    let Some(node) = level_node(words.level) else {
        return Err(Fault::Level);
    };
    Ok(Physical {
        node,
        weight: word(ctx, words.weight, W::Weight)?,
        carry: word(ctx, words.carry, W::Carry)?,
        cross: word(ctx, words.cross, W::Cross)?,
        speed: word(ctx, words.speed, W::Speed)?,
        speed_far: word(ctx, words.speed_far, W::SpeedFar)?,
        shear: word(ctx, words.shear, W::Shear)?,
        shear_far: word(ctx, words.shear_far, W::ShearFar)?,
        mass: word(ctx, words.mass, W::Mass)?,
        lift: word(ctx, words.lift, W::Lift)?,
        surface: word(ctx, words.surface, W::Surface)?,
    })
}

/// The root words as exact quotients.
pub(super) struct Roots {
    pub(super) half: Ratio,
    pub(super) two: Ratio,
    pub(super) inverse: Ratio,
    pub(super) weight: Ratio,
}

fn root(ctx: &mut Context, word: u64, mode: usize, root: StepRoot) -> Layered<Ratio> {
    decoded(ctx, word).map_err(|fault| match fault {
        Some(inner) => StepLayerRefusal::Arithmetic(inner),
        None => StepLayerRefusal::RootWord { mode, root },
    })
}

/// The root words in field order, each `+0` or positive and finite, else
/// `RootWord`.
pub(super) fn roots(
    ctx: &mut Context,
    words: &StepLayerCandidatesV1,
    mode: usize,
) -> Layered<Roots> {
    Ok(Roots {
        half: root(ctx, words.half, mode, StepRoot::Half)?,
        two: root(ctx, words.two, mode, StepRoot::Two)?,
        inverse: root(ctx, words.inverse, mode, StepRoot::Inverse)?,
        weight: root(ctx, words.weight, mode, StepRoot::Weight)?,
    })
}
