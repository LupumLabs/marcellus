//! The similarity atlas of the scalar relaxation, checked once.
//!
//! The relaxation `|a beta(f)| <= b ||f'||^2 + k ||f||^2` of the erfc shape
//! on `[0, 16]` is homogeneous of degree one in `(a, b, k)` and convex in
//! `a`, so it is a property of the similarity parameter `z = a / b` alone:
//! for a drift cell `z = a1 t1 / d`. A node is a sharp cell at `a1 = z_j`,
//! `d = t1 = 1` on the 81 hats of `x_k = k / 5` and `c2 = 1/150`, with the
//! node words `lambda_j`, `a*_j` and the node rate `K_j` in place of `k`.
//! For `j = 1..=64`, `z_j = j / 8`, these are the rows of Lean
//! `AtlasNodeRows`, each with its field:
//!
//! ```text
//! words    lambda_j, a*_j, K_j positive finite      normWord (zWord: z_j > 0)
//! enclose  the box holds lambda_j M + K + i z_j B   enclosure (assembly.rs)
//! definite the box is positive semidefinite         definite (definite.rs)
//! norm     4 pi_hi a*_j^2 + 2 z_j^2 >= pi_hi z_j^2  norm
//! margin   150 > a*_j                               margin
//! tail     150 K_j + lambda_j a*_j >= (K_j + a*_j)^2 + K_j a*_j + 150 lambda_j
//!                                                   tail
//! ```
//!
//! The origin `z_0 = 0`, `K_0 = 0` and the order `z_j < z_(j+1)` of Lean
//! `AtlasRows` hold by construction. Before any node the moment words must
//! contain the proved erfc table (`erfc.rs`, Lean `MomentTableRows`), so
//! `erfcProfile_of_rows` gives `ErfcProfile` on them, and the pi words must
//! be separated from `pi` (Lean `PiSeparated`, the basis row of
//! setting.rs), so `pi_lo <= pi <= pi_hi` holds; with `SharpBasisRows`,
//! `atlas_of_kernel` gives `SimilarityAtlas` on `[0, 16]`. The atlas reads
//! only the moment and pi words of a basis: it is independent of wind, time,
//! mode and split, and is bound to those words (`binds`).
//!
//! Every acceptance is the sharp cell's own row (`assembly.rs`,
//! `definite.rs`, `tail.rs`) on exact words.
use super::super::definite::{
    DefiniteCandidatesV1, HermitianBoxV1, IntervalWordsV1, evaluate_definite_certificate,
};
use super::assembly::{self, EnclosureWords};
use super::erfc::moment_table;
use super::setting::{named, pi_words, positive};
use super::shape::Moments;
use super::tail::{TailWords, margin_holds, norm_holds, schur_holds};
use super::{NODES, Sharp, SharpBasisV1, SharpPiWord, SharpRefusal, SharpWord, merged};
use crate::free_surface::response::piecewise_flow::charge::ChargeStage;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::Ratio;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::unit;
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusStatistics,
};

mod cell;

pub use cell::{AtlasCellAssessment, AtlasRelaxationV1, evaluate_atlas_cell};

/// Nodes of the atlas besides the origin.
pub const ATLAS_NODES: usize = 64;

/// `z_j = j / 2^SHIFT`.
const SHIFT: u32 = 3;

/// The binary64 word of `numerator / 2^shift`, `numerator < 2^53`; `+0` for
/// a zero numerator.
const fn dyadic(numerator: u64, shift: u32) -> u64 {
    if numerator == 0 {
        return 0;
    }
    let top = 63 - numerator.leading_zeros();
    let fraction = (numerator << (52 - top)) & ((1 << 52) - 1);
    let field = (top + 1023 - shift) as u64;
    (field << 52) | fraction
}

const fn parameters() -> [u64; ATLAS_NODES + 1] {
    let mut out = [0; ATLAS_NODES + 1];
    let mut j = 0;
    while j <= ATLAS_NODES {
        out[j] = dyadic(j as u64, SHIFT);
        j += 1;
    }
    out
}

/// The words of `z_j`, `j = 0..=64`.
const PARAMETERS: [u64; ATLAS_NODES + 1] = parameters();

/// The word of `1`, the budget and the end of every node.
const ONE: u64 = dyadic(1, 0);

const NONE: RadiusStatistics = RadiusStatistics {
    maximum_intermediate_bits: 0,
    arithmetic_operations: 0,
    limb_work: 0,
};

/// The binary64 word of `z_j = j / 8`, or `None` past the table.
pub const fn atlas_parameter(j: usize) -> Option<u64> {
    if j > ATLAS_NODES {
        return None;
    }
    Some(PARAMETERS[j])
}

/// Untrusted words of one node `j >= 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AtlasNodeWordsV1 {
    /// `lambda_j`, the finite top of the pencil at `a = z_j`, `b = 1`.
    pub lambda: u64,
    /// `a*_j >= z_j sqrt(C) / 2`, `C = 1 - 2 / pi_hi`.
    pub norm: u64,
    /// `K_j`, the node rate, Lean `AtlasNode.top`.
    pub top: u64,
}

/// One refusal per failing check.
#[derive(Clone, Copy, Debug)]
pub enum AtlasRefusal {
    /// A pi word is nonfinite or not positive, or `pi_lo > pi_hi`.
    Pi,
    /// Lean `PiSeparated`: the pi word is not separated from `pi` by its
    /// decimal.
    PiSeparated {
        word: SharpPiWord,
    },
    /// A moment word of this node is nonfinite.
    Moment {
        node: usize,
        moment: usize,
    },
    /// Lean `MomentTableRows`: this moment interval does not contain the
    /// proved table's.
    MomentTable {
        node: usize,
        moment: usize,
    },
    /// A row of node `j`, as the sharp cell refuses it at `a1 = z_j`,
    /// `d = t1 = 1` with `cell = j`: the node words are the cell words
    /// `Lambda`, `Norm` and `Relaxed` (the rate `K_j`).
    Node(SharpRefusal),
    Arithmetic(RadiusRefusal),
}

impl std::fmt::Display for AtlasRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "relaxation atlas refusal: {self:?}")
    }
}

impl std::error::Error for AtlasRefusal {}

fn refused(refusal: SharpRefusal) -> AtlasRefusal {
    match refusal {
        SharpRefusal::Arithmetic(inner) => AtlasRefusal::Arithmetic(inner),
        other => AtlasRefusal::Node(other),
    }
}

/// Only `evaluate_atlas` constructs this result, once every node row
/// accepts; it keeps the node words and the moment and pi words it was
/// checked on.
///
/// Its moment words contain the proved erfc table, so `ErfcProfile` holds on
/// them (`erfcProfile_of_rows`), and its pi words meet Lean `PiSeparated`,
/// so `pi_lo <= pi <= pi_hi` (`PiSeparated.pi`). With the basis rows of the
/// cell that reads it, it grants Lean `AtlasRows` on the node words
/// `(j / 8, lambda_j, a*_j, K_j)` and so `SimilarityAtlas`
/// (`atlas_of_kernel`): the similarity bound at `(z_j, K_j)` for every
/// `j <= 64`. It grants no bound past `z_64 = 8` (cells there take the norm
/// fallback), no cell row, and nothing for another shape, another mesh or
/// other premise words.
#[derive(Debug)]
pub struct RelaxationAtlas {
    pi: IntervalWordsV1,
    moments: Moments,
    nodes: [AtlasNodeWordsV1; ATLAS_NODES],
    statistics: RadiusStatistics,
}

impl RelaxationAtlas {
    /// The checked node words, node `j` at index `j - 1`.
    pub const fn nodes(&self) -> &[AtlasNodeWordsV1; ATLAS_NODES] {
        &self.nodes
    }

    /// The word of `K_j`, `+0` at the origin, or `None` past the table.
    pub const fn top(&self, j: usize) -> Option<u64> {
        if j == 0 {
            return Some(0);
        }
        if j > ATLAS_NODES {
            return None;
        }
        Some(self.nodes[j - 1].top)
    }

    /// The word of `K_j`, `j <= 64`.
    pub(super) const fn top_word(&self, j: usize) -> u64 {
        if j == 0 {
            return 0;
        }
        self.nodes[j - 1].top
    }

    /// The pi words the atlas was checked on.
    pub const fn pi(&self) -> IntervalWordsV1 {
        self.pi
    }

    /// The moment words the atlas was checked on.
    pub const fn moments(&self) -> &Moments {
        &self.moments
    }

    /// The sums and maxima over the node rows.
    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }

    /// Whether `basis` presents the atlas's moment and pi words, word for
    /// word.
    pub(super) fn binds(&self, basis: &SharpBasisV1) -> bool {
        let premises = &basis.premises;
        same_interval(&self.pi, &premises.pi) && same_moments(&self.moments, &premises.moments)
    }

    /// Whether `other` is the same atlas, word for word.
    pub(super) fn same(&self, other: &RelaxationAtlas) -> bool {
        let mut same =
            same_interval(&self.pi, &other.pi) && same_moments(&self.moments, &other.moments);
        let mut j = 0;
        while j < ATLAS_NODES {
            let (mine, theirs) = (&self.nodes[j], &other.nodes[j]);
            if mine.lambda != theirs.lambda || mine.norm != theirs.norm || mine.top != theirs.top {
                same = false;
            }
            j += 1;
        }
        same
    }
}

const fn same_interval(left: &IntervalWordsV1, right: &IntervalWordsV1) -> bool {
    left.lower == right.lower && left.upper == right.upper
}

fn same_moments(left: &Moments, right: &Moments) -> bool {
    let mut same = true;
    let mut node = 0;
    while node < NODES {
        let mut moment = 0;
        while moment < 3 {
            if !same_interval(&left[node][moment], &right[node][moment]) {
                same = false;
            }
            moment += 1;
        }
        node += 1;
    }
    same
}

fn table_refused(refusal: SharpRefusal) -> AtlasRefusal {
    match refusal {
        SharpRefusal::Moment { node, moment } => AtlasRefusal::Moment { node, moment },
        SharpRefusal::MomentTable { node, moment } => AtlasRefusal::MomentTable { node, moment },
        SharpRefusal::Arithmetic(inner) => AtlasRefusal::Arithmetic(inner),
        other => AtlasRefusal::Node(other),
    }
}

fn pi_refused(refusal: SharpRefusal) -> AtlasRefusal {
    match refusal {
        SharpRefusal::Arithmetic(inner) => AtlasRefusal::Arithmetic(inner),
        SharpRefusal::PiSeparated { word } => AtlasRefusal::PiSeparated { word },
        _ => AtlasRefusal::Pi,
    }
}

/// `pi_hi`, after the form and the separation of both pi words, the cell's
/// own basis row (setting.rs).
fn pi_upper(ctx: &mut Context, pi: &IntervalWordsV1) -> Result<Ratio, AtlasRefusal> {
    let [_, upper] = pi_words(ctx, pi).map_err(pi_refused)?;
    Ok(upper)
}

/// The rows of node `j` in refusal order: words, enclosure, definiteness,
/// norm, margin, tail. Returns the statistics of the box rows.
fn node(
    ctx: &mut Context,
    basis: &SharpBasisV1,
    pi_upper: &Ratio,
    j: usize,
    words: &AtlasNodeWordsV1,
    matrix: &HermitianBoxV1<NODES>,
    factor: &DefiniteCandidatesV1<NODES>,
) -> Sharp<[RadiusStatistics; 2]> {
    let lambda = positive(ctx, words.lambda, named(j, SharpWord::Lambda))?;
    let norm = positive(ctx, words.norm, named(j, SharpWord::Norm))?;
    let top = positive(ctx, words.top, named(j, SharpWord::Relaxed))?;
    let scale = positive(ctx, PARAMETERS[j], named(j, SharpWord::Scale))?;
    let enclosed = EnclosureWords {
        moments: &basis.premises.moments,
        lambda: words.lambda,
        scale: PARAMETERS[j],
        budget: ONE,
        end: ONE,
        cell: j,
    };
    let enclosure = assembly::enclosure(&enclosed, matrix)?;
    let definite = evaluate_definite_certificate(matrix, factor)
        .map_err(|refusal| SharpRefusal::Definite { cell: j, refusal })?;
    if !norm_holds(ctx, pi_upper, &norm, &scale)? {
        return Err(SharpRefusal::Norm { cell: j });
    }
    let one = unit(ctx)?;
    let tail = TailWords {
        budget: &one,
        end: &one,
        norm: &norm,
        lambda: &lambda,
        relaxed: &top,
    };
    if !margin_holds(ctx, &tail)? {
        return Err(SharpRefusal::Margin { cell: j });
    }
    if !schur_holds(ctx, &tail)? {
        return Err(SharpRefusal::Tail { cell: j });
    }
    Ok([enclosure, definite.statistics()])
}

/// Every node in order; returns the merged statistics of the box rows.
fn checked_nodes(
    ctx: &mut Context,
    basis: &SharpBasisV1,
    pi_upper: &Ratio,
    nodes: &[AtlasNodeWordsV1; ATLAS_NODES],
    boxes: &[HermitianBoxV1<NODES>; ATLAS_NODES],
    factors: &[DefiniteCandidatesV1<NODES>; ATLAS_NODES],
) -> Result<RadiusStatistics, AtlasRefusal> {
    let mut out = NONE;
    let mut j = 1;
    while j <= ATLAS_NODES {
        let at = j - 1;
        let [enclosure, definite] = node(
            ctx,
            basis,
            pi_upper,
            j,
            &nodes[at],
            &boxes[at],
            &factors[at],
        )
        .map_err(refused)?;
        out = merged([out, enclosure, definite]);
        j += 1;
    }
    Ok(out)
}

/// Checks the 64 nodes on actual words, against the moment and pi words of
/// `basis`; no other basis word is read. Refusal order: the pi words
/// (`Pi`, then `PiSeparated`), the moment table (`Moment`, `MomentTable`),
/// then node by node (`j = 1..=64`) its words, enclosure (with the moment
/// order), definiteness, norm, margin and tail rows.
///
/// The boxes and factors, node `j` at index `j - 1`, are borrowed for the
/// call only. Success is conditional on the premises `RelaxationAtlas`
/// names.
pub fn evaluate_atlas(
    basis: &SharpBasisV1,
    nodes: &[AtlasNodeWordsV1; ATLAS_NODES],
    boxes: &[HermitianBoxV1<NODES>; ATLAS_NODES],
    factors: &[DefiniteCandidatesV1<NODES>; ATLAS_NODES],
) -> Result<RelaxationAtlas, AtlasRefusal> {
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let pi_upper = pi_upper(&mut ctx, &basis.premises.pi)?;
    moment_table(&mut ctx, &basis.premises.moments).map_err(table_refused)?;
    let boxed = checked_nodes(&mut ctx, basis, &pi_upper, nodes, boxes, factors)?;
    let rows = RadiusStatistics {
        maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
        arithmetic_operations: ctx.stats.arithmetic_operations,
        limb_work: ctx.stats.limb_work,
    };
    Ok(RelaxationAtlas {
        pi: basis.premises.pi,
        moments: basis.premises.moments,
        nodes: *nodes,
        statistics: merged([rows, boxed, NONE]),
    })
}
