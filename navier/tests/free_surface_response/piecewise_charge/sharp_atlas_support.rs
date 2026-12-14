//! Proposer of the similarity atlas and of its cells, outside the kernel:
//! for node `j` the floating top at `a = j / 8`, `b = 1`, a grid word above
//! it whose floating factor the definiteness certificate accepts, and the
//! least binary64 words of the norm and tail rows; for a cell its bracket
//! and the least relaxed word of the interpolation row, or the norm
//! fallback past the table. The rows are written here from Lean
//! `AtlasNodeRows`, `AtlasLookup` and `NormFallback`.
use super::definite::{above, propose};
use super::port_allowance::ratio_to_f64;
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::{
    DefiniteCandidatesV1, HermitianBoxV1, evaluate_definite_certificate,
};
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::sync::LazyLock;

/// Grid of the proposed node tops, in 1/s at `b = 1`.
const NODE_UNIT: f64 = 1.0 / 4_294_967_296.0;

/// `z_j = j / 8`.
pub(super) fn z(j: usize) -> Q {
    q(j as i64) / q(8)
}

/// Lean `AtlasNodeRows.norm` at `z`.
pub(super) fn node_norm(model: &Model, z: &Q, star: &Q) -> bool {
    &model.pi_hi * z * z <= q(4) * (&model.pi_hi * star * star) + q(2) * z * z
}

/// Lean `AtlasNodeRows.margin` and `.tail`.
pub(super) fn node_tail(lambda: &Q, star: &Q, top: &Q) -> bool {
    star < &q(150)
        && (top + star) * (top + star) + top * star + q(150) * lambda
            <= q(150) * top + lambda * star
}

/// The least norm and top words of a node at `lambda`.
pub(super) fn node_words(model: &Model, j: usize, lambda: f64) -> AtlasNodeWordsV1 {
    let zq = z(j);
    let zf = j as f64 / 8.0;
    let norm = least(zf * (1.0 - 2.0 / std::f64::consts::PI).sqrt() / 2.0, |a| {
        node_norm(model, &zq, a)
    });
    let (lq, nq) = (exact(lambda), exact(norm));
    // Smaller root of (K + a*)^2 = (K - lambda)(150 - a*), cancellation free.
    let c = 1.0 / 150.0;
    let margin = 1.0 - norm * c;
    let p = margin - 2.0 * c * norm;
    let constant = c * norm * norm + lambda * margin;
    let guess = 2.0 * constant / (p + (p * p - 4.0 * c * constant).sqrt());
    let top = least(guess, |k| node_tail(&lq, &nq, k));
    AtlasNodeWordsV1 {
        lambda: lambda.to_bits(),
        norm: norm.to_bits(),
        top: top.to_bits(),
    }
}

/// One node: words, box and factor.
pub(super) struct NodeProposal {
    pub(super) words: AtlasNodeWordsV1,
    pub(super) matrix: Box<HermitianBoxV1<81>>,
    pub(super) factor: Box<DefiniteCandidatesV1<81>>,
    pub(super) top: f64,
    pub(super) refused: usize,
}

/// Node `j` on the grid above its floating top, the first grid word whose
/// factor the certificate accepts.
pub(super) fn node_proposal(model: &Model, j: usize) -> NodeProposal {
    let zf = j as f64 / 8.0;
    let top = float_top(model, zf, 1.0);
    let mut lambda = (top / NODE_UNIT).ceil() * NODE_UNIT;
    for refused in 0..16 {
        let matrix = pencil_box(model, &exact(lambda), &z(j), &q(1));
        let (factor, _) = propose(&matrix);
        if evaluate_definite_certificate(&matrix, &factor).is_ok() {
            return NodeProposal {
                words: node_words(model, j, lambda),
                matrix,
                factor,
                top,
                refused,
            };
        }
        lambda += NODE_UNIT;
    }
    panic!("node {j}: no grid word accepted");
}

/// The atlas input, node `j` at index `j - 1`.
pub(super) struct AtlasInput {
    pub(super) nodes: [AtlasNodeWordsV1; ATLAS_NODES],
    pub(super) boxes: Box<[HermitianBoxV1<81>; ATLAS_NODES]>,
    pub(super) factors: Box<[DefiniteCandidatesV1<81>; ATLAS_NODES]>,
    pub(super) tops: Vec<f64>,
    pub(super) refused: usize,
}

/// All 64 node proposals, on as many threads as the host offers.
pub(super) fn atlas_input(model: &Model) -> AtlasInput {
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut proposals: Vec<Option<NodeProposal>> = (0..ATLAS_NODES).map(|_| None).collect();
    let size = ATLAS_NODES.div_ceil(threads);
    std::thread::scope(|scope| {
        for (chunk, slots) in proposals.chunks_mut(size).enumerate() {
            scope.spawn(move || {
                for (offset, slot) in slots.iter_mut().enumerate() {
                    *slot = Some(node_proposal(model, chunk * size + offset + 1));
                }
            });
        }
    });
    let proposals: Vec<NodeProposal> = proposals.into_iter().map(Option::unwrap).collect();
    let boxes: Vec<HermitianBoxV1<81>> = proposals.iter().map(|p| *p.matrix).collect();
    let factors: Vec<DefiniteCandidatesV1<81>> = proposals.iter().map(|p| *p.factor).collect();
    AtlasInput {
        nodes: std::array::from_fn(|i| proposals[i].words),
        boxes: boxes.into_boxed_slice().try_into().unwrap(),
        factors: factors.into_boxed_slice().try_into().unwrap(),
        tops: proposals.iter().map(|p| p.top).collect(),
        refused: proposals.iter().map(|p| p.refused).sum(),
    }
}

pub(super) static ATLAS_INPUT: LazyLock<AtlasInput> = LazyLock::new(|| atlas_input(&MODEL_10));

/// The atlas of the benchmark moment and pi words, which every wind shares.
pub(super) static ATLAS: LazyLock<RelaxationAtlas> = LazyLock::new(|| {
    let input = &*ATLAS_INPUT;
    evaluate_atlas(&MODEL_10.basis, &input.nodes, &input.boxes, &input.factors).unwrap()
});

/// `K_j` of the atlas, `0` at the origin.
pub(super) fn atlas_top(atlas: &RelaxationAtlas, j: usize) -> Q {
    value(atlas.top(j).unwrap())
}

/// Lean `AtlasLookup.lower`, `.upper` and `.interp` at node `j` on the
/// cell words `d`, `a1`, `t1`, `k`.
pub(super) fn lookup_rows(
    atlas: &RelaxationAtlas,
    j: usize,
    d: &Q,
    a1: &Q,
    t1: &Q,
    k: &Q,
) -> [bool; 3] {
    let (z0, z1) = (z(j), z(j + 1));
    let (k0, k1) = (atlas_top(atlas, j), atlas_top(atlas, j + 1));
    let reach = a1 * t1;
    let interp =
        &z1 * d * &k0 + &reach * &k1 + &z0 * t1 * k <= &z1 * t1 * k + &reach * &k0 + &z0 * d * &k1;
    [&z0 * d <= reach, reach <= &z1 * d, interp]
}

/// Lean `NormFallback.norm` and `.cover`.
pub(super) fn fallback_rows(model: &Model, a1: &Q, star: &Q, k: &Q) -> [bool; 2] {
    let norm = &model.pi_hi * a1 * a1 <= q(4) * (&model.pi_hi * star * star) + q(2) * a1 * a1;
    [norm, star <= k]
}

/// A cell of the atlas route: its words and relaxation.
#[derive(Clone, Copy, Debug)]
pub(super) struct AtlasCell {
    pub(super) words: SharpCellWordsV1,
    pub(super) relaxation: AtlasRelaxationV1,
}

/// The least words of cell `index` (`t1 = (index + 1) / 8`) at the
/// bracket of its `z = a1 t1 / d`, or, past `z_64` and when `norm` allows
/// it, the norm fallback; past the table without it, the last bracket.
pub(super) fn atlas_cell(
    model: &Model,
    atlas: &RelaxationAtlas,
    index: usize,
    form: SharpRateForm,
    norm: bool,
) -> AtlasCell {
    let (t0, t1f) = times(index);
    let t1 = exact(t1f);
    let x = drive(model, &t1);
    let a1 = least(ratio_to_f64(&x).sqrt(), |a| a * a >= x);
    let a1q = exact(a1);
    let reach = &a1q * &t1;
    let inside = reach <= q(8) * &model.d;
    let (relaxation, relaxed, star) = if inside || !norm {
        let j = (0..ATLAS_NODES)
            .rev()
            .find(|&j| z(j) * &model.d <= reach)
            .unwrap();
        let (z0, z1) = (z(j), z(j + 1));
        let k = ((&z1 * &model.d - &reach) * atlas_top(atlas, j)
            + (&reach - &z0 * &model.d) * atlas_top(atlas, j + 1))
            / ((&z1 - &z0) * &t1);
        assert!(k > q(0));
        (
            AtlasRelaxationV1::Lookup { node: j },
            f64::from_bits(above(&k)),
            0.0,
        )
    } else {
        let a1s = &a1q * &a1q;
        let star = least(a1 * (1.0 - 2.0 / std::f64::consts::PI).sqrt() / 2.0, |a| {
            q(4) * &model.pi_hi * a * a + q(2) * &a1s >= &model.pi_hi * &a1s
        });
        (AtlasRelaxationV1::Norm, star, star)
    };
    let remote = remote_word(model, &x);
    let root = root_word(model, &t1);
    AtlasCell {
        words: SharpCellWordsV1 {
            index,
            start: t0.to_bits(),
            end: t1f.to_bits(),
            lambda: 0,
            scale: a1.to_bits(),
            norm: star.to_bits(),
            relaxed: relaxed.to_bits(),
            remote: remote.to_bits(),
            root: root.to_bits(),
            modes: mode_words(model, &t1, root, relaxed, remote, form),
        },
        relaxation,
    }
}
