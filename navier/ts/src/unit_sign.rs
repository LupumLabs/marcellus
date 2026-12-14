//! Snapshot untrusted evidence before scheduling exact replay on Node's worker pool.

use navier_arith::unit_sign::{
    self as sign, DyadicLeaf, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_LEAVES, UNIT_SIGN_MAX_TERMS,
    UnitBracketClaim, UnitMultiplier, UnitPoint, UnitSignBracket, UnitSignCertificate,
    UnitSignClaim, UnitSquareTerm, UnitWeightedCertificate,
};
use neon::{prelude::*, types::JsBigInt};

use crate::{
    Boxed,
    convert::{array, count, signed, tag, uint, unsigned},
    worker::{self, Cancelled, Stop},
};

// Retain the first over-limit length for the kernel's own DegreeCap refusal.
const REPLAY_SLOTS: usize = UNIT_SIGN_COEFFICIENTS + 1;

fn coefficients<'a>(
    cx: &mut Cx<'a>,
    input: Handle<'a, JsArray>,
    field: &str,
    cap: usize,
) -> NeonResult<Vec<i128>> {
    let len = array(cx, input, field, cap)?;
    (0..len as u32)
        .map(|i| {
            let n = input.prop(cx, i).get()?;
            signed(cx, n, field)
        })
        .collect()
}

fn propose(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let input = cx.argument(0)?;
    let factor = coefficients(&mut cx, input, "factor", UNIT_SIGN_COEFFICIENTS)?;
    let depth = uint(&mut cx, 1, "maxDepth")?;
    let cap = (uint(&mut cx, 2, "maxLeaves")? as usize).min(UNIT_SIGN_MAX_LEAVES);
    if cap == 0 {
        return cx.throw_range_error("maxLeaves must be positive");
    }
    let stop = cx.argument::<Boxed<Stop>>(3)?.0.clone();
    permit.schedule(
        &mut cx,
        move || {
            let mut leaves = vec![DyadicLeaf { depth: 0, index: 0 }; cap];
            sign::propose_leaves_with_checkpoint(&factor, depth, &mut leaves, || stop.checkpoint())
                .map(|result| {
                    result.map(|len| {
                        leaves.truncate(len);
                        leaves
                    })
                })
        },
        |mut cx, outcome| {
            let leaves = match outcome {
                Err(Cancelled) => return cx.throw_error("leaf proposal cancelled"),
                Ok(Err(e)) => return cx.throw_error(format!("leaf proposal failed: {e:?}")),
                Ok(Ok(leaves)) => leaves,
            };
            let out = JsArray::new(&mut cx, leaves.len());
            for (i, leaf) in leaves.into_iter().enumerate() {
                let entry = cx.empty_object();
                let index = JsBigInt::from_u64(&mut cx, leaf.index);
                entry.prop(&mut cx, "depth").set(leaf.depth)?;
                entry.prop(&mut cx, "index").set(index)?;
                out.prop(&mut cx, i as u32).set(entry)?;
            }
            Ok(out)
        },
    )
}

fn read_leaves<'a>(cx: &mut Cx<'a>, input: Handle<'a, JsArray>) -> NeonResult<Vec<DyadicLeaf>> {
    let len = array(cx, input, "leaves", UNIT_SIGN_MAX_LEAVES + 1)?;
    (0..len as u32)
        .map(|i| {
            let leaf: Handle<JsObject> = input.prop(cx, i).get()?;
            let depth = leaf.prop(cx, "depth").get()?;
            let index = leaf.prop(cx, "index").get()?;
            Ok(DyadicLeaf {
                depth: count(cx, depth, "depth")?,
                index: unsigned(cx, index, "index")?,
            })
        })
        .collect()
}

fn read_terms<'a>(cx: &mut Cx<'a>, input: Handle<'a, JsArray>) -> NeonResult<Vec<UnitSquareTerm>> {
    let len = array(cx, input, "terms", UNIT_SIGN_MAX_TERMS + 1)?;
    (0..len as u32)
        .map(|i| {
            let term: Handle<JsObject> = input.prop(cx, i).get()?;
            let weight = term.prop(cx, "weight").get()?;
            let name = term.prop(cx, "multiplier").get()?;
            let multiplier = match tag(cx, name)?.as_str() {
                "one" => UnitMultiplier::One,
                "left" => UnitMultiplier::Left,
                "right" => UnitMultiplier::Right,
                "both" => UnitMultiplier::Both,
                _ => return cx.throw_range_error("unknown square multiplier"),
            };
            let values = term.prop(cx, "square").get()?;
            let coeffs = coefficients(cx, values, "square", UNIT_SIGN_COEFFICIENTS)?;
            let mut square = [0; UNIT_SIGN_COEFFICIENTS];
            square[..coeffs.len()].copy_from_slice(&coeffs);
            Ok(UnitSquareTerm {
                weight: signed(cx, weight, "weight")?,
                multiplier,
                square,
            })
        })
        .collect()
}

fn point<'a>(cx: &mut Cx<'a>, value: Handle<'a, JsObject>) -> NeonResult<UnitPoint> {
    let num = value.prop(cx, "numerator").get()?;
    let den = value.prop(cx, "denominator").get()?;
    Ok(UnitPoint {
        numerator: unsigned(cx, num, "numerator")?,
        denominator: unsigned(cx, den, "denominator")?,
    })
}

struct Claim {
    kind: UnitSignClaim,
    coeffs: Vec<i128>,
}

impl Claim {
    fn parse(cx: &mut FunctionContext) -> NeonResult<Self> {
        let name = cx.argument(0)?;
        let kind = match tag(cx, name)?.as_str() {
            "nonnegative" => UnitSignClaim::Nonnegative,
            "positive" => UnitSignClaim::Positive,
            "first_contact" => UnitSignClaim::FirstContact,
            _ => return cx.throw_range_error("unknown unit sign claim"),
        };
        let coeffs = cx.argument(1)?;
        Ok(Self {
            kind,
            coeffs: coefficients(cx, coeffs, "coeffs", REPLAY_SLOTS)?,
        })
    }

    fn replay<'a, E: std::fmt::Debug + Send + 'static>(
        self,
        permit: worker::Permit,
        cx: &mut FunctionContext<'a>,
        field: &'static str,
        kernel: impl FnOnce(UnitSignClaim, &[i128]) -> Result<(), E> + Send + 'static,
    ) -> JsResult<'a, JsPromise> {
        let kind = self.kind;
        permit.schedule(
            cx,
            move || kernel(kind, &self.coeffs),
            move |mut cx, result| {
                let out = cx.empty_object();
                out.prop(&mut cx, "claim").set(match kind {
                    UnitSignClaim::Nonnegative => "nonnegative",
                    UnitSignClaim::Positive => "positive",
                    UnitSignClaim::FirstContact => "first_contact",
                })?;
                out.prop(&mut cx, field).set(result.is_ok())?;
                let refusal = match result {
                    Ok(()) => cx.null().upcast::<JsValue>(),
                    Err(err) => cx.string(format!("{err:?}")).upcast(),
                };
                out.prop(&mut cx, "refusal").set(refusal)?;
                Ok(out)
            },
        )
    }
}

fn verify(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let claim = Claim::parse(&mut cx)?;
    let k = cx.argument(2)?;
    let scale = unsigned(&mut cx, k, "scale")?;
    let left_order = uint(&mut cx, 3, "leftOrder")? as usize;
    let right_order = uint(&mut cx, 4, "rightOrder")? as usize;
    let root = cx.argument(5)?;
    let root = coefficients(&mut cx, root, "root", REPLAY_SLOTS)?;
    let factor = cx.argument(6)?;
    let factor = coefficients(&mut cx, factor, "factor", REPLAY_SLOTS)?;
    let leaves = cx.argument(7)?;
    let leaves = read_leaves(&mut cx, leaves)?;
    claim.replay(permit, &mut cx, "ok", move |kind, coeffs| {
        sign::verify_unit_sign(
            kind,
            coeffs,
            &UnitSignCertificate {
                scale,
                left_order,
                right_order,
                root: &root,
                factor: &factor,
                leaves: &leaves,
            },
        )
        .map(|_| ())
    })
}

fn weighted(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let claim = Claim::parse(&mut cx)?;
    let k = cx.argument(2)?;
    let scale = signed(&mut cx, k, "scale")?;
    let left_order = uint(&mut cx, 3, "leftOrder")? as usize;
    let right_order = uint(&mut cx, 4, "rightOrder")? as usize;
    let root = cx.argument(5)?;
    let root = coefficients(&mut cx, root, "root", REPLAY_SLOTS)?;
    let offset = cx.argument(6)?;
    let offset = signed(&mut cx, offset, "offset")?;
    let terms = cx.argument(7)?;
    let terms = read_terms(&mut cx, terms)?;
    claim.replay(permit, &mut cx, "ok", move |kind, coeffs| {
        sign::verify_weighted_unit_sign(
            kind,
            coeffs,
            &UnitWeightedCertificate {
                scale,
                left_order,
                right_order,
                root: &root,
                offset,
                terms: &terms,
            },
        )
        .map(|_| ())
    })
}

fn refute(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let claim = Claim::parse(&mut cx)?;
    let num = cx.argument(2)?;
    let den = cx.argument(3)?;
    let point = UnitPoint {
        numerator: unsigned(&mut cx, num, "numerator")?,
        denominator: unsigned(&mut cx, den, "denominator")?,
    };
    claim.replay(permit, &mut cx, "refuted", move |kind, coeffs| {
        sign::refute_unit_sign(kind, coeffs, point).map(|_| ())
    })
}

fn bracket(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let claim = Claim::parse(&mut cx)?;
    let kind = match claim.kind {
        UnitSignClaim::Positive => UnitBracketClaim::Positive,
        UnitSignClaim::FirstContact => UnitBracketClaim::FirstContact,
        UnitSignClaim::Nonnegative => {
            return cx.throw_range_error("a root cannot refute nonnegativity");
        }
    };
    let k = cx.argument(2)?;
    let scale = unsigned(&mut cx, k, "scale")?;
    let divisor = cx.argument(3)?;
    let divisor = coefficients(&mut cx, divisor, "divisor", REPLAY_SLOTS)?;
    let cofactor = cx.argument(4)?;
    let cofactor = coefficients(&mut cx, cofactor, "cofactor", REPLAY_SLOTS)?;
    let low = cx.argument(5)?;
    let low = point(&mut cx, low)?;
    let high = cx.argument(6)?;
    let high = point(&mut cx, high)?;
    claim.replay(permit, &mut cx, "refuted", move |_, coeffs| {
        sign::refute_unit_sign_bracket(
            kind,
            coeffs,
            &UnitSignBracket {
                scale,
                divisor: &divisor,
                cofactor: &cofactor,
                low,
                high,
            },
        )
        .map(|_| ())
    })
}

pub fn register(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("propose", propose)?;
    cx.export_function("verify", verify)?;
    cx.export_function("weighted", weighted)?;
    cx.export_function("refute", refute)?;
    cx.export_function("refuteBracket", bracket)
}
