//! CPython bindings for `navier_env::unit_sign` RLVR environment, procedural
//! generator, bracket refutation, and GIL-free parallel batch verification.

use std::sync::Arc;

use navier_arith::unit_sign::{
    UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_LEAVES, UNIT_SIGN_MAX_TERMS, UnitBracketClaim,
    UnitBracketEnd, UnitBracketOperand, UnitBracketRefusal, UnitBracketStage, UnitMultiplier,
    UnitPoint, UnitRefutationRefusal, UnitSignBracket, UnitSignClaim, UnitSignOperand,
    UnitSignRefusal, UnitSignShape, UnitSignStage, UnitWeightedOperand, UnitWeightedRefusal,
    UnitWeightedStage, refute_unit_sign_bracket as rust_refute_unit_sign_bracket,
};
use navier_core::{Verdict, WorkBudget as RustWorkBudget};
use navier_env::{
    BinaryVerdictGrader as RustBinaryVerdictGrader, DEFAULT_UNIT_SIGN_BUDGET, Difficulty,
    Environment, UnitSignAction, UnitSignBatchItem, UnitSignEnv as RustUnitSignEnv,
    UnitSignEnvConfig, UnitSignObservation, UnitSignProofMethod, UnitSignRefusalReason,
    UnitSignRefutationWitness, UnitSignTask as RustUnitSignTask, UnitSignTaskFamily,
    UnitSignVerdict, UnitSquareTermInput, generate_unit_sign_task as rust_generate_unit_sign_task,
    generate_unit_sign_task_in_family as rust_generate_unit_sign_task_in_family,
    reference_unit_sign_action as rust_reference_unit_sign_action, run_on_worker_stack,
    verify_unit_sign_batch as rust_verify_unit_sign_batch,
};
use pyo3::{
    exceptions::{PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyTuple},
};

use crate::convert::{
    extract_bool, extract_bounded_any_vec, extract_bounded_i128_vec, extract_i128, extract_tag_str,
    extract_u32, extract_u64, extract_usize,
};
use crate::env::{
    BinaryVerdictGrader, DecodeBudget, MAX_BATCH_DECODE_BYTES, MAX_BATCH_SIZE,
    MAX_SINGLE_DECODE_BYTES, OwnerCounters, WorkBudget, WorkUsage, budget_exceeded_dict,
    format_difficulty, format_status, hex_encode, parse_difficulty_obj,
};
use crate::unit_sign::{DyadicLeaf, UnitSquareTerm};

fn parse_claim(name: &str) -> PyResult<UnitSignClaim> {
    match name {
        "nonnegative" => Ok(UnitSignClaim::Nonnegative),
        "positive" => Ok(UnitSignClaim::Positive),
        "first_contact" => Ok(UnitSignClaim::FirstContact),
        _ => Err(PyValueError::new_err(
            "unknown claim: expected 'nonnegative', 'positive', or 'first_contact'",
        )),
    }
}

fn format_claim(claim: UnitSignClaim) -> &'static str {
    match claim {
        UnitSignClaim::Nonnegative => "nonnegative",
        UnitSignClaim::Positive => "positive",
        UnitSignClaim::FirstContact => "first_contact",
    }
}

fn parse_family(name: &str) -> PyResult<UnitSignTaskFamily> {
    match name {
        "positive_margin" => Ok(UnitSignTaskFamily::PositiveMargin),
        "nonnegative_grazing" => Ok(UnitSignTaskFamily::NonnegativeGrazing),
        "first_contact_strict" => Ok(UnitSignTaskFamily::FirstContactStrict),
        "refutable_rational_dip" => Ok(UnitSignTaskFamily::RefutableRationalDip),
        "refutable_irrational_bracket" => Ok(UnitSignTaskFamily::RefutableIrrationalBracket),
        _ => Err(PyValueError::new_err(
            "unknown unit_sign family: expected 'positive_margin', 'nonnegative_grazing', 'first_contact_strict', 'refutable_rational_dip', or 'refutable_irrational_bracket'",
        )),
    }
}

fn format_family(family: UnitSignTaskFamily) -> &'static str {
    match family {
        UnitSignTaskFamily::PositiveMargin => "positive_margin",
        UnitSignTaskFamily::NonnegativeGrazing => "nonnegative_grazing",
        UnitSignTaskFamily::FirstContactStrict => "first_contact_strict",
        UnitSignTaskFamily::RefutableRationalDip => "refutable_rational_dip",
        UnitSignTaskFamily::RefutableIrrationalBracket => "refutable_irrational_bracket",
    }
}

fn parse_multiplier(name: &str) -> PyResult<UnitMultiplier> {
    match name {
        "one" => Ok(UnitMultiplier::One),
        "left" => Ok(UnitMultiplier::Left),
        "right" => Ok(UnitMultiplier::Right),
        "both" => Ok(UnitMultiplier::Both),
        _ => Err(PyValueError::new_err(
            "unknown multiplier: expected 'one', 'left', 'right', or 'both'",
        )),
    }
}

fn extract_unit_point(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<UnitPoint> {
    if !obj.is_exact_instance_of::<PyTuple>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a (numerator, denominator) tuple of exact ints"
        )));
    }
    let tup = obj.cast::<PyTuple>()?;
    if tup.len() != 2 {
        return Err(PyValueError::new_err(format!(
            "{name} must have length 2 (numerator, denominator)"
        )));
    }
    Ok(UnitPoint {
        numerator: extract_u64(&tup.get_item(0)?, &format!("{name}[0]"))?,
        denominator: extract_u64(&tup.get_item(1)?, &format!("{name}[1]"))?,
    })
}

fn format_shape(shape: UnitSignShape) -> &'static str {
    match shape {
        UnitSignShape::LeftOrder => "left_order",
        UnitSignShape::RightOrder => "right_order",
        UnitSignShape::Root => "root",
    }
}

fn bracket_refusal_dict<'py>(
    py: Python<'py>,
    refusal: UnitBracketRefusal,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match refusal {
        UnitBracketRefusal::DegreeCap { operand } => {
            d.set_item("detail", "degree_cap")?;
            d.set_item(
                "operand",
                match operand {
                    UnitBracketOperand::Polynomial => "polynomial",
                    UnitBracketOperand::Divisor => "divisor",
                    UnitBracketOperand::Cofactor => "cofactor",
                },
            )?;
        }
        UnitBracketRefusal::ZeroScale => d.set_item("detail", "zero_scale")?,
        UnitBracketRefusal::ProductDegreeCap => d.set_item("detail", "product_degree_cap")?,
        UnitBracketRefusal::PointRange { end } => {
            d.set_item("detail", "point_range")?;
            d.set_item(
                "end",
                match end {
                    UnitBracketEnd::Low => "low",
                    UnitBracketEnd::High => "high",
                },
            )?;
        }
        UnitBracketRefusal::Order => d.set_item("detail", "order")?,
        UnitBracketRefusal::WidthCap { stage } => {
            d.set_item("detail", "width_cap")?;
            d.set_item(
                "stage",
                match stage {
                    UnitBracketStage::Ends => "ends",
                    UnitBracketStage::Scaled => "scaled",
                    UnitBracketStage::Product => "product",
                    UnitBracketStage::Value {
                        end: UnitBracketEnd::Low,
                    } => "value_low",
                    UnitBracketStage::Value {
                        end: UnitBracketEnd::High,
                    } => "value_high",
                },
            )?;
        }
        UnitBracketRefusal::Identity { coefficient } => {
            d.set_item("detail", "identity")?;
            d.set_item("coefficient", coefficient)?;
        }
        UnitBracketRefusal::SameSign => d.set_item("detail", "same_sign")?,
    }
    Ok(d)
}

fn refusal_to_dict<'py>(
    py: Python<'py>,
    reason: UnitSignRefusalReason,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match reason {
        UnitSignRefusalReason::EpisodeClosed => d.set_item("kind", "episode_closed")?,
        UnitSignRefusalReason::ProbeDisabled => d.set_item("kind", "probe_disabled")?,
        UnitSignRefusalReason::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("budget", budget_exceeded_dict(py, b)?)?;
        }
        UnitSignRefusalReason::InvalidInput(msg) => {
            d.set_item("kind", "invalid_input")?;
            d.set_item("message", msg)?;
        }
        UnitSignRefusalReason::Subdivision(r) => {
            d.set_item("kind", "subdivision")?;
            match r {
                UnitSignRefusal::ClaimShape { shape } => {
                    d.set_item("detail", "claim_shape")?;
                    d.set_item("shape", format_shape(shape))?;
                }
                UnitSignRefusal::DegreeCap { operand } => {
                    d.set_item("detail", "degree_cap")?;
                    d.set_item(
                        "operand",
                        match operand {
                            UnitSignOperand::Polynomial => "polynomial",
                            UnitSignOperand::Root => "root",
                            UnitSignOperand::Factor => "factor",
                        },
                    )?;
                }
                UnitSignRefusal::ZeroScale => d.set_item("detail", "zero_scale")?,
                UnitSignRefusal::ProductDegreeCap => d.set_item("detail", "product_degree_cap")?,
                UnitSignRefusal::WidthCap { stage } => {
                    d.set_item("detail", "width_cap")?;
                    match stage {
                        UnitSignStage::Scaled => d.set_item("stage", "scaled")?,
                        UnitSignStage::Product => d.set_item("stage", "product")?,
                        UnitSignStage::Leaf { leaf } => {
                            d.set_item("stage", "leaf")?;
                            d.set_item("leaf", leaf)?;
                        }
                    }
                }
                UnitSignRefusal::Identity { coefficient } => {
                    d.set_item("detail", "identity")?;
                    d.set_item("coefficient", coefficient)?;
                }
                UnitSignRefusal::LeafCount => d.set_item("detail", "leaf_count")?,
                UnitSignRefusal::LeafRange { leaf } => {
                    d.set_item("detail", "leaf_range")?;
                    d.set_item("leaf", leaf)?;
                }
                UnitSignRefusal::LeafGap { leaf } => {
                    d.set_item("detail", "leaf_gap")?;
                    d.set_item("leaf", leaf)?;
                }
                UnitSignRefusal::LeafOverlap { leaf } => {
                    d.set_item("detail", "leaf_overlap")?;
                    d.set_item("leaf", leaf)?;
                }
                UnitSignRefusal::LeafSign { leaf, coefficient } => {
                    d.set_item("detail", "leaf_sign")?;
                    d.set_item("leaf", leaf)?;
                    d.set_item("coefficient", coefficient)?;
                }
                UnitSignRefusal::ShortCover => d.set_item("detail", "short_cover")?,
            }
        }
        UnitSignRefusalReason::Weighted(r) => {
            d.set_item("kind", "weighted")?;
            match r {
                UnitWeightedRefusal::ClaimShape { shape } => {
                    d.set_item("detail", "claim_shape")?;
                    d.set_item("shape", format_shape(shape))?;
                }
                UnitWeightedRefusal::Offset => d.set_item("detail", "offset")?,
                UnitWeightedRefusal::DegreeCap { operand } => {
                    d.set_item("detail", "degree_cap")?;
                    d.set_item(
                        "operand",
                        match operand {
                            UnitWeightedOperand::Polynomial => "polynomial",
                            UnitWeightedOperand::Root => "root",
                        },
                    )?;
                }
                UnitWeightedRefusal::TermCount => d.set_item("detail", "term_count")?,
                UnitWeightedRefusal::Weight { term } => {
                    d.set_item("detail", "weight")?;
                    d.set_item("term", term)?;
                }
                UnitWeightedRefusal::Scale => d.set_item("detail", "scale")?,
                UnitWeightedRefusal::ProductDegreeCap => {
                    d.set_item("detail", "product_degree_cap")?;
                }
                UnitWeightedRefusal::WidthCap { stage } => {
                    d.set_item("detail", "width_cap")?;
                    match stage {
                        UnitWeightedStage::Scaled => d.set_item("stage", "scaled")?,
                        UnitWeightedStage::Product => d.set_item("stage", "product")?,
                        UnitWeightedStage::Term { term } => {
                            d.set_item("stage", "term")?;
                            d.set_item("term", term)?;
                        }
                    }
                }
                UnitWeightedRefusal::Identity { coefficient } => {
                    d.set_item("detail", "identity")?;
                    d.set_item("coefficient", coefficient)?;
                }
            }
        }
        UnitSignRefusalReason::PointRefutation(r) => {
            d.set_item("kind", "point_refutation")?;
            d.set_item(
                "detail",
                match r {
                    UnitRefutationRefusal::DegreeCap => "degree_cap",
                    UnitRefutationRefusal::PointRange => "point_range",
                    UnitRefutationRefusal::WidthCap => "width_cap",
                    UnitRefutationRefusal::NoViolation => "no_violation",
                },
            )?;
        }
        UnitSignRefusalReason::BracketNotApplicable => {
            d.set_item("kind", "bracket_not_applicable")?;
        }
        UnitSignRefusalReason::BracketRefutation(r) => {
            let inner = bracket_refusal_dict(py, r)?;
            d.set_item("kind", "bracket_refutation")?;
            for (k, v) in inner.iter() {
                d.set_item(k, v)?;
            }
        }
        UnitSignRefusalReason::LeafProbeFailed(f) => {
            d.set_item("kind", "leaf_probe_failed")?;
            match f {
                navier_arith::unit_sign::LeafProposalFailure::DegreeCap => {
                    d.set_item("detail", "degree_cap")?;
                }
                navier_arith::unit_sign::LeafProposalFailure::LeafCap => {
                    d.set_item("detail", "leaf_cap")?;
                }
                navier_arith::unit_sign::LeafProposalFailure::DepthCap { leaf } => {
                    d.set_item("detail", "depth_cap")?;
                    d.set_item("leaf", DyadicLeaf { inner: leaf })?;
                }
                navier_arith::unit_sign::LeafProposalFailure::WidthCap { leaf } => {
                    d.set_item("detail", "width_cap")?;
                    d.set_item("leaf", DyadicLeaf { inner: leaf })?;
                }
            }
        }
    }
    Ok(d)
}

fn observation_to_dict<'py>(
    py: Python<'py>,
    obs: &UnitSignObservation,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("task_id_hex", hex_encode(&obs.task_id))?;
    d.set_item("claim", format_claim(obs.claim))?;
    d.set_item("coeffs", obs.coeffs.clone())?;
    d.set_item("status", format_status(obs.status))?;
    d.set_item("allow_leaf_probe", obs.allow_leaf_probe)?;
    match &obs.last_probe {
        Some(probe) => {
            let leaves: Vec<DyadicLeaf> = probe
                .leaves
                .iter()
                .copied()
                .map(|inner| DyadicLeaf { inner })
                .collect();
            d.set_item("last_probe_leaves", leaves)?;
        }
        None => d.set_item("last_probe_leaves", py.None())?,
    }
    match obs.last_refusal {
        Some(r) => d.set_item("last_refusal", refusal_to_dict(py, r)?)?,
        None => d.set_item("last_refusal", py.None())?,
    }
    d.set_item(
        "remaining",
        WorkUsage {
            inner: obs.remaining,
        },
    )?;
    d.set_item(
        "counters",
        OwnerCounters {
            inner: obs.counters,
        },
    )?;
    Ok(d)
}

fn step_outcome_to_dict<'py>(
    py: Python<'py>,
    step: &navier_env::StepOutcome<UnitSignObservation, UnitSignVerdict>,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("status", format_status(step.status))?;
    d.set_item(
        "step_usage",
        WorkUsage {
            inner: step.step_usage,
        },
    )?;
    d.set_item(
        "total_usage",
        WorkUsage {
            inner: step.total_usage,
        },
    )?;
    d.set_item(
        "remaining",
        WorkUsage {
            inner: step.remaining,
        },
    )?;
    d.set_item(
        "counters",
        OwnerCounters {
            inner: step.counters,
        },
    )?;
    d.set_item("observation", observation_to_dict(py, &step.observation)?)?;

    match &step.verdict {
        Verdict::Certified(proof) => {
            d.set_item("outcome", "certified")?;
            d.set_item("task_id_hex", hex_encode(proof.task_id()))?;
            d.set_item("claim", format_claim(proof.claim()))?;
            let m = PyDict::new(py);
            match proof.method() {
                UnitSignProofMethod::Subdivision { leaf_count } => {
                    m.set_item("kind", "subdivision")?;
                    m.set_item("leaf_count", leaf_count)?;
                }
                UnitSignProofMethod::Weighted { term_count } => {
                    m.set_item("kind", "weighted")?;
                    m.set_item("term_count", term_count)?;
                }
            }
            d.set_item("method", m)?;
            d.set_item("refusal", py.None())?;
        }
        Verdict::Refuted(refut) => {
            d.set_item("outcome", "refuted")?;
            d.set_item("task_id_hex", hex_encode(refut.task_id()))?;
            d.set_item("claim", format_claim(refut.claim()))?;
            let w = PyDict::new(py);
            match refut.witness() {
                UnitSignRefutationWitness::Point(pt) => {
                    w.set_item("kind", "point")?;
                    w.set_item("point", (pt.numerator, pt.denominator))?;
                }
                UnitSignRefutationWitness::Bracket { low, high } => {
                    w.set_item("kind", "bracket")?;
                    w.set_item("low", (low.numerator, low.denominator))?;
                    w.set_item("high", (high.numerator, high.denominator))?;
                }
            }
            d.set_item("witness", w)?;
            d.set_item("refusal", py.None())?;
        }
        Verdict::Inconclusive(probe) => {
            d.set_item("outcome", "inconclusive")?;
            let leaves: Vec<DyadicLeaf> = probe
                .leaves
                .iter()
                .copied()
                .map(|inner| DyadicLeaf { inner })
                .collect();
            d.set_item("probe_leaves", leaves)?;
            d.set_item("refusal", py.None())?;
        }
        Verdict::Refused(reason) => {
            d.set_item("outcome", "refused")?;
            d.set_item("refusal", refusal_to_dict(py, *reason)?)?;
        }
    }
    Ok(d)
}

/// Returns the canonical prefix of square coefficients with trailing zeros
/// removed (keeping at least `[0]`), so `UnitSquareTerm` objects and equivalent
/// dictionaries allocate only their minimal coefficient slice and incur
/// identical logical read-word charges.
fn canonical_square_slice(coeffs: &[i128]) -> &[i128] {
    let mut end = coeffs.len();
    while end > 1 && coeffs[end - 1] == 0 {
        end -= 1;
    }
    if end == 0 { &[0] } else { &coeffs[..end] }
}

fn extract_term_inputs(
    obj: &Bound<'_, PyAny>,
    decode: &mut DecodeBudget,
) -> PyResult<Vec<UnitSquareTermInput>> {
    let items = extract_bounded_any_vec(obj, "terms", UNIT_SIGN_MAX_TERMS)?;
    decode.charge_bytes(
        items
            .len()
            .saturating_mul(std::mem::size_of::<UnitSquareTermInput>()),
        "weighted terms",
    )?;
    let mut out = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        if let Ok(term_ref) = item.extract::<PyRef<'_, UnitSquareTerm>>() {
            let t = term_ref.inner;
            let trimmed = canonical_square_slice(&t.square);
            decode.charge_bytes(
                trimmed.len().saturating_mul(std::mem::size_of::<i128>()),
                "weighted terms",
            )?;
            out.push(UnitSquareTermInput {
                multiplier: t.multiplier,
                weight: t.weight,
                square: trimmed.to_vec(),
            });
        } else if let Ok(dict) = item.cast::<PyDict>() {
            let mult_obj = dict.get_item("multiplier")?.ok_or_else(|| {
                PyValueError::new_err(format!("terms[{idx}] missing 'multiplier'"))
            })?;
            let mult_str = extract_tag_str(&mult_obj, &format!("terms[{idx}].multiplier"))?;
            let weight_obj = dict
                .get_item("weight")?
                .ok_or_else(|| PyValueError::new_err(format!("terms[{idx}] missing 'weight'")))?;
            let square_obj = dict
                .get_item("square")?
                .ok_or_else(|| PyValueError::new_err(format!("terms[{idx}] missing 'square'")))?;
            let raw_square = extract_bounded_i128_vec(
                &square_obj,
                &format!("terms[{idx}].square"),
                UNIT_SIGN_COEFFICIENTS,
            )?;
            let trimmed = canonical_square_slice(&raw_square);
            decode.charge_bytes(
                trimmed.len().saturating_mul(std::mem::size_of::<i128>()),
                "weighted terms",
            )?;
            out.push(UnitSquareTermInput {
                multiplier: parse_multiplier(&mult_str)?,
                weight: extract_i128(&weight_obj, &format!("terms[{idx}].weight"))?,
                square: trimmed.to_vec(),
            });
        } else {
            return Err(PyTypeError::new_err(format!(
                "terms[{idx}] must be a UnitSquareTerm or dict"
            )));
        }
    }
    Ok(out)
}

fn extract_leaves(
    obj: &Bound<'_, PyAny>,
    decode: &mut DecodeBudget,
) -> PyResult<Vec<navier_arith::unit_sign::DyadicLeaf>> {
    let items = extract_bounded_any_vec(obj, "leaves", UNIT_SIGN_MAX_LEAVES)?;
    decode.charge_bytes(
        items.len() * std::mem::size_of::<navier_arith::unit_sign::DyadicLeaf>(),
        "leaves",
    )?;
    let mut out = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        if let Ok(leaf_ref) = item.extract::<PyRef<'_, DyadicLeaf>>() {
            out.push(leaf_ref.inner);
        } else if item.is_exact_instance_of::<PyTuple>() {
            let tup = item.cast::<PyTuple>()?;
            if tup.len() != 2 {
                return Err(PyValueError::new_err(format!(
                    "leaves[{idx}] tuple must have length 2 (depth, index)"
                )));
            }
            out.push(navier_arith::unit_sign::DyadicLeaf {
                depth: extract_u32(&tup.get_item(0)?, &format!("leaves[{idx}].depth"))?,
                index: extract_u64(&tup.get_item(1)?, &format!("leaves[{idx}].index"))?,
            });
        } else {
            return Err(PyTypeError::new_err(format!(
                "leaves[{idx}] must be a DyadicLeaf or (depth, index) tuple"
            )));
        }
    }
    Ok(out)
}

fn extract_unit_sign_action(
    dict: &Bound<'_, PyDict>,
    decode: &mut DecodeBudget,
) -> PyResult<UnitSignAction> {
    let kind_obj = dict
        .get_item("kind")?
        .ok_or_else(|| PyValueError::new_err("action dict missing 'kind'"))?;
    let kind = extract_tag_str(&kind_obj, "action.kind")?;
    match kind.as_str() {
        "subdivision" => {
            let scale = extract_u64(
                &dict
                    .get_item("scale")?
                    .ok_or_else(|| PyValueError::new_err("subdivision action missing 'scale'"))?,
                "scale",
            )?;
            let left_order = match dict.get_item("left_order")? {
                Some(v) => extract_usize(&v, "left_order")?,
                None => 0,
            };
            let right_order = match dict.get_item("right_order")? {
                Some(v) => extract_usize(&v, "right_order")?,
                None => 0,
            };
            let root = extract_bounded_i128_vec(
                &dict
                    .get_item("root")?
                    .ok_or_else(|| PyValueError::new_err("subdivision action missing 'root'"))?,
                "root",
                UNIT_SIGN_COEFFICIENTS,
            )?;
            let factor = extract_bounded_i128_vec(
                &dict
                    .get_item("factor")?
                    .ok_or_else(|| PyValueError::new_err("subdivision action missing 'factor'"))?,
                "factor",
                UNIT_SIGN_COEFFICIENTS,
            )?;
            decode.charge_bytes(
                64 + (root.len() + factor.len()) * std::mem::size_of::<i128>(),
                "subdivision action",
            )?;
            let leaves = extract_leaves(
                &dict
                    .get_item("leaves")?
                    .ok_or_else(|| PyValueError::new_err("subdivision action missing 'leaves'"))?,
                decode,
            )?;
            Ok(UnitSignAction::SubmitSubdivision {
                scale,
                left_order,
                right_order,
                root,
                factor,
                leaves,
            })
        }
        "weighted" => {
            let scale = extract_i128(
                &dict
                    .get_item("scale")?
                    .ok_or_else(|| PyValueError::new_err("weighted action missing 'scale'"))?,
                "scale",
            )?;
            let left_order = match dict.get_item("left_order")? {
                Some(v) => extract_usize(&v, "left_order")?,
                None => 0,
            };
            let right_order = match dict.get_item("right_order")? {
                Some(v) => extract_usize(&v, "right_order")?,
                None => 0,
            };
            let root = extract_bounded_i128_vec(
                &dict
                    .get_item("root")?
                    .ok_or_else(|| PyValueError::new_err("weighted action missing 'root'"))?,
                "root",
                UNIT_SIGN_COEFFICIENTS,
            )?;
            let offset = extract_i128(
                &dict
                    .get_item("offset")?
                    .ok_or_else(|| PyValueError::new_err("weighted action missing 'offset'"))?,
                "offset",
            )?;
            decode.charge_bytes(
                64 + root.len() * std::mem::size_of::<i128>(),
                "weighted action",
            )?;
            let terms = extract_term_inputs(
                &dict
                    .get_item("terms")?
                    .ok_or_else(|| PyValueError::new_err("weighted action missing 'terms'"))?,
                decode,
            )?;
            Ok(UnitSignAction::SubmitWeighted {
                scale,
                left_order,
                right_order,
                root,
                offset,
                terms,
            })
        }
        "point_refutation" => {
            decode.charge_bytes(32, "point_refutation")?;
            let numerator = extract_u64(
                &dict
                    .get_item("numerator")?
                    .ok_or_else(|| PyValueError::new_err("point_refutation missing 'numerator'"))?,
                "numerator",
            )?;
            let denominator = extract_u64(
                &dict.get_item("denominator")?.ok_or_else(|| {
                    PyValueError::new_err("point_refutation missing 'denominator'")
                })?,
                "denominator",
            )?;
            Ok(UnitSignAction::SubmitPointRefutation {
                numerator,
                denominator,
            })
        }
        "bracket_refutation" => {
            let scale = extract_u64(
                &dict
                    .get_item("scale")?
                    .ok_or_else(|| PyValueError::new_err("bracket_refutation missing 'scale'"))?,
                "scale",
            )?;
            let divisor = extract_bounded_i128_vec(
                &dict
                    .get_item("divisor")?
                    .ok_or_else(|| PyValueError::new_err("bracket_refutation missing 'divisor'"))?,
                "divisor",
                UNIT_SIGN_COEFFICIENTS,
            )?;
            let cofactor = extract_bounded_i128_vec(
                &dict.get_item("cofactor")?.ok_or_else(|| {
                    PyValueError::new_err("bracket_refutation missing 'cofactor'")
                })?,
                "cofactor",
                UNIT_SIGN_COEFFICIENTS,
            )?;
            decode.charge_bytes(
                64 + (divisor.len() + cofactor.len()) * std::mem::size_of::<i128>(),
                "bracket_refutation",
            )?;
            let low = extract_unit_point(
                &dict
                    .get_item("low")?
                    .ok_or_else(|| PyValueError::new_err("bracket_refutation missing 'low'"))?,
                "low",
            )?;
            let high = extract_unit_point(
                &dict
                    .get_item("high")?
                    .ok_or_else(|| PyValueError::new_err("bracket_refutation missing 'high'"))?,
                "high",
            )?;
            Ok(UnitSignAction::SubmitBracketRefutation {
                scale,
                divisor,
                cofactor,
                low,
                high,
            })
        }
        "probe_leaves" => {
            let factor = extract_bounded_i128_vec(
                &dict
                    .get_item("factor")?
                    .ok_or_else(|| PyValueError::new_err("probe_leaves missing 'factor'"))?,
                "factor",
                UNIT_SIGN_COEFFICIENTS,
            )?;
            decode.charge_bytes(
                32 + factor.len() * std::mem::size_of::<i128>(),
                "probe_leaves",
            )?;
            let max_depth = match dict.get_item("max_depth")? {
                Some(v) => extract_u32(&v, "max_depth")?,
                None => 20,
            };
            let max_leaves = match dict.get_item("max_leaves")? {
                Some(v) => extract_usize(&v, "max_leaves")?,
                None => 256,
            };
            Ok(UnitSignAction::ProbeLeaves {
                factor,
                max_depth,
                max_leaves,
            })
        }
        _ => Err(PyValueError::new_err(
            "unknown unit_sign action kind: expected 'subdivision', 'weighted', 'point_refutation', 'bracket_refutation', or 'probe_leaves'",
        )),
    }
}

/// Validated, canonically identified unit-interval polynomial sign RLVR task.
#[pyclass(frozen, module = "navier")]
#[derive(Clone)]
pub struct UnitSignTask {
    pub(crate) inner: Arc<RustUnitSignTask>,
}

#[pymethods]
impl UnitSignTask {
    /// Construct a `UnitSignTask` for `claim` (`'nonnegative'`, `'positive'`, or
    /// `'first_contact'`) and ascending integer coefficients `coeffs`.
    #[new]
    fn new(claim: &Bound<'_, PyAny>, coeffs: &Bound<'_, PyAny>) -> PyResult<Self> {
        let claim = parse_claim(&extract_tag_str(claim, "claim")?)?;
        let coeffs = extract_bounded_i128_vec(coeffs, "coeffs", UNIT_SIGN_COEFFICIENTS)?;
        let task = RustUnitSignTask::new(claim, coeffs)
            .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self {
            inner: Arc::new(task),
        })
    }

    /// Claim kind string.
    #[getter]
    fn claim(&self) -> &'static str {
        format_claim(self.inner.claim())
    }

    /// Ascending integer polynomial coefficients.
    #[getter]
    fn coeffs(&self) -> Vec<i128> {
        self.inner.coeffs().to_vec()
    }

    /// Formal polynomial degree.
    #[getter]
    fn formal_degree(&self) -> usize {
        self.inner.formal_degree()
    }

    /// Hex-encoded canonical task identity.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    fn __repr__(&self) -> String {
        format!(
            "UnitSignTask(claim={:?}, degree={})",
            self.claim(),
            self.formal_degree()
        )
    }
}

/// Interactive, forkable, work-metered RLVR environment for `unit_sign`.
#[pyclass(module = "navier")]
pub struct UnitSignEnv {
    inner: RustUnitSignEnv,
}

#[pymethods]
impl UnitSignEnv {
    /// Create a fresh `UnitSignEnv` episode for `task`.
    #[new]
    #[pyo3(signature = (task, *, budget=None, allow_leaf_probe=None))]
    fn new(
        task: &UnitSignTask,
        budget: Option<WorkBudget>,
        allow_leaf_probe: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let allow_leaf_probe = match allow_leaf_probe {
            Some(obj) => extract_bool(obj, "allow_leaf_probe")?,
            None => true,
        };
        let config = UnitSignEnvConfig {
            budget: budget.map_or(DEFAULT_UNIT_SIGN_BUDGET, |b| b.inner),
            allow_leaf_probe,
        };
        Ok(Self {
            inner: RustUnitSignEnv::from_shared(Arc::clone(&task.inner), config),
        })
    }

    /// Assigned `UnitSignTask`.
    #[getter]
    fn task(&self) -> UnitSignTask {
        UnitSignTask {
            inner: Arc::new(self.inner.task().clone()),
        }
    }

    /// Hex-encoded canonical task identity.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    /// Lifecycle status (`'running'`, `'settled'`, or `'truncated'`).
    #[getter]
    fn status(&self) -> &'static str {
        format_status(self.inner.status())
    }

    /// Declared work budget.
    #[getter]
    fn budget(&self) -> WorkBudget {
        WorkBudget {
            inner: self.inner.budget(),
        }
    }

    /// Cumulative work billed so far.
    #[getter]
    fn usage(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.usage(),
        }
    }

    /// Remaining work allowance.
    #[getter]
    fn remaining(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.remaining(),
        }
    }

    /// Monotonic owner lifecycle counters.
    #[getter]
    fn counters(&self) -> OwnerCounters {
        OwnerCounters {
            inner: self.inner.counters(),
        }
    }

    /// Return the current structured observation dictionary without spending work.
    fn observation<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        observation_to_dict(py, &self.inner.observation())
    }

    /// Fork the episode at its current committed state and remaining work budget.
    fn fork(&self) -> Self {
        Self {
            inner: self.inner.fork(),
        }
    }

    /// Submit a dyadic Bernstein subdivision certificate while releasing the GIL on a 2 MiB stack.
    #[pyo3(signature = (*, scale, left_order=None, right_order=None, root, factor, leaves))]
    #[allow(clippy::too_many_arguments)]
    fn submit_subdivision<'py>(
        &mut self,
        py: Python<'py>,
        scale: &Bound<'_, PyAny>,
        left_order: Option<&Bound<'_, PyAny>>,
        right_order: Option<&Bound<'_, PyAny>>,
        root: &Bound<'_, PyAny>,
        factor: &Bound<'_, PyAny>,
        leaves: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, 0);
        let action = UnitSignAction::SubmitSubdivision {
            scale: extract_u64(scale, "scale")?,
            left_order: match left_order {
                Some(v) => extract_usize(v, "left_order")?,
                None => 0,
            },
            right_order: match right_order {
                Some(v) => extract_usize(v, "right_order")?,
                None => 0,
            },
            root: extract_bounded_i128_vec(root, "root", UNIT_SIGN_COEFFICIENTS)?,
            factor: extract_bounded_i128_vec(factor, "factor", UNIT_SIGN_COEFFICIENTS)?,
            leaves: extract_leaves(leaves, &mut decode)?,
        };
        self.run_action(py, action)
    }

    /// Submit a weighted sum-of-squares certificate while releasing the GIL on a 2 MiB stack.
    #[pyo3(signature = (*, scale, left_order=None, right_order=None, root, offset, terms))]
    #[allow(clippy::too_many_arguments)]
    fn submit_weighted<'py>(
        &mut self,
        py: Python<'py>,
        scale: &Bound<'_, PyAny>,
        left_order: Option<&Bound<'_, PyAny>>,
        right_order: Option<&Bound<'_, PyAny>>,
        root: &Bound<'_, PyAny>,
        offset: &Bound<'_, PyAny>,
        terms: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, 0);
        let action = UnitSignAction::SubmitWeighted {
            scale: extract_i128(scale, "scale")?,
            left_order: match left_order {
                Some(v) => extract_usize(v, "left_order")?,
                None => 0,
            },
            right_order: match right_order {
                Some(v) => extract_usize(v, "right_order")?,
                None => 0,
            },
            root: extract_bounded_i128_vec(root, "root", UNIT_SIGN_COEFFICIENTS)?,
            offset: extract_i128(offset, "offset")?,
            terms: extract_term_inputs(terms, &mut decode)?,
        };
        self.run_action(py, action)
    }

    /// Submit an exact rational point counterexample `numerator / denominator in [0, 1]`.
    fn submit_point_refutation<'py>(
        &mut self,
        py: Python<'py>,
        numerator: &Bound<'_, PyAny>,
        denominator: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let action = UnitSignAction::SubmitPointRefutation {
            numerator: extract_u64(numerator, "numerator")?,
            denominator: extract_u64(denominator, "denominator")?,
        };
        self.run_action(py, action)
    }

    /// Submit an algebraic divisor sign-change bracket refutation.
    #[pyo3(signature = (*, scale, divisor, cofactor, low, high))]
    fn submit_bracket_refutation<'py>(
        &mut self,
        py: Python<'py>,
        scale: &Bound<'_, PyAny>,
        divisor: &Bound<'_, PyAny>,
        cofactor: &Bound<'_, PyAny>,
        low: &Bound<'_, PyAny>,
        high: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let action = UnitSignAction::SubmitBracketRefutation {
            scale: extract_u64(scale, "scale")?,
            divisor: extract_bounded_i128_vec(divisor, "divisor", UNIT_SIGN_COEFFICIENTS)?,
            cofactor: extract_bounded_i128_vec(cofactor, "cofactor", UNIT_SIGN_COEFFICIENTS)?,
            low: extract_unit_point(low, "low")?,
            high: extract_unit_point(high, "high")?,
        };
        self.run_action(py, action)
    }

    /// Invoke the metered dyadic leaf-proposal probe on `factor`.
    #[pyo3(signature = (factor, *, max_depth=None, max_leaves=None))]
    fn probe_leaves<'py>(
        &mut self,
        py: Python<'py>,
        factor: &Bound<'_, PyAny>,
        max_depth: Option<&Bound<'_, PyAny>>,
        max_leaves: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let action = UnitSignAction::ProbeLeaves {
            factor: extract_bounded_i128_vec(factor, "factor", UNIT_SIGN_COEFFICIENTS)?,
            max_depth: match max_depth {
                Some(v) => extract_u32(v, "max_depth")?,
                None => 20,
            },
            max_leaves: match max_leaves {
                Some(v) => extract_usize(v, "max_leaves")?,
                None => 256,
            },
        };
        self.run_action(py, action)
    }

    /// Grade this episode's verified terminal outcome using `grader` (defaults to `BinaryVerdictGrader()`).
    #[pyo3(signature = (grader=None))]
    fn grade<'py>(
        &self,
        py: Python<'py>,
        grader: Option<BinaryVerdictGrader>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let grader = grader.map_or_else(RustBinaryVerdictGrader::default, |g| g.inner);
        let verdict: Verdict<(), (), (), ()> = if self.inner.settled_proof().is_some() {
            Verdict::Certified(())
        } else if self.inner.settled_refutation().is_some() {
            Verdict::Refuted(())
        } else {
            Verdict::Inconclusive(())
        };
        let out = grader.grade(&verdict, self.inner.usage(), self.inner.budget());
        let d = PyDict::new(py);
        d.set_item("reward", out.reward)?;
        d.set_item("settled", out.settled)?;
        d.set_item("work_penalty", out.work_penalty)?;
        Ok(d)
    }
}

impl UnitSignEnv {
    fn run_action<'py>(
        &mut self,
        py: Python<'py>,
        action: UnitSignAction,
    ) -> PyResult<Bound<'py, PyDict>> {
        // Steps in place, so work billed before a panic stays billed.
        let step = py
            .detach(|| run_on_worker_stack(|| self.inner.step_ref(&action)))
            .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?;
        step_outcome_to_dict(py, &step)
    }
}

/// Deterministically generate a calibrated `UnitSignTask` for `(seed, difficulty)`.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None, *, family=None))]
pub fn generate_unit_sign_task<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
    family: Option<&Bound<'_, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = extract_u64(seed, "seed")?;
    let difficulty = match difficulty {
        Some(v) => parse_difficulty_obj(v)?,
        None => Difficulty::Medium,
    };
    let generated = match family {
        Some(f) => rust_generate_unit_sign_task_in_family(
            seed,
            difficulty,
            parse_family(&extract_tag_str(f, "family")?)?,
        ),
        None => rust_generate_unit_sign_task(seed, difficulty),
    };
    let d = PyDict::new(py);
    d.set_item(
        "task",
        UnitSignTask {
            inner: Arc::new(generated.task),
        },
    )?;
    d.set_item("seed", generated.seed)?;
    d.set_item("difficulty", format_difficulty(generated.difficulty))?;
    d.set_item("expected_truth", generated.expected_truth)?;
    d.set_item("family", format_family(generated.family))?;
    Ok(d)
}

/// Reference solution of `generate_unit_sign_task(seed, difficulty)`, as the
/// action `parse_action` takes.
///
/// This is a solution, for benchmarks and tests. Never show it to a policy.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn reference_unit_sign_action<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = extract_u64(seed, "seed")?;
    let difficulty = difficulty.map_or(Ok(Difficulty::Medium), parse_difficulty_obj)?;
    let action = py
        .detach(|| run_on_worker_stack(|| rust_reference_unit_sign_action(seed, difficulty)))
        .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?
        .map_err(|e| PyRuntimeError::new_err(format!("reference leaf proposal failed: {e:?}")))?;
    let d = PyDict::new(py);
    match action {
        UnitSignAction::SubmitSubdivision {
            scale,
            left_order,
            right_order,
            root,
            factor,
            leaves,
        } => {
            let leaves: Vec<_> = leaves.iter().map(|l| (l.depth, l.index)).collect();
            d.set_item("kind", "subdivision")?;
            d.set_item("scale", scale)?;
            d.set_item("left_order", left_order)?;
            d.set_item("right_order", right_order)?;
            d.set_item("root", root)?;
            d.set_item("factor", factor)?;
            d.set_item("leaves", leaves)?;
        }
        UnitSignAction::SubmitPointRefutation {
            numerator,
            denominator,
        } => {
            d.set_item("kind", "point_refutation")?;
            d.set_item("numerator", numerator)?;
            d.set_item("denominator", denominator)?;
        }
        UnitSignAction::SubmitBracketRefutation {
            scale,
            divisor,
            cofactor,
            low,
            high,
        } => {
            d.set_item("kind", "bracket_refutation")?;
            d.set_item("scale", scale)?;
            d.set_item("divisor", divisor)?;
            d.set_item("cofactor", cofactor)?;
            d.set_item("low", (low.numerator, low.denominator))?;
            d.set_item("high", (high.numerator, high.denominator))?;
        }
        // No generated family is solved any other way.
        _ => return Err(PyRuntimeError::new_err("unexpected reference action")),
    }
    Ok(d)
}

/// Replay an algebraic divisor sign-change bracket refutation `k p = f g` directly.
#[pyfunction]
#[pyo3(signature = (claim, coeffs, *, scale, divisor, cofactor, low, high))]
#[allow(clippy::too_many_arguments)]
pub fn refute_unit_sign_bracket<'py>(
    py: Python<'py>,
    claim: &Bound<'_, PyAny>,
    coeffs: &Bound<'_, PyAny>,
    scale: &Bound<'_, PyAny>,
    divisor: &Bound<'_, PyAny>,
    cofactor: &Bound<'_, PyAny>,
    low: &Bound<'_, PyAny>,
    high: &Bound<'_, PyAny>,
) -> PyResult<Bound<'py, PyDict>> {
    let claim_str = extract_tag_str(claim, "claim")?;
    let bracket_claim = match claim_str.as_str() {
        "positive" => UnitBracketClaim::Positive,
        "first_contact" => UnitBracketClaim::FirstContact,
        _ => {
            return Err(PyValueError::new_err(
                "bracket refutation claim must be 'positive' or 'first_contact'",
            ));
        }
    };
    let coeffs = extract_bounded_i128_vec(coeffs, "coeffs", UNIT_SIGN_COEFFICIENTS)?;
    let scale = extract_u64(scale, "scale")?;
    let divisor = extract_bounded_i128_vec(divisor, "divisor", UNIT_SIGN_COEFFICIENTS)?;
    let cofactor = extract_bounded_i128_vec(cofactor, "cofactor", UNIT_SIGN_COEFFICIENTS)?;
    let low = extract_unit_point(low, "low")?;
    let high = extract_unit_point(high, "high")?;

    let result = py
        .detach(|| {
            run_on_worker_stack(move || {
                let bracket = UnitSignBracket {
                    scale,
                    divisor: &divisor,
                    cofactor: &cofactor,
                    low,
                    high,
                };
                match rust_refute_unit_sign_bracket(bracket_claim, &coeffs, &bracket) {
                    Ok(r) => Ok((r.claim(), r.low(), r.high())),
                    Err(e) => Err(e),
                }
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?;

    let d = PyDict::new(py);
    match result {
        Ok((c, lo, hi)) => {
            d.set_item("ok", true)?;
            d.set_item("claim", format_claim(c))?;
            d.set_item("low", (lo.numerator, lo.denominator))?;
            d.set_item("high", (hi.numerator, hi.denominator))?;
            d.set_item("refusal", py.None())?;
        }
        Err(refusal) => {
            d.set_item("ok", false)?;
            d.set_item("claim", format_claim(bracket_claim.claim()))?;
            d.set_item("refusal", bracket_refusal_dict(py, refusal)?)?;
        }
    }
    Ok(d)
}

/// Verify a batch of `(UnitSignTask, action_dict[, budget[, allow_leaf_probe]])`
/// tuples in parallel across up to `max_workers` 2 MiB-stack Rust threads while
/// releasing the GIL.
///
/// Unlike interactive `UnitSignEnv`, `allow_leaf_probe` defaults to `False` in
/// single-shot batch grading unless the 4th tuple element explicitly sets `True`.
/// Cumulative decoded payload size across the batch is capped at 32 MiB.
#[pyfunction]
#[pyo3(signature = (items, *, max_workers=None))]
pub fn verify_unit_sign_batch<'py>(
    py: Python<'py>,
    items: &Bound<'_, PyAny>,
    max_workers: Option<&Bound<'_, PyAny>>,
) -> PyResult<Vec<Bound<'py, PyDict>>> {
    let workers = match max_workers {
        Some(v) => {
            let n = extract_usize(v, "max_workers")?;
            if n == 0 {
                return Err(PyValueError::new_err("max_workers must be >= 1"));
            }
            n
        }
        None => std::thread::available_parallelism()
            .map(|p| p.get())
            .unwrap_or(1),
    };
    let raw_items = extract_bounded_any_vec(items, "items", MAX_BATCH_SIZE)?;
    let mut decode = DecodeBudget::new(MAX_BATCH_DECODE_BYTES, 0);
    decode.charge_bytes(
        raw_items
            .len()
            .saturating_mul(std::mem::size_of::<UnitSignBatchItem>()),
        "unit_sign batch",
    )?;
    let mut batch = Vec::with_capacity(raw_items.len());
    for (idx, item) in raw_items.iter().enumerate() {
        if !item.is_exact_instance_of::<PyTuple>() {
            return Err(PyTypeError::new_err(format!(
                "items[{idx}] must be a tuple (task, action_dict[, budget[, allow_leaf_probe]])"
            )));
        }
        let tup = item.cast::<PyTuple>()?;
        if !(2..=4).contains(&tup.len()) {
            return Err(PyValueError::new_err(format!(
                "items[{idx}] tuple length must be 2..=4"
            )));
        }
        let task_ref = tup.get_item(0)?.extract::<PyRef<'_, UnitSignTask>>()?;
        decode.charge_bytes(
            task_ref
                .inner
                .coeffs()
                .len()
                .saturating_mul(std::mem::size_of::<i128>()),
            "unit_sign batch task",
        )?;
        let action_obj = tup.get_item(1)?;
        let action_dict = action_obj
            .cast::<PyDict>()
            .map_err(|_| PyTypeError::new_err(format!("items[{idx}][1] must be an action dict")))?;
        let action = extract_unit_sign_action(action_dict, &mut decode)?;
        let budget: RustWorkBudget = if tup.len() >= 3 && !tup.get_item(2)?.is_none() {
            tup.get_item(2)?.extract::<PyRef<'_, WorkBudget>>()?.inner
        } else {
            DEFAULT_UNIT_SIGN_BUDGET
        };
        let allow_leaf_probe = if tup.len() == 4 {
            extract_bool(&tup.get_item(3)?, &format!("items[{idx}][3]"))?
        } else {
            false
        };
        batch.push(UnitSignBatchItem {
            task: (*task_ref.inner).clone(),
            action,
            budget,
            allow_leaf_probe,
        });
    }

    let results = py
        .detach(|| rust_verify_unit_sign_batch(&batch, workers))
        .map_err(|e| PyRuntimeError::new_err(format!("batch worker spawn failed: {e}")))?;

    let mut out = Vec::with_capacity(results.len());
    for step in &results {
        out.push(step_outcome_to_dict(py, step)?);
    }
    Ok(out)
}

pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<UnitSignTask>()?;
    module.add_class::<UnitSignEnv>()?;
    module.add_function(wrap_pyfunction!(generate_unit_sign_task, module)?)?;
    module.add_function(wrap_pyfunction!(reference_unit_sign_action, module)?)?;
    module.add_function(wrap_pyfunction!(refute_unit_sign_bracket, module)?)?;
    module.add_function(wrap_pyfunction!(verify_unit_sign_batch, module)?)?;
    Ok(())
}
