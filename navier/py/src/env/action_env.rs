//! CPython bindings for `navier_env::action` (`ActionTask`, `ActionEnv`,
//! untrusted dual/primal verification, procedural generator, and batch runner).

use std::sync::Arc;

use navier_action::poly::{PolyPair, RatPoly};
use navier_action::{
    CertifiedBracket, DualArcCertificate, DualArcPiece, DualArcRefusal, Point2, PrimalPathWitness,
    PrimalPiece, PrimalRefusal, RatTerm, SignEvidence, SlabModel,
    verify_dual_arc as rust_verify_dual_arc, verify_primal_path as rust_verify_primal_path,
};
use navier_arith::unit_sign::{
    DyadicLeaf as RustDyadicLeaf, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_LEAVES,
    UNIT_SIGN_MAX_TERMS, UnitMultiplier, UnitSquareTerm as RustUnitSquareTerm,
};
use navier_core::{
    CanonicalId, OwnerCounters as RustOwnerCounters, Verdict, WorkBudget as RustWorkBudget,
    WorkUsage as RustWorkUsage,
};
use navier_env::{
    ActionBenchmarkKind, ActionEnv as RustActionEnv, ActionGapGrader as RustActionGapGrader,
    ActionGradedOutcome, ActionObservation, ActionStep, ActionStepCertified, ActionStepRefusal,
    ActionTask as RustActionTask, ActionVerdict, DEFAULT_ACTION_BUDGET, Difficulty, Environment,
    EpisodeStatus, eval_batch_parallel, generate_action_task as rust_generate_action_task,
    reference_action_certificates, run_on_worker_stack,
};
use num_rational::BigRational;
use pyo3::{
    exceptions::{PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyTuple},
};

use crate::convert::{
    RawRational, big_rational_to_fraction, extract_bounded_any_vec, extract_bounded_i128_vec,
    extract_i128, extract_raw_rational, extract_tag_str, extract_u32, extract_u64, extract_usize,
};
use crate::env::{
    ActionGapGrader, DecodeBudget, MAX_BATCH_DECODE_BYTES, MAX_BATCH_SIZE, MAX_PY_RATIONAL_BITS,
    MAX_SINGLE_DECODE_BYTES, OwnerCounters, WorkBudget, WorkUsage, budget_exceeded_dict,
    format_difficulty, format_status, hex_encode, parse_difficulty_obj,
};
use crate::unit_sign::{DyadicLeaf, UnitSquareTerm};

const MAX_MODEL_TERMS: usize = 64;
const MAX_MODEL_VERTICES: usize = 128;
const MAX_CERT_PIECES: usize = 128;
const MAX_SIGN_EVIDENCE_LIST: usize = 256;
const MAX_BATCH_STEPS_PER_ITEM: usize = 256;
const MAX_BATCH_STEPS_TOTAL: usize = 2048;
/// Maximum cumulative off-GIL rational GCD work permitted during FFI decode.
const MAX_FFI_GCD_WORK: u64 = 4_000_000;

fn parse_benchmark_kind(name: &str) -> PyResult<ActionBenchmarkKind> {
    match name {
        "forced_jump" => Ok(ActionBenchmarkKind::ForcedJump),
        "anisotropic_corner" => Ok(ActionBenchmarkKind::AnisotropicCorner),
        "two_cell_stopping" => Ok(ActionBenchmarkKind::TwoCellStopping),
        "one_cell_radial" => Ok(ActionBenchmarkKind::OneCellRadial),
        _ => Err(PyValueError::new_err(
            "unknown benchmark: expected 'forced_jump', 'anisotropic_corner', 'two_cell_stopping', or 'one_cell_radial'",
        )),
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

/// Raw unnormalized polynomial extracted under the GIL without GCD reduction.
type RawPoly = Vec<RawRational>;
type RawPolyPair = [RawPoly; 2];

struct RawPoint2 {
    x: RawRational,
    y: RawRational,
}

impl RawPoint2 {
    fn into_canonical(self) -> Point2 {
        Point2::new(self.x.into_canonical(), self.y.into_canonical())
    }
}

struct RawTerm {
    s11: RawRational,
    s12: RawRational,
    s22: RawRational,
    base: RawRational,
    slope: RawPoint2,
}

impl RawTerm {
    fn into_canonical(self) -> RatTerm {
        RatTerm {
            s11: self.s11.into_canonical(),
            s12: self.s12.into_canonical(),
            s22: self.s22.into_canonical(),
            base: self.base.into_canonical(),
            slope: self.slope.into_canonical(),
        }
    }
}

struct RawSlabModel {
    terms: Vec<RawTerm>,
    start: RawPoint2,
    finish: RawPoint2,
    contact: RawRational,
    horizon: RawRational,
    first: Vec<RawPoint2>,
    second: Vec<RawPoint2>,
    touch: Vec<RawPoint2>,
}

impl RawSlabModel {
    fn into_canonical(self) -> SlabModel {
        SlabModel {
            terms: self
                .terms
                .into_iter()
                .map(RawTerm::into_canonical)
                .collect(),
            start: self.start.into_canonical(),
            finish: self.finish.into_canonical(),
            contact: self.contact.into_canonical(),
            horizon: self.horizon.into_canonical(),
            first: self
                .first
                .into_iter()
                .map(RawPoint2::into_canonical)
                .collect(),
            second: self
                .second
                .into_iter()
                .map(RawPoint2::into_canonical)
                .collect(),
            touch: self
                .touch
                .into_iter()
                .map(RawPoint2::into_canonical)
                .collect(),
        }
    }
}

fn raw_poly_into_canonical(poly: RawPoly) -> RatPoly {
    RatPoly::from_coeffs(poly.into_iter().map(RawRational::into_canonical).collect())
}

fn raw_pair_into_canonical(pair: RawPolyPair) -> PolyPair {
    let [p0, p1] = pair;
    [raw_poly_into_canonical(p0), raw_poly_into_canonical(p1)]
}

struct RawDualPiece {
    stop: RawRational,
    costate: RawPolyPair,
    tests: Vec<RawPolyPair>,
    envelope: RawPoly,
    rate_evidence: [SignEvidence; 2],
    vertex_evidence: Vec<SignEvidence>,
}

struct RawDualCertificate {
    cut: usize,
    pieces: Vec<RawDualPiece>,
}

impl RawDualCertificate {
    fn into_canonical(self) -> DualArcCertificate {
        DualArcCertificate {
            cut: self.cut,
            pieces: self
                .pieces
                .into_iter()
                .map(|p| DualArcPiece {
                    stop: p.stop.into_canonical(),
                    costate: raw_pair_into_canonical(p.costate),
                    tests: p.tests.into_iter().map(raw_pair_into_canonical).collect(),
                    envelope: raw_poly_into_canonical(p.envelope),
                    rate_evidence: p.rate_evidence,
                    vertex_evidence: p.vertex_evidence,
                })
                .collect(),
        }
    }
}

struct RawPrimalPiece {
    stop: RawRational,
    path: RawPolyPair,
    term_upper: Vec<RawPoly>,
    rate_evidence: [SignEvidence; 2],
    hull_evidence: Vec<SignEvidence>,
    mass_pos_evidence: Vec<SignEvidence>,
    upper_evidence: Vec<SignEvidence>,
}

struct RawPrimalWitness {
    cut: usize,
    pieces: Vec<RawPrimalPiece>,
}

impl RawPrimalWitness {
    fn into_canonical(self) -> PrimalPathWitness {
        PrimalPathWitness {
            cut: self.cut,
            pieces: self
                .pieces
                .into_iter()
                .map(|p| PrimalPiece {
                    stop: p.stop.into_canonical(),
                    path: raw_pair_into_canonical(p.path),
                    term_upper: p
                        .term_upper
                        .into_iter()
                        .map(raw_poly_into_canonical)
                        .collect(),
                    rate_evidence: p.rate_evidence,
                    hull_evidence: p.hull_evidence,
                    mass_pos_evidence: p.mass_pos_evidence,
                    upper_evidence: p.upper_evidence,
                })
                .collect(),
        }
    }
}

enum RawActionStep {
    SubmitDual(RawDualCertificate),
    SubmitPrimal(RawPrimalWitness),
    Finish,
}

impl RawActionStep {
    fn into_canonical(self) -> ActionStep {
        match self {
            Self::SubmitDual(c) => ActionStep::SubmitDual(c.into_canonical()),
            Self::SubmitPrimal(w) => ActionStep::SubmitPrimal(w.into_canonical()),
            Self::Finish => ActionStep::Finish,
        }
    }
}

fn extract_metered_rational(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<RawRational> {
    let raw = extract_raw_rational(obj, name, MAX_PY_RATIONAL_BITS)?;
    let byte_cost = 64usize.saturating_add((raw.words() as usize).saturating_mul(8));
    decode.charge_bytes(byte_cost, name)?;
    decode.charge_gcd_work(raw.gcd_work(), name)?;
    Ok(raw)
}

fn extract_raw_point2(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<RawPoint2> {
    let items = extract_bounded_any_vec(obj, name, 2)?;
    if items.len() != 2 {
        return Err(PyValueError::new_err(format!(
            "{name} must contain exactly 2 coordinates (x, y)"
        )));
    }
    Ok(RawPoint2 {
        x: extract_metered_rational(&items[0], &format!("{name}[0]"), decode)?,
        y: extract_metered_rational(&items[1], &format!("{name}[1]"), decode)?,
    })
}

fn extract_raw_point_list(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<Vec<RawPoint2>> {
    let items = extract_bounded_any_vec(obj, name, MAX_MODEL_VERTICES)?;
    decode.charge_bytes(
        items.len().saturating_mul(std::mem::size_of::<RawPoint2>()),
        name,
    )?;
    let mut out = Vec::with_capacity(items.len());
    for (i, it) in items.iter().enumerate() {
        out.push(extract_raw_point2(it, &format!("{name}[{i}]"), decode)?);
    }
    Ok(out)
}

fn extract_raw_poly(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<RawPoly> {
    let items = extract_bounded_any_vec(obj, name, UNIT_SIGN_COEFFICIENTS)?;
    decode.charge_bytes(
        items
            .len()
            .saturating_mul(std::mem::size_of::<RawRational>()),
        name,
    )?;
    let mut coeffs = Vec::with_capacity(items.len());
    for (i, item) in items.iter().enumerate() {
        coeffs.push(extract_metered_rational(
            item,
            &format!("{name}[{i}]"),
            decode,
        )?);
    }
    Ok(coeffs)
}

fn extract_raw_poly_pair(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<RawPolyPair> {
    let items = extract_bounded_any_vec(obj, name, 2)?;
    if items.len() != 2 {
        return Err(PyValueError::new_err(format!(
            "{name} must contain exactly 2 polynomials"
        )));
    }
    Ok([
        extract_raw_poly(&items[0], &format!("{name}[0]"), decode)?,
        extract_raw_poly(&items[1], &format!("{name}[1]"), decode)?,
    ])
}

fn extract_sign_evidence(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<SignEvidence> {
    let dict = obj
        .cast::<PyDict>()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be a dict")))?;
    let kind_obj = dict
        .get_item("kind")?
        .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'kind'")))?;
    let kind = extract_tag_str(&kind_obj, &format!("{name}.kind"))?;
    match kind.as_str() {
        "subdivision" => {
            let scale = extract_u64(
                &dict
                    .get_item("scale")?
                    .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'scale'")))?,
                &format!("{name}.scale"),
            )?;
            let left_order = match dict.get_item("left_order")? {
                Some(v) => extract_usize(&v, &format!("{name}.left_order"))?,
                None => 0,
            };
            let right_order = match dict.get_item("right_order")? {
                Some(v) => extract_usize(&v, &format!("{name}.right_order"))?,
                None => 0,
            };
            let root = extract_bounded_i128_vec(
                &dict
                    .get_item("root")?
                    .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'root'")))?,
                &format!("{name}.root"),
                UNIT_SIGN_COEFFICIENTS,
            )?;
            let factor = extract_bounded_i128_vec(
                &dict
                    .get_item("factor")?
                    .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'factor'")))?,
                &format!("{name}.factor"),
                UNIT_SIGN_COEFFICIENTS,
            )?;
            decode.charge_bytes(
                96 + (root.len() + factor.len()) * std::mem::size_of::<i128>(),
                name,
            )?;
            let leaves_obj = dict
                .get_item("leaves")?
                .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'leaves'")))?;
            let raw_leaves = extract_bounded_any_vec(
                &leaves_obj,
                &format!("{name}.leaves"),
                UNIT_SIGN_MAX_LEAVES,
            )?;
            decode.charge_bytes(
                raw_leaves.len() * std::mem::size_of::<RustDyadicLeaf>(),
                name,
            )?;
            let mut leaves = Vec::with_capacity(raw_leaves.len());
            for (i, item) in raw_leaves.iter().enumerate() {
                if let Ok(leaf_ref) = item.extract::<PyRef<'_, DyadicLeaf>>() {
                    leaves.push(leaf_ref.inner);
                } else if item.is_exact_instance_of::<PyTuple>() {
                    let tup = item.cast::<PyTuple>()?;
                    if tup.len() != 2 {
                        return Err(PyValueError::new_err(format!(
                            "{name}.leaves[{i}] tuple must have length 2"
                        )));
                    }
                    leaves.push(RustDyadicLeaf {
                        depth: extract_u32(&tup.get_item(0)?, "depth")?,
                        index: extract_u64(&tup.get_item(1)?, "index")?,
                    });
                } else {
                    return Err(PyTypeError::new_err(format!(
                        "{name}.leaves[{i}] must be a DyadicLeaf or (depth, index) tuple"
                    )));
                }
            }
            Ok(SignEvidence::Subdivision {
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
                    .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'scale'")))?,
                &format!("{name}.scale"),
            )?;
            let left_order = match dict.get_item("left_order")? {
                Some(v) => extract_usize(&v, &format!("{name}.left_order"))?,
                None => 0,
            };
            let right_order = match dict.get_item("right_order")? {
                Some(v) => extract_usize(&v, &format!("{name}.right_order"))?,
                None => 0,
            };
            let root = extract_bounded_i128_vec(
                &dict
                    .get_item("root")?
                    .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'root'")))?,
                &format!("{name}.root"),
                UNIT_SIGN_COEFFICIENTS,
            )?;
            let offset = extract_i128(
                &dict
                    .get_item("offset")?
                    .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'offset'")))?,
                &format!("{name}.offset"),
            )?;
            let terms_obj = dict
                .get_item("terms")?
                .ok_or_else(|| PyValueError::new_err(format!("{name} missing 'terms'")))?;
            let raw_terms =
                extract_bounded_any_vec(&terms_obj, &format!("{name}.terms"), UNIT_SIGN_MAX_TERMS)?;
            // Charge full packed `UnitSquareTerm` allocation size BEFORE copying.
            decode.charge_bytes(
                96 + root.len() * std::mem::size_of::<i128>()
                    + raw_terms.len() * std::mem::size_of::<RustUnitSquareTerm>(),
                name,
            )?;
            let mut terms = Vec::with_capacity(raw_terms.len());
            for (i, item) in raw_terms.iter().enumerate() {
                if let Ok(term_ref) = item.extract::<PyRef<'_, UnitSquareTerm>>() {
                    terms.push(term_ref.inner);
                } else if let Ok(td) = item.cast::<PyDict>() {
                    let mult_obj = td.get_item("multiplier")?.ok_or_else(|| {
                        PyValueError::new_err(format!("{name}.terms[{i}] missing 'multiplier'"))
                    })?;
                    let mult_str =
                        extract_tag_str(&mult_obj, &format!("{name}.terms[{i}].multiplier"))?;
                    let weight = extract_i128(
                        &td.get_item("weight")?.ok_or_else(|| {
                            PyValueError::new_err(format!("{name}.terms[{i}] missing 'weight'"))
                        })?,
                        &format!("{name}.terms[{i}].weight"),
                    )?;
                    let square = extract_bounded_i128_vec(
                        &td.get_item("square")?.ok_or_else(|| {
                            PyValueError::new_err(format!("{name}.terms[{i}] missing 'square'"))
                        })?,
                        &format!("{name}.terms[{i}].square"),
                        UNIT_SIGN_COEFFICIENTS,
                    )?;
                    let packed =
                        RustUnitSquareTerm::new(parse_multiplier(&mult_str)?, weight, &square)
                            .ok_or_else(|| {
                                PyValueError::new_err(format!(
                                    "{name}.terms[{i}].square exceeds UNIT_SIGN_COEFFICIENTS"
                                ))
                            })?;
                    terms.push(packed);
                } else {
                    return Err(PyTypeError::new_err(format!(
                        "{name}.terms[{i}] must be a UnitSquareTerm or dict"
                    )));
                }
            }
            Ok(SignEvidence::Weighted {
                scale,
                left_order,
                right_order,
                root,
                offset,
                terms,
            })
        }
        _ => Err(PyValueError::new_err(format!(
            "{name}.kind must be 'subdivision' or 'weighted'"
        ))),
    }
}

fn extract_sign_evidence_list(
    obj: &Bound<'_, PyAny>,
    name: &str,
    max_len: usize,
    decode: &mut DecodeBudget,
) -> PyResult<Vec<SignEvidence>> {
    let items = extract_bounded_any_vec(obj, name, max_len)?;
    decode.charge_bytes(
        items
            .len()
            .saturating_mul(std::mem::size_of::<SignEvidence>()),
        name,
    )?;
    let mut out = Vec::with_capacity(items.len());
    for (i, it) in items.iter().enumerate() {
        out.push(extract_sign_evidence(it, &format!("{name}[{i}]"), decode)?);
    }
    Ok(out)
}

fn extract_raw_slab_model(
    dict: &Bound<'_, PyDict>,
    decode: &mut DecodeBudget,
) -> PyResult<RawSlabModel> {
    let terms_obj = dict
        .get_item("terms")?
        .ok_or_else(|| PyValueError::new_err("model dict missing 'terms'"))?;
    let raw_terms = extract_bounded_any_vec(&terms_obj, "terms", MAX_MODEL_TERMS)?;
    decode.charge_bytes(
        std::mem::size_of::<RawSlabModel>().saturating_add(
            raw_terms
                .len()
                .saturating_mul(std::mem::size_of::<RawTerm>()),
        ),
        "slab model",
    )?;
    let mut terms = Vec::with_capacity(raw_terms.len());
    for (i, item) in raw_terms.iter().enumerate() {
        let td = item
            .cast::<PyDict>()
            .map_err(|_| PyTypeError::new_err(format!("terms[{i}] must be a dict")))?;
        let mut get_r = |k: &str| -> PyResult<RawRational> {
            let v = td
                .get_item(k)?
                .ok_or_else(|| PyValueError::new_err(format!("terms[{i}] missing '{k}'")))?;
            extract_metered_rational(&v, &format!("terms[{i}].{k}"), decode)
        };
        let s11 = get_r("s11")?;
        let s12 = get_r("s12")?;
        let s22 = get_r("s22")?;
        let base = get_r("base")?;
        let slope_obj = td
            .get_item("slope")?
            .ok_or_else(|| PyValueError::new_err(format!("terms[{i}] missing 'slope'")))?;
        let slope = extract_raw_point2(&slope_obj, &format!("terms[{i}].slope"), decode)?;
        terms.push(RawTerm {
            s11,
            s12,
            s22,
            base,
            slope,
        });
    }
    let start = extract_raw_point2(
        &dict
            .get_item("start")?
            .ok_or_else(|| PyValueError::new_err("model dict missing 'start'"))?,
        "start",
        decode,
    )?;
    let finish = extract_raw_point2(
        &dict
            .get_item("finish")?
            .ok_or_else(|| PyValueError::new_err("model dict missing 'finish'"))?,
        "finish",
        decode,
    )?;
    let contact = extract_metered_rational(
        &dict
            .get_item("contact")?
            .ok_or_else(|| PyValueError::new_err("model dict missing 'contact'"))?,
        "contact",
        decode,
    )?;
    let horizon = extract_metered_rational(
        &dict
            .get_item("horizon")?
            .ok_or_else(|| PyValueError::new_err("model dict missing 'horizon'"))?,
        "horizon",
        decode,
    )?;
    let first = extract_raw_point_list(
        &dict
            .get_item("first")?
            .ok_or_else(|| PyValueError::new_err("model dict missing 'first'"))?,
        "first",
        decode,
    )?;
    let second = extract_raw_point_list(
        &dict
            .get_item("second")?
            .ok_or_else(|| PyValueError::new_err("model dict missing 'second'"))?,
        "second",
        decode,
    )?;
    let touch = extract_raw_point_list(
        &dict
            .get_item("touch")?
            .ok_or_else(|| PyValueError::new_err("model dict missing 'touch'"))?,
        "touch",
        decode,
    )?;
    Ok(RawSlabModel {
        terms,
        start,
        finish,
        contact,
        horizon,
        first,
        second,
        touch,
    })
}

fn extract_raw_dual_certificate(
    dict: &Bound<'_, PyDict>,
    decode: &mut DecodeBudget,
) -> PyResult<RawDualCertificate> {
    let cut = extract_usize(
        &dict
            .get_item("cut")?
            .ok_or_else(|| PyValueError::new_err("dual certificate missing 'cut'"))?,
        "cut",
    )?;
    let pieces_obj = dict
        .get_item("pieces")?
        .ok_or_else(|| PyValueError::new_err("dual certificate missing 'pieces'"))?;
    let raw_pieces = extract_bounded_any_vec(&pieces_obj, "pieces", MAX_CERT_PIECES)?;
    decode.charge_bytes(
        std::mem::size_of::<RawDualCertificate>().saturating_add(
            raw_pieces
                .len()
                .saturating_mul(std::mem::size_of::<RawDualPiece>()),
        ),
        "dual certificate",
    )?;
    let mut pieces = Vec::with_capacity(raw_pieces.len());
    for (i, item) in raw_pieces.iter().enumerate() {
        let pd = item
            .cast::<PyDict>()
            .map_err(|_| PyTypeError::new_err(format!("pieces[{i}] must be a dict")))?;
        let stop = extract_metered_rational(
            &pd.get_item("stop")?
                .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'stop'")))?,
            &format!("pieces[{i}].stop"),
            decode,
        )?;
        let costate = extract_raw_poly_pair(
            &pd.get_item("costate")?
                .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'costate'")))?,
            &format!("pieces[{i}].costate"),
            decode,
        )?;
        let tests_obj = pd
            .get_item("tests")?
            .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'tests'")))?;
        let raw_tests =
            extract_bounded_any_vec(&tests_obj, &format!("pieces[{i}].tests"), MAX_MODEL_TERMS)?;
        decode.charge_bytes(
            raw_tests
                .len()
                .saturating_mul(std::mem::size_of::<RawPolyPair>()),
            &format!("pieces[{i}].tests"),
        )?;
        let mut tests = Vec::with_capacity(raw_tests.len());
        for (j, t) in raw_tests.iter().enumerate() {
            tests.push(extract_raw_poly_pair(
                t,
                &format!("pieces[{i}].tests[{j}]"),
                decode,
            )?);
        }
        let envelope = extract_raw_poly(
            &pd.get_item("envelope")?
                .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'envelope'")))?,
            &format!("pieces[{i}].envelope"),
            decode,
        )?;
        let rate_obj = pd
            .get_item("rate_evidence")?
            .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'rate_evidence'")))?;
        let rate_vec = extract_sign_evidence_list(
            &rate_obj,
            &format!("pieces[{i}].rate_evidence"),
            2,
            decode,
        )?;
        if rate_vec.len() != 2 {
            return Err(PyValueError::new_err(format!(
                "pieces[{i}].rate_evidence must have length 2"
            )));
        }
        let mut rate_iter = rate_vec.into_iter();
        let rate_evidence = [rate_iter.next().unwrap(), rate_iter.next().unwrap()];
        let vertex_evidence = extract_sign_evidence_list(
            &pd.get_item("vertex_evidence")?.ok_or_else(|| {
                PyValueError::new_err(format!("pieces[{i}] missing 'vertex_evidence'"))
            })?,
            &format!("pieces[{i}].vertex_evidence"),
            MAX_SIGN_EVIDENCE_LIST,
            decode,
        )?;
        pieces.push(RawDualPiece {
            stop,
            costate,
            tests,
            envelope,
            rate_evidence,
            vertex_evidence,
        });
    }
    Ok(RawDualCertificate { cut, pieces })
}

fn extract_raw_primal_witness(
    dict: &Bound<'_, PyDict>,
    decode: &mut DecodeBudget,
) -> PyResult<RawPrimalWitness> {
    let cut = extract_usize(
        &dict
            .get_item("cut")?
            .ok_or_else(|| PyValueError::new_err("primal witness missing 'cut'"))?,
        "cut",
    )?;
    let pieces_obj = dict
        .get_item("pieces")?
        .ok_or_else(|| PyValueError::new_err("primal witness missing 'pieces'"))?;
    let raw_pieces = extract_bounded_any_vec(&pieces_obj, "pieces", MAX_CERT_PIECES)?;
    decode.charge_bytes(
        std::mem::size_of::<RawPrimalWitness>().saturating_add(
            raw_pieces
                .len()
                .saturating_mul(std::mem::size_of::<RawPrimalPiece>()),
        ),
        "primal witness",
    )?;
    let mut pieces = Vec::with_capacity(raw_pieces.len());
    for (i, item) in raw_pieces.iter().enumerate() {
        let pd = item
            .cast::<PyDict>()
            .map_err(|_| PyTypeError::new_err(format!("pieces[{i}] must be a dict")))?;
        let stop = extract_metered_rational(
            &pd.get_item("stop")?
                .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'stop'")))?,
            &format!("pieces[{i}].stop"),
            decode,
        )?;
        let path = extract_raw_poly_pair(
            &pd.get_item("path")?
                .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'path'")))?,
            &format!("pieces[{i}].path"),
            decode,
        )?;
        let upper_obj = pd
            .get_item("term_upper")?
            .ok_or_else(|| PyValueError::new_err(format!("pieces[{i}] missing 'term_upper'")))?;
        let raw_upper = extract_bounded_any_vec(
            &upper_obj,
            &format!("pieces[{i}].term_upper"),
            MAX_MODEL_TERMS,
        )?;
        decode.charge_bytes(
            raw_upper
                .len()
                .saturating_mul(std::mem::size_of::<RawPoly>()),
            &format!("pieces[{i}].term_upper"),
        )?;
        let mut term_upper = Vec::with_capacity(raw_upper.len());
        for (j, u) in raw_upper.iter().enumerate() {
            term_upper.push(extract_raw_poly(
                u,
                &format!("pieces[{i}].term_upper[{j}]"),
                decode,
            )?);
        }
        let rate_vec = extract_sign_evidence_list(
            &pd.get_item("rate_evidence")?.ok_or_else(|| {
                PyValueError::new_err(format!("pieces[{i}] missing 'rate_evidence'"))
            })?,
            &format!("pieces[{i}].rate_evidence"),
            2,
            decode,
        )?;
        if rate_vec.len() != 2 {
            return Err(PyValueError::new_err(format!(
                "pieces[{i}].rate_evidence must have length 2"
            )));
        }
        let mut rate_iter = rate_vec.into_iter();
        let rate_evidence = [rate_iter.next().unwrap(), rate_iter.next().unwrap()];
        let hull_evidence = extract_sign_evidence_list(
            &pd.get_item("hull_evidence")?.ok_or_else(|| {
                PyValueError::new_err(format!("pieces[{i}] missing 'hull_evidence'"))
            })?,
            &format!("pieces[{i}].hull_evidence"),
            MAX_SIGN_EVIDENCE_LIST,
            decode,
        )?;
        let mass_pos_evidence = extract_sign_evidence_list(
            &pd.get_item("mass_pos_evidence")?.ok_or_else(|| {
                PyValueError::new_err(format!("pieces[{i}] missing 'mass_pos_evidence'"))
            })?,
            &format!("pieces[{i}].mass_pos_evidence"),
            MAX_MODEL_TERMS,
            decode,
        )?;
        let upper_evidence = extract_sign_evidence_list(
            &pd.get_item("upper_evidence")?.ok_or_else(|| {
                PyValueError::new_err(format!("pieces[{i}] missing 'upper_evidence'"))
            })?,
            &format!("pieces[{i}].upper_evidence"),
            MAX_MODEL_TERMS,
            decode,
        )?;
        pieces.push(RawPrimalPiece {
            stop,
            path,
            term_upper,
            rate_evidence,
            hull_evidence,
            mass_pos_evidence,
            upper_evidence,
        });
    }
    Ok(RawPrimalWitness { cut, pieces })
}

fn point2_to_py(py: Python<'_>, p: &Point2) -> PyResult<Py<PyAny>> {
    let x = big_rational_to_fraction(py, &p.x)?;
    let y = big_rational_to_fraction(py, &p.y)?;
    Ok(PyTuple::new(py, [x, y])?.into_any().unbind())
}

fn poly_to_py(py: Python<'_>, poly: &RatPoly) -> PyResult<Vec<Py<PyAny>>> {
    let coeffs = poly.coeffs().iter();
    coeffs.map(|c| big_rational_to_fraction(py, c)).collect()
}

fn polys_to_py<'a>(
    py: Python<'_>,
    polys: impl IntoIterator<Item = &'a RatPoly>,
) -> PyResult<Vec<Vec<Py<PyAny>>>> {
    polys.into_iter().map(|p| poly_to_py(py, p)).collect()
}

fn sign_evidence_to_py<'py>(
    py: Python<'py>,
    evidence: &[SignEvidence],
) -> PyResult<Vec<Bound<'py, PyDict>>> {
    let to_dict = |evidence: &SignEvidence| {
        let SignEvidence::Subdivision {
            scale,
            left_order,
            right_order,
            root,
            factor,
            leaves,
        } = evidence
        else {
            // The producer behind the references only subdivides.
            return Err(PyRuntimeError::new_err("reference has weighted evidence"));
        };
        let leaves: Vec<_> = leaves.iter().map(|l| (l.depth, l.index)).collect();
        let d = PyDict::new(py);
        d.set_item("kind", "subdivision")?;
        d.set_item("scale", scale)?;
        d.set_item("left_order", left_order)?;
        d.set_item("right_order", right_order)?;
        d.set_item("root", root)?;
        d.set_item("factor", factor)?;
        d.set_item("leaves", leaves)?;
        Ok(d)
    };
    evidence.iter().map(to_dict).collect()
}

fn dual_certificate_to_py<'py>(
    py: Python<'py>,
    cert: &DualArcCertificate,
) -> PyResult<Bound<'py, PyDict>> {
    let mut pieces = Vec::with_capacity(cert.pieces.len());
    for p in &cert.pieces {
        let d = PyDict::new(py);
        d.set_item("stop", big_rational_to_fraction(py, &p.stop)?)?;
        d.set_item("costate", polys_to_py(py, &p.costate)?)?;
        let tests = p.tests.iter().map(|z| polys_to_py(py, z));
        d.set_item("tests", tests.collect::<PyResult<Vec<_>>>()?)?;
        d.set_item("envelope", poly_to_py(py, &p.envelope)?)?;
        d.set_item("rate_evidence", sign_evidence_to_py(py, &p.rate_evidence)?)?;
        d.set_item(
            "vertex_evidence",
            sign_evidence_to_py(py, &p.vertex_evidence)?,
        )?;
        pieces.push(d);
    }
    let out = PyDict::new(py);
    out.set_item("cut", cert.cut)?;
    out.set_item("pieces", pieces)?;
    Ok(out)
}

fn primal_witness_to_py<'py>(
    py: Python<'py>,
    witness: &PrimalPathWitness,
) -> PyResult<Bound<'py, PyDict>> {
    let mut pieces = Vec::with_capacity(witness.pieces.len());
    for p in &witness.pieces {
        let d = PyDict::new(py);
        d.set_item("stop", big_rational_to_fraction(py, &p.stop)?)?;
        d.set_item("path", polys_to_py(py, &p.path)?)?;
        d.set_item("term_upper", polys_to_py(py, &p.term_upper)?)?;
        for (key, evidence) in [
            ("rate_evidence", p.rate_evidence.as_slice()),
            ("hull_evidence", &p.hull_evidence),
            ("mass_pos_evidence", &p.mass_pos_evidence),
            ("upper_evidence", &p.upper_evidence),
        ] {
            d.set_item(key, sign_evidence_to_py(py, evidence)?)?;
        }
        pieces.push(d);
    }
    let out = PyDict::new(py);
    out.set_item("cut", witness.cut)?;
    out.set_item("pieces", pieces)?;
    Ok(out)
}

fn opt_rat_to_py(py: Python<'_>, r: Option<&BigRational>) -> PyResult<Py<PyAny>> {
    match r {
        Some(v) => big_rational_to_fraction(py, v),
        None => Ok(py.None()),
    }
}

fn dual_refusal_dict<'py>(py: Python<'py>, r: &DualArcRefusal) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match r {
        DualArcRefusal::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("budget", budget_exceeded_dict(py, *b)?)?;
        }
        other => {
            d.set_item("kind", "dual")?;
            d.set_item("message", other.to_string())?;
        }
    }
    Ok(d)
}

fn primal_refusal_dict<'py>(py: Python<'py>, r: &PrimalRefusal) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match r {
        PrimalRefusal::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("budget", budget_exceeded_dict(py, *b)?)?;
        }
        other => {
            d.set_item("kind", "primal")?;
            d.set_item("message", other.to_string())?;
        }
    }
    Ok(d)
}

fn refusal_to_dict<'py>(
    py: Python<'py>,
    reason: &ActionStepRefusal,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match reason {
        ActionStepRefusal::EpisodeClosed => d.set_item("kind", "episode_closed")?,
        ActionStepRefusal::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("budget", budget_exceeded_dict(py, *b)?)?;
        }
        ActionStepRefusal::Dual(r) => return dual_refusal_dict(py, r),
        ActionStepRefusal::Primal(r) => return primal_refusal_dict(py, r),
        ActionStepRefusal::Bracket(e) => {
            d.set_item("kind", "bracket")?;
            d.set_item("message", e.to_string())?;
        }
        ActionStepRefusal::IncompleteBracket => d.set_item("kind", "incomplete_bracket")?,
    }
    Ok(d)
}

fn observation_to_dict<'py>(
    py: Python<'py>,
    obs: &ActionObservation,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("task_id_hex", hex_encode(&obs.task_id))?;
    d.set_item("model_id_hex", hex_encode(&obs.model_id))?;
    d.set_item("status", format_status(obs.status))?;
    d.set_item("best_lower", opt_rat_to_py(py, obs.best_lower.as_ref())?)?;
    d.set_item("best_upper", opt_rat_to_py(py, obs.best_upper.as_ref())?)?;
    d.set_item(
        "absolute_gap",
        opt_rat_to_py(py, obs.absolute_gap.as_ref())?,
    )?;
    d.set_item("target_gap", opt_rat_to_py(py, obs.target_gap.as_ref())?)?;
    match &obs.last_refusal {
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
    step: &navier_env::StepOutcome<ActionObservation, ActionVerdict>,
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
        Verdict::Certified(cert) => {
            d.set_item("outcome", "certified")?;
            d.set_item("refusal", py.None())?;
            match cert {
                ActionStepCertified::Dual {
                    bound,
                    improved,
                    bracket,
                } => {
                    d.set_item("kind", "dual")?;
                    d.set_item("price", big_rational_to_fraction(py, bound.price())?)?;
                    d.set_item("sign_checks", bound.sign_checks())?;
                    d.set_item("improved", *improved)?;
                    d.set_item("has_bracket", bracket.is_some())?;
                }
                ActionStepCertified::Primal {
                    bound,
                    improved,
                    bracket,
                } => {
                    d.set_item("kind", "primal")?;
                    d.set_item("action", big_rational_to_fraction(py, bound.action())?)?;
                    d.set_item("contact_point", point2_to_py(py, bound.contact_point())?)?;
                    d.set_item("sign_checks", bound.sign_checks())?;
                    d.set_item("improved", *improved)?;
                    d.set_item("has_bracket", bracket.is_some())?;
                }
                ActionStepCertified::Finished { bracket } => {
                    d.set_item("kind", "finished")?;
                    d.set_item(
                        "lower",
                        big_rational_to_fraction(py, bracket.lower().price())?,
                    )?;
                    d.set_item(
                        "upper",
                        big_rational_to_fraction(py, bracket.upper().action())?,
                    )?;
                    d.set_item("has_bracket", true)?;
                }
            }
        }
        Verdict::Refused(reason) => {
            d.set_item("outcome", "refused")?;
            d.set_item("refusal", refusal_to_dict(py, reason)?)?;
        }
        Verdict::Refuted(never) => match *never {},
        Verdict::Inconclusive(()) => {
            d.set_item("outcome", "inconclusive")?;
            d.set_item("refusal", py.None())?;
        }
    }
    Ok(d)
}

/// Validated, canonically identified `navier-action` optimal-control RLVR task.
#[pyclass(frozen, module = "navier")]
#[derive(Clone)]
pub struct ActionTask {
    pub(crate) inner: Arc<RustActionTask>,
}

#[pymethods]
impl ActionTask {
    /// Construct an `ActionTask` from one of the four built-in calibration benchmarks.
    #[staticmethod]
    #[pyo3(signature = (name, *, target_gap=None))]
    fn benchmark(
        py: Python<'_>,
        name: &Bound<'_, PyAny>,
        target_gap: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let kind = parse_benchmark_kind(&extract_tag_str(name, "name")?)?;
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, MAX_FFI_GCD_WORK);
        let raw_gap = match target_gap {
            Some(obj) if !obj.is_none() => {
                Some(extract_metered_rational(obj, "target_gap", &mut decode)?)
            }
            _ => None,
        };
        let task = py
            .detach(move || {
                let gap = raw_gap.map(RawRational::into_canonical);
                RustActionTask::benchmark(kind, gap)
            })
            .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self {
            inner: Arc::new(task),
        })
    }

    /// Construct an `ActionTask` from an arbitrary `SlabModel` dictionary.
    #[staticmethod]
    #[pyo3(signature = (model, *, target_gap=None))]
    fn from_dict(
        py: Python<'_>,
        model: &Bound<'_, PyDict>,
        target_gap: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, MAX_FFI_GCD_WORK);
        let raw_slab = extract_raw_slab_model(model, &mut decode)?;
        let raw_gap = match target_gap {
            Some(obj) if !obj.is_none() => {
                Some(extract_metered_rational(obj, "target_gap", &mut decode)?)
            }
            _ => None,
        };
        let task = py
            .detach(move || {
                let slab = raw_slab.into_canonical();
                let gap = raw_gap.map(RawRational::into_canonical);
                RustActionTask::new(slab, gap)
            })
            .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self {
            inner: Arc::new(task),
        })
    }

    /// Hex-encoded canonical identity of this task (binding `model_id` and `target_gap`).
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    /// Hex-encoded canonical identity of the underlying `SlabModel`.
    #[getter]
    fn model_id_hex(&self) -> String {
        hex_encode(self.inner.model_id())
    }

    /// Optional settlement `target_gap` as a `fractions.Fraction`.
    #[getter]
    fn target_gap(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        opt_rat_to_py(py, self.inner.target_gap())
    }

    /// Export the validated `SlabModel` specification as a dictionary of exact `Fraction`s.
    fn to_dict<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        let m = self.inner.model();
        let d = PyDict::new(py);
        let mut py_terms = Vec::with_capacity(m.terms.len());
        for t in &m.terms {
            let td = PyDict::new(py);
            td.set_item("s11", big_rational_to_fraction(py, &t.s11)?)?;
            td.set_item("s12", big_rational_to_fraction(py, &t.s12)?)?;
            td.set_item("s22", big_rational_to_fraction(py, &t.s22)?)?;
            td.set_item("base", big_rational_to_fraction(py, &t.base)?)?;
            td.set_item("slope", point2_to_py(py, &t.slope)?)?;
            py_terms.push(td);
        }
        d.set_item("terms", py_terms)?;
        d.set_item("start", point2_to_py(py, &m.start)?)?;
        d.set_item("finish", point2_to_py(py, &m.finish)?)?;
        d.set_item("contact", big_rational_to_fraction(py, &m.contact)?)?;
        d.set_item("horizon", big_rational_to_fraction(py, &m.horizon)?)?;
        let to_pts = |pts: &[Point2]| -> PyResult<Vec<Py<PyAny>>> {
            pts.iter().map(|p| point2_to_py(py, p)).collect()
        };
        d.set_item("first", to_pts(&m.first)?)?;
        d.set_item("second", to_pts(&m.second)?)?;
        d.set_item("touch", to_pts(&m.touch)?)?;
        Ok(d)
    }

    fn __repr__(&self) -> String {
        format!("ActionTask(model_id_hex={:?})", self.model_id_hex())
    }
}

/// Interactive, forkable, work-metered RLVR environment for `navier-action`.
#[pyclass(module = "navier")]
pub struct ActionEnv {
    inner: RustActionEnv,
}

#[pymethods]
impl ActionEnv {
    /// Create a fresh `ActionEnv` episode for `task`.
    #[new]
    #[pyo3(signature = (task, *, budget=None))]
    fn new(task: &ActionTask, budget: Option<WorkBudget>) -> Self {
        let budget = budget.map_or(DEFAULT_ACTION_BUDGET, |b| b.inner);
        Self {
            inner: RustActionEnv::from_shared(Arc::clone(&task.inner), budget),
        }
    }

    /// Assigned `ActionTask`.
    #[getter]
    fn task(&self) -> ActionTask {
        ActionTask {
            inner: Arc::new(self.inner.task().clone()),
        }
    }

    /// Hex-encoded canonical task identity.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    /// Hex-encoded canonical model identity.
    #[getter]
    fn model_id_hex(&self) -> String {
        hex_encode(self.inner.task().model_id())
    }

    /// Current episode lifecycle status.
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

    /// Best certified exact lower bound as a `fractions.Fraction`, or `None`.
    #[getter]
    fn best_lower(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        opt_rat_to_py(py, self.inner.best_lower().map(|b| b.price()))
    }

    /// Best certified exact upper bound as a `fractions.Fraction`, or `None`.
    #[getter]
    fn best_upper(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        opt_rat_to_py(py, self.inner.best_upper().map(|b| b.action()))
    }

    /// Cached exact duality gap `upper - lower` as a `fractions.Fraction`, or `None`.
    #[getter]
    fn best_gap(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        opt_rat_to_py(py, self.inner.best_gap())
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

    /// Submit an untrusted `DualArcCertificate` dictionary, releasing the GIL on a 2 MiB stack.
    fn submit_dual<'py>(
        &mut self,
        py: Python<'py>,
        cert: &Bound<'_, PyDict>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let gcd_cap = self.inner.remaining().read_words.min(MAX_FFI_GCD_WORK);
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, gcd_cap);
        let raw_cert = extract_raw_dual_certificate(cert, &mut decode)?;
        self.run_step(py, RawActionStep::SubmitDual(raw_cert))
    }

    /// Submit an untrusted `PrimalPathWitness` dictionary, releasing the GIL on a 2 MiB stack.
    fn submit_primal<'py>(
        &mut self,
        py: Python<'py>,
        witness: &Bound<'_, PyDict>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let gcd_cap = self.inner.remaining().read_words.min(MAX_FFI_GCD_WORK);
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, gcd_cap);
        let raw_witness = extract_raw_primal_witness(witness, &mut decode)?;
        self.run_step(py, RawActionStep::SubmitPrimal(raw_witness))
    }

    /// Finalize the episode, locking in its current certified `[lower, upper]` bracket.
    fn finish<'py>(&mut self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        self.run_step(py, RawActionStep::Finish)
    }

    /// Grade this episode's verified bracket state via `grader` (defaults to `ActionGapGrader()`).
    #[pyo3(signature = (grader=None))]
    fn grade<'py>(
        &self,
        py: Python<'py>,
        grader: Option<ActionGapGrader>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let grader = grader.map_or_else(RustActionGapGrader::default, |g| g.inner);
        let out = grader.grade_env(&self.inner);
        let d = PyDict::new(py);
        d.set_item("reward", out.reward)?;
        d.set_item("has_bracket", out.has_bracket)?;
        d.set_item("tightness", out.tightness)?;
        d.set_item("work_penalty", out.work_penalty)?;
        Ok(d)
    }
}

impl ActionEnv {
    fn run_step<'py>(
        &mut self,
        py: Python<'py>,
        raw_action: RawActionStep,
    ) -> PyResult<Bound<'py, PyDict>> {
        // Steps in place, so work billed before a panic stays billed.
        let step = py
            .detach(|| run_on_worker_stack(|| self.inner.step_ref(&raw_action.into_canonical())))
            .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?;
        step_outcome_to_dict(py, &step)
    }
}

/// Deterministically generate a validated, strictly feasible `ActionTask`.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn generate_action_task<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = extract_u64(seed, "seed")?;
    let difficulty = match difficulty {
        Some(v) => parse_difficulty_obj(v)?,
        None => Difficulty::Medium,
    };
    let g = rust_generate_action_task(seed, difficulty);
    let d = PyDict::new(py);
    d.set_item(
        "task",
        ActionTask {
            inner: Arc::new(g.task),
        },
    )?;
    d.set_item("seed", g.seed)?;
    d.set_item("difficulty", format_difficulty(g.difficulty))?;
    d.set_item("feasible_contact", point2_to_py(py, &g.feasible_contact)?)?;
    Ok(d)
}

/// Reference solution of `generate_action_task(seed, difficulty)`, as the steps
/// `parse_action` takes: the dual, the primal, then `finish`.
///
/// This is a solution, for benchmarks and tests. Never show it to a policy.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn reference_action_steps<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
) -> PyResult<Vec<Bound<'py, PyDict>>> {
    let seed = extract_u64(seed, "seed")?;
    let difficulty = difficulty.map_or(Ok(Difficulty::Medium), parse_difficulty_obj)?;
    let (cert, witness) = py
        .detach(|| {
            run_on_worker_stack(|| {
                reference_action_certificates(&rust_generate_action_task(seed, difficulty))
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?
        .map_err(|e| PyRuntimeError::new_err(e.to_string()))?;
    let [dual, primal, finish] = [PyDict::new(py), PyDict::new(py), PyDict::new(py)];
    dual.set_item("kind", "dual")?;
    dual.set_item("certificate", dual_certificate_to_py(py, &cert)?)?;
    primal.set_item("kind", "primal")?;
    primal.set_item("witness", primal_witness_to_py(py, &witness)?)?;
    finish.set_item("kind", "finish")?;
    Ok(vec![dual, primal, finish])
}

/// One-shot verification of an untrusted `DualArcCertificate` against `task`.
#[pyfunction]
#[pyo3(signature = (task, cert, *, budget=None))]
pub fn verify_dual_arc<'py>(
    py: Python<'py>,
    task: &ActionTask,
    cert: &Bound<'_, PyDict>,
    budget: Option<WorkBudget>,
) -> PyResult<Bound<'py, PyDict>> {
    let budget: RustWorkBudget = budget.map_or(DEFAULT_ACTION_BUDGET, |b| b.inner);
    let mut decode = DecodeBudget::new(
        MAX_SINGLE_DECODE_BYTES,
        budget.max_read_words.min(MAX_FFI_GCD_WORK),
    );
    let raw_cert = extract_raw_dual_certificate(cert, &mut decode)?;
    let task_arc = Arc::clone(&task.inner);
    let checked = py
        .detach(|| {
            run_on_worker_stack(move || {
                let cert = raw_cert.into_canonical();
                rust_verify_dual_arc(task_arc.model(), &cert, budget)
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?;
    let d = PyDict::new(py);
    d.set_item(
        "usage",
        WorkUsage {
            inner: checked.usage,
        },
    )?;
    match checked.verdict {
        Verdict::Certified(bound) => {
            d.set_item("ok", true)?;
            d.set_item("model_id_hex", hex_encode(bound.model_id()))?;
            d.set_item("price", big_rational_to_fraction(py, bound.price())?)?;
            d.set_item("sign_checks", bound.sign_checks())?;
            d.set_item("refusal", py.None())?;
        }
        Verdict::Refused(refusal) => {
            d.set_item("ok", false)?;
            d.set_item("refusal", dual_refusal_dict(py, &refusal)?)?;
        }
        Verdict::Refuted(never) | Verdict::Inconclusive(never) => match never {},
    }
    Ok(d)
}

/// One-shot verification of an untrusted `PrimalPathWitness` against `task`.
#[pyfunction]
#[pyo3(signature = (task, witness, *, budget=None))]
pub fn verify_primal_path<'py>(
    py: Python<'py>,
    task: &ActionTask,
    witness: &Bound<'_, PyDict>,
    budget: Option<WorkBudget>,
) -> PyResult<Bound<'py, PyDict>> {
    let budget: RustWorkBudget = budget.map_or(DEFAULT_ACTION_BUDGET, |b| b.inner);
    let mut decode = DecodeBudget::new(
        MAX_SINGLE_DECODE_BYTES,
        budget.max_read_words.min(MAX_FFI_GCD_WORK),
    );
    let raw_witness = extract_raw_primal_witness(witness, &mut decode)?;
    let task_arc = Arc::clone(&task.inner);
    let checked = py
        .detach(|| {
            run_on_worker_stack(move || {
                let witness = raw_witness.into_canonical();
                rust_verify_primal_path(task_arc.model(), &witness, budget)
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?;
    let d = PyDict::new(py);
    d.set_item(
        "usage",
        WorkUsage {
            inner: checked.usage,
        },
    )?;
    match checked.verdict {
        Verdict::Certified(bound) => {
            d.set_item("ok", true)?;
            d.set_item("model_id_hex", hex_encode(bound.model_id()))?;
            d.set_item("action", big_rational_to_fraction(py, bound.action())?)?;
            d.set_item("contact_point", point2_to_py(py, bound.contact_point())?)?;
            d.set_item("sign_checks", bound.sign_checks())?;
            d.set_item("refusal", py.None())?;
        }
        Verdict::Refused(refusal) => {
            d.set_item("ok", false)?;
            d.set_item("refusal", primal_refusal_dict(py, &refusal)?)?;
        }
        Verdict::Refuted(never) | Verdict::Inconclusive(never) => match never {},
    }
    Ok(d)
}

struct ActionSummaryItem {
    task: Arc<RustActionTask>,
    actions: Vec<RawActionStep>,
    budget: RustWorkBudget,
}

struct ActionSummaryResult {
    task_id: CanonicalId,
    model_id: CanonicalId,
    status: EpisodeStatus,
    bracket: Option<CertifiedBracket>,
    best_gap: Option<BigRational>,
    grade: ActionGradedOutcome,
    last_refusal: Option<ActionStepRefusal>,
    total_usage: RustWorkUsage,
    counters: RustOwnerCounters,
}

/// Evaluate a batch of `(ActionTask, step_dicts[, budget])` rollouts in
/// parallel across up to `max_workers` 2 MiB-stack Rust threads while releasing
/// the GIL.
///
/// Discards per-step verdicts immediately (O(1) retained output per episode),
/// grades each episode natively via `grader` (defaults to `ActionGapGrader()`),
/// and caps cumulative decoded payloads at 32 MiB and total steps at 2,048.
#[pyfunction]
#[pyo3(signature = (items, *, grader=None, max_workers=None))]
pub fn evaluate_action_batch<'py>(
    py: Python<'py>,
    items: &Bound<'_, PyAny>,
    grader: Option<ActionGapGrader>,
    max_workers: Option<&Bound<'_, PyAny>>,
) -> PyResult<Vec<Bound<'py, PyDict>>> {
    let rust_grader = grader.map_or_else(RustActionGapGrader::default, |g| g.inner);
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
    let mut decode = DecodeBudget::new(MAX_BATCH_DECODE_BYTES, MAX_FFI_GCD_WORK);
    decode.charge_bytes(
        raw_items
            .len()
            .saturating_mul(std::mem::size_of::<ActionSummaryItem>()),
        "action batch",
    )?;
    let mut batch = Vec::with_capacity(raw_items.len());
    let mut total_steps: usize = 0;

    for (idx, item) in raw_items.iter().enumerate() {
        if !item.is_exact_instance_of::<PyTuple>() {
            return Err(PyTypeError::new_err(format!(
                "items[{idx}] must be a tuple (task, step_dicts[, budget])"
            )));
        }
        let tup = item.cast::<PyTuple>()?;
        if !(2..=3).contains(&tup.len()) {
            return Err(PyValueError::new_err(format!(
                "items[{idx}] tuple length must be 2 or 3"
            )));
        }
        let task_ref = tup.get_item(0)?.extract::<PyRef<'_, ActionTask>>()?;
        decode.charge_bytes(
            task_ref
                .inner
                .task_id()
                .as_bytes()
                .len()
                .saturating_add(task_ref.inner.model_id().as_bytes().len())
                .saturating_mul(3),
            "action batch task_id",
        )?;
        let budget: RustWorkBudget = if tup.len() == 3 && !tup.get_item(2)?.is_none() {
            tup.get_item(2)?.extract::<PyRef<'_, WorkBudget>>()?.inner
        } else {
            DEFAULT_ACTION_BUDGET
        };
        let remaining_steps = MAX_BATCH_STEPS_TOTAL.saturating_sub(total_steps);
        let step_cap = MAX_BATCH_STEPS_PER_ITEM.min(remaining_steps);
        let raw_steps =
            extract_bounded_any_vec(&tup.get_item(1)?, &format!("items[{idx}][1]"), step_cap)?;
        total_steps += raw_steps.len();
        decode.charge_bytes(
            raw_steps
                .len()
                .saturating_mul(std::mem::size_of::<RawActionStep>()),
            "action batch steps",
        )?;

        let mut item_gcd = DecodeBudget::new(
            MAX_SINGLE_DECODE_BYTES,
            budget.max_read_words.min(MAX_FFI_GCD_WORK),
        );
        let mut actions = Vec::with_capacity(raw_steps.len());
        for (j, step_obj) in raw_steps.iter().enumerate() {
            let sd = step_obj.cast::<PyDict>().map_err(|_| {
                PyTypeError::new_err(format!("items[{idx}][1][{j}] must be an action dict"))
            })?;
            let kind_obj = sd.get_item("kind")?.ok_or_else(|| {
                PyValueError::new_err(format!("items[{idx}][1][{j}] missing 'kind'"))
            })?;
            let kind = extract_tag_str(&kind_obj, &format!("items[{idx}][1][{j}].kind"))?;
            match kind.as_str() {
                "dual" => {
                    let cert_obj = sd.get_item("certificate")?.ok_or_else(|| {
                        PyValueError::new_err(format!(
                            "items[{idx}][1][{j}] dual action missing 'certificate'"
                        ))
                    })?;
                    let cert_dict = cert_obj.cast::<PyDict>().map_err(|_| {
                        PyTypeError::new_err(format!(
                            "items[{idx}][1][{j}].certificate must be a dict"
                        ))
                    })?;
                    let step_byte_cap = decode.remaining_bytes().min(MAX_SINGLE_DECODE_BYTES);
                    let step_gcd_cap = decode
                        .remaining_gcd_work()
                        .min(item_gcd.remaining_gcd_work());
                    let mut step_decode = DecodeBudget::new(step_byte_cap, step_gcd_cap);
                    let raw_cert = extract_raw_dual_certificate(cert_dict, &mut step_decode)?;
                    let used_bytes = step_byte_cap - step_decode.remaining_bytes();
                    let used_gcd = step_gcd_cap - step_decode.remaining_gcd_work();
                    decode.charge_bytes(used_bytes, "action batch")?;
                    decode.charge_gcd_work(used_gcd, "action batch")?;
                    item_gcd.charge_gcd_work(used_gcd, "action item")?;
                    actions.push(RawActionStep::SubmitDual(raw_cert));
                }
                "primal" => {
                    let wit_obj = sd.get_item("witness")?.ok_or_else(|| {
                        PyValueError::new_err(format!(
                            "items[{idx}][1][{j}] primal action missing 'witness'"
                        ))
                    })?;
                    let wit_dict = wit_obj.cast::<PyDict>().map_err(|_| {
                        PyTypeError::new_err(format!("items[{idx}][1][{j}].witness must be a dict"))
                    })?;
                    let step_byte_cap = decode.remaining_bytes().min(MAX_SINGLE_DECODE_BYTES);
                    let step_gcd_cap = decode
                        .remaining_gcd_work()
                        .min(item_gcd.remaining_gcd_work());
                    let mut step_decode = DecodeBudget::new(step_byte_cap, step_gcd_cap);
                    let raw_wit = extract_raw_primal_witness(wit_dict, &mut step_decode)?;
                    let used_bytes = step_byte_cap - step_decode.remaining_bytes();
                    let used_gcd = step_gcd_cap - step_decode.remaining_gcd_work();
                    decode.charge_bytes(used_bytes, "action batch")?;
                    decode.charge_gcd_work(used_gcd, "action batch")?;
                    item_gcd.charge_gcd_work(used_gcd, "action item")?;
                    actions.push(RawActionStep::SubmitPrimal(raw_wit));
                }
                "finish" => actions.push(RawActionStep::Finish),
                _ => {
                    return Err(PyValueError::new_err(format!(
                        "items[{idx}][1][{j}].kind must be 'dual', 'primal', or 'finish'"
                    )));
                }
            }
        }
        batch.push(ActionSummaryItem {
            task: Arc::clone(&task_ref.inner),
            actions,
            budget,
        });
    }

    let results = py
        .detach(|| {
            eval_batch_parallel(&batch, workers, |item| {
                let mut env = RustActionEnv::from_shared(Arc::clone(&item.task), item.budget);
                for raw_step in &item.actions {
                    if env.status().is_done() {
                        break;
                    }
                    let step = match raw_step {
                        RawActionStep::SubmitDual(c) => {
                            let canonical = DualArcCertificate {
                                cut: c.cut,
                                pieces: c
                                    .pieces
                                    .iter()
                                    .map(|p| DualArcPiece {
                                        stop: p.stop.clone().into_canonical(),
                                        costate: [
                                            raw_poly_into_canonical(p.costate[0].clone()),
                                            raw_poly_into_canonical(p.costate[1].clone()),
                                        ],
                                        tests: p
                                            .tests
                                            .iter()
                                            .map(|pair| {
                                                [
                                                    raw_poly_into_canonical(pair[0].clone()),
                                                    raw_poly_into_canonical(pair[1].clone()),
                                                ]
                                            })
                                            .collect(),
                                        envelope: raw_poly_into_canonical(p.envelope.clone()),
                                        rate_evidence: p.rate_evidence.clone(),
                                        vertex_evidence: p.vertex_evidence.clone(),
                                    })
                                    .collect(),
                            };
                            ActionStep::SubmitDual(canonical)
                        }
                        RawActionStep::SubmitPrimal(w) => {
                            let canonical = PrimalPathWitness {
                                cut: w.cut,
                                pieces: w
                                    .pieces
                                    .iter()
                                    .map(|p| PrimalPiece {
                                        stop: p.stop.clone().into_canonical(),
                                        path: [
                                            raw_poly_into_canonical(p.path[0].clone()),
                                            raw_poly_into_canonical(p.path[1].clone()),
                                        ],
                                        term_upper: p
                                            .term_upper
                                            .iter()
                                            .cloned()
                                            .map(raw_poly_into_canonical)
                                            .collect(),
                                        rate_evidence: p.rate_evidence.clone(),
                                        hull_evidence: p.hull_evidence.clone(),
                                        mass_pos_evidence: p.mass_pos_evidence.clone(),
                                        upper_evidence: p.upper_evidence.clone(),
                                    })
                                    .collect(),
                            };
                            ActionStep::SubmitPrimal(canonical)
                        }
                        RawActionStep::Finish => ActionStep::Finish,
                    };
                    let _ = env.step_ref(&step);
                }
                let obs = env.observation();
                let grade = rust_grader.grade_env(&env);
                ActionSummaryResult {
                    task_id: env.task_id().clone(),
                    model_id: env.task().model_id().clone(),
                    status: env.status(),
                    bracket: env.best_bracket().cloned(),
                    best_gap: env.best_gap().cloned(),
                    grade,
                    last_refusal: obs.last_refusal,
                    total_usage: env.usage(),
                    counters: env.counters(),
                }
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("batch worker spawn failed: {e}")))?;

    let mut out = Vec::with_capacity(results.len());
    for res in &results {
        let d = PyDict::new(py);
        d.set_item("task_id_hex", hex_encode(&res.task_id))?;
        d.set_item("model_id_hex", hex_encode(&res.model_id))?;
        d.set_item("status", format_status(res.status))?;
        match (&res.bracket, &res.best_gap) {
            (Some(b), Some(gap)) => {
                d.set_item("has_bracket", true)?;
                d.set_item("lower", big_rational_to_fraction(py, b.lower().price())?)?;
                d.set_item("upper", big_rational_to_fraction(py, b.upper().action())?)?;
                d.set_item("gap", big_rational_to_fraction(py, gap)?)?;
            }
            _ => {
                d.set_item("has_bracket", false)?;
                d.set_item("lower", py.None())?;
                d.set_item("upper", py.None())?;
                d.set_item("gap", py.None())?;
            }
        }
        let gd = PyDict::new(py);
        gd.set_item("reward", res.grade.reward)?;
        gd.set_item("has_bracket", res.grade.has_bracket)?;
        gd.set_item("tightness", res.grade.tightness)?;
        gd.set_item("work_penalty", res.grade.work_penalty)?;
        d.set_item("grade", gd)?;
        match &res.last_refusal {
            Some(r) => d.set_item("last_refusal", refusal_to_dict(py, r)?)?,
            None => d.set_item("last_refusal", py.None())?,
        }
        d.set_item(
            "total_usage",
            WorkUsage {
                inner: res.total_usage,
            },
        )?;
        d.set_item(
            "counters",
            OwnerCounters {
                inner: res.counters,
            },
        )?;
        out.push(d);
    }
    Ok(out)
}

pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<ActionTask>()?;
    module.add_class::<ActionEnv>()?;
    module.add_function(wrap_pyfunction!(generate_action_task, module)?)?;
    module.add_function(wrap_pyfunction!(reference_action_steps, module)?)?;
    module.add_function(wrap_pyfunction!(verify_dual_arc, module)?)?;
    module.add_function(wrap_pyfunction!(verify_primal_path, module)?)?;
    module.add_function(wrap_pyfunction!(evaluate_action_batch, module)?)?;
    Ok(())
}
