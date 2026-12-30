//! Exact dual-arc lower-bound certificate types and metered replay checker.

use core::convert::Infallible;

use hce::{BudgetExceeded, CanonicalId, Checked, Verdict, WorkBudget, WorkMeter};
use navier_arith::unit_sign::UnitSignClaim;
use num_rational::BigRational;
use num_traits::Zero;
use thiserror::Error;

use crate::model::{ModelError, SlabModel, support_validated_metered};
use crate::poly::{
    ClearDenomError, PolyInputError, PolyPair, RatPoly, RationalError, cmp_canonical_rational,
    eq_canonical_rational, eq_rational_safe, rational_gcd_work, rational_words, validate_rational,
};

use super::sign::{
    AcceptedSigns, SignEvidence, SignRefusal, replay_sign_reserved, reserve_replay_round,
};
use super::work::{
    eval_pair_one_metered, eval_pair_zero, pair_const_words, point_words, poly_words,
    preflight_input_poly, reserve_model_arithmetic, reserve_model_baseline, term_words,
};

/// One time piece of a `DualArc` certificate in local time `u in [0, 1]`.
#[derive(Clone, Debug)]
pub struct DualArcPiece {
    /// Right physical endpoint of this piece.
    pub stop: BigRational,
    /// Costate polynomial `P(u) = (P_1(u), P_2(u))`.
    pub costate: PolyPair,
    /// Per-term auxiliary vector polynomials `z_i(u) = (z_{i,1}(u), z_{i,2}(u))`.
    pub tests: Vec<PolyPair>,
    /// Scalar envelope polynomial `Q(u)`.
    pub envelope: RatPoly,
    /// Sign certificates for the two rate-test coordinates `2 sum S_i z_i - P >= 0`.
    pub rate_evidence: [SignEvidence; 2],
    /// Sign certificates for every generator `w` of this piece's active slab
    /// (`model.first` before `cut`, `model.second` from `cut` onward), in the
    /// exact generator order of that slice.
    pub vertex_evidence: Vec<SignEvidence>,
}

impl PartialEq for DualArcPiece {
    fn eq(&self, other: &Self) -> bool {
        eq_rational_safe(&self.stop, &other.stop)
            && self.costate == other.costate
            && self.tests == other.tests
            && self.envelope == other.envelope
            && self.rate_evidence == other.rate_evidence
            && self.vertex_evidence == other.vertex_evidence
    }
}

impl Eq for DualArcPiece {}

/// Complete time-only dual certificate (`DualArc.Certificate` in Lean).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualArcCertificate {
    /// Piece index where the slab transitions from `K_1` to `K_2` at `model.contact`.
    pub cut: usize,
    /// Ordered pieces covering `[0, model.horizon]`.
    pub pieces: Vec<DualArcPiece>,
}

/// Exact certified lower bound produced only by [`verify_dual_arc`].
#[derive(Clone, Debug)]
pub struct CertifiedLowerBound {
    model_id: CanonicalId,
    price: BigRational,
    sign_checks: usize,
}

impl PartialEq for CertifiedLowerBound {
    fn eq(&self, other: &Self) -> bool {
        self.model_id == other.model_id
            && self.sign_checks == other.sign_checks
            && eq_canonical_rational(&self.price, &other.price)
    }
}

impl Eq for CertifiedLowerBound {}

impl CertifiedLowerBound {
    /// Canonical identity of the bound [`SlabModel`].
    pub fn model_id(&self) -> &CanonicalId {
        &self.model_id
    }

    /// Exact rational lower bound on the action of every admissible forward path.
    pub fn price(&self) -> &BigRational {
        &self.price
    }

    /// Number of polynomial sign obligations discharged, equal ones included.
    pub fn sign_checks(&self) -> usize {
        self.sign_checks
    }
}

/// Why [`verify_dual_arc`] refused a certificate (proves nothing about the model).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DualArcRefusal {
    #[error("invalid slab model: {0}")]
    Model(#[from] ModelError),
    #[error("work budget exceeded: {0}")]
    Budget(#[from] BudgetExceeded),
    #[error("contact cut index {cut} must satisfy 0 < cut < pieces ({pieces})")]
    InvalidCut { cut: usize, pieces: usize },
    #[error("piece {piece} stop time is not strictly increasing")]
    NonIncreasingStop { piece: usize },
    #[error("time at cut does not match model contact time")]
    ContactTimeMismatch,
    #[error("final stop time does not match model horizon")]
    HorizonTimeMismatch,
    #[error("piece {piece} has {actual} term tests, expected {expected}")]
    TermTestCountMismatch {
        piece: usize,
        expected: usize,
        actual: usize,
    },
    #[error("piece {piece} has {actual} vertex certificates, expected {expected}")]
    VertexEvidenceCountMismatch {
        piece: usize,
        expected: usize,
        actual: usize,
    },
    #[error("piece {piece} stop time is not a canonical rational: {error:?}")]
    InvalidStopRational { piece: usize, error: RationalError },
    #[error("piece {piece} input `{field}` rejected before arithmetic: {error:?}")]
    InvalidInputPoly {
        piece: usize,
        field: &'static str,
        error: PolyInputError,
    },
    #[error("piece {piece} rate test coord {coord} exceeded kernel caps: {error:?}")]
    RateClearDenom {
        piece: usize,
        coord: usize,
        error: ClearDenomError,
    },
    #[error("piece {piece} rate test coord {coord} refused by unit_sign: {refusal:?}")]
    RateSignRefused {
        piece: usize,
        coord: usize,
        refusal: SignRefusal,
    },
    #[error("piece {piece} vertex {vertex} test exceeded kernel caps: {error:?}")]
    VertexClearDenom {
        piece: usize,
        vertex: usize,
        error: ClearDenomError,
    },
    #[error("piece {piece} vertex {vertex} test refused by unit_sign: {refusal:?}")]
    VertexSignRefused {
        piece: usize,
        vertex: usize,
        refusal: SignRefusal,
    },
}

/// Replays a [`DualArcCertificate`] against `model` under `budget`.
///
/// Mirrors `DualArc.Certificate.Valid` and `DualArc.Certificate.price` in Lean:
/// acceptance certifies `lower.price() <= A(r)` for every admissible forward
/// path `r` of `model`.
///
/// # Refusal precedence
/// Preflight runs before invoking `verify_unit_sign` or `verify_weighted_unit_sign`:
/// - For [`SignEvidence::Subdivision`], constant-time shape/cap checks (including
///   `LeafCount`) and per-leaf depth checks precede identity or earlier-leaf index
///   refusals from `verify_unit_sign`.
/// - For [`SignEvidence::Weighted`], preflight bills the fixed header (8 read words),
///   the `root` slice, and the `terms` slice strictly before inspecting their
///   contents, so a tight read-word budget can return [`DualArcRefusal::Budget`]
///   before a typed `ClaimShape`, `Offset`, `Weight`, `Scale`, or `ProductDegreeCap`
///   refusal; once funded, preflight matches the refusal priority order of
///   `verify_weighted_unit_sign`.
///
/// # Stack usage
/// Inherits the `navier_arith::unit_sign` kernel's stack footprint (measured at
/// roughly 330 KiB optimized and 460 KiB unoptimized on aarch64); callers running
/// on custom worker threads should provision at least 1 MiB of stack.
pub fn verify_dual_arc(
    model: &SlabModel,
    cert: &DualArcCertificate,
    budget: WorkBudget,
) -> Checked<CertifiedLowerBound, Infallible, Infallible, DualArcRefusal> {
    let mut meter = WorkMeter::new(budget);
    let outcome = verify_dual_arc_inner(model, cert, &mut meter);
    let verdict = match outcome {
        Ok(bound) => Verdict::Certified(bound),
        Err(refusal) => Verdict::Refused(refusal),
    };
    Checked::new(verdict, meter.used())
}

fn preflight_dual_poly(
    poly: &RatPoly,
    piece: usize,
    field: &'static str,
    meter: &mut WorkMeter,
) -> Result<(), DualArcRefusal> {
    match preflight_input_poly(poly, meter) {
        Ok(()) => Ok(()),
        Err(Ok(b)) => Err(DualArcRefusal::Budget(b)),
        Err(Err(error)) => Err(DualArcRefusal::InvalidInputPoly {
            piece,
            field,
            error,
        }),
    }
}

fn verify_dual_arc_inner(
    model: &SlabModel,
    cert: &DualArcCertificate,
    meter: &mut WorkMeter,
) -> Result<CertifiedLowerBound, DualArcRefusal> {
    let n_pieces = cert.pieces.len();
    reserve_model_baseline(model, n_pieces, meter).map_err(DualArcRefusal::Budget)?;

    if cert.cut == 0 || cert.cut >= n_pieces {
        return Err(DualArcRefusal::InvalidCut {
            cut: cert.cut,
            pieces: n_pieces,
        });
    }

    // Enforce the 16 KiB model identity cap BEFORE walking nested term-vertex
    // pairs or charging multi-limb GCD reservations.
    model.check_identity_byte_cap()?;
    reserve_model_arithmetic(model, meter).map_err(DualArcRefusal::Budget)?;

    model.validate()?;
    let model_id = model.canonical_id_validated()?;

    // Check counts and degrees in O(1), charge baseline + quadratic mul cost, then
    // charge extra limb words incrementally before any GCD or polynomial arithmetic.
    let mut times = Vec::with_capacity(n_pieces + 1);
    times.push(BigRational::zero());
    for (j, piece) in cert.pieces.iter().enumerate() {
        if piece.tests.len() != model.terms.len() {
            return Err(DualArcRefusal::TermTestCountMismatch {
                piece: j,
                expected: model.terms.len(),
                actual: piece.tests.len(),
            });
        }
        let slab = if j < cert.cut {
            &model.first
        } else {
            &model.second
        };
        if piece.vertex_evidence.len() != slab.len() {
            return Err(DualArcRefusal::VertexEvidenceCountMismatch {
                piece: j,
                expected: slab.len(),
                actual: piece.vertex_evidence.len(),
            });
        }

        let prev_time = times.last().expect("times non-empty");
        let cmp_w = rational_words(&piece.stop).saturating_add(rational_words(prev_time));
        meter
            .charge_read_words(
                rational_gcd_work(&piece.stop).saturating_add(cmp_w.saturating_mul(cmp_w)),
            )
            .map_err(DualArcRefusal::Budget)?;
        validate_rational(&piece.stop)
            .map_err(|error| DualArcRefusal::InvalidStopRational { piece: j, error })?;
        if !cmp_canonical_rational(&piece.stop, prev_time).is_gt() {
            return Err(DualArcRefusal::NonIncreasingStop { piece: j });
        }
        times.push(piece.stop.clone());

        for p in &piece.costate {
            preflight_dual_poly(p, j, "costate", meter)?;
        }
        preflight_dual_poly(&piece.envelope, j, "envelope", meter)?;
        for z in &piece.tests {
            let mut z_len = 0u64;
            for coord in z {
                preflight_dual_poly(coord, j, "tests", meter)?;
                z_len = z_len.saturating_add(coord.len() as u64);
            }
            // Account for quadratic cost of forming z^T S z even if S later scales to zero.
            meter
                .charge_read_words(z_len.saturating_mul(z_len))
                .map_err(DualArcRefusal::Budget)?;
        }
    }
    if !eq_canonical_rational(&times[cert.cut], &model.contact) {
        return Err(DualArcRefusal::ContactTimeMismatch);
    }
    if !eq_canonical_rational(&times[n_pieces], &model.horizon) {
        return Err(DualArcRefusal::HorizonTimeMismatch);
    }

    let two = BigRational::from_integer(2.into());
    let mut sign_checks = 0usize;
    let mut accepted = AcceptedSigns::default();
    let mut integral_sum = BigRational::zero();

    for (j, piece) in cert.pieces.iter().enumerate() {
        let slab = if j < cert.cut {
            &model.first
        } else {
            &model.second
        };

        // 1. Rate test: 2 * sum_i (S_i z_i) - P >= 0 in both coordinates.
        // Reserve the first rate obligation and bill quadratic operand-width
        // normalization work before each `term.apply(z)`.
        reserve_replay_round(meter, UnitSignClaim::Nonnegative, &piece.rate_evidence[0]).map_err(
            |err| match err {
                Ok(b) => DualArcRefusal::Budget(b),
                Err(refusal) => DualArcRefusal::RateSignRefused {
                    piece: j,
                    coord: 0,
                    refusal,
                },
            },
        )?;
        let rate_work = model
            .terms
            .iter()
            .zip(piece.tests.iter())
            .fold(0u64, |acc, (term, z)| {
                let op_w = term_words(term)
                    .saturating_add(poly_words(&z[0]))
                    .saturating_add(poly_words(&z[1]));
                acc.saturating_add(op_w.saturating_mul(op_w))
            });
        meter
            .charge_read_words(rate_work)
            .map_err(DualArcRefusal::Budget)?;

        let mut sum_sz = [RatPoly::zero(), RatPoly::zero()];
        for (term, z) in model.terms.iter().zip(piece.tests.iter()) {
            let sz = term
                .apply_metered(z, |w| meter.charge_read_words(w))
                .map_err(DualArcRefusal::Budget)?;
            sum_sz[0] = sum_sz[0]
                .add_metered(&sz[0], |w| meter.charge_read_words(w))
                .map_err(DualArcRefusal::Budget)?;
            sum_sz[1] = sum_sz[1]
                .add_metered(&sz[1], |w| meter.charge_read_words(w))
                .map_err(DualArcRefusal::Budget)?;
        }
        for (coord, sum_sz_coord) in sum_sz.iter().enumerate() {
            if coord > 0 {
                reserve_replay_round(
                    meter,
                    UnitSignClaim::Nonnegative,
                    &piece.rate_evidence[coord],
                )
                .map_err(|err| match err {
                    Ok(b) => DualArcRefusal::Budget(b),
                    Err(refusal) => DualArcRefusal::RateSignRefused {
                        piece: j,
                        coord,
                        refusal,
                    },
                })?;
            }
            let two_sz = sum_sz_coord
                .scale_metered(&two, |w| meter.charge_read_words(w))
                .map_err(DualArcRefusal::Budget)?;
            let rate_poly = two_sz
                .sub_metered(&piece.costate[coord], |w| meter.charge_read_words(w))
                .map_err(DualArcRefusal::Budget)?;
            match replay_sign_reserved(
                meter,
                &mut accepted,
                UnitSignClaim::Nonnegative,
                &rate_poly,
                &piece.rate_evidence[coord],
            ) {
                Ok(Ok(())) => sign_checks += 1,
                Ok(Err(refusal)) => {
                    return Err(DualArcRefusal::RateSignRefused {
                        piece: j,
                        coord,
                        refusal,
                    });
                }
                Err(Ok(b)) => return Err(DualArcRefusal::Budget(b)),
                Err(Err(error)) => {
                    return Err(DualArcRefusal::RateClearDenom {
                        piece: j,
                        coord,
                        error,
                    });
                }
            }
        }

        // 2. Vertex tests: d_j Q - P'_u . w - d_j sum_i m_i(w) z_i^T S_i z_i >= 0.
        // Reserve quadratic duration subtraction work and the first vertex
        // obligation before constructing any quadratic term `z_i^T S_i z_i`.
        let dur_sub_w = rational_words(&times[j + 1]).saturating_add(rational_words(&times[j]));
        meter
            .charge_read_words(dur_sub_w.saturating_mul(dur_sub_w))
            .map_err(DualArcRefusal::Budget)?;
        let duration = &times[j + 1] - &times[j];
        let duration_words = rational_words(&duration);
        if !slab.is_empty() {
            reserve_replay_round(meter, UnitSignClaim::Nonnegative, &piece.vertex_evidence[0])
                .map_err(|err| match err {
                    Ok(b) => DualArcRefusal::Budget(b),
                    Err(refusal) => DualArcRefusal::VertexSignRefused {
                        piece: j,
                        vertex: 0,
                        refusal,
                    },
                })?;
            let mut term_quads = Vec::with_capacity(model.terms.len());
            let mut term_word_costs = Vec::with_capacity(model.terms.len());
            for (t, z) in model.terms.iter().zip(piece.tests.iter()) {
                let z_words = poly_words(&z[0]).saturating_add(poly_words(&z[1]));
                let t_words = term_words(t);
                // Charge full quadratic operand-width floor before `quad_metered`
                // and meter every intermediate polynomial product and growing
                // coefficient addition live inside `quad_metered`.
                let op_w = t_words.saturating_add(z_words);
                let pre_quad_work = op_w.saturating_mul(op_w);
                meter
                    .charge_read_words(pre_quad_work)
                    .map_err(DualArcRefusal::Budget)?;
                let q = t
                    .quad_metered(z, |w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?;
                let q_words = poly_words(&q);
                meter
                    .charge_read_words(q_words)
                    .map_err(DualArcRefusal::Budget)?;
                term_word_costs.push(t_words);
                term_quads.push(q);
            }
            let d_q = piece
                .envelope
                .scale_metered(&duration, |w| meter.charge_read_words(w))
                .map_err(DualArcRefusal::Budget)?;
            let dp = [
                piece.costate[0]
                    .derivative_metered(|w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?,
                piece.costate[1]
                    .derivative_metered(|w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?,
            ];

            for (v_idx, w) in slab.iter().enumerate() {
                if v_idx > 0 {
                    reserve_replay_round(
                        meter,
                        UnitSignClaim::Nonnegative,
                        &piece.vertex_evidence[v_idx],
                    )
                    .map_err(|err| match err {
                        Ok(b) => DualArcRefusal::Budget(b),
                        Err(refusal) => DualArcRefusal::VertexSignRefused {
                            piece: j,
                            vertex: v_idx,
                            refusal,
                        },
                    })?;
                }
                let w_words = point_words(w);
                // Meter every per-coefficient scaling, addition, and subtraction
                // live so reusing a wide scalar across many narrow coefficients
                // or exact cancellation against `d_q` cannot bypass metering.
                let dp_wx = dp[0]
                    .scale_metered(&w.x, |w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?;
                let dp_wy = dp[1]
                    .scale_metered(&w.y, |w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?;
                let dp_dot_w = dp_wx
                    .add_metered(&dp_wy, |w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?;

                let mut quad_sum = RatPoly::zero();
                for ((term, &t_words), q_poly) in model
                    .terms
                    .iter()
                    .zip(term_word_costs.iter())
                    .zip(term_quads.iter())
                {
                    let mass_op_w = t_words.saturating_add(w_words);
                    meter
                        .charge_read_words(mass_op_w.saturating_mul(mass_op_w))
                        .map_err(DualArcRefusal::Budget)?;
                    let m_w = term.mass(w);
                    let scaled_q = q_poly
                        .scale_metered(&m_w, |w| meter.charge_read_words(w))
                        .map_err(DualArcRefusal::Budget)?;
                    quad_sum = quad_sum
                        .add_metered(&scaled_q, |w| meter.charge_read_words(w))
                        .map_err(DualArcRefusal::Budget)?;
                }

                let dur_quad = quad_sum
                    .scale_metered(&duration, |w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?;
                let vertex_poly = d_q
                    .sub_metered(&dp_dot_w, |w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?
                    .sub_metered(&dur_quad, |w| meter.charge_read_words(w))
                    .map_err(DualArcRefusal::Budget)?;
                match replay_sign_reserved(
                    meter,
                    &mut accepted,
                    UnitSignClaim::Nonnegative,
                    &vertex_poly,
                    &piece.vertex_evidence[v_idx],
                ) {
                    Ok(Ok(())) => sign_checks += 1,
                    Ok(Err(refusal)) => {
                        return Err(DualArcRefusal::VertexSignRefused {
                            piece: j,
                            vertex: v_idx,
                            refusal,
                        });
                    }
                    Err(Ok(b)) => return Err(DualArcRefusal::Budget(b)),
                    Err(Err(error)) => {
                        return Err(DualArcRefusal::VertexClearDenom {
                            piece: j,
                            vertex: v_idx,
                            error,
                        });
                    }
                }
            }
        }

        let env_mean = piece
            .envelope
            .mean_metered(|w| meter.charge_read_words(w))
            .map_err(DualArcRefusal::Budget)?;
        let acc_w = rational_words(&integral_sum);
        let inc_w = duration_words.saturating_add(rational_words(&env_mean));
        // Reserve quadratic rational product and GCD reduction work BEFORE
        // updating `integral_sum`.
        let acc_work = acc_w
            .saturating_mul(inc_w)
            .saturating_add(inc_w.saturating_mul(inc_w))
            .saturating_add(acc_w.saturating_mul(acc_w));
        meter
            .charge_read_words(acc_work)
            .map_err(DualArcRefusal::Budget)?;
        integral_sum += &duration * env_mean;
    }

    // 3. Exact rational price matching `DualArc.Certificate.price`.
    let end_pt = eval_pair_one_metered(&cert.pieces[n_pieces - 1].costate, |w| {
        meter.charge_read_words(w)
    })
    .map_err(DualArcRefusal::Budget)?;
    let end_w = point_words(&end_pt).saturating_add(point_words(&model.finish));
    let start_const_w =
        pair_const_words(&cert.pieces[0].costate).saturating_add(point_words(&model.start));
    meter
        .charge_read_words(
            end_w
                .saturating_mul(end_w)
                .saturating_add(start_const_w.saturating_mul(start_const_w)),
        )
        .map_err(DualArcRefusal::Budget)?;
    let end_term = end_pt.dot(&model.finish);
    let start_term = eval_pair_zero(&cert.pieces[0].costate).dot(&model.start);

    let mut jump_sum = BigRational::zero();
    for j in 1..n_pieces {
        let cut_set = if j < cert.cut {
            &model.first
        } else if j == cert.cut {
            &model.touch
        } else {
            &model.second
        };
        let left =
            eval_pair_one_metered(&cert.pieces[j - 1].costate, |w| meter.charge_read_words(w))
                .map_err(DualArcRefusal::Budget)?;
        let seam_op_w =
            point_words(&left).saturating_add(pair_const_words(&cert.pieces[j].costate));
        meter
            .charge_read_words(seam_op_w.saturating_mul(seam_op_w))
            .map_err(DualArcRefusal::Budget)?;
        let right = eval_pair_zero(&cert.pieces[j].costate);
        let jump = right.sub(&left);
        if jump.x.is_zero() && jump.y.is_zero() {
            continue;
        }
        // Meter every dot product and running-maximum cross-multiplication
        // inside `support_validated_metered` before performing each operation.
        let jump_val = support_validated_metered(cut_set, &jump, |w| meter.charge_read_words(w))
            .map_err(DualArcRefusal::Budget)?
            .expect("validated model cut_set is non-empty");
        let acc_w = rational_words(&jump_sum);
        let inc_w = rational_words(&jump_val);
        let jump_acc_work = acc_w
            .saturating_mul(inc_w)
            .saturating_add(inc_w.saturating_mul(inc_w))
            .saturating_add(acc_w.saturating_mul(acc_w));
        meter
            .charge_read_words(jump_acc_work)
            .map_err(DualArcRefusal::Budget)?;
        jump_sum += jump_val;
    }

    let final_sum_w = rational_words(&end_term)
        .saturating_add(rational_words(&start_term))
        .saturating_add(rational_words(&integral_sum))
        .saturating_add(rational_words(&jump_sum));
    meter
        .charge_read_words(final_sum_w.saturating_mul(final_sum_w))
        .map_err(DualArcRefusal::Budget)?;
    let price = end_term - start_term - integral_sum - jump_sum;
    Ok(CertifiedLowerBound {
        model_id,
        price,
        sign_checks,
    })
}
