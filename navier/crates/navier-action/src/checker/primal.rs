//! Exact primal-path upper-bound witness types and metered replay checker.

use core::convert::Infallible;

use hce::{BudgetExceeded, CanonicalId, Checked, Verdict, WorkBudget, WorkMeter};
use navier_arith::unit_sign::UnitSignClaim;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use thiserror::Error;

use crate::model::{ModelError, Point2, SlabModel, convex_hull_halfspaces_validated};
use crate::poly::{
    ClearDenomError, PolyInputError, PolyPair, RatPoly, RationalError, cmp_canonical_rational,
    eq_canonical_rational, eq_rational_safe, rational_gcd_work, rational_words, validate_rational,
};

use super::sign::{
    AcceptedSigns, SignEvidence, SignRefusal, replay_sign_reserved, reserve_replay_round,
};
use super::work::{
    eq_const_canonical, eval_pair_one_metered, eval_pair_zero, hull_construction_work,
    pair_const_words, point_words, poly_words, preflight_input_poly, reserve_model_arithmetic,
    reserve_model_baseline, term_words,
};

/// One time piece of a piecewise-polynomial admissible primal path witness.
#[derive(Clone, Debug)]
pub struct PrimalPiece {
    /// Right physical endpoint of this piece.
    pub stop: BigRational,
    /// Trajectory polynomial `r(u) = (x(u), y(u))` on `u in [0, 1]`.
    pub path: PolyPair,
    /// Polynomial upper envelopes `U_i(u)` certifying `r'(u)^T S_i r'(u) / m_i(r(u)) <= U_i(u)`.
    pub term_upper: Vec<RatPoly>,
    /// Sign certificates for forward monotonicity `r'_1(u) >= 0`, `r'_2(u) >= 0`.
    pub rate_evidence: [SignEvidence; 2],
    /// Sign certificates for every half-space of this piece's active slab
    /// convex hull (`model.first` before `cut`, `model.second` from `cut`
    /// onward), in the exact order returned by
    /// [`crate::model::convex_hull_halfspaces`].
    pub hull_evidence: Vec<SignEvidence>,
    /// Strict positivity certificates `m_i(r(u)) > 0` for each term.
    pub mass_pos_evidence: Vec<SignEvidence>,
    /// Nonnegativity certificates `U_i(u) * m_i(r(u)) - r'(u)^T S_i r'(u) >= 0` for each term.
    pub upper_evidence: Vec<SignEvidence>,
}

impl PartialEq for PrimalPiece {
    fn eq(&self, other: &Self) -> bool {
        eq_rational_safe(&self.stop, &other.stop)
            && self.path == other.path
            && self.term_upper == other.term_upper
            && self.rate_evidence == other.rate_evidence
            && self.hull_evidence == other.hull_evidence
            && self.mass_pos_evidence == other.mass_pos_evidence
            && self.upper_evidence == other.upper_evidence
    }
}

impl Eq for PrimalPiece {}

/// Complete piecewise-polynomial admissible primal witness for a [`SlabModel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrimalPathWitness {
    /// Piece index where `r_cut(0)` meets `conv(model.touch)` at `model.contact`.
    pub cut: usize,
    /// Ordered trajectory pieces covering `[0, model.horizon]`.
    pub pieces: Vec<PrimalPiece>,
}

/// Exact certified upper bound produced only by [`verify_primal_path`].
#[derive(Clone, Debug)]
pub struct CertifiedUpperBound {
    model_id: CanonicalId,
    action: BigRational,
    contact_point: Point2,
    sign_checks: usize,
}

impl PartialEq for CertifiedUpperBound {
    fn eq(&self, other: &Self) -> bool {
        self.model_id == other.model_id
            && self.sign_checks == other.sign_checks
            && eq_canonical_rational(&self.action, &other.action)
            && eq_canonical_rational(&self.contact_point.x, &other.contact_point.x)
            && eq_canonical_rational(&self.contact_point.y, &other.contact_point.y)
    }
}

impl Eq for CertifiedUpperBound {}

impl CertifiedUpperBound {
    /// Canonical identity of the bound [`SlabModel`].
    pub fn model_id(&self) -> &CanonicalId {
        &self.model_id
    }

    /// Exact rational upper bound on the action of the certified admissible
    /// witness, and therefore on the infimum over admissible forward paths of `model`.
    pub fn action(&self) -> &BigRational {
        &self.action
    }

    /// Exact rational contact point `r(contact) in conv(model.touch)`.
    pub fn contact_point(&self) -> &Point2 {
        &self.contact_point
    }

    /// Number of polynomial sign obligations discharged, equal ones included.
    pub fn sign_checks(&self) -> usize {
        self.sign_checks
    }
}

/// Why [`verify_primal_path`] refused a primal witness.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PrimalRefusal {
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
    #[error("start point r_0(0) does not equal model.start")]
    StartMismatch,
    #[error("finish point r_last(1) does not equal model.finish")]
    FinishMismatch,
    #[error("trajectory discontinuity at cut {cut}")]
    SeamDiscontinuity { cut: usize },
    #[error("contact point r(contact) lies outside conv(model.touch)")]
    ContactOutsideGuard,
    #[error("piece {piece} half-space evidence count {actual} != expected {expected}")]
    HullEvidenceCountMismatch {
        piece: usize,
        expected: usize,
        actual: usize,
    },
    #[error("piece {piece} term envelope/evidence count mismatch")]
    TermCountMismatch { piece: usize },
    #[error("piece {piece} stop time is not a canonical rational: {error:?}")]
    InvalidStopRational { piece: usize, error: RationalError },
    #[error("piece {piece} input `{field}` rejected before arithmetic: {error:?}")]
    InvalidInputPoly {
        piece: usize,
        field: &'static str,
        error: PolyInputError,
    },
    #[error("piece {piece} forward rate coord {coord} failed clear-denom: {error:?}")]
    RateClearDenom {
        piece: usize,
        coord: usize,
        error: ClearDenomError,
    },
    #[error("piece {piece} forward rate coord {coord} refused by unit_sign: {refusal:?}")]
    RateSignRefused {
        piece: usize,
        coord: usize,
        refusal: SignRefusal,
    },
    #[error("piece {piece} hull constraint {halfspace} failed clear-denom: {error:?}")]
    HullClearDenom {
        piece: usize,
        halfspace: usize,
        error: ClearDenomError,
    },
    #[error("piece {piece} hull constraint {halfspace} refused by unit_sign: {refusal:?}")]
    HullSignRefused {
        piece: usize,
        halfspace: usize,
        refusal: SignRefusal,
    },
    #[error("piece {piece} term {term} mass positivity failed clear-denom: {error:?}")]
    MassClearDenom {
        piece: usize,
        term: usize,
        error: ClearDenomError,
    },
    #[error("piece {piece} term {term} mass positivity refused by unit_sign: {refusal:?}")]
    MassSignRefused {
        piece: usize,
        term: usize,
        refusal: SignRefusal,
    },
    #[error("piece {piece} term {term} upper envelope failed clear-denom: {error:?}")]
    UpperClearDenom {
        piece: usize,
        term: usize,
        error: ClearDenomError,
    },
    #[error("piece {piece} term {term} upper envelope refused by unit_sign: {refusal:?}")]
    UpperSignRefused {
        piece: usize,
        term: usize,
        refusal: SignRefusal,
    },
}

/// Replays a [`PrimalPathWitness`] against `model` under `budget`.
///
/// Acceptance certifies admissibility (endpoints, seam continuity, guard contact,
/// forward rates `r' >= 0`, state containment in `conv(K_1)` and `conv(K_2)`)
/// and an exact rational upper bound on the trajectory's action.
///
/// # Refusal precedence
/// Preflight runs before invoking `verify_unit_sign` or `verify_weighted_unit_sign`:
/// - For [`SignEvidence::Subdivision`], constant-time shape/cap checks (including
///   `LeafCount`) and per-leaf depth checks precede identity or earlier-leaf index
///   refusals from `verify_unit_sign`.
/// - For [`SignEvidence::Weighted`], preflight bills the fixed header (8 read words),
///   the `root` slice, and the `terms` slice strictly before inspecting their
///   contents, so a tight read-word budget can return [`PrimalRefusal::Budget`]
///   before a typed `ClaimShape`, `Offset`, `Weight`, `Scale`, or `ProductDegreeCap`
///   refusal; once funded, preflight matches the refusal priority order of
///   `verify_weighted_unit_sign`.
///
/// # Stack usage
/// Inherits the `navier_arith::unit_sign` kernel's stack footprint (measured at
/// roughly 330 KiB optimized and 460 KiB unoptimized on aarch64); callers running
/// on custom worker threads should provision at least 1 MiB of stack.
pub fn verify_primal_path(
    model: &SlabModel,
    witness: &PrimalPathWitness,
    budget: WorkBudget,
) -> Checked<CertifiedUpperBound, Infallible, Infallible, PrimalRefusal> {
    let mut meter = WorkMeter::new(budget);
    let outcome = verify_primal_path_inner(model, witness, &mut meter);
    let verdict = match outcome {
        Ok(bound) => Verdict::Certified(bound),
        Err(refusal) => Verdict::Refused(refusal),
    };
    Checked::new(verdict, meter.used())
}

fn preflight_primal_poly(
    poly: &RatPoly,
    piece: usize,
    field: &'static str,
    meter: &mut WorkMeter,
) -> Result<(), PrimalRefusal> {
    match preflight_input_poly(poly, meter) {
        Ok(()) => Ok(()),
        Err(Ok(b)) => Err(PrimalRefusal::Budget(b)),
        Err(Err(error)) => Err(PrimalRefusal::InvalidInputPoly {
            piece,
            field,
            error,
        }),
    }
}

fn verify_primal_path_inner(
    model: &SlabModel,
    witness: &PrimalPathWitness,
    meter: &mut WorkMeter,
) -> Result<CertifiedUpperBound, PrimalRefusal> {
    let n_pieces = witness.pieces.len();
    reserve_model_baseline(model, n_pieces, meter).map_err(PrimalRefusal::Budget)?;

    if witness.cut == 0 || witness.cut >= n_pieces {
        return Err(PrimalRefusal::InvalidCut {
            cut: witness.cut,
            pieces: n_pieces,
        });
    }

    // Enforce the 16 KiB model identity cap BEFORE walking nested term-vertex
    // pairs or charging multi-limb GCD reservations.
    model.check_identity_byte_cap()?;
    reserve_model_arithmetic(model, meter).map_err(PrimalRefusal::Budget)?;

    model.validate()?;
    let model_id = model.canonical_id_validated()?;

    // Charge slab hull sorting, cross-product, and half-space construction work
    // BEFORE building either slab hull.
    let slab_hull_words =
        hull_construction_work(&model.first).saturating_add(hull_construction_work(&model.second));
    meter
        .charge_read_words(slab_hull_words)
        .map_err(PrimalRefusal::Budget)?;

    let first_hs =
        convex_hull_halfspaces_validated(&model.first).expect("validated model.first is non-empty");
    let second_hs = convex_hull_halfspaces_validated(&model.second)
        .expect("validated model.second is non-empty");
    let n_terms = model.terms.len();

    // Check counts and degrees in O(1), charge baseline + quadratic mul cost, then
    // charge extra limb words incrementally before any GCD or polynomial product.
    let mut times = Vec::with_capacity(n_pieces + 1);
    times.push(BigRational::zero());
    for (j, piece) in witness.pieces.iter().enumerate() {
        let hs_list = if j < witness.cut {
            &first_hs
        } else {
            &second_hs
        };
        if piece.hull_evidence.len() != hs_list.len() {
            return Err(PrimalRefusal::HullEvidenceCountMismatch {
                piece: j,
                expected: hs_list.len(),
                actual: piece.hull_evidence.len(),
            });
        }
        if piece.term_upper.len() != n_terms
            || piece.mass_pos_evidence.len() != n_terms
            || piece.upper_evidence.len() != n_terms
        {
            return Err(PrimalRefusal::TermCountMismatch { piece: j });
        }

        let prev_time = times.last().expect("times non-empty");
        let cmp_w = rational_words(&piece.stop).saturating_add(rational_words(prev_time));
        meter
            .charge_read_words(
                rational_gcd_work(&piece.stop).saturating_add(cmp_w.saturating_mul(cmp_w)),
            )
            .map_err(PrimalRefusal::Budget)?;
        validate_rational(&piece.stop)
            .map_err(|error| PrimalRefusal::InvalidStopRational { piece: j, error })?;
        if !cmp_canonical_rational(&piece.stop, prev_time).is_gt() {
            return Err(PrimalRefusal::NonIncreasingStop { piece: j });
        }
        times.push(piece.stop.clone());

        let mut path_len = 0u64;
        for coord in &piece.path {
            preflight_primal_poly(coord, j, "path", meter)?;
            path_len = path_len.saturating_add(coord.len() as u64);
        }
        for u_poly in &piece.term_upper {
            preflight_primal_poly(u_poly, j, "term_upper", meter)?;
            let u_len = u_poly.len() as u64;
            let mul_words = u_len
                .saturating_mul(path_len.max(1))
                .saturating_add(path_len.saturating_mul(path_len));
            meter
                .charge_read_words(mul_words)
                .map_err(PrimalRefusal::Budget)?;
        }
    }
    if !eq_canonical_rational(&times[witness.cut], &model.contact) {
        return Err(PrimalRefusal::ContactTimeMismatch);
    }
    if !eq_canonical_rational(&times[n_pieces], &model.horizon) {
        return Err(PrimalRefusal::HorizonTimeMismatch);
    }

    // Charge endpoint, seam, and guard-contact evaluation work BEFORE cloning
    // or evaluating any rational polynomial coefficients. Evaluations at `u = 0`
    // borrow the constant term directly; evaluations at `u = 1` meter every
    // coefficient addition using the live accumulator width.
    let start_eval_words =
        pair_const_words(&witness.pieces[0].path).saturating_add(point_words(&model.start));
    meter
        .charge_read_words(start_eval_words)
        .map_err(PrimalRefusal::Budget)?;
    if !eq_const_canonical(&witness.pieces[0].path[0], &model.start.x)
        || !eq_const_canonical(&witness.pieces[0].path[1], &model.start.y)
    {
        return Err(PrimalRefusal::StartMismatch);
    }
    let finish_pt = eval_pair_one_metered(&witness.pieces[n_pieces - 1].path, |w| {
        meter.charge_read_words(w)
    })
    .map_err(PrimalRefusal::Budget)?;
    let finish_cmp_words = point_words(&finish_pt).saturating_add(point_words(&model.finish));
    meter
        .charge_read_words(finish_cmp_words)
        .map_err(PrimalRefusal::Budget)?;
    if !eq_canonical_rational(&finish_pt.x, &model.finish.x)
        || !eq_canonical_rational(&finish_pt.y, &model.finish.y)
    {
        return Err(PrimalRefusal::FinishMismatch);
    }
    for j in 1..n_pieces {
        let left =
            eval_pair_one_metered(&witness.pieces[j - 1].path, |w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
        let seam_cmp_words =
            point_words(&left).saturating_add(pair_const_words(&witness.pieces[j].path));
        meter
            .charge_read_words(seam_cmp_words)
            .map_err(PrimalRefusal::Budget)?;
        if !eq_const_canonical(&witness.pieces[j].path[0], &left.x)
            || !eq_const_canonical(&witness.pieces[j].path[1], &left.y)
        {
            return Err(PrimalRefusal::SeamDiscontinuity { cut: j });
        }
    }
    let contact_words = pair_const_words(&witness.pieces[witness.cut].path);
    let guard_hull_words = contact_words.saturating_add(hull_construction_work(&model.touch));
    meter
        .charge_read_words(guard_hull_words)
        .map_err(PrimalRefusal::Budget)?;
    let contact_point = eval_pair_zero(&witness.pieces[witness.cut].path);
    let touch_hs =
        convex_hull_halfspaces_validated(&model.touch).expect("validated model.touch is non-empty");
    for hs in &touch_hs {
        let hs_op_w = point_words(&hs.normal)
            .saturating_add(rational_words(&hs.offset))
            .saturating_add(contact_words);
        meter
            .charge_read_words(hs_op_w.saturating_mul(hs_op_w))
            .map_err(PrimalRefusal::Budget)?;
        if hs.slack(&contact_point).is_negative() {
            return Err(PrimalRefusal::ContactOutsideGuard);
        }
    }

    let mut sign_checks = 0usize;
    let mut accepted = AcceptedSigns::default();
    let mut total_action = BigRational::zero();

    for (j, piece) in witness.pieces.iter().enumerate() {
        let hs_list = if j < witness.cut {
            &first_hs
        } else {
            &second_hs
        };

        // 1. Forward monotonicity: r'_1(u) >= 0, r'_2(u) >= 0.
        let mut dr = [RatPoly::zero(), RatPoly::zero()];
        for (coord, dr_coord) in dr.iter_mut().enumerate() {
            reserve_replay_round(
                meter,
                UnitSignClaim::Nonnegative,
                &piece.rate_evidence[coord],
            )
            .map_err(|err| match err {
                Ok(b) => PrimalRefusal::Budget(b),
                Err(refusal) => PrimalRefusal::RateSignRefused {
                    piece: j,
                    coord,
                    refusal,
                },
            })?;
            *dr_coord = piece.path[coord]
                .derivative_metered(|w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
            match replay_sign_reserved(
                meter,
                &mut accepted,
                UnitSignClaim::Nonnegative,
                dr_coord,
                &piece.rate_evidence[coord],
            ) {
                Ok(Ok(())) => sign_checks += 1,
                Ok(Err(refusal)) => {
                    return Err(PrimalRefusal::RateSignRefused {
                        piece: j,
                        coord,
                        refusal,
                    });
                }
                Err(Ok(b)) => return Err(PrimalRefusal::Budget(b)),
                Err(Err(error)) => {
                    return Err(PrimalRefusal::RateClearDenom {
                        piece: j,
                        coord,
                        error,
                    });
                }
            }
        }

        // 2. Convex hull containment: offset - normal . r(u) >= 0 for each edge.
        for (h_idx, hs) in hs_list.iter().enumerate() {
            reserve_replay_round(
                meter,
                UnitSignClaim::Nonnegative,
                &piece.hull_evidence[h_idx],
            )
            .map_err(|err| match err {
                Ok(b) => PrimalRefusal::Budget(b),
                Err(refusal) => PrimalRefusal::HullSignRefused {
                    piece: j,
                    halfspace: h_idx,
                    refusal,
                },
            })?;
            let slack = hs
                .slack_along_metered(&piece.path, |w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
            match replay_sign_reserved(
                meter,
                &mut accepted,
                UnitSignClaim::Nonnegative,
                &slack,
                &piece.hull_evidence[h_idx],
            ) {
                Ok(Ok(())) => sign_checks += 1,
                Ok(Err(refusal)) => {
                    return Err(PrimalRefusal::HullSignRefused {
                        piece: j,
                        halfspace: h_idx,
                        refusal,
                    });
                }
                Err(Ok(b)) => return Err(PrimalRefusal::Budget(b)),
                Err(Err(error)) => {
                    return Err(PrimalRefusal::HullClearDenom {
                        piece: j,
                        halfspace: h_idx,
                        error,
                    });
                }
            }
        }

        // 3. Per-term mass positivity and action envelope:
        //    m_i(r(u)) > 0 and U_i(u) * m_i(r(u)) - dr^T S_i dr >= 0.
        let dur_sub_w = rational_words(&times[j + 1]).saturating_add(rational_words(&times[j]));
        meter
            .charge_read_words(dur_sub_w.saturating_mul(dur_sub_w))
            .map_err(PrimalRefusal::Budget)?;
        let duration = &times[j + 1] - &times[j];
        let dr_words = poly_words(&dr[0]).saturating_add(poly_words(&dr[1]));
        for (t_idx, term) in model.terms.iter().enumerate() {
            reserve_replay_round(
                meter,
                UnitSignClaim::Positive,
                &piece.mass_pos_evidence[t_idx],
            )
            .map_err(|err| match err {
                Ok(b) => PrimalRefusal::Budget(b),
                Err(refusal) => PrimalRefusal::MassSignRefused {
                    piece: j,
                    term: t_idx,
                    refusal,
                },
            })?;
            let mass_poly = term
                .mass_along_metered(&piece.path, |w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
            match replay_sign_reserved(
                meter,
                &mut accepted,
                UnitSignClaim::Positive,
                &mass_poly,
                &piece.mass_pos_evidence[t_idx],
            ) {
                Ok(Ok(())) => sign_checks += 1,
                Ok(Err(refusal)) => {
                    return Err(PrimalRefusal::MassSignRefused {
                        piece: j,
                        term: t_idx,
                        refusal,
                    });
                }
                Err(Ok(b)) => return Err(PrimalRefusal::Budget(b)),
                Err(Err(error)) => {
                    return Err(PrimalRefusal::MassClearDenom {
                        piece: j,
                        term: t_idx,
                        error,
                    });
                }
            }

            // Reserve the upper-gap round and meter every polynomial product,
            // scaling, and evolving coefficient addition live before executing it.
            reserve_replay_round(
                meter,
                UnitSignClaim::Nonnegative,
                &piece.upper_evidence[t_idx],
            )
            .map_err(|err| match err {
                Ok(b) => PrimalRefusal::Budget(b),
                Err(refusal) => PrimalRefusal::UpperSignRefused {
                    piece: j,
                    term: t_idx,
                    refusal,
                },
            })?;
            let u_poly = &piece.term_upper[t_idx];
            let u_words = poly_words(u_poly);
            let m_words = poly_words(&mass_poly);
            let um_w = u_words.saturating_add(m_words);
            let t_dr_w = term_words(term).saturating_add(dr_words);
            let mul_work = um_w
                .saturating_mul(um_w)
                .saturating_add(t_dr_w.saturating_mul(t_dr_w));
            meter
                .charge_read_words(mul_work)
                .map_err(PrimalRefusal::Budget)?;

            let dr_quad = term
                .quad_metered(&dr, |w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
            let u_times_m = u_poly
                .mul_metered(&mass_poly, |w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
            let upper_gap = u_times_m
                .sub_metered(&dr_quad, |w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
            match replay_sign_reserved(
                meter,
                &mut accepted,
                UnitSignClaim::Nonnegative,
                &upper_gap,
                &piece.upper_evidence[t_idx],
            ) {
                Ok(Ok(())) => sign_checks += 1,
                Ok(Err(refusal)) => {
                    return Err(PrimalRefusal::UpperSignRefused {
                        piece: j,
                        term: t_idx,
                        refusal,
                    });
                }
                Err(Ok(b)) => return Err(PrimalRefusal::Budget(b)),
                Err(Err(error)) => {
                    return Err(PrimalRefusal::UpperClearDenom {
                        piece: j,
                        term: t_idx,
                        error,
                    });
                }
            }

            let u_mean = u_poly
                .mean_metered(|w| meter.charge_read_words(w))
                .map_err(PrimalRefusal::Budget)?;
            let acc_w = rational_words(&total_action);
            let inc_w = rational_words(&duration).saturating_add(rational_words(&u_mean));
            // Reserve quadratic rational division, product, and GCD reduction
            // work BEFORE updating `total_action`.
            let acc_work = acc_w
                .saturating_mul(inc_w)
                .saturating_add(inc_w.saturating_mul(inc_w))
                .saturating_add(acc_w.saturating_mul(acc_w));
            meter
                .charge_read_words(acc_work)
                .map_err(PrimalRefusal::Budget)?;
            total_action += u_mean / &duration;
        }
    }

    Ok(CertifiedUpperBound {
        model_id,
        action: total_action,
        contact_point,
        sign_checks,
    })
}
