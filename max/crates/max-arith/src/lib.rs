//! Pure `no_std`, unsafe-free, zero-dependency exact bounded arithmetic kernels.
//!
//! Extractable arithmetic for Max's offline certificate verifiers:
//!
//! - [`rational`]: normalized exact signed rationals over bounded `i128` words
//!   with overflow-checked operations.
//! - [`quadratic`]: overflow-checked signed inner products, symmetric 2x2
//!   positive-semidefinite/positive-definite predicates, and rank-one gain
//!   slack checks.
//! - [`orbit_box`]: deterministic verification of rational nonnegative
//!   invariant-box orbit certificates (`A u <= u`, `0 < alpha <= A_ii`).
//! - [`dyadic`]: interpolation, row divisibility and onset. [`dyadic_minor`]: minor budgets.
//! - [`four_log`]: saturated rank-two descent and weighted height certificates.
//! - [`four_log_span`]: rational plane membership for saturated four-log certificates.
//! - [`modular_residue`]: denominator-cleared finite modular residue invariant
//!   verification for coupled multi-base exponential polynomials.
//! - [`coupled_cone`]: relational invariant-triangle and binary integer-offset
//!   sector verifiers for noncommuting and single-base discrete returns.
//! - [`quotient_lmi`]: fixed-degree ordered-root quotient ring `Z[T]/(m(T))`,
//!   unrolled 3x3 determinant, 2x2 PSD block checks, 4x4 congruence compression,
//!   tight division-free Bareiss clearing, Horner interval positivity, and
//!   ordered-domain 4x4 `L D L^T` PSD verifiers.
//! - [`prefix`], [`prefix_split`], [`fragment`], [`rolling`] and [`backtrack`]: adaptive prefix search.
//! - [`root_oracle`]: division-free degree-`<= 8` cleared unnormalized integer
//!   Bernstein sign oracles (open and closed bracket), positive-scaled signed
//!   PRS Tarski queries (supporting non-squarefree moduli and terminal common
//!   factors), sealed isolated-root sign certification, 4x4 Hermite/Bezoutian
//!   congruence inertia checks, endpoint-corrected open-interval Hermite Tarski
//!   queries, and three-query distinct-root sign-partition counters.
//! - [`diophantine_reduce`]: integer Dujella-Petho and Bezout scalar reduction,
//!   3x3 adjugate lattice separation, pure-integer `U256`/`U384` 3x3
//!   modular-lattice box exclusion, fifth- and sixth-exponent power bounds,
//!   `r = 4` five-prime closure-budget and short-relation height-transfer
//!   verifiers, modular right-inverse rank checks, and sparse ramified `p`-adic
//!   log-tail minima.
//! - [`amgm_sonc`]: fixed-stack integer-weight Cauchy AM-GM / SONC circuit atom
//!   and unit-interval Handelman/Bernstein certificate verifiers (zero roots,
//!   `exp`, or `log`).
//! - [`eisenstein_pell`]: Eisenstein ramified `p`-adic quotient specs, exact
//!   ramified log cutoffs and extended-log lower envelopes, integral Pell
//!   pair-ring arithmetic, division-free CF fundamental-unit checks, `U256`
//!   Brahmagupta orbit checks, smoothness/minimality checks, and H1c three-log
//!   relation elimination.
//! - [`terminal`]: least common denominators of cleared terminal equations.
//! - [`wide_uint`]: monomorphic, division-free fixed-limb `U256`/`S256` and
//!   `U384`/`S384` exact arithmetic for 256-bit and 384-bit lattice and Pell checks.

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

/// Three-valued verdict distinguishing verified acceptance, mathematical
/// rejection, and arithmetic-width or verifier-budget exhaustion.
///
/// Only `Accept` may trigger soundness theorems; `Overflow` never implies
/// nonexistence of a certificate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CertVerdict<T> {
    /// Certificate invariants verified exactly.
    Accept(T),
    /// Certificate is mathematically invalid or malformed.
    Reject,
    /// Exact integer arithmetic exceeded checked capacity, or an explicit
    /// verifier work/scan budget was exhausted.
    Overflow,
}

pub mod amgm_sonc;
pub mod axial;
pub mod axial_residual;
pub mod backtrack;
pub mod coupled_cone;
pub mod diophantine_reduce;
pub mod dyadic;
pub mod dyadic_minor;
pub mod eisenstein_pell;
pub mod facet;
pub mod four_log;
pub mod four_log_span;
pub mod fragment;
pub mod mirror;
pub mod modular_residue;
pub mod motzkin;
pub mod octahedral;
pub mod orbit_box;
pub mod prefix;
pub mod prefix_split;
pub mod quadratic;
pub mod quartet;
pub mod quotient_lmi;
pub mod rational;
pub mod rolling;
pub mod root_oracle;
/// For a common cap in three-dimensional real space through degree two,
/// use [`is_pd_2x2_i64`] with `(3r, 3rb, r − 2b)` in one exact positive
/// unit. The physical radii are 1 and 0 < r ≤ 1. On both shells the
/// projection x of each active unit direction onto the same unit axis
/// must lie in [−1, b] with 0 ≤ b ≤ 1. Weights are nonnegative and
/// sum to one across both shells.
/// True excludes every mass split. False permits a projected rule
/// through degree two, including contact. Never round the entries.
///
/// ```
/// use max_arith::is_pd_2x2_i64;
///
/// // b = 1/5. At r = 5/11 the block is singular in units of 1/55.
/// assert!(!is_pd_2x2_i64(75, 15, 3));
/// // At r = 1/2 the same cutoff is excluded, in units of 1/10.
/// assert!(is_pd_2x2_i64(15, 3, 1));
/// ```
pub mod strip;
pub mod terminal;
pub mod wide_uint;

pub use amgm_sonc::{
    AmgmAtom, MAX_AMGM_OUTER, MAX_AMGM_VARS, MAX_HANDELMAN_DEG, MAX_REPEATED_SONC_DEG,
    MAX_REPEATED_SONC_TERMS, RepeatedSoncTerm, verify_amgm_atom, verify_handelman_unit_interval,
    verify_log_convex_separator, verify_repeated_sonc_univar,
};
pub use axial::{AxialBracket, AxialCell, AxialError, AxialRange};
pub use axial_residual::{AxialResidual, AxialVerdict};
pub use backtrack::{plan_backtrack, plan_backtrack_root};
pub use coupled_cone::{
    CoupledConeError, VerifiedOffsetSectors, VerifiedTriangle2, verify_binary_offset_sectors,
    verify_symmetric_triangle,
};
pub use diophantine_reduce::{
    FivePrimeR4BudgetWitness, HomBezoutWitness, InhomDpWitness, PrincipalUnitRatioWitnessU256,
    PrincipalUnitRatioWitnessU384, VerifiedFivePrimeR4Closure, VerifiedLatticeBound3,
    VerifiedModularBox3, VerifiedModularBox3U256, VerifiedModularBox3U384,
    VerifiedPrincipalUnitCutoff3U256, VerifiedPrincipalUnitCutoff3U384, VerifiedPrincipalUnitU256,
    VerifiedPrincipalUnitU384, VerifiedShortRelationTransfer, adjugate_3x3, min_ramified_log_tail,
    verify_adjugate_lattice_3x3, verify_e_power_bound, verify_f_power_bound_6prime,
    verify_five_prime_r4_closure_budget, verify_hom_bezout, verify_inhom_dp,
    verify_modular_lattice_box_3x3, verify_modular_lattice_box_3x3_u256,
    verify_modular_lattice_box_3x3_u384, verify_modular_right_inverse_3x3,
    verify_principal_unit_box_cutoff_3x3_u256, verify_principal_unit_box_cutoff_3x3_u384,
    verify_principal_unit_group_ratio_u256, verify_principal_unit_group_ratio_u384,
    verify_short_relation_height_transfer,
};
pub use dyadic::{
    DyadicProjection, DyadicRows, VerifiedDyadicProjection, VerifiedDyadicThreshold, binary_dot,
    dyadic_jet_onset, verify_binary_inverse, verify_dyadic_projection, verify_dyadic_row,
    verify_dyadic_row_parity, verify_dyadic_threshold,
};
pub use dyadic_minor::{DyadicMinors, MinorLoss};
pub use eisenstein_pell::{
    EliminatedTwoLogHeights, MAX_EISENSTEIN_DEGREE, MAX_PELL_CF_PERIOD, MAX_PELL_ORBIT_STEPS,
    PellPair, PellPairU256, VerifiedEisensteinQuotient, exact_ramified_log_cutoff,
    extended_log_lower_envelope, pell_pair_mul, verify_eisenstein_spec,
    verify_h1c_relation_reduction, verify_pell_cf_fundamental_u128,
    verify_pell_fundamental_plus_one, verify_pell_norm_plus_one, verify_pell_orbit_u256,
    verify_s_smooth_u128,
};
pub use four_log::{
    FourLogBudget, FourLogTerms, FourLogWitness, ReducedFourLogPlane, VerifiedFourLogDescent,
    VerifiedFourLogIdentity, VerifiedFourLogPlane, verify_four_log_descent,
    verify_four_log_identity, verify_four_log_plane, verify_four_log_reduction,
};
pub use four_log_span::{VerifiedFourLogSpan, verify_four_log_span};
pub use fragment::{FragmentQuery, plan_fragment};
pub use mirror::{MirrorError, MirrorPair, verify_mirror_arc};
pub use modular_residue::{
    MAX_MODULUS, ModularGapSpec, ModularResidueError, VerifiedModularGap, residue_distance,
    verify_cleared_square_bound, verify_modular_gap,
};
pub use motzkin::{MotzkinMoments, MotzkinVerdict};
pub use octahedral::{OctahedralError, OctahedralRule, verify_octahedral};
pub use orbit_box::{OrbitBoxError, VerifiedOrbitBox, verify_orbit_box};
pub use prefix::{PrefixDemand, PrefixError, PrefixStep};
pub use prefix_split::{PrefixSplit, ReplyOrder, SplitError, WeightedWord};
pub use quadratic::{
    checked_dot_i64, checked_dot_rational, gain_slack_nonneg, is_pd_2x2, is_pd_2x2_i64, is_psd_2x2,
};
pub use quartet::{QuartetError, QuartetTerm, verify_quartet};
pub use quotient_lmi::{
    BareissTightClearing, FacialReductionKind, FacialReductionStep4, MAX_FR_DIRS,
    ModularBareissCert4, QuotElem, QuotientModulus, RootBracket, VerifiedFacialReduction4,
    VerifiedModularBareiss4, det3_i128, eval_cleared_modulus, eval_horner_interval_pos,
    is_canonical_elem, psd2_i128, quotient_add, quotient_mul, quotient_sub,
    verify_bareiss_tight_clearing, verify_common_factor_zero, verify_compression_4x4,
    verify_domain_ldl_psd_4x4, verify_facial_reduction_step_4x4, verify_ldl_psd_4x4,
    verify_modular_bareiss_ldl_4x4, verify_ordered_root_bracket, verify_sign_change_root_bracket,
    verify_trace_pairing_4x4,
};
pub use rational::Rational;
pub use rolling::{RollingError, verify_rolling_schedule};
pub use root_oracle::{
    BernsteinCoeffs, BoundedPoly, HermiteCongruence4, HermiteLocalizedCert4, HermiteTarskiCert4,
    MAX_CONV_DEG, MAX_ORACLE_DEG, MAX_PRS_LEN, MAX_PRS_STEPS, OracleBracket, POLY_SLOTS, RootSign,
    RootSignCounts, SignedPrsCert, SignedPrsStep, VerifiedIsolatedRoot, VerifiedRootSignCounts,
    combine_tarski_root_counts, compute_bernstein_coeffs, eval_cleared_poly, hermite_matrix_4x4,
    verify_bernstein_closed_neg, verify_bernstein_closed_pos, verify_bernstein_open_neg,
    verify_bernstein_open_pos, verify_bernstein_root_sign, verify_hermite_congruence_4x4,
    verify_hermite_localized_sign_4x4, verify_hermite_open_root_counts_4x4,
    verify_hermite_open_tarski_4x4, verify_isolated_root_prs, verify_prs_root_sign,
    verify_prs_tarski_query,
};
pub use strip::{
    LegendreNode, RadialVerdict, StripVerdict, quartic_sextic_strip, radial_strip,
    spectral_buffered_node, spectral_gap_node, spectral_residual_weight, three_layer_strip,
};
pub use terminal::{TerminalWitness, VerifiedTerminalDenominator, verify_terminal_denominator};
pub use wide_uint::{S256, S384, U256, U384};
