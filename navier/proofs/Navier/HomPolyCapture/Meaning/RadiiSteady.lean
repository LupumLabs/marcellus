import Mathlib
import Navier.HomPolyCapture.ArithRefinement
import Navier.BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses
import Navier.WienerRegularityMirrorHypotheses

/-!
# Decoded Radii-Polynomial Meaning Layer and Steady 3D Navier-Stokes Closure

Implements the layered contract connecting exact fixed-width / mirror radii-polynomial
checkers to steady forced 3D periodic Navier-Stokes classical `C^{1,2}` existence and
local uniqueness:

1. **Data and canonical rational predicate (`RadiiData`, `RadiiRatPredicate`):**
   A route-independent specification of decoded bounds `(Y, Z1, Z2, r)` with explicit
   nonnegativity and strict radius positivity.
2. **Dual sibling refinements:**
   - Aeneas route: `hom_poly.kernel.check_radii_polynomial_contraction` -> `RadiiRatPredicate`,
     plus execution completeness on safe fixed-width inputs and explicit ABI refusal divergence
     at `grid_shift = 129`.
   - Total `Nat` mirror route: `radiiContractionMirror ... = true <-> RadiiRatPredicate ...`,
     keeping Rust, Charon, and Aeneas outside the PDE theorem's trusted base.
3. **Named explicit premise record (`SteadyPremises`) and route-agnostic meaning:**
   Packages `injective`, `residual`, `linearDefect`, and `quadratic` as named `Prop` fields
   above `RadiiArithmetic`, with abstract `steady_meaning`, concrete `steady_ns_meaning`,
   and thin compatibility wrappers for both routes.
4. **Completeness and resource contract:**
   Constructive outward-rounding completeness on robust dyadic witnesses and the explicit
   `3 * b + 2` intermediate bit-width bound for `radiiContractionMirror`.
5. **Unconditional nonzero forced 3D steady Navier-Stokes classical `C^{1,2}` closure:**
   Constructs a concrete 2-mode non-shear base velocity `twoModeBaseState` (`‖uBar‖ = 1/8`,
   `lerayConvOp uBar uBar ≠ 0`) and nonzero forcing `twoModeForcing`, discharges all four
   fields of `SteadyPremises` without residual analytic hypotheses, and certifies a unique
   nonzero classical `C^{1,2}` solution (`1/16 ≤ ‖uStar‖`, `uStar ≠ 0`) through both the
   Lean `Nat` mirror (`decide`) and the Aeneas-extracted Rust kernel.
-/

set_option autoImplicit false

namespace Navier.HomPolyCapture.Meaning.RadiiSteady

open Aeneas Aeneas.Std NavierHomPolyCapture
open Navier.BanachRadiiPolynomialBridge
open Navier.ForcedNavierStokesDuhamelBridge
open Navier.FourierClassicalSynthesisHypotheses
open Navier.WienerRegularityMirrorHypotheses (radiiContractionMirror)
open scoped Real

/-! ## 1. Data, Decoding, and Canonical Rational Predicate -/

/-- Decoded radii-polynomial parameters over a scalar ring `α`. -/
structure RadiiData (α : Type*) where
  Y : α
  Z1 : α
  Z2 : α
  r : α

/-- Cast decoded rational radii data into `ℝ`. -/
def castRadiiData (q : RadiiData ℚ) : RadiiData ℝ where
  Y := (q.Y : ℝ)
  Z1 := (q.Z1 : ℝ)
  Z2 := (q.Z2 : ℝ)
  r := (q.r : ℝ)

/-- Exact dyadic decoding of `Nat` radii parameters at shift `G` (`x / 2^G`). -/
def decodeRadiiNat (y z1 z2 r G : ℕ) : RadiiData ℚ where
  Y := (y : ℚ) / (2 ^ G : ℚ)
  Z1 := (z1 : ℚ) / (2 ^ G : ℚ)
  Z2 := (z2 : ℚ) / (2 ^ G : ℚ)
  r := (r : ℚ) / (2 ^ G : ℚ)

/-- Exact dyadic decoding of fixed-width `U128`/`U32` Aeneas inputs. -/
def decodeRadiiU128 (y z1 z2 r : U128) (grid_shift : U32) : RadiiData ℚ :=
  decodeRadiiNat y.val z1.val z2.val r.val grid_shift.val

/-- Canonical route-independent rational radii-polynomial specification. -/
structure RadiiRatPredicate (q : RadiiData ℚ) : Prop where
  Y_nonneg : 0 ≤ q.Y
  Z1_nonneg : 0 ≤ q.Z1
  Z2_nonneg : 0 ≤ q.Z2
  r_pos : 0 < q.r
  self_map : q.Y + q.Z1 * q.r + q.Z2 * q.r ^ 2 ≤ q.r
  contraction : q.Z1 + 2 * q.Z2 * q.r < 1

/-- Real interpretation of the decoded radii-polynomial predicate. -/
structure RadiiArithmetic (q : RadiiData ℝ) : Prop where
  Y_nonneg : 0 ≤ q.Y
  Z1_nonneg : 0 ≤ q.Z1
  Z2_nonneg : 0 ≤ q.Z2
  r_pos : 0 < q.r
  self_map : q.Y + q.Z1 * q.r + q.Z2 * q.r ^ 2 ≤ q.r
  contraction : q.Z1 + 2 * q.Z2 * q.r < 1

/-- Order-preserving cast from `RadiiRatPredicate` to `RadiiArithmetic`. -/
theorem radii_rat_to_real {q : RadiiData ℚ} (hq : RadiiRatPredicate q) :
    RadiiArithmetic (castRadiiData q) where
  Y_nonneg := by simpa [castRadiiData] using (Rat.cast_nonneg (K := ℝ)).mpr hq.Y_nonneg
  Z1_nonneg := by simpa [castRadiiData] using (Rat.cast_nonneg (K := ℝ)).mpr hq.Z1_nonneg
  Z2_nonneg := by simpa [castRadiiData] using (Rat.cast_nonneg (K := ℝ)).mpr hq.Z2_nonneg
  r_pos := by simpa [castRadiiData] using (Rat.cast_pos (K := ℝ)).mpr hq.r_pos
  self_map := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq.self_map
    simpa [castRadiiData] using h
  contraction := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hq.contraction
    simpa [castRadiiData] using h

/-! ## 2. Dual Sibling Route Refinements into `RadiiRatPredicate` -/

/-- **Aeneas Route Refinement:** Acceptance by the extracted fixed-width Rust kernel
implies the canonical decoded rational predicate `RadiiRatPredicate`. -/
theorem aeneas_radii_refines_predicate
    (y z1 z2 r : U128) (grid_shift : U32)
    (h_ok : hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r grid_shift =
      Result.ok hom_poly.kernel.HomStatus.Ok) :
    RadiiRatPredicate (decodeRadiiU128 y z1 z2 r grid_shift) := by
  have hQ := Navier.HomPolyCapture.ArithRefinement.check_radii_polynomial_contraction_sound_end_to_end
    y z1 z2 r grid_shift h_ok
  dsimp only at hQ
  refine ⟨?_, ?_, ?_, hQ.1, hQ.2.1, hQ.2.2⟩ <;>
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- **Total `Nat` Mirror Route (Exact Equivalence):** Acceptance by `radiiContractionMirror`
is logically equivalent to `RadiiRatPredicate (decodeRadiiNat y z1 z2 r G)`. -/
theorem mirror_radii_iff_predicate (y z1 z2 r G : ℕ) :
    radiiContractionMirror y z1 z2 r G = true ↔
      RadiiRatPredicate (decodeRadiiNat y z1 z2 r G) := by
  have hshift : ((1 : ℕ) <<< G) = 2 ^ G := by rw [Nat.shiftLeft_eq, one_mul]
  set s : ℚ := (2 ^ G : ℚ)
  have hs_pos : (0 : ℚ) < s := by positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  constructor
  · intro hok
    unfold radiiContractionMirror at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hr_pos, hball⟩, hlip⟩
    rw [hshift] at hball hlip
    have hball_q :
        (y : ℚ) * s * s + (z1 : ℚ) * (r : ℚ) * s + (z2 : ℚ) * (r : ℚ) * (r : ℚ) ≤
          (r : ℚ) * s * s := by
      have h : ((y * 2 ^ G * 2 ^ G + z1 * r * 2 ^ G + z2 * r * r : ℕ) : ℚ) ≤
          ((r * 2 ^ G * 2 ^ G : ℕ) : ℚ) := by exact_mod_cast hball
      simpa [s, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
    have hlip_q : (z1 : ℚ) * s + 2 * (z2 : ℚ) * (r : ℚ) < s * s := by
      have h : ((z1 * 2 ^ G + 2 * z2 * r : ℕ) : ℚ) < ((2 ^ G * 2 ^ G : ℕ) : ℚ) := by
        exact_mod_cast hlip
      simpa [s, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
    refine ⟨div_nonneg (Nat.cast_nonneg _) hs_pos.le,
            div_nonneg (Nat.cast_nonneg _) hs_pos.le,
            div_nonneg (Nat.cast_nonneg _) hs_pos.le,
            div_pos (by exact_mod_cast hr_pos) hs_pos, ?_, ?_⟩
    · change (y : ℚ) / s + (z1 : ℚ) / s * ((r : ℚ) / s) +
          (z2 : ℚ) / s * ((r : ℚ) / s) ^ 2 ≤ (r : ℚ) / s
      have hdiv := div_le_div_of_nonneg_right hball_q (by positivity : (0 : ℚ) ≤ s ^ 3)
      have hlhs :
          ((y : ℚ) * s * s + (z1 : ℚ) * (r : ℚ) * s + (z2 : ℚ) * (r : ℚ) * (r : ℚ)) / s ^ 3 =
            (y : ℚ) / s + (z1 : ℚ) / s * ((r : ℚ) / s) + (z2 : ℚ) / s * ((r : ℚ) / s) ^ 2 := by
        field_simp [hs_ne]
      have hrhs : ((r : ℚ) * s * s) / s ^ 3 = (r : ℚ) / s := by field_simp [hs_ne]
      linarith
    · change (z1 : ℚ) / s + 2 * ((z2 : ℚ) / s) * ((r : ℚ) / s) < 1
      have hdiv := div_lt_div_of_pos_right hlip_q (by positivity : (0 : ℚ) < s ^ 2)
      have hlhs : ((z1 : ℚ) * s + 2 * (z2 : ℚ) * (r : ℚ)) / s ^ 2 =
          (z1 : ℚ) / s + 2 * ((z2 : ℚ) / s) * ((r : ℚ) / s) := by
        field_simp [hs_ne]
      have hrhs : (s * s) / s ^ 2 = 1 := by field_simp [hs_ne]
      linarith
  · intro hpred
    unfold radiiContractionMirror
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hshift]
    have hr_pos_q : (0 : ℚ) < (r : ℚ) := by
      have hr := hpred.r_pos
      change (0 : ℚ) < (r : ℚ) / s at hr
      exact (div_pos_iff_of_pos_right hs_pos).mp hr
    have hr_pos : 0 < r := by exact_mod_cast hr_pos_q
    have hball_q :
        ((y * 2 ^ G * 2 ^ G + z1 * r * 2 ^ G + z2 * r * r : ℕ) : ℚ) ≤
          ((r * 2 ^ G * 2 ^ G : ℕ) : ℚ) := by
      have hself := hpred.self_map
      change (y : ℚ) / s + (z1 : ℚ) / s * ((r : ℚ) / s) +
          (z2 : ℚ) / s * ((r : ℚ) / s) ^ 2 ≤ (r : ℚ) / s at hself
      have hmul := mul_le_mul_of_nonneg_right hself (by positivity : (0 : ℚ) ≤ s ^ 3)
      have hlhs :
          ((y : ℚ) / s + (z1 : ℚ) / s * ((r : ℚ) / s) +
            (z2 : ℚ) / s * ((r : ℚ) / s) ^ 2) * s ^ 3 =
          ((y * 2 ^ G * 2 ^ G + z1 * r * 2 ^ G + z2 * r * r : ℕ) : ℚ) := by
        dsimp only [s]; push_cast; field_simp [hs_ne]
      have hrhs : ((r : ℚ) / s) * s ^ 3 = ((r * 2 ^ G * 2 ^ G : ℕ) : ℚ) := by
        dsimp only [s]; push_cast; field_simp [hs_ne]
      linarith
    have hlip_q :
        ((z1 * 2 ^ G + 2 * z2 * r : ℕ) : ℚ) < ((2 ^ G * 2 ^ G : ℕ) : ℚ) := by
      have hcon := hpred.contraction
      change (z1 : ℚ) / s + 2 * ((z2 : ℚ) / s) * ((r : ℚ) / s) < 1 at hcon
      have hmul := mul_lt_mul_of_pos_right hcon (by positivity : (0 : ℚ) < s ^ 2)
      have hlhs :
          ((z1 : ℚ) / s + 2 * ((z2 : ℚ) / s) * ((r : ℚ) / s)) * s ^ 2 =
            ((z1 * 2 ^ G + 2 * z2 * r : ℕ) : ℚ) := by
        dsimp only [s]; push_cast; field_simp [hs_ne]
      have hrhs : (1 : ℚ) * s ^ 2 = ((2 ^ G * 2 ^ G : ℕ) : ℚ) := by
        dsimp only [s]; push_cast; ring
      linarith
    exact ⟨⟨hr_pos, by exact_mod_cast hball_q⟩, by exact_mod_cast hlip_q⟩

/-- **Route Capacity Divergence Witness (`G = 129`):** The unbounded `Nat` mirror accepts
`(0, 0, 1, 1, 129)` (which satisfies `RadiiRatPredicate`), while the Aeneas-extracted
fixed-width Rust kernel refuses it with `HomStatus.InvalidScale` because `129 > 128`. -/
theorem mirror_accepts_aeneas_refuses_at_grid_129 :
    radiiContractionMirror 0 0 1 1 129 = true ∧
    RadiiRatPredicate (decodeRadiiNat 0 0 1 1 129) ∧
    hom_poly.kernel.check_radii_polynomial_contraction 0#u128 0#u128 1#u128 1#u128 129#u32 =
      Result.ok hom_poly.kernel.HomStatus.InvalidScale := by
  have hmir : radiiContractionMirror 0 0 1 1 129 = true := by
    unfold radiiContractionMirror
    have hshift : ((1 : ℕ) <<< 129) = 2 ^ 129 := by rw [Nat.shiftLeft_eq, one_mul]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hshift]
    have h2 : 2 < 2 ^ 129 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 129))
    refine ⟨⟨by decide, ?_⟩, ?_⟩
    · simp only [zero_mul, zero_add, one_mul]
      exact Nat.mul_pos (by positivity) (by positivity)
    · simp only [zero_mul, zero_add, mul_one]
      have hsq : 2 ^ 129 ≤ 2 ^ 129 * 2 ^ 129 := Nat.le_mul_of_pos_right _ (by positivity)
      omega
  have hpred : RadiiRatPredicate (decodeRadiiNat 0 0 1 1 129) :=
    (mirror_radii_iff_predicate 0 0 1 1 129).mp hmir
  have haeneas :
      hom_poly.kernel.check_radii_polynomial_contraction 0#u128 0#u128 1#u128 1#u128 129#u32 =
        Result.ok hom_poly.kernel.HomStatus.InvalidScale := by
    unfold hom_poly.kernel.check_radii_polynomial_contraction
    have hr0 : ¬ (1#u128 = 0#u128) := by decide
    have hg128 : (129#u32) > 128#u32 := by decide
    rw [if_neg hr0, if_pos hg128]
  exact ⟨hmir, hpred, haeneas⟩

set_option exponentiation.threshold 520 in
/-- **Fixed-Width Execution Completeness on Safe Inputs:** Any `U128`/`U32` tuple satisfying
the ABI scale bound (`grid_shift ≤ 128`), `RadiiRatPredicate`, and `U512` intermediate-fit
guards is accepted by the Aeneas-extracted Rust kernel `check_radii_polynomial_contraction`. -/
theorem aeneas_radii_complete_on_safe_inputs
    (y z1 z2 r : U128) (g : U32)
    (hg : g.val ≤ 128)
    (hpred : RadiiRatPredicate (decodeRadiiU128 y z1 z2 r g))
    (h1 : 2 ^ (2 * g.val) < 2 ^ 512)
    (h2 : y.val * 2 ^ (2 * g.val) < 2 ^ 512)
    (h3 : z1.val * r.val * 2 ^ g.val < 2 ^ 512)
    (hr2 : r.val * r.val < 2 ^ 512)
    (h4 : z2.val * r.val * r.val < 2 ^ 512)
    (h6 : r.val * 2 ^ (2 * g.val) < 2 ^ 512) :
    hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r g =
      Result.ok hom_poly.kernel.HomStatus.Ok := by
  open Aeneas.Std.WP Navier.HomPolyCapture.ArithRefinement in
  have hmir : radiiContractionMirror y.val z1.val z2.val r.val g.val = true :=
    (mirror_radii_iff_predicate y.val z1.val z2.val r.val g.val).mpr hpred
  unfold radiiContractionMirror at hmir
  have hshift : ((1 : ℕ) <<< g.val) = 2 ^ g.val := by rw [Nat.shiftLeft_eq, one_mul]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hshift] at hmir
  rcases hmir with ⟨⟨hr_pos, hball⟩, hlip⟩
  have h5 : y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val ≤
      r.val * 2 ^ (2 * g.val) := by
    have hpow : 2 ^ g.val * 2 ^ g.val = 2 ^ (2 * g.val) := by
      rw [← pow_add, two_mul]
    calc y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val
        = y.val * 2 ^ g.val * 2 ^ g.val + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val := by
            rw [← hpow]; ring
      _ ≤ r.val * 2 ^ g.val * 2 ^ g.val := hball
      _ = r.val * 2 ^ (2 * g.val) := by rw [← hpow]; ring
  have h7 : z1.val * 2 ^ g.val + 2 * z2.val * r.val < 2 ^ (2 * g.val) := by
    have hpow : 2 ^ g.val * 2 ^ g.val = 2 ^ (2 * g.val) := by
      rw [← pow_add, two_mul]
    rw [← hpow]
    exact hlip
  have hr : r.val ≠ 0 := Nat.ne_of_gt hr_pos
  unfold hom_poly.kernel.check_radii_polynomial_contraction
  have hr0 : ¬ (r = 0#u128) := fun h => hr (by simp [h])
  have hg128 : ¬ (g > 128#u32) := by
    intro hgt
    have hlt : 128 < g.val := (UScalar.lt_equiv _ _).mp hgt
    omega
  rw [if_neg hr0, if_neg hg128]
  obtain ⟨g2, hg2_call, hg2_val⟩ := spec_imp_exists (U32.mul_spec (x := g) (y := 2#u32) (by scalar_tac))
  have hg2_eq : g2.val = 2 * g.val := by
    rw [hg2_val]; change g.val * 2 = 2 * g.val; ring
  rw [hg2_call, bind_tc_ok]
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec 1#u128)
  rw [hu_call, bind_tc_ok]
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_shl_spec u g2)
  rw [ho_call, bind_tc_ok]
  cases o with
  | none =>
    exfalso
    have hval : u512Val u.limbs * 2 ^ g2.val = 2 ^ (2 * g.val) := by rw [hu_val, hg2_eq]; simp
    omega
  | some v =>
    dsimp only
    have hv_eq : u512Val v.limbs = 2 ^ (2 * g.val) := by rw [ho_post, hu_val, hg2_eq]; simp
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec y)
    rw [hu1_call, bind_tc_ok]
    obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_shl_spec u1 g2)
    rw [ho1_call, bind_tc_ok]
    cases o1 with
    | none =>
      exfalso
      have hval : u512Val u1.limbs * 2 ^ g2.val = y.val * 2 ^ (2 * g.val) := by rw [hu1_val, hg2_eq]
      omega
    | some v1 =>
      dsimp only
      have hv1_eq : u512Val v1.limbs = y.val * 2 ^ (2 * g.val) := by rw [ho1_post, hu1_val, hg2_eq]
      obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec z1)
      rw [hu2_call, bind_tc_ok]
      obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_mul_u128_spec u2 r)
      rw [ho2_call, bind_tc_ok]
      have hpow_ge1 : 1 ≤ 2 ^ g.val := Nat.one_le_two_pow
      have hzr_lt : z1.val * r.val < 2 ^ 512 := by
        have : z1.val * r.val ≤ z1.val * r.val * 2 ^ g.val := Nat.le_mul_of_pos_right _ hpow_ge1
        omega
      cases o2 with
      | none =>
        exfalso
        have hval : u512Val u2.limbs * r.val = z1.val * r.val := by rw [hu2_val]
        omega
      | some v2 =>
        dsimp only
        have hv2_eq : u512Val v2.limbs = z1.val * r.val := by rw [ho2_post, hu2_val]
        obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_shl_spec v2 g)
        rw [ho3_call, bind_tc_ok]
        cases o3 with
        | none =>
          exfalso
          have hval : u512Val v2.limbs * 2 ^ g.val = z1.val * r.val * 2 ^ g.val := by rw [hv2_eq]
          omega
        | some v3 =>
          dsimp only
          have hv3_eq : u512Val v3.limbs = z1.val * r.val * 2 ^ g.val := by rw [ho3_post, hv2_eq]
          obtain ⟨u3, hu3_call, hu3_val⟩ := spec_imp_exists (u512_from_u128_spec r)
          rw [hu3_call, bind_tc_ok]
          obtain ⟨o4, ho4_call, ho4_post⟩ := spec_imp_exists (u512_mul_u128_spec u3 r)
          rw [ho4_call, bind_tc_ok]
          cases o4 with
          | none =>
            exfalso
            have hval : u512Val u3.limbs * r.val = r.val * r.val := by rw [hu3_val]
            omega
          | some v4 =>
            dsimp only
            have hv4_eq : u512Val v4.limbs = r.val * r.val := by rw [ho4_post, hu3_val]
            obtain ⟨o5, ho5_call, ho5_post⟩ := spec_imp_exists (u512_mul_u128_spec v4 z2)
            rw [ho5_call, bind_tc_ok]
            cases o5 with
            | none =>
              exfalso
              have hval : u512Val v4.limbs * z2.val = z2.val * r.val * r.val := by rw [hv4_eq]; ring
              omega
            | some v5 =>
              dsimp only
              have hv5_eq : u512Val v5.limbs = z2.val * r.val * r.val := by rw [ho5_post, hv4_eq]; ring
              obtain ⟨o6, ho6_call, ho6_post⟩ := spec_imp_exists (u512_add_spec v1 v3)
              rw [ho6_call, bind_tc_ok]
              cases o6 with
              | none =>
                exfalso
                have hval : u512Val v1.limbs + u512Val v3.limbs =
                    y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val := by rw [hv1_eq, hv3_eq]
                omega
              | some v6 =>
                dsimp only
                have hv6_eq : u512Val v6.limbs =
                    y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val := by
                  rw [ho6_post, hv1_eq, hv3_eq]
                obtain ⟨o7, ho7_call, ho7_post⟩ := spec_imp_exists (u512_add_spec v6 v5)
                rw [ho7_call, bind_tc_ok]
                cases o7 with
                | none =>
                  exfalso
                  have hval : u512Val v6.limbs + u512Val v5.limbs =
                      y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val := by
                    rw [hv6_eq, hv5_eq]
                  omega
                | some v7 =>
                  dsimp only
                  have hv7_eq : u512Val v7.limbs =
                      y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val := by
                    rw [ho7_post, hv6_eq, hv5_eq]
                  obtain ⟨o8, ho8_call, ho8_post⟩ := spec_imp_exists (u512_shl_spec u3 g2)
                  rw [ho8_call, bind_tc_ok]
                  cases o8 with
                  | none =>
                    exfalso
                    have hval : u512Val u3.limbs * 2 ^ g2.val = r.val * 2 ^ (2 * g.val) := by
                      rw [hu3_val, hg2_eq]
                    omega
                  | some v8 =>
                    dsimp only
                    have hv8_eq : u512Val v8.limbs = r.val * 2 ^ (2 * g.val) := by
                      rw [ho8_post, hu3_val, hg2_eq]
                    obtain ⟨i, hi_call, hi_post⟩ := spec_imp_exists (u512_cmp_spec v7 v8)
                    rw [hi_call, bind_tc_ok]
                    have hi_not_gt : ¬ (i > 0#i8) := by
                      intro hgt
                      have hlt : 0 < i.val := (IScalar.lt_equiv _ _).mp hgt
                      have hcmp : u512Val v8.limbs < u512Val v7.limbs := (hi_post.2.2).mp (by omega)
                      omega
                    rw [if_neg hi_not_gt]
                    obtain ⟨o9, ho9_call, ho9_post⟩ := spec_imp_exists (u512_shl_spec u2 g)
                    rw [ho9_call, bind_tc_ok]
                    cases o9 with
                    | none =>
                      exfalso
                      have hval : u512Val u2.limbs * 2 ^ g.val = z1.val * 2 ^ g.val := by rw [hu2_val]
                      omega
                    | some v9 =>
                      dsimp only
                      have hv9_eq : u512Val v9.limbs = z1.val * 2 ^ g.val := by rw [ho9_post, hu2_val]
                      obtain ⟨u4, hu4_call, hu4_val⟩ := spec_imp_exists (u512_from_u128_spec z2)
                      rw [hu4_call, bind_tc_ok]
                      obtain ⟨o10, ho10_call, ho10_post⟩ := spec_imp_exists (u512_mul_u128_spec u4 r)
                      rw [ho10_call, bind_tc_ok]
                      cases o10 with
                      | none =>
                        exfalso
                        have hval : u512Val u4.limbs * r.val = z2.val * r.val := by rw [hu4_val]
                        have hle2 : z2.val * r.val ≤ 2 * z2.val * r.val :=
                          Nat.mul_le_mul_right r.val (Nat.le_mul_of_pos_left z2.val (by decide))
                        omega
                      | some v10 =>
                        dsimp only
                        have hv10_eq : u512Val v10.limbs = z2.val * r.val := by rw [ho10_post, hu4_val]
                        obtain ⟨o11, ho11_call, ho11_post⟩ := spec_imp_exists (u512_shl_spec v10 1#u32)
                        rw [ho11_call, bind_tc_ok]
                        cases o11 with
                        | none =>
                          exfalso
                          have hval : u512Val v10.limbs * 2 ^ (1#u32).val = 2 * z2.val * r.val := by
                            rw [hv10_eq]; change z2.val * r.val * 2 = 2 * z2.val * r.val; ring
                          omega
                        | some v11 =>
                          dsimp only
                          have hv11_eq : u512Val v11.limbs = 2 * z2.val * r.val := by
                            rw [ho11_post, hv10_eq]; change z2.val * r.val * 2 = 2 * z2.val * r.val; ring
                          obtain ⟨o12, ho12_call, ho12_post⟩ := spec_imp_exists (u512_add_spec v9 v11)
                          rw [ho12_call, bind_tc_ok]
                          cases o12 with
                          | none =>
                            exfalso
                            have hval : u512Val v9.limbs + u512Val v11.limbs =
                                z1.val * 2 ^ g.val + 2 * z2.val * r.val := by rw [hv9_eq, hv11_eq]
                            omega
                          | some v12 =>
                            dsimp only
                            have hv12_eq : u512Val v12.limbs =
                                z1.val * 2 ^ g.val + 2 * z2.val * r.val := by
                              rw [ho12_post, hv9_eq, hv11_eq]
                            obtain ⟨i1, hi1_call, hi1_post⟩ := spec_imp_exists (u512_cmp_spec v12 v)
                            rw [hi1_call, bind_tc_ok]
                            have hi1_lt : ¬ (i1 ≥ 0#i8) := by
                              intro hge
                              have hge0 : 0 ≤ i1.val := (IScalar.le_equiv _ _).mp hge
                              have hcmp : u512Val v12.limbs < u512Val v.limbs := by omega
                              have hm1 : i1.val = -1 := (hi1_post.1).mpr hcmp
                              omega
                            rw [if_neg hi1_lt]

/-! ## 3. Named Premise Record and Route-Agnostic Meaning Theorems -/

/-- Explicit `Prop`-valued analytic premise record for a two-space quadratic radii-polynomial
contraction problem `L u + B u u = f`. Every analytic obligation is addressable by field name. -/
structure SteadyPremises
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (A : Y →L[ℝ] X) (uBar : X) (f : Y) (q : RadiiData ℝ) : Prop where
  injective : Function.Injective A
  residual : ‖A (L uBar + B uBar uBar - f)‖ ≤ q.Y
  linearDefect :
    ‖ContinuousLinearMap.id ℝ X - A.comp (L + B uBar + B.flip uBar)‖ ≤ q.Z1
  quadratic : ∀ h₁ h₂ : X, ‖A (B h₁ h₂)‖ ≤ q.Z2 * ‖h₁‖ * ‖h₂‖

/-- **Abstract Route-Agnostic Meaning:** `RadiiArithmetic` + `SteadyPremises` yield a unique
solution of `L u + B u u = f` inside `Metric.closedBall uBar q.r`. -/
theorem steady_meaning
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X →L[ℝ] Y} {B : X →L[ℝ] X →L[ℝ] Y}
    {A : Y →L[ℝ] X} {uBar : X} {f : Y} {q : RadiiData ℝ}
    (ha : RadiiArithmetic q)
    (hp : SteadyPremises L B A uBar f q) :
    ∃! uStar : X, uStar ∈ Metric.closedBall uBar q.r ∧ L uStar + B uStar uStar = f := by
  have hbanach := two_space_banach_radii_polynomial L B f A uBar
    ha.r_pos ha.Y_nonneg ha.Z1_nonneg ha.Z2_nonneg
    hp.residual hp.linearDefect hp.quadratic ha.self_map ha.contraction
  obtain ⟨uStar, ⟨hmem, hzero⟩, huniq⟩ := hbanach.2.1 hp.injective
  refine ⟨uStar, ⟨hmem, sub_eq_zero.mp hzero⟩, ?_⟩
  rintro v ⟨hv_mem, hv_eq⟩
  exact huniq v ⟨hv_mem, sub_eq_zero.mpr hv_eq⟩

/-- **Concrete Route-Agnostic 3D Periodic Steady Navier-Stokes Meaning:**
Independent of whether `RadiiArithmetic` came from the Aeneas Rust checker or the Lean mirror. -/
theorem steady_ns_meaning
    {nu t0 t1 : ℝ} (hnu : 0 < nu) (ht01 : t0 < t1)
    {f : PhysicalWienerSpace 0}
    {A : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2}
    {uBar : PhysicalWienerSpace 2}
    {q : RadiiData ℝ}
    (ha : RadiiArithmetic q)
    (hp : SteadyPremises (stokesOp nu hnu) lerayConvOp A uBar f q) :
    ∃! uStar : PhysicalWienerSpace 2,
      uStar ∈ Metric.closedBall uBar q.r ∧
      (∀ k i, ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 f.1 k i) ∧
      IsClassicalForced3DNSSolution nu t0 t1
        (fun _ => toCoeff 2 uStar.1) (fun _ => toCoeff 0 f.1) := by
  obtain ⟨uStar, ⟨hmem, heq⟩, huniq⟩ := steady_meaning ha hp
  have hzero : stokesOp nu hnu uStar + lerayConvOp uStar uStar - f = 0 := sub_eq_zero.mpr heq
  have hpde : ∀ k i, ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
      lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 f.1 k i :=
    (concrete_steady_3d_ns_residual_iff hnu uStar f).mp hzero
  have hclassical := steady_wiener2_to_classical_forced_3d_ns hnu.le ht01 uStar.1 f.1
    uStar.2.1 uStar.2.2.1 f.2.1 f.2.2.1 hpde
  refine ⟨uStar, ⟨hmem, hpde, hclassical⟩, ?_⟩
  rintro v ⟨hv_mem, hv_pde, _⟩
  exact huniq v ⟨hv_mem, sub_eq_zero.mp ((concrete_steady_3d_ns_residual_iff hnu v f).mpr hv_pde)⟩

/-- Thin compatibility wrapper for the Charon/Aeneas route. -/
theorem aeneas_steady_ns_meaning
    (y z1 z2 r : U128) (grid_shift : U32)
    (h_ok : hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r grid_shift =
      Result.ok hom_poly.kernel.HomStatus.Ok)
    {nu t0 t1 : ℝ} (hnu : 0 < nu) (ht01 : t0 < t1)
    {f : PhysicalWienerSpace 0}
    {A : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2}
    {uBar : PhysicalWienerSpace 2}
    (hp : SteadyPremises (stokesOp nu hnu) lerayConvOp A uBar f
      (castRadiiData (decodeRadiiU128 y z1 z2 r grid_shift))) :
    ∃! uStar : PhysicalWienerSpace 2,
      uStar ∈ Metric.closedBall uBar (castRadiiData (decodeRadiiU128 y z1 z2 r grid_shift)).r ∧
      (∀ k i, ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 f.1 k i) ∧
      IsClassicalForced3DNSSolution nu t0 t1
        (fun _ => toCoeff 2 uStar.1) (fun _ => toCoeff 0 f.1) :=
  steady_ns_meaning hnu ht01
    (radii_rat_to_real (aeneas_radii_refines_predicate y z1 z2 r grid_shift h_ok)) hp

/-- Thin wrapper for the minimal-TCB total `Nat` mirror route (zero Rust/Charon/Aeneas in TCB). -/
theorem mirror_steady_ns_meaning
    (y z1 z2 r G : ℕ)
    (h_ok : radiiContractionMirror y z1 z2 r G = true)
    {nu t0 t1 : ℝ} (hnu : 0 < nu) (ht01 : t0 < t1)
    {f : PhysicalWienerSpace 0}
    {A : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2}
    {uBar : PhysicalWienerSpace 2}
    (hp : SteadyPremises (stokesOp nu hnu) lerayConvOp A uBar f
      (castRadiiData (decodeRadiiNat y z1 z2 r G))) :
    ∃! uStar : PhysicalWienerSpace 2,
      uStar ∈ Metric.closedBall uBar (castRadiiData (decodeRadiiNat y z1 z2 r G)).r ∧
      (∀ k i, ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 f.1 k i) ∧
      IsClassicalForced3DNSSolution nu t0 t1
        (fun _ => toCoeff 2 uStar.1) (fun _ => toCoeff 0 f.1) :=
  steady_ns_meaning hnu ht01
    (radii_rat_to_real ((mirror_radii_iff_predicate y z1 z2 r G).mp h_ok)) hp

/-! ## 4. Constructive Robust Completeness and Resource Width Law -/

/-- **Constructive Robust Dyadic Completeness for the Total `Nat` Mirror:**
Given nonnegative real bounds `(y, z1, z2)`, an exact dyadic radius `r = rNat / 2^G0 > 0`,
and positive slacks `(eta0, eta1)` at grid `G ≥ G0` fine enough that outward ceiling rounding
by `h = 2^(-G)` consumes at most half of each slack, outward rounding yields an explicit
`Nat` tuple accepted by `radiiContractionMirror` that majorizes `(y, z1, z2)` and matches `r`. -/
theorem robust_radii_mirror_complete
    (y z1 z2 eta0 eta1 : ℝ) (rNat G0 G : ℕ)
    (hy : 0 ≤ y) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2)
    (hrNat : 0 < rNat) (hG : G0 ≤ G)
    (hslack0 : 0 < eta0 ∧
      y + z1 * ((rNat : ℝ) / (2 : ℝ) ^ G0) + z2 * ((rNat : ℝ) / (2 : ℝ) ^ G0) ^ 2 ≤
        ((rNat : ℝ) / (2 : ℝ) ^ G0) - eta0)
    (hslack1 : 0 < eta1 ∧
      z1 + 2 * z2 * ((rNat : ℝ) / (2 : ℝ) ^ G0) ≤ 1 - eta1)
    (hround0 : ((2 : ℝ) ^ G)⁻¹ *
      (1 + ((rNat : ℝ) / (2 : ℝ) ^ G0) + ((rNat : ℝ) / (2 : ℝ) ^ G0) ^ 2) ≤ eta0 / 2)
    (hround1 : ((2 : ℝ) ^ G)⁻¹ * (1 + 2 * ((rNat : ℝ) / (2 : ℝ) ^ G0)) ≤ eta1 / 2) :
    let scale : ℝ := (2 : ℝ) ^ G
    let yHat : ℕ := Nat.ceil (y * scale)
    let z1Hat : ℕ := Nat.ceil (z1 * scale)
    let z2Hat : ℕ := Nat.ceil (z2 * scale)
    let rHat : ℕ := rNat * 2 ^ (G - G0)
    let q := castRadiiData (decodeRadiiNat yHat z1Hat z2Hat rHat G)
    radiiContractionMirror yHat z1Hat z2Hat rHat G = true ∧
    y ≤ q.Y ∧ z1 ≤ q.Z1 ∧ z2 ≤ q.Z2 ∧ q.r = (rNat : ℝ) / (2 : ℝ) ^ G0 := by
  intro scale yHat z1Hat z2Hat rHat q
  have hscale_pos : (0 : ℝ) < scale := by dsimp only [scale]; positivity
  have hscale_ne : scale ≠ 0 := ne_of_gt hscale_pos
  have hceil_bounds : ∀ x : ℝ, 0 ≤ x →
      x ≤ (Nat.ceil (x * scale) : ℝ) / scale ∧
      (Nat.ceil (x * scale) : ℝ) / scale ≤ x + scale⁻¹ := by
    intro x hx
    have hxs : 0 ≤ x * scale := mul_nonneg hx hscale_pos.le
    have hle : x * scale ≤ (Nat.ceil (x * scale) : ℝ) := Nat.le_ceil (x * scale)
    have hlt : (Nat.ceil (x * scale) : ℝ) < x * scale + 1 := Nat.ceil_lt_add_one hxs
    constructor
    · exact (le_div_iff₀ hscale_pos).mpr hle
    · rw [div_le_iff₀ hscale_pos]
      have h1 : (x + scale⁻¹) * scale = x * scale + 1 := by field_simp [hscale_ne]
      linarith
  have hy_b := hceil_bounds y hy
  have hz1_b := hceil_bounds z1 hz1
  have hz2_b := hceil_bounds z2 hz2
  have hqY : q.Y = (yHat : ℝ) / scale := by simp [q, castRadiiData, decodeRadiiNat, scale]
  have hqZ1 : q.Z1 = (z1Hat : ℝ) / scale := by simp [q, castRadiiData, decodeRadiiNat, scale]
  have hqZ2 : q.Z2 = (z2Hat : ℝ) / scale := by simp [q, castRadiiData, decodeRadiiNat, scale]
  have hqr : q.r = (rNat : ℝ) / (2 : ℝ) ^ G0 := by
    simp only [q, castRadiiData, decodeRadiiNat, rHat]
    push_cast
    have hpow : (2 : ℝ) ^ G = (2 : ℝ) ^ G0 * (2 : ℝ) ^ (G - G0) := by
      rw [← pow_add, Nat.add_sub_of_le hG]
    rw [hpow]
    have h1 : (2 : ℝ) ^ G0 ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (G - G0) ≠ 0 := by positivity
    field_simp [h1, h2]
  set rVal : ℝ := (rNat : ℝ) / (2 : ℝ) ^ G0
  have hr_pos : 0 < rVal := by dsimp only [rVal]; positivity
  have hself_r : q.Y + q.Z1 * q.r + q.Z2 * q.r ^ 2 ≤ q.r := by
    rw [hqY, hqZ1, hqZ2, hqr]
    have hsum :
        (yHat : ℝ) / scale + (z1Hat : ℝ) / scale * rVal + (z2Hat : ℝ) / scale * rVal ^ 2 ≤
          (y + scale⁻¹) + (z1 + scale⁻¹) * rVal + (z2 + scale⁻¹) * rVal ^ 2 := by
      have h1 := hy_b.2
      have h2 := mul_le_mul_of_nonneg_right hz1_b.2 hr_pos.le
      have h3 := mul_le_mul_of_nonneg_right hz2_b.2 (sq_nonneg rVal)
      linarith
    have hexpand :
        (y + scale⁻¹) + (z1 + scale⁻¹) * rVal + (z2 + scale⁻¹) * rVal ^ 2 =
          (y + z1 * rVal + z2 * rVal ^ 2) + scale⁻¹ * (1 + rVal + rVal ^ 2) := by ring
    linarith [hslack0.1, hslack0.2, hround0]
  have hcon_r : q.Z1 + 2 * q.Z2 * q.r < 1 := by
    rw [hqZ1, hqZ2, hqr]
    have hsum :
        (z1Hat : ℝ) / scale + 2 * ((z2Hat : ℝ) / scale) * rVal ≤
          (z1 + scale⁻¹) + 2 * (z2 + scale⁻¹) * rVal := by
      have h1 := hz1_b.2
      have h2 : 2 * ((z2Hat : ℝ) / scale) * rVal ≤ 2 * (z2 + scale⁻¹) * rVal := by
        nlinarith [hz2_b.2, hr_pos]
      linarith
    have hexpand :
        (z1 + scale⁻¹) + 2 * (z2 + scale⁻¹) * rVal =
          (z1 + 2 * z2 * rVal) + scale⁻¹ * (1 + 2 * rVal) := by ring
    linarith [hslack1.1, hslack1.2, hround1]
  have hpred : RadiiRatPredicate (decodeRadiiNat yHat z1Hat z2Hat rHat G) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
            div_nonneg (Nat.cast_nonneg _) (by positivity),
            div_nonneg (Nat.cast_nonneg _) (by positivity),
            div_pos (Nat.cast_pos.mpr (Nat.mul_pos hrNat (by positivity))) (by positivity),
            ?_, ?_⟩
    · exact (Rat.cast_le (K := ℝ)).mp (by simpa [q, castRadiiData] using hself_r)
    · exact (Rat.cast_lt (K := ℝ)).mp (by simpa [q, castRadiiData] using hcon_r)
  refine ⟨(mirror_radii_iff_predicate yHat z1Hat z2Hat rHat G).mpr hpred, ?_, ?_, ?_, hqr⟩
  · rw [hqY]; exact hy_b.1
  · rw [hqZ1]; exact hz1_b.1
  · rw [hqZ2]; exact hz2_b.1

/-- **Intermediate Bit-Width Resource Law:** When all four inputs and the scale `2^G` fit in
`b` bits (`< 2^b`), every intermediate product and sum formed by `radiiContractionMirror`
is strictly bounded by `2^(3 * b + 2)`. -/
theorem mirror_intermediate_width_bound
    (y z1 z2 r G b : ℕ)
    (hy : y < 2 ^ b) (hz1 : z1 < 2 ^ b) (hz2 : z2 < 2 ^ b)
    (hr : r < 2 ^ b) (hs : 2 ^ G < 2 ^ b) :
    let s := 2 ^ G
    y * s * s + z1 * r * s + z2 * r * r < 2 ^ (3 * b + 2) ∧
    r * s * s < 2 ^ (3 * b + 2) ∧
    z1 * s + 2 * z2 * r < 2 ^ (3 * b + 2) ∧
    s * s < 2 ^ (3 * b + 2) := by
  intro s
  have h3b : 2 ^ b * 2 ^ b * 2 ^ b = 2 ^ (3 * b) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2b_le_3b : 2 ^ b * 2 ^ b ≤ 2 ^ (3 * b) := by
    rw [← h3b]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h3b2 : 2 ^ (3 * b + 2) = 4 * 2 ^ (3 * b) := by
    rw [pow_add]; ring
  have ht1 : y * s * s < 2 ^ (3 * b) := by
    rw [← h3b]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hy hs) hs
  have ht2 : z1 * r * s < 2 ^ (3 * b) := by
    rw [← h3b]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hz1 hr) hs
  have ht3 : z2 * r * r < 2 ^ (3 * b) := by
    rw [← h3b]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hz2 hr) hr
  have hrss : r * s * s < 2 ^ (3 * b) := by
    rw [← h3b]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hr hs) hs
  have hzs : z1 * s < 2 ^ (3 * b) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hz1 hs) h2b_le_3b
  have hz2r : z2 * r < 2 ^ (3 * b) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hz2 hr) h2b_le_3b
  have h2zr : 2 * z2 * r = 2 * (z2 * r) := by ring
  have hss : s * s < 2 ^ (3 * b) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hs hs) h2b_le_3b
  omega

/-! ## 5. Concrete Finite-Form Premise Constructors -/

/-- **Bilinear Composition Discharge:** An operator norm bound `‖A‖ ≤ MA` composes with the
proved bilinear bound `‖B h k‖ ≤ CB * ‖h‖ * ‖k‖` to discharge `SteadyPremises.quadratic`. -/
theorem preconditioned_bilinear_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Y →L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] Y)
    (MA CB Z2 : ℝ)
    (hA : ‖A‖ ≤ MA) (_hCB : 0 ≤ CB)
    (hB : ∀ h k : X, ‖B h k‖ ≤ CB * ‖h‖ * ‖k‖)
    (hZ : MA * CB ≤ Z2) :
    ∀ h k : X, ‖A (B h k)‖ ≤ Z2 * ‖h‖ * ‖k‖ := by
  intro h k
  have hMA : 0 ≤ MA := le_trans (norm_nonneg A) hA
  calc ‖A (B h k)‖ ≤ ‖A‖ * ‖B h k‖ := A.le_opNorm (B h k)
    _ ≤ MA * (CB * ‖h‖ * ‖k‖) :=
        mul_le_mul hA (hB h k) (norm_nonneg _) hMA
    _ = (MA * CB) * ‖h‖ * ‖k‖ := by ring
    _ ≤ Z2 * ‖h‖ * ‖k‖ := by
        have hhk : 0 ≤ ‖h‖ * ‖k‖ := mul_nonneg (norm_nonneg h) (norm_nonneg k)
        nlinarith

/-- Concrete bilinear norm inequality `‖lerayConvOp u v‖ ≤ ‖u‖ * ‖v‖` on `PhysicalWienerSpace 2`. -/
theorem lerayConvOp_norm_le (u v : PhysicalWienerSpace 2) :
    ‖lerayConvOp u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hnorm := (wienerSpace_inWiener_and_norm 0 (lerayConvOp u v).1).2
  have hbd := (wienerSpace_leray_convection_bound u.1 v.1).2
  change ‖(lerayConvOp u v).1‖ ≤ ‖u.1‖ * ‖v.1‖
  rw [hnorm]
  have hfn : (fun k : Wave => wWeight 0 k * cNorm (toCoeff 0 (lerayConvOp u v).1 k)) =
      fun k : Wave => cNorm (lerayProj (convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1)) k) := by
    ext k
    simp only [wWeight, pow_zero, one_mul]
    exact congrArg cNorm (funext (toCoeff_lerayConvOp u v k))
  rw [hfn]
  exact hbd

/-- **Stokes-Preconditioned `SteadyPremises` Constructor:** Discharges all four fields of
`SteadyPremises` for `A = stokesInvOp nu hnu` on `PhysicalWienerSpace 2 / 0` from explicit
scalar bounds on residual, base norm `‖uBar‖`, and `nu⁻¹`. -/
theorem stokes_preconditioner_steady_premises
    {nu : ℝ} (hnu : 0 < nu)
    (uBar : PhysicalWienerSpace 2) (f : PhysicalWienerSpace 0) (q : RadiiData ℝ)
    (hY : nu⁻¹ * ‖stokesOp nu hnu uBar + lerayConvOp uBar uBar - f‖ ≤ q.Y)
    (hZ1 : 2 * nu⁻¹ * ‖uBar‖ ≤ q.Z1)
    (hZ2 : nu⁻¹ ≤ q.Z2) :
    SteadyPremises (stokesOp nu hnu) lerayConvOp (stokesInvOp nu hnu) uBar f q where
  injective := stokesInvOp_injective nu hnu
  residual := le_trans (stokesInvOp_norm_le nu hnu _) hY
  linearDefect := by
    have hcomp :
        ContinuousLinearMap.id ℝ (PhysicalWienerSpace 2) -
          (stokesInvOp nu hnu).comp (stokesOp nu hnu + lerayConvOp uBar + lerayConvOp.flip uBar) =
        -((stokesInvOp nu hnu).comp (lerayConvOp uBar + lerayConvOp.flip uBar)) := by
      refine ContinuousLinearMap.ext fun h => ?_
      change h - stokesInvOp nu hnu (stokesOp nu hnu h + lerayConvOp uBar h + lerayConvOp h uBar) =
        -(stokesInvOp nu hnu (lerayConvOp uBar h + lerayConvOp h uBar))
      have hst : stokesInvOp nu hnu (stokesOp nu hnu h) = h := by
        have hid := DFunLike.congr_fun (stokesInvOp_comp_stokesOp nu hnu) h
        simpa using hid
      rw [map_add, map_add, map_add, hst]
      abel
    rw [hcomp, norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have : 0 ≤ 2 * nu⁻¹ * ‖uBar‖ := by positivity
      linarith) fun h => ?_
    calc ‖stokesInvOp nu hnu (lerayConvOp uBar h + lerayConvOp h uBar)‖
        ≤ nu⁻¹ * ‖lerayConvOp uBar h + lerayConvOp h uBar‖ := stokesInvOp_norm_le nu hnu _
      _ ≤ nu⁻¹ * (‖lerayConvOp uBar h‖ + ‖lerayConvOp h uBar‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hnu.le)
      _ ≤ nu⁻¹ * (‖uBar‖ * ‖h‖ + ‖h‖ * ‖uBar‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (lerayConvOp_norm_le uBar h) (lerayConvOp_norm_le h uBar))
            (inv_nonneg.mpr hnu.le)
      _ = (2 * nu⁻¹ * ‖uBar‖) * ‖h‖ := by ring
      _ ≤ q.Z1 * ‖h‖ := mul_le_mul_of_nonneg_right hZ1 (norm_nonneg h)
  quadratic := by
    intro h₁ h₂
    calc ‖stokesInvOp nu hnu (lerayConvOp h₁ h₂)‖
        ≤ nu⁻¹ * ‖lerayConvOp h₁ h₂‖ := stokesInvOp_norm_le nu hnu _
      _ ≤ nu⁻¹ * (‖h₁‖ * ‖h₂‖) :=
          mul_le_mul_of_nonneg_left (lerayConvOp_norm_le h₁ h₂) (inv_nonneg.mpr hnu.le)
      _ = nu⁻¹ * ‖h₁‖ * ‖h₂‖ := by ring
      _ ≤ q.Z2 * ‖h₁‖ * ‖h₂‖ := by
          have h12 : 0 ≤ ‖h₁‖ * ‖h₂‖ := mul_nonneg (norm_nonneg h₁) (norm_nonneg h₂)
          nlinarith

/-! ## 6. First Unconditional Nonzero 3D Forced Steady Navier-Stokes Classical Theorem -/

/-- Fundamental vertical wavevector `k₁ = (0, 0, 1)`. -/
def k1Wave : Wave := ![0, 0, 1]

/-- Fundamental horizontal wavevector `k₂ = (1, 0, 0)`. -/
def k2Wave : Wave := ![1, 0, 0]

private lemma four_waves_distinct :
    k1Wave ≠ -k1Wave ∧ k1Wave ≠ k2Wave ∧ k1Wave ≠ -k2Wave ∧
    -k1Wave ≠ k2Wave ∧ -k1Wave ≠ -k2Wave ∧ k2Wave ≠ -k2Wave ∧
    k1Wave ≠ 0 ∧ -k1Wave ≠ 0 ∧ k2Wave ≠ 0 ∧ -k2Wave ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrFun h 2; simp [k1Wave] at this
  · have := congrFun h 2; simp [k1Wave, k2Wave] at this
  · have := congrFun h 2; simp [k1Wave, k2Wave] at this
  · have := congrFun h 2; simp [k1Wave, k2Wave] at this
  · have := congrFun h 2; simp [k1Wave, k2Wave] at this
  · have := congrFun h 0; simp [k2Wave] at this
  · have := congrFun h 2; simp [k1Wave] at this
  · have := congrFun h 2; simp [k1Wave] at this
  · have := congrFun h 0; simp [k2Wave] at this
  · have := congrFun h 0; simp [k2Wave] at this

/-- Weighted Fourier storage of the 2-mode non-shear 3D velocity field:
weighted amplitude `1/32` along `e₁` at `±k₁ = ±(0,0,1)` and along `e₂` at `±k₂ = ±(1,0,0)`. -/
noncomputable def twoModeRawFun (k : Wave) : Vec3 :=
  if k = k1Wave ∨ k = -k1Wave then WithLp.toLp 2 ![((1 / 32 : ℝ) : ℂ), 0, 0]
  else if k = k2Wave ∨ k = -k2Wave then WithLp.toLp 2 ![0, ((1 / 32 : ℝ) : ℂ), 0]
  else 0

private lemma norm_twoModeRawFun_e1 :
    ‖(WithLp.toLp 2 ![((1 / 32 : ℝ) : ℂ), 0, 0] : Vec3)‖ = (1 / 32 : ℝ) := by
  rw [vec3_norm_eq_cNorm]
  unfold cNorm
  simp [Fin.sum_univ_three]

private lemma norm_twoModeRawFun_e2 :
    ‖(WithLp.toLp 2 ![0, ((1 / 32 : ℝ) : ℂ), 0] : Vec3)‖ = (1 / 32 : ℝ) := by
  rw [vec3_norm_eq_cNorm]
  unfold cNorm
  simp [Fin.sum_univ_three]

private lemma twoModeRawFun_support (k : Wave)
    (hk : k ∉ ({k1Wave, -k1Wave, k2Wave, -k2Wave} : Finset Wave)) :
    twoModeRawFun k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases hk with ⟨h1, h2, h3, h4⟩
  unfold twoModeRawFun
  rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg (not_or.mpr ⟨h3, h4⟩)]

private lemma twoModeRawFun_memℓp : Memℓp twoModeRawFun 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine summable_of_ne_finset_zero (s := ({k1Wave, -k1Wave, k2Wave, -k2Wave} : Finset Wave)) ?_
  intro k hk
  rw [twoModeRawFun_support k hk, norm_zero]

/-- Concrete 2-mode non-shear base velocity `twoModeBaseState : PhysicalWienerSpace 2`. -/
noncomputable def twoModeBaseState : PhysicalWienerSpace 2 :=
  let raw : WienerSpace 2 := ⟨⟨twoModeRawFun, twoModeRawFun_memℓp⟩⟩
  have hmem : raw ∈ physicalSubmodule 2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro k i
      unfold toCoeff raw
      have hw_neg : wWeight 2 (-k) = wWeight 2 k := by
        unfold wWeight qNorm; rw [qNormSq_neg]
      rw [hw_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
      congr 1
      change twoModeRawFun (-k) i = (starRingEnd ℂ) (twoModeRawFun k i)
      have hreal : ∀ m : Wave, twoModeRawFun (-m) = twoModeRawFun m ∧
          (starRingEnd ℂ) (twoModeRawFun m i) = twoModeRawFun m i := by
        intro m
        unfold twoModeRawFun
        have h1 : (-m = k1Wave ∨ -m = -k1Wave) ↔ (m = k1Wave ∨ m = -k1Wave) := by
          constructor <;> rintro (h | h)
          · right; exact neg_eq_iff_eq_neg.mp h
          · left; exact neg_injective h
          · right; rw [h]
          · left; rw [h, neg_neg]
        have h2 : (-m = k2Wave ∨ -m = -k2Wave) ↔ (m = k2Wave ∨ m = -k2Wave) := by
          constructor <;> rintro (h | h)
          · right; exact neg_eq_iff_eq_neg.mp h
          · left; exact neg_injective h
          · right; rw [h]
          · left; rw [h, neg_neg]
        refine ⟨by simp only [h1, h2], ?_⟩
        split_ifs
        · fin_cases i <;> simp [map_ofNat]
        · fin_cases i <;> simp [map_ofNat]
        · simp
      rw [(hreal k).1, (hreal k).2]
    · intro k
      unfold toCoeff raw
      have hpull : (∑ j : Fin 3, (qVec k j : ℂ) * ((((wWeight 2 k)⁻¹ : ℝ) : ℂ) * twoModeRawFun k j)) =
          (((wWeight 2 k)⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (qVec k j : ℂ) * twoModeRawFun k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]
      suffices h0 : (∑ j : Fin 3, (qVec k j : ℂ) * twoModeRawFun k j) = 0 by rw [h0, mul_zero]
      unfold twoModeRawFun
      split_ifs with h1 h2
      · rcases h1 with rfl | rfl <;>
          simp [Fin.sum_univ_three, qVec, k1Wave]
      · rcases h2 with rfl | rfl <;>
          simp [Fin.sum_univ_three, qVec, k2Wave]
      · simp
    · intro i
      unfold toCoeff raw
      have h0 : twoModeRawFun 0 = 0 := by
        refine twoModeRawFun_support 0 ?_
        have hd := four_waves_distinct
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1.symm,
          hd.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.symm⟩
      change (((wWeight 2 0)⁻¹ : ℝ) : ℂ) * twoModeRawFun 0 i = 0
      rw [h0]; simp
  ⟨raw, hmem⟩

/-- Exact norm of `twoModeBaseState` in `PhysicalWienerSpace 2`: `‖twoModeBaseState‖ = 1 / 8`. -/
theorem twoModeBaseState_norm : ‖twoModeBaseState‖ = (1 / 8 : ℝ) := by
  change ‖twoModeBaseState.1.toLp‖ = 1 / 8
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  change (∑' k : Wave, ‖twoModeRawFun k‖) = (8 : ℝ)⁻¹
  rw [tsum_eq_sum (s := ({k1Wave, -k1Wave, k2Wave, -k2Wave} : Finset Wave)) fun k hk => by
    rw [twoModeRawFun_support k hk, norm_zero]]
  have hd := four_waves_distinct
  rw [Finset.sum_insert (by simp [hd.1, hd.2.1, hd.2.2.1]),
      Finset.sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
      Finset.sum_insert (by simp [hd.2.2.2.2.2.1]),
      Finset.sum_singleton]
  have h1 : ‖twoModeRawFun k1Wave‖ = 1 / 32 := by
    unfold twoModeRawFun; rw [if_pos (Or.inl rfl)]; exact norm_twoModeRawFun_e1
  have h2 : ‖twoModeRawFun (-k1Wave)‖ = 1 / 32 := by
    unfold twoModeRawFun; rw [if_pos (Or.inr rfl)]; exact norm_twoModeRawFun_e1
  have h3 : ‖twoModeRawFun k2Wave‖ = 1 / 32 := by
    unfold twoModeRawFun
    rw [if_neg (not_or.mpr ⟨hd.2.1.symm, hd.2.2.2.1.symm⟩), if_pos (Or.inl rfl)]
    exact norm_twoModeRawFun_e2
  have h4 : ‖twoModeRawFun (-k2Wave)‖ = 1 / 32 := by
    unfold twoModeRawFun
    rw [if_neg (not_or.mpr ⟨hd.2.2.1.symm, hd.2.2.2.2.1.symm⟩), if_pos (Or.inr rfl)]
    exact norm_twoModeRawFun_e2
  rw [h1, h2, h3, h4]
  norm_num

/-- `twoModeBaseState` is genuinely non-shear: its nonlinear Leray-projected convection is
strictly nonzero at the sum mode `k₁ + k₂ = (1, 0, 1)`. -/
theorem twoModeBaseState_convection_ne_zero :
    lerayConvOp twoModeBaseState twoModeBaseState ≠ 0 := by
  intro hzero
  have h0 : toCoeff 0 (lerayConvOp twoModeBaseState twoModeBaseState).1 (k1Wave + k2Wave) 1 = 0 := by
    rw [hzero]; exact toCoeff_zero 0 (k1Wave + k2Wave) 1
  rw [toCoeff_lerayConvOp] at h0
  have hk_ne : k1Wave + k2Wave ≠ 0 := by
    intro h; have := congrFun h 0; simp [k1Wave, k2Wave] at this
  have hq1 : qVec (k1Wave + k2Wave) 1 = 0 := by simp [qVec, k1Wave, k2Wave]
  have hleray :
      lerayProj (convectionBilin (toCoeff 2 twoModeBaseState.1) (toCoeff 2 twoModeBaseState.1))
        (k1Wave + k2Wave) 1 =
      convectionBilin (toCoeff 2 twoModeBaseState.1) (toCoeff 2 twoModeBaseState.1)
        (k1Wave + k2Wave) 1 := by
    unfold lerayProj
    rw [if_neg hk_ne, hq1]
    simp
  rw [hleray] at h0
  unfold convectionBilin at h0
  have honly : ∀ l : Wave, l ≠ k2Wave →
      (∑ j : Fin 3, toCoeff 2 twoModeBaseState.1 (k1Wave + k2Wave - l) j *
        ((qVec l j : ℂ) * Complex.I)) * toCoeff 2 twoModeBaseState.1 l 1 = 0 := by
    intro l hl
    by_cases hlm : l = -k2Wave
    · subst hlm
      have hdiff_notin : k1Wave + k2Wave - -k2Wave ∉
          ({k1Wave, -k1Wave, k2Wave, -k2Wave} : Finset Wave) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
        · have := congrFun h 0; simp [k1Wave, k2Wave] at this
        · have := congrFun h 0; simp [k1Wave, k2Wave] at this
        · have := congrFun h 0; simp [k1Wave, k2Wave] at this
        · have := congrFun h 0; simp [k1Wave, k2Wave] at this
      have hzero_coeff : ∀ j : Fin 3,
          toCoeff 2 twoModeBaseState.1 (k1Wave + k2Wave - -k2Wave) j = 0 := fun j => by
        unfold toCoeff twoModeBaseState
        change (((wWeight 2 (k1Wave + k2Wave - -k2Wave))⁻¹ : ℝ) : ℂ) *
          twoModeRawFun (k1Wave + k2Wave - -k2Wave) j = 0
        rw [twoModeRawFun_support _ hdiff_notin]; simp
      simp_rw [hzero_coeff, zero_mul, Finset.sum_const_zero, zero_mul]
    · have hl1 : toCoeff 2 twoModeBaseState.1 l 1 = 0 := by
        unfold toCoeff twoModeBaseState
        change (((wWeight 2 l)⁻¹ : ℝ) : ℂ) * twoModeRawFun l 1 = 0
        unfold twoModeRawFun
        split_ifs with h1 h2
        · simp
        · exfalso; rcases h2 with rfl | rfl
          · exact hl rfl
          · exact hlm rfl
        · simp
      rw [hl1, mul_zero]
  rw [tsum_eq_single k2Wave honly] at h0
  have hsub : k1Wave + k2Wave - k2Wave = k1Wave := by abel
  rw [hsub] at h0
  have hd := four_waves_distinct
  have ha1 : ∀ j : Fin 3, toCoeff 2 twoModeBaseState.1 k1Wave j =
      if j = 0 then (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ) else 0 := by
    intro j
    unfold toCoeff twoModeBaseState
    change (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * twoModeRawFun k1Wave j = _
    unfold twoModeRawFun
    rw [if_pos (Or.inl rfl)]
    fin_cases j <;> simp
  have ha2 : toCoeff 2 twoModeBaseState.1 k2Wave 1 =
      (((wWeight 2 k2Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ) := by
    unfold toCoeff twoModeBaseState
    change (((wWeight 2 k2Wave)⁻¹ : ℝ) : ℂ) * twoModeRawFun k2Wave 1 = _
    unfold twoModeRawFun
    rw [if_neg (not_or.mpr ⟨hd.2.1.symm, hd.2.2.2.1.symm⟩), if_pos (Or.inl rfl)]
    rfl
  simp only [Fin.sum_univ_three, ha1, ha2, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    zero_mul, add_zero] at h0
  have hq20 : qVec k2Wave 0 = 2 * Real.pi := by simp [qVec, k2Wave]
  rw [hq20] at h0
  have hw1_ne : (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (wWeight_pos 2 k1Wave).ne')
  have hw2_ne : (((wWeight 2 k2Wave)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (wWeight_pos 2 k2Wave).ne')
  have h32_ne : ((1 / 32 : ℝ) : ℂ) ≠ 0 := by norm_num
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hne :
      (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        ((((wWeight 2 k2Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hw1_ne h32_ne) (mul_ne_zero h2pi_ne hI_ne))
      (mul_ne_zero hw2_ne h32_ne)
  exact hne h0

/-- Concrete nonzero steady forcing `f = L_1(twoModeBaseState)` in `PhysicalWienerSpace 0`. -/
noncomputable def twoModeForcing : PhysicalWienerSpace 0 :=
  stokesOp 1 zero_lt_one twoModeBaseState

/-- `twoModeForcing` is strictly nonzero (`‖twoModeForcing‖ = 1/8`). -/
theorem twoModeForcing_ne_zero : twoModeForcing ≠ 0 := by
  intro h0
  have h1 : stokesInvOp 1 zero_lt_one twoModeForcing = 0 := by rw [h0, map_zero]
  have hid : stokesInvOp 1 zero_lt_one (stokesOp 1 zero_lt_one twoModeBaseState) = twoModeBaseState := by
    have h := DFunLike.congr_fun (stokesInvOp_comp_stokesOp 1 zero_lt_one) twoModeBaseState
    simpa using h
  rw [twoModeForcing, hid] at h1
  have hnorm := twoModeBaseState_norm
  rw [h1, norm_zero] at hnorm
  norm_num at hnorm

/-- Discharged `SteadyPremises` for `twoModeBaseState` and `twoModeForcing` at `nu = 1`
for the dyadic tuple `(y=1, z1=16, z2=64, r=4, G=6)` (`Y=1/64, Z1=1/4, Z2=1, r=1/16`). -/
theorem twoMode_steady_premises_discharged :
    SteadyPremises (stokesOp 1 zero_lt_one) lerayConvOp (stokesInvOp 1 zero_lt_one)
      twoModeBaseState twoModeForcing (castRadiiData (decodeRadiiNat 1 16 64 4 6)) := by
  refine stokes_preconditioner_steady_premises zero_lt_one twoModeBaseState twoModeForcing _ ?_ ?_ ?_
  · have hres : stokesOp 1 zero_lt_one twoModeBaseState +
        lerayConvOp twoModeBaseState twoModeBaseState - twoModeForcing =
        lerayConvOp twoModeBaseState twoModeBaseState := by
      unfold twoModeForcing; abel
    rw [hres, inv_one, one_mul]
    have hle := lerayConvOp_norm_le twoModeBaseState twoModeBaseState
    rw [twoModeBaseState_norm] at hle
    have hq : (castRadiiData (decodeRadiiNat 1 16 64 4 6)).Y = (1 / 64 : ℝ) := by
      simp [castRadiiData, decodeRadiiNat]; norm_num
    rw [hq]
    linarith
  · rw [inv_one, twoModeBaseState_norm]
    have hq : (castRadiiData (decodeRadiiNat 1 16 64 4 6)).Z1 = (1 / 4 : ℝ) := by
      simp [castRadiiData, decodeRadiiNat]; norm_num
    rw [hq]
    norm_num
  · rw [inv_one]
    have hq : (castRadiiData (decodeRadiiNat 1 16 64 4 6)).Z2 = (1 : ℝ) := by
      simp [castRadiiData, decodeRadiiNat]; norm_num
    rw [hq]

/-- **Headline Closure (Minimal-TCB Mirror Route):** Unconditional existence and local uniqueness
of a NONZERO classical `C^{1,2}` 3D forced steady Navier-Stokes solution near `twoModeBaseState`
(`1/16 ≤ ‖uStar‖`, `uStar ≠ 0`, `twoModeForcing ≠ 0`, `lerayConvOp twoModeBaseState twoModeBaseState ≠ 0`),
certified by `radiiContractionMirror 1 16 64 4 6 = true` via `decide` with zero analytic premises
and only `[propext, Classical.choice, Quot.sound]`. -/
theorem mirror_unconditional_nonzero_3d_ns_classical
    {t0 t1 : ℝ} (ht01 : t0 < t1) :
    radiiContractionMirror 1 16 64 4 6 = true ∧
    ∃! uStar : PhysicalWienerSpace 2,
      uStar ∈ Metric.closedBall twoModeBaseState (1 / 16 : ℝ) ∧
      uStar ≠ 0 ∧ (1 / 16 : ℝ) ≤ ‖uStar‖ ∧
      (∀ k i, ((1 * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 twoModeForcing.1 k i) ∧
      IsClassicalForced3DNSSolution 1 t0 t1
        (fun _ => toCoeff 2 uStar.1) (fun _ => toCoeff 0 twoModeForcing.1) := by
  have hmir : radiiContractionMirror 1 16 64 4 6 = true := by decide
  refine ⟨hmir, ?_⟩
  have hns := mirror_steady_ns_meaning 1 16 64 4 6 hmir zero_lt_one ht01
    twoMode_steady_premises_discharged
  have hr : (castRadiiData (decodeRadiiNat 1 16 64 4 6)).r = (1 / 16 : ℝ) := by
    simp [castRadiiData, decodeRadiiNat]; norm_num
  rw [hr] at hns
  obtain ⟨uStar, ⟨hmem, hpde, hcl⟩, huniq⟩ := hns
  have hnorm_lb : (1 / 16 : ℝ) ≤ ‖uStar‖ := by
    have hdist : ‖uStar - twoModeBaseState‖ ≤ 1 / 16 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    have hrev : ‖twoModeBaseState‖ - ‖uStar‖ ≤ ‖uStar - twoModeBaseState‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le twoModeBaseState uStar
    rw [twoModeBaseState_norm] at hrev
    linarith
  have hne0 : uStar ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_lb; norm_num at hnorm_lb
  refine ⟨uStar, ⟨hmem, hne0, hnorm_lb, hpde, hcl⟩, ?_⟩
  rintro v ⟨hv_mem, _, _, hv_pde, hv_cl⟩
  exact huniq v ⟨hv_mem, hv_pde, hv_cl⟩

set_option exponentiation.threshold 520 in
/-- **Headline Closure (Charon/Aeneas Extracted Rust Kernel Route):** Certifies the exact same
nonzero classical `C^{1,2}` 3D forced steady Navier-Stokes solution directly through the
Charon/Aeneas-extracted `hom_poly.kernel.check_radii_polynomial_contraction` returning `ok Ok`. -/
theorem aeneas_unconditional_nonzero_3d_ns_classical
    {t0 t1 : ℝ} (ht01 : t0 < t1) :
    hom_poly.kernel.check_radii_polynomial_contraction 1#u128 16#u128 64#u128 4#u128 6#u32 =
      Result.ok hom_poly.kernel.HomStatus.Ok ∧
    ∃! uStar : PhysicalWienerSpace 2,
      uStar ∈ Metric.closedBall twoModeBaseState (1 / 16 : ℝ) ∧
      uStar ≠ 0 ∧ (1 / 16 : ℝ) ≤ ‖uStar‖ ∧
      (∀ k i, ((1 * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 twoModeForcing.1 k i) ∧
      IsClassicalForced3DNSSolution 1 t0 t1
        (fun _ => toCoeff 2 uStar.1) (fun _ => toCoeff 0 twoModeForcing.1) := by
  have hpred : RadiiRatPredicate (decodeRadiiU128 1#u128 16#u128 64#u128 4#u128 6#u32) :=
    (mirror_radii_iff_predicate 1 16 64 4 6).mp (by decide)
  have hpow512 : 2 ^ 16 < 2 ^ 512 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 16 < 512)
  have h_ok :
      hom_poly.kernel.check_radii_polynomial_contraction 1#u128 16#u128 64#u128 4#u128 6#u32 =
        Result.ok hom_poly.kernel.HomStatus.Ok :=
    aeneas_radii_complete_on_safe_inputs 1#u128 16#u128 64#u128 4#u128 6#u32
      (by decide) hpred
      (lt_trans (by decide : 2 ^ (2 * 6) < 2 ^ 16) hpow512)
      (lt_trans (by decide : 1 * 2 ^ (2 * 6) < 2 ^ 16) hpow512)
      (lt_trans (by decide : 16 * 4 * 2 ^ 6 < 2 ^ 16) hpow512)
      (lt_trans (by decide : 4 * 4 < 2 ^ 16) hpow512)
      (lt_trans (by decide : 64 * 4 * 4 < 2 ^ 16) hpow512)
      (lt_trans (by decide : 4 * 2 ^ (2 * 6) < 2 ^ 16) hpow512)
  refine ⟨h_ok, ?_⟩
  have hns := aeneas_steady_ns_meaning 1#u128 16#u128 64#u128 4#u128 6#u32 h_ok
    zero_lt_one ht01 twoMode_steady_premises_discharged
  have hr : (castRadiiData (decodeRadiiU128 1#u128 16#u128 64#u128 4#u128 6#u32)).r = (1 / 16 : ℝ) := by
    simp [castRadiiData, decodeRadiiU128, decodeRadiiNat]; norm_num
  rw [hr] at hns
  obtain ⟨uStar, ⟨hmem, hpde, hcl⟩, huniq⟩ := hns
  have hnorm_lb : (1 / 16 : ℝ) ≤ ‖uStar‖ := by
    have hdist : ‖uStar - twoModeBaseState‖ ≤ 1 / 16 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    have hrev : ‖twoModeBaseState‖ - ‖uStar‖ ≤ ‖uStar - twoModeBaseState‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le twoModeBaseState uStar
    rw [twoModeBaseState_norm] at hrev
    linarith
  have hne0 : uStar ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_lb; norm_num at hnorm_lb
  refine ⟨uStar, ⟨hmem, hne0, hnorm_lb, hpde, hcl⟩, ?_⟩
  rintro v ⟨hv_mem, _, _, hv_pde, hv_cl⟩
  exact huniq v ⟨hv_mem, hv_pde, hv_cl⟩

end Navier.HomPolyCapture.Meaning.RadiiSteady
