/-
  Navier.HomPolyCapture.StreamingAndGateRefinement

  End-to-end Charon/Aeneas refinement proofs for the five extended `no_std` fixed-width
  kernels in `crates/navier-arith/src/hom_poly/kernel.rs`, directly linked to the Batch 9
  through Batch 12 analytical bridge theorems:

  1. `check_u512_product_lt_shifted`: exact division-free `U512` shifted-product gate
     (`a * b * 2^s_l < (or <=) c * d * 2^s_r`), bridged to Batch 10's fourth-power Gevrey
     Picard fixed-point gate (`fourier_agmon_gevrey_gates_and_decay_maxima`).
  2. `check_temporal_block_majorant` (K3): exact `U256` column-sum majorant gate, bridged to
     Batch 10's finite and countable `l^1` induced operator norm majorants
     (`mixed_l1_h2_coercive_resolvent_and_column_majorant`).
  3. `check_weighted_matrix_contraction_2x2` (F1): exact `U512` coupled `2 x 2` weighted
     matrix contraction gate, bridged to a weighted `l^infty` contraction factor `κ < 1` and
     unique coupled Banach fixed points on `E0 × E1`.
  4. `check_parametric_continuation_gate`: exact `U512` vertical-damping, parametric
     radii-polynomial, and transversality gate, bridged to Batch 11's vertical-damping and
     parametric continuation theorems (`vertical_damping_split_and_sharpened_gates`,
     `parametric_continuation_gate_log2_and_negative_radius_refutation`) and Batch 12's
     concrete steady forced classical 3D Navier-Stokes branch (`two_space_banach_radii_polynomial`,
     `concrete_steady_3d_ns_residual_iff`, `steady_wiener2_to_classical_forced_3d_ns`).
  5. `check_sym_matrix_factor_dd_deg0`: exact `O(1)`-stack row-streaming degree-0 symmetric
     factor-DD verifier (`dim <= 200`, `rank <= 200`), bridged to Batch 9's
     `integer_factor_dd_sound` and a quantitative SPD/PSD quadratic-form lower bound.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib
import Navier.HomPolyCapture.MatrixFactorDDRefinement
import Navier.EquivariantGramSchurAndNonQuadraticBasinHypotheses
import Navier.HilbertTailSmoothingAndTameMetricHypotheses
import Navier.GlobalOccupationTailAnd3DChaosFrontierHypotheses
import Navier.BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.I320ElevateEqualRefinement
open Navier.HomPolyCapture.MulDerivRefinement
open Navier.HomPolyCapture.LinearWronskianRefinement

namespace Navier.HomPolyCapture.StreamingAndGateRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520
set_option maxHeartbeats 1600000

/-! ## 1. Shared Slice, Arithmetic, and Index Geometry Helpers -/

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem slice_index_usize_eq {α : Type} (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  have hspec := Slice.index_usize_spec s i (by simpa [Slice.length] using hi)
  obtain ⟨x, hcall, hval⟩ := spec_imp_exists hspec
  rw [hcall]
  exact congrArg ok (by simpa using hval)

/-- Total 256-bit unsigned accessor for a slice of 4-limb words. -/
def sliceMag4Val (s : Slice (Array U64 4#usize)) (idx : ℕ) : ℕ :=
  match s.val[idx]? with
  | some a => mag4Val a
  | none => 0

theorem sliceMag4Val_eq_getElem (s : Slice (Array U64 4#usize)) {idx : ℕ}
    (hidx : idx < s.val.length) :
    sliceMag4Val s idx = mag4Val (s.val[idx]'hidx) := by
  unfold sliceMag4Val
  rw [List.getElem?_eq_getElem hidx]

/-- Total signed 256-bit accessor for a slice of `I256` words. -/
def sliceI256At (s : Slice hom_poly.kernel.I256) (idx : ℕ) : hom_poly.kernel.I256 :=
  (s.val[idx]?).getD hom_poly.kernel.I256_ZERO

theorem sliceI256At_eq_getElem (s : Slice hom_poly.kernel.I256) {idx : ℕ}
    (hidx : idx < s.val.length) :
    sliceI256At s idx = s.val[idx]'hidx := by
  unfold sliceI256At
  simp [List.getElem?_eq_getElem hidx]

/-- Column-major symmetric upper-triangle slot for any `(a, b)`. -/
def symDdSlot (a b : ℕ) : ℕ :=
  if a ≤ b then b * (b + 1) / 2 + a else a * (a + 1) / 2 + b

theorem symDdSlot_comm (a b : ℕ) : symDdSlot a b = symDdSlot b a := by
  unfold symDdSlot
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have : a = b := by omega
      subst this; simp
    · simp [h1, h2]
  · have h2 : b ≤ a := by omega
    simp [h1, h2]

private theorem two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide), mul_add, ih]

theorem symDdSlot_lt_tri {a b dim : ℕ} (ha : a < dim) (hb : b < dim) :
    symDdSlot a b < dim * (dim + 1) / 2 := by
  have hlt : ∀ {u v : ℕ}, u ≤ v → v < dim → v * (v + 1) / 2 + u < dim * (dim + 1) / 2 := by
    intro u v huv hv
    have h1 := two_mul_tri_nat v
    have h2 := two_mul_tri_nat dim
    have hle : v + 1 ≤ dim := hv
    nlinarith
  unfold symDdSlot
  split_ifs with h
  · exact hlt h hb
  · exact hlt (by omega) ha

private theorem i320Val_abs_eq_mag5Val (x : hom_poly.kernel.I320) :
    |i320Val x| = (mag5Val x.limbs : ℤ) := by
  unfold i320Val
  cases x.negative <;> simp

private theorem mag4Val_eq_mag5Val_ext (a : Array U64 4#usize) :
    let l0 := a.val[0]'(by have := a.property; scalar_tac)
    let l1 := a.val[1]'(by have := a.property; scalar_tac)
    let l2 := a.val[2]'(by have := a.property; scalar_tac)
    let l3 := a.val[3]'(by have := a.property; scalar_tac)
    mag5Val (Array.make 5#usize [l0, l1, l2, l3, 0#u64]) = mag4Val a := by
  intro l0 l1 l2 l3
  have hlen : a.val.length = 4 := by have := a.property; scalar_tac
  unfold mag5Val prefixVal limbVal
  rw [mag4Val_eq_getElem a]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : (Array.make 5#usize [l0, l1, l2, l3, 0#u64]).val[0]? = some l0 := rfl
  have h1 : (Array.make 5#usize [l0, l1, l2, l3, 0#u64]).val[1]? = some l1 := rfl
  have h2 : (Array.make 5#usize [l0, l1, l2, l3, 0#u64]).val[2]? = some l2 := rfl
  have h3 : (Array.make 5#usize [l0, l1, l2, l3, 0#u64]).val[3]? = some l3 := rfl
  have h4 : (Array.make 5#usize [l0, l1, l2, l3, 0#u64]).val[4]? = some 0#u64 := rfl
  rw [h0, h1, h2, h3, h4]
  simp only [Option.map_some, Option.getD_some]
  have hz : (0#u64).val = 0 := rfl
  rw [hz]
  dsimp only [l0, l1, l2, l3]
  ring

private theorem zero4_mag4Val : mag4Val (Array.repeat 4#usize 0#u64) = 0 := by
  rw [mag4Val_eq_prefixVal]
  exact prefixVal_repeat_zero 4

private theorem u512_val_lt (a : Array U64 8#usize) : u512Val a < 2 ^ 512 := by
  unfold u512Val
  simpa using prefixVal_lt a 8

/-! ## 2. Exact Refinement of `check_u512_product_lt_shifted` & Batch 10 Gevrey Picard Bridge -/

/-- **End-to-end Rust-to-`ℕ` refinement of `hom_poly.kernel.check_u512_product_lt_shifted`:**
whenever the Charon/Aeneas-extracted function returns `ok HomStatus.Ok`, the exact shifted
product inequality `a * b * 2^shift_lhs < c * d * 2^shift_rhs` (when `strict = true`) or
`a * b * 2^shift_lhs ≤ c * d * 2^shift_rhs` (when `strict = false`) holds over `ℕ`. -/
theorem check_u512_product_lt_shifted_sound
    (a b : Array U64 4#usize) (shift_lhs : U32)
    (c d : Array U64 4#usize) (shift_rhs : U32) (strict : Bool)
    (h_ok : hom_poly.kernel.check_u512_product_lt_shifted a b shift_lhs c d shift_rhs strict =
      ok hom_poly.kernel.HomStatus.Ok) :
    if strict then
      mag4Val a * mag4Val b * 2 ^ shift_lhs.val < mag4Val c * mag4Val d * 2 ^ shift_rhs.val
    else
      mag4Val a * mag4Val b * 2 ^ shift_lhs.val ≤ mag4Val c * mag4Val d * 2 ^ shift_rhs.val := by
  unfold hom_poly.kernel.check_u512_product_lt_shifted at h_ok
  obtain ⟨a1, ha1_call, ha1_eq⟩ := spec_imp_exists (mul_mag4_full_spec a b)
  obtain ⟨a2, ha2_call, ha2_eq⟩ := spec_imp_exists (mul_mag4_full_spec c d)
  rw [ha1_call, bind_tc_ok, ha2_call, bind_tc_ok] at h_ok
  by_cases hge : shift_lhs ≥ shift_rhs
  · rw [if_pos hge] at h_ok
    have hge_nat : shift_rhs.val ≤ shift_lhs.val := (UScalar.le_equiv _ _).mp hge
    obtain ⟨rem_l, hrem_call, hrem_val⟩ :=
      spec_imp_exists (U32.sub_spec (x := shift_lhs) (y := shift_rhs) (by omega))
    rw [hrem_call, bind_tc_ok] at h_ok
    obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_shl_spec { limbs := a1 } rem_l)
    rw [ho_call, bind_tc_ok] at h_ok
    cases o with
    | none => simp at h_ok
    | some lhs_s =>
      dsimp only at h_ok ho_post
      obtain ⟨ord, hord_call, hord_lt, hord_eq, _⟩ :=
        spec_imp_exists (u512_cmp_spec lhs_s { limbs := a2 })
      rw [hord_call, bind_tc_ok] at h_ok
      have hpow_split : 2 ^ shift_lhs.val = 2 ^ rem_l.val * 2 ^ shift_rhs.val := by
        rw [← pow_add]; congr 1; omega
      have hpow_pos : 0 < 2 ^ shift_rhs.val := Nat.two_pow_pos _
      cases strict with
      | true =>
        simp only [↓reduceIte] at h_ok ⊢
        by_cases hlt0 : ord < 0#i8
        · have hord_neg : ord.val = -1 := by
            have h1 : ord.val < 0 := (IScalar.lt_equiv _ _).mp hlt0
            have htri : u512Val lhs_s.limbs < u512Val a2 ∨ u512Val lhs_s.limbs = u512Val a2 ∨
                u512Val a2 < u512Val lhs_s.limbs := lt_trichotomy _ _
            rcases htri with h | h | h
            · exact hord_lt.mpr h
            · have := hord_eq.mpr h; omega
            · exfalso
              have hnotlt : ¬ u512Val lhs_s.limbs < u512Val a2 := by omega
              have hne : u512Val lhs_s.limbs ≠ u512Val a2 := by omega
              have h1' : ord.val ≠ -1 := fun heq => hnotlt (hord_lt.mp heq)
              have h0' : ord.val ≠ 0 := fun heq => hne (hord_eq.mp heq)
              -- `u512_cmp` only takes values in `{-1, 0, 1}`, and `a2 < lhs_s` forces `ord = 1`.
              have : ord.val = 1 := by
                have hgt_spec := (u512_cmp_spec lhs_s { limbs := a2 })
                obtain ⟨ord', hord'_call, _, _, hgt'⟩ := spec_imp_exists hgt_spec
                rw [hord_call] at hord'_call
                have heq_ord : ord = ord' := ok.inj hord'_call
                rw [heq_ord]
                exact hgt'.mpr h
              omega
          have hlt_u : u512Val lhs_s.limbs < u512Val a2 := hord_lt.mp hord_neg
          rw [ho_post, ha1_eq, ha2_eq] at hlt_u
          rw [hpow_split, ← mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hlt_u hpow_pos
        · simp [hlt0] at h_ok
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h_ok ⊢
        by_cases hle0 : ord ≤ 0#i8
        · have hle_u : u512Val lhs_s.limbs ≤ u512Val a2 := by
            by_contra hgt
            push Not at hgt
            obtain ⟨ord', hord'_call, _, _, hgt'⟩ :=
              spec_imp_exists (u512_cmp_spec lhs_s { limbs := a2 })
            rw [hord_call] at hord'_call
            have heq_ord : ord = ord' := ok.inj hord'_call
            have h1 : ord.val = 1 := by rw [heq_ord]; exact hgt'.mpr hgt
            have hle_val : ord.val ≤ 0 := (IScalar.le_equiv _ _).mp hle0
            omega
          rw [ho_post, ha1_eq, ha2_eq] at hle_u
          rw [hpow_split, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hle_u
        · simp [hle0] at h_ok
  · rw [if_neg hge] at h_ok
    have hlt_nat : shift_lhs.val < shift_rhs.val := by
      have : ¬ shift_rhs.val ≤ shift_lhs.val := fun h => hge ((UScalar.le_equiv _ _).mpr h)
      omega
    obtain ⟨rem_r, hrem_call, hrem_val⟩ :=
      spec_imp_exists (U32.sub_spec (x := shift_rhs) (y := shift_lhs) (by omega))
    rw [hrem_call, bind_tc_ok] at h_ok
    obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_shl_spec { limbs := a2 } rem_r)
    rw [ho_call, bind_tc_ok] at h_ok
    have hpow_split : 2 ^ shift_rhs.val = 2 ^ rem_r.val * 2 ^ shift_lhs.val := by
      rw [← pow_add]; congr 1; omega
    have hpow_pos : 0 < 2 ^ shift_lhs.val := Nat.two_pow_pos _
    cases o with
    | none =>
      dsimp only at ho_post
      have ha1_lt : u512Val a1 < 2 ^ 512 := u512_val_lt a1
      have hlt_u : u512Val a1 < u512Val a2 * 2 ^ rem_r.val := lt_of_lt_of_le ha1_lt ho_post
      rw [ha1_eq, ha2_eq] at hlt_u
      have hlt_full : mag4Val a * mag4Val b * 2 ^ shift_lhs.val <
          mag4Val c * mag4Val d * 2 ^ shift_rhs.val := by
        rw [hpow_split, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hlt_u hpow_pos
      cases strict <;> simp [hlt_full, hlt_full.le]
    | some rhs_s =>
      dsimp only at h_ok ho_post
      obtain ⟨ord, hord_call, hord_lt, _, hord_gt⟩ :=
        spec_imp_exists (u512_cmp_spec { limbs := a1 } rhs_s)
      rw [hord_call, bind_tc_ok] at h_ok
      cases strict with
      | true =>
        simp only [↓reduceIte] at h_ok ⊢
        by_cases hlt0 : ord < 0#i8
        · have hlt_u : u512Val a1 < u512Val rhs_s.limbs := by
            have h1 : ord.val < 0 := (IScalar.lt_equiv _ _).mp hlt0
            by_contra hnotlt
            push Not at hnotlt
            rcases Nat.eq_or_lt_of_le hnotlt with heq | hgt
            · obtain ⟨ord', hord'_call, _, hord'_eq, _⟩ :=
                spec_imp_exists (u512_cmp_spec { limbs := a1 } rhs_s)
              rw [hord_call] at hord'_call
              have : ord.val = 0 := by rw [ok.inj hord'_call]; exact hord'_eq.mpr heq.symm
              omega
            · have : ord.val = 1 := hord_gt.mpr hgt
              omega
          rw [ho_post, ha1_eq, ha2_eq] at hlt_u
          rw [hpow_split, ← mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hlt_u hpow_pos
        · simp [hlt0] at h_ok
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h_ok ⊢
        by_cases hle0 : ord ≤ 0#i8
        · have hle_u : u512Val a1 ≤ u512Val rhs_s.limbs := by
            by_contra hgt
            push Not at hgt
            have h1 : ord.val = 1 := hord_gt.mpr hgt
            have hle_val : ord.val ≤ 0 := (IScalar.le_equiv _ _).mp hle0
            omega
          rw [ho_post, ha1_eq, ha2_eq] at hle_u
          rw [hpow_split, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hle_u
        · simp [hle0] at h_ok

/-- **Batch 10 Bridge (`check_u512_product_lt_shifted` → Gevrey Fourth-Power Picard Fixed Point):**
Whenever two calls to the Charon/Aeneas-extracted Rust kernel `check_u512_product_lt_shifted`
certify the dyadic rational fourth-power Gevrey lifespan inequalities
`512 * T * A_U^2 ≤ nu` and `32768 * T * C_A^4 * rho^4 ≤ nu^3`
(via `T_num * AU_sq_num * 2^(9 + s_nu) ≤ nu_num * 1 * 2^(s_T + s_AU2)` and
`T_num * CArho4_num * 2^(15 + s_nu3) ≤ nu3_num * 1 * 2^(s_T + s_CArho4)`),
Batch 10's `fourier_agmon_gevrey_gates_and_decay_maxima` immediately produces
`L ≤ 1/4`, `Q * rho ≤ 1/8`, self-mapping of `closedBall 0 (2 * rho)`, and a UNIQUE fixed point
for any abstract Banach Picard map `Φ : X → X`. -/
theorem aeneas_u512_shifted_product_to_gevrey_picard_fixed_point
    (t_num au_sq_num nu_num carho4_num nu3_num one4 : Array U64 4#usize)
    (s_lhs1 s_rhs1 s_lhs2 s_rhs2 : U32)
    (hone : mag4Val one4 = 1)
    (h_ok1 : hom_poly.kernel.check_u512_product_lt_shifted t_num au_sq_num s_lhs1 nu_num one4 s_rhs1 false =
      ok hom_poly.kernel.HomStatus.Ok)
    (h_ok2 : hom_poly.kernel.check_u512_product_lt_shifted t_num carho4_num s_lhs2 nu3_num one4 s_rhs2 false =
      ok hom_poly.kernel.HomStatus.Ok)
    {nu AU CA rho T : ℝ} (hnu : 0 < nu) (hAU : 0 ≤ AU) (hCA : 0 ≤ CA) (hrho : 0 < rho) (hT : 0 < T)
    (h_dom1 : 512 * T * AU ^ 2 / nu ≤
      ((mag4Val t_num : ℝ) * (mag4Val au_sq_num : ℝ) * (2 : ℝ) ^ s_lhs1.val) /
        ((mag4Val nu_num : ℝ) * (2 : ℝ) ^ s_rhs1.val))
    (h_nu1_pos : 0 < mag4Val nu_num)
    (h_dom2 : 32768 * T * CA ^ 4 * rho ^ 4 / nu ^ 3 ≤
      ((mag4Val t_num : ℝ) * (mag4Val carho4_num : ℝ) * (2 : ℝ) ^ s_lhs2.val) /
        ((mag4Val nu3_num : ℝ) * (2 : ℝ) ^ s_rhs2.val))
    (h_nu3_pos : 0 < mag4Val nu3_num) :
    let L : ℝ := Real.sqrt (32 * T / nu) * AU
    let Q : ℝ := (8 * T / nu ^ 3) ^ ((1 / 4 : ℝ)) * CA
    L ≤ 1 / 4 ∧ Q * rho ≤ 1 / 8 ∧
    (∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Φ : X → X),
      ‖Φ 0‖ ≤ rho →
      (∀ u ∈ Metric.closedBall (0 : X) (2 * rho), ∀ v ∈ Metric.closedBall (0 : X) (2 * rho),
        ‖Φ u - Φ v‖ ≤ (L + Q * (‖u‖ + ‖v‖)) * ‖u - v‖) →
      Set.MapsTo Φ (Metric.closedBall (0 : X) (2 * rho)) (Metric.closedBall (0 : X) (2 * rho)) ∧
      ∃! uStar : X, uStar ∈ Metric.closedBall (0 : X) (2 * rho) ∧ Φ uStar = uStar) := by
  have h1 := check_u512_product_lt_shifted_sound t_num au_sq_num s_lhs1 nu_num one4 s_rhs1 false h_ok1
  have h2 := check_u512_product_lt_shifted_sound t_num carho4_num s_lhs2 nu3_num one4 s_rhs2 false h_ok2
  simp only [Bool.false_eq_true, ↓reduceIte, hone, mul_one] at h1 h2
  have h1R : (mag4Val t_num : ℝ) * (mag4Val au_sq_num : ℝ) * (2 : ℝ) ^ s_lhs1.val ≤
      (mag4Val nu_num : ℝ) * (2 : ℝ) ^ s_rhs1.val := by exact_mod_cast h1
  have h2R : (mag4Val t_num : ℝ) * (mag4Val carho4_num : ℝ) * (2 : ℝ) ^ s_lhs2.val ≤
      (mag4Val nu3_num : ℝ) * (2 : ℝ) ^ s_rhs2.val := by exact_mod_cast h2
  have hden1 : (0 : ℝ) < (mag4Val nu_num : ℝ) * (2 : ℝ) ^ s_rhs1.val := by positivity
  have hden2 : (0 : ℝ) < (mag4Val nu3_num : ℝ) * (2 : ℝ) ^ s_rhs2.val := by positivity
  have hratio1 : ((mag4Val t_num : ℝ) * (mag4Val au_sq_num : ℝ) * (2 : ℝ) ^ s_lhs1.val) /
      ((mag4Val nu_num : ℝ) * (2 : ℝ) ^ s_rhs1.val) ≤ 1 :=
    (div_le_one hden1).mpr h1R
  have hratio2 : ((mag4Val t_num : ℝ) * (mag4Val carho4_num : ℝ) * (2 : ℝ) ^ s_lhs2.val) /
      ((mag4Val nu3_num : ℝ) * (2 : ℝ) ^ s_rhs2.val) ≤ 1 :=
    (div_le_one hden2).mpr h2R
  have hgate1 : 512 * T * AU ^ 2 ≤ nu := (div_le_one hnu).mp (le_trans h_dom1 hratio1)
  have hgate2 : 32768 * T * CA ^ 4 * rho ^ 4 ≤ nu ^ 3 :=
    (div_le_one (by positivity : 0 < nu ^ 3)).mp (le_trans h_dom2 hratio2)
  have hmain :=
    Navier.HilbertTailSmoothingAndTameMetric.fourier_agmon_gevrey_gates_and_decay_maxima.2.2.1
      nu AU CA rho T hnu hAU hCA hrho hT hgate1 hgate2
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2.2⟩

/-! ## 3. Exact Refinement of `check_temporal_block_majorant` (K3) & Batch 10 `l^1` Bridge -/

private theorem check_temporal_block_col_loop_spec
    (num_rows num_cols col : Usize)
    (block_bounds : Slice (Array U64 4#usize))
    (hrows_le : num_rows.val ≤ 4096) (hcols_le : num_cols.val ≤ 4096)
    (hcol_lt : col.val < num_cols.val)
    (hlen : block_bounds.val.length = num_rows.val * num_cols.val) :
    hom_poly.kernel.check_temporal_block_col_loop num_rows num_cols col block_bounds
      (Array.repeat 4#usize 0#u64) true 0#usize ⦃ p =>
        p.2 = true →
          mag4Val p.1 = ∑ m ∈ Finset.range num_rows.val,
            sliceMag4Val block_bounds (m * num_cols.val + col.val) ⦄ := by
  unfold hom_poly.kernel.check_temporal_block_col_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, ok_cur, row) : Array U64 4#usize × Bool × Usize) =>
      2 * (num_rows.val - row.val) + if ok_cur then 1 else 0)
    (inv := fun ((sum, ok_cur, row) : Array U64 4#usize × Bool × Usize) =>
      row.val ≤ num_rows.val ∧
      (ok_cur = true →
        mag4Val sum = ∑ m ∈ Finset.range row.val,
          sliceMag4Val block_bounds (m * num_cols.val + col.val)))
    (post := fun (p : Array U64 4#usize × Bool) =>
      p.2 = true →
        mag4Val p.1 = ∑ m ∈ Finset.range num_rows.val,
          sliceMag4Val block_bounds (m * num_cols.val + col.val))
    _ (Array.repeat 4#usize 0#u64, true, 0#usize) ?_ ?_
  · rintro ⟨sum, ok_cur, row⟩ ⟨hrow_le, hinv⟩
    unfold hom_poly.kernel.check_temporal_block_col_loop.body
    dsimp only
    by_cases hlt : row < num_rows
    · rw [if_pos hlt]
      have hrow_lt : row.val < num_rows.val := (UScalar.lt_equiv _ _).mp hlt
      cases ok_cur with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        have hsum_eq := hinv rfl
        have hmul_le : row.val * num_cols.val ≤ Usize.max := by
          have : row.val * num_cols.val ≤ 4096 * 4096 := Nat.mul_le_mul (by omega) hcols_le
          scalar_tac
        obtain ⟨i0, hi0_call, hi0_val⟩ :=
          spec_imp_exists (Usize.mul_spec (x := row) (y := num_cols) hmul_le)
        rw [hi0_call, bind_tc_ok]
        have hidx_lt : i0.val + col.val < block_bounds.val.length := by
          rw [hlen, hi0_val]
          have hstep : (row.val + 1) * num_cols.val ≤ num_rows.val * num_cols.val :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have hlen_le_max : block_bounds.val.length ≤ Usize.max := by
          have := block_bounds.property; scalar_tac
        obtain ⟨i1, hi1_call, hi1_val⟩ :=
          spec_imp_exists (Usize.add_spec (x := i0) (y := col) (by omega))
        rw [hi1_call, bind_tc_ok]
        rw [slice_index_usize_eq block_bounds i1 (by omega), bind_tc_ok]
        obtain ⟨o, ho_call, ho_post⟩ :=
          spec_imp_exists (add_mag4_spec sum (block_bounds.val[i1.val]'(by omega)))
        rw [ho_call, bind_tc_ok]
        cases o with
        | none =>
          rw [WP.spec_ok]
          refine ⟨⟨hrow_le, (fun h => by cases h)⟩, by dsimp only; simp⟩
        | some next =>
          dsimp only at ho_post ⊢
          obtain ⟨row1, hrow1_call, hrow1_val⟩ := spec_imp_exists (usize_add_one_spec row (by scalar_tac))
          rw [hrow1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, fun _ => ?_⟩, by simp only [↓reduceIte, hrow1_val]; omega⟩
          rw [hrow1_val, Finset.sum_range_succ, ← hsum_eq, ho_post]
          have hentry : sliceMag4Val block_bounds (row.val * num_cols.val + col.val) =
              mag4Val (block_bounds.val[i1.val]'(by omega)) := by
            have heq_idx : i1.val = row.val * num_cols.val + col.val := by rw [hi1_val, hi0_val]
            rw [← heq_idx]
            exact sliceMag4Val_eq_getElem block_bounds (by omega)
          rw [hentry]
    · rw [if_neg hlt, WP.spec_ok]
      have hrow_eq : row.val = num_rows.val := by
        have : ¬ row.val < num_rows.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      rw [← hrow_eq]
      exact hinv hok
  · exact ⟨by scalar_tac, fun _ => by simp [zero4_mag4Val]⟩

private theorem check_temporal_block_col_spec
    (num_rows num_cols col : Usize)
    (block_bounds : Slice (Array U64 4#usize))
    (z_bound : Array U64 4#usize) (require_strict : Bool)
    (hrows_le : num_rows.val ≤ 4096) (hcols_le : num_cols.val ≤ 4096)
    (hcol_lt : col.val < num_cols.val)
    (hlen : block_bounds.val.length = num_rows.val * num_cols.val) :
    hom_poly.kernel.check_temporal_block_col num_rows num_cols col block_bounds z_bound require_strict
      ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          if require_strict then
            (∑ m ∈ Finset.range num_rows.val,
              sliceMag4Val block_bounds (m * num_cols.val + col.val)) < mag4Val z_bound
          else
            (∑ m ∈ Finset.range num_rows.val,
              sliceMag4Val block_bounds (m * num_cols.val + col.val)) ≤ mag4Val z_bound ⦄ := by
  unfold hom_poly.kernel.check_temporal_block_col
  obtain ⟨⟨sum1, ok1⟩, hloop_call, hloop_post⟩ := spec_imp_exists
    (check_temporal_block_col_loop_spec num_rows num_cols col block_bounds hrows_le hcols_le hcol_lt hlen)
  change (do
    let (sum1, ok1) ← hom_poly.kernel.check_temporal_block_col_loop num_rows num_cols col
      block_bounds (Array.repeat 4#usize 0#u64) true 0#usize
    if ok1 = true then do
      let ord ← hom_poly.kernel.cmp_mag4 sum1 z_bound
      if require_strict = true then
        if ord < 0#i8 then ok hom_poly.kernel.HomStatus.Ok
        else ok hom_poly.kernel.HomStatus.BracketFailed
      else
        if ord ≤ 0#i8 then ok hom_poly.kernel.HomStatus.Ok
        else ok hom_poly.kernel.HomStatus.BracketFailed
    else ok hom_poly.kernel.HomStatus.BracketFailed) ⦃ _ ⦄
  rw [hloop_call, bind_tc_ok]
  change (if ok1 = true then do
      let ord ← hom_poly.kernel.cmp_mag4 sum1 z_bound
      if require_strict = true then
        if ord < 0#i8 then ok hom_poly.kernel.HomStatus.Ok
        else ok hom_poly.kernel.HomStatus.BracketFailed
      else
        if ord ≤ 0#i8 then ok hom_poly.kernel.HomStatus.Ok
        else ok hom_poly.kernel.HomStatus.BracketFailed
    else ok hom_poly.kernel.HomStatus.BracketFailed) ⦃ _ ⦄
  cases ok1 with
  | false =>
    rw [if_neg Bool.false_ne_true, WP.spec_ok]
    intro h; cases h
  | true =>
    rw [if_pos rfl]
    have hsum_eq := hloop_post rfl
    obtain ⟨ord, hord_call, hord_lt, hord_eq, hord_gt⟩ := spec_imp_exists (cmp_mag4_spec sum1 z_bound)
    rw [hord_call, bind_tc_ok]
    by_cases hrs : require_strict = true
    · rw [if_pos hrs]
      by_cases hlt0 : ord < 0#i8
      · rw [if_pos hlt0, WP.spec_ok]
        intro _
        rw [if_pos hrs, ← hsum_eq]
        have h1 : ord.val < 0 := (IScalar.lt_equiv _ _).mp hlt0
        by_contra hnotlt
        push Not at hnotlt
        rcases Nat.eq_or_lt_of_le hnotlt with heq | hgt
        · have := hord_eq.mpr heq.symm; omega
        · have := hord_gt.mpr hgt; omega
      · rw [if_neg hlt0, WP.spec_ok]; intro h; cases h
    · rw [if_neg hrs]
      by_cases hle0 : ord ≤ 0#i8
      · rw [if_pos hle0, WP.spec_ok]
        intro _
        rw [if_neg hrs, ← hsum_eq]
        by_contra hgt
        push Not at hgt
        have h1 : ord.val = 1 := hord_gt.mpr hgt
        have hle_val : ord.val ≤ 0 := (IScalar.le_equiv _ _).mp hle0
        omega
      · rw [if_neg hle0, WP.spec_ok]; intro h; cases h

private theorem check_temporal_block_majorant_loop_spec
    (num_rows num_cols : Usize)
    (block_bounds : Slice (Array U64 4#usize))
    (z_bound : Array U64 4#usize) (require_strict : Bool)
    (hrows_le : num_rows.val ≤ 4096) (hcols_le : num_cols.val ≤ 4096)
    (hlen : block_bounds.val.length = num_rows.val * num_cols.val) :
    hom_poly.kernel.check_temporal_block_majorant_loop num_rows num_cols block_bounds z_bound
      require_strict hom_poly.kernel.HomStatus.Ok 0#usize true ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          ∀ n < num_cols.val,
            if require_strict then
              (∑ m ∈ Finset.range num_rows.val,
                sliceMag4Val block_bounds (m * num_cols.val + n)) < mag4Val z_bound
            else
              (∑ m ∈ Finset.range num_rows.val,
                sliceMag4Val block_bounds (m * num_cols.val + n)) ≤ mag4Val z_bound ⦄ := by
  unfold hom_poly.kernel.check_temporal_block_majorant_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, col, kg) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      2 * (num_cols.val - col.val) + if kg then 1 else 0)
    (inv := fun ((st, col, kg) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      col.val ≤ num_cols.val ∧
      (kg = true → st = hom_poly.kernel.HomStatus.Ok) ∧
      (kg = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok → ∀ n < col.val,
        if require_strict then
          (∑ m ∈ Finset.range num_rows.val,
            sliceMag4Val block_bounds (m * num_cols.val + n)) < mag4Val z_bound
        else
          (∑ m ∈ Finset.range num_rows.val,
            sliceMag4Val block_bounds (m * num_cols.val + n)) ≤ mag4Val z_bound))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ n < num_cols.val,
          if require_strict then
            (∑ m ∈ Finset.range num_rows.val,
              sliceMag4Val block_bounds (m * num_cols.val + n)) < mag4Val z_bound
          else
            (∑ m ∈ Finset.range num_rows.val,
              sliceMag4Val block_bounds (m * num_cols.val + n)) ≤ mag4Val z_bound)
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize, true) ?_ ?_
  · rintro ⟨st, col, kg⟩ ⟨hcol_le, hkg_t, hkg_f, hinv⟩
    unfold hom_poly.kernel.check_temporal_block_majorant_loop.body
    dsimp only
    by_cases hlt : col < num_cols
    · rw [if_pos hlt]
      have hcol_lt : col.val < num_cols.val := (UScalar.lt_equiv _ _).mp hlt
      cases kg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro hok; exact absurd hok (hkg_f rfl)
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := hkg_t rfl
        obtain ⟨s, hs_call, hs_post⟩ := spec_imp_exists
          (check_temporal_block_col_spec num_rows num_cols col block_bounds z_bound require_strict
            hrows_le hcols_le hcol_lt hlen)
        rw [hs_call, bind_tc_ok]
        cases s with
        | Ok =>
          dsimp only
          obtain ⟨col1, hcol1_call, hcol1_val⟩ := spec_imp_exists (usize_add_one_spec col (by scalar_tac))
          rw [hcol1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, (fun _ => hst_ok), (fun h => by cases h), ?_⟩,
            by simp only [↓reduceIte, hcol1_val]; omega⟩
          intro _ n hn
          rw [hcol1_val] at hn
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt' | rfl
          · exact hinv hst_ok n hlt'
          · exact hs_post rfl
        | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
          dsimp only
          rw [WP.spec_ok]
          refine ⟨⟨hcol_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
            by dsimp only; simp⟩
    · rw [if_neg hlt, WP.spec_ok]
      have hcol_eq : col.val = num_cols.val := by
        have : ¬ col.val < num_cols.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok n hn
      exact hinv hok n (by omega)
  · exact ⟨by scalar_tac, (fun _ => rfl), (fun h => by cases h), (fun _ n hn => by scalar_tac)⟩

/-- **End-to-end Rust-to-`ℕ` refinement of `hom_poly.kernel.check_temporal_block_majorant` (K3):**
whenever the Charon/Aeneas-extracted K3 checker returns `ok HomStatus.Ok`, the shape caps and
exact length hold and every column sum satisfies `∑ m < num_rows, b_{m,n} ≤ z_bound` (strict
`<` when `require_strict = true`). -/
theorem check_temporal_block_majorant_sound
    (num_rows num_cols : Usize)
    (block_bounds : Slice (Array U64 4#usize))
    (z_bound : Array U64 4#usize) (require_strict : Bool)
    (h_ok : hom_poly.kernel.check_temporal_block_majorant num_rows num_cols block_bounds z_bound
      require_strict = ok hom_poly.kernel.HomStatus.Ok) :
    0 < num_rows.val ∧ num_rows.val ≤ 4096 ∧
    0 < num_cols.val ∧ num_cols.val ≤ 4096 ∧
    block_bounds.val.length = num_rows.val * num_cols.val ∧
    ∀ n < num_cols.val,
      if require_strict then
        (∑ m ∈ Finset.range num_rows.val,
          sliceMag4Val block_bounds (m * num_cols.val + n)) < mag4Val z_bound
      else
        (∑ m ∈ Finset.range num_rows.val,
          sliceMag4Val block_bounds (m * num_cols.val + n)) ≤ mag4Val z_bound := by
  unfold hom_poly.kernel.check_temporal_block_majorant at h_ok
  by_cases hr0 : num_rows = 0#usize
  · simp [hr0] at h_ok
  · rw [if_neg hr0] at h_ok
    have hrows_pos : 0 < num_rows.val := by
      have : num_rows.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    by_cases hc0 : num_cols = 0#usize
    · simp [hc0] at h_ok
    · rw [if_neg hc0] at h_ok
      have hcols_pos : 0 < num_cols.val := by
        have : num_cols.val ≠ 0 := fun h => hc0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      by_cases hrmax : num_rows > hom_poly.kernel.TEMPORAL_BLOCK_MAX_DIM
      · simp [hrmax] at h_ok
      · rw [if_neg hrmax] at h_ok
        have hcap_max : hom_poly.kernel.TEMPORAL_BLOCK_MAX_DIM.val = 4096 := by
          unfold hom_poly.kernel.TEMPORAL_BLOCK_MAX_DIM; scalar_tac
        have hrows_le : num_rows.val ≤ 4096 := by
          have : ¬ (hom_poly.kernel.TEMPORAL_BLOCK_MAX_DIM.val < num_rows.val) :=
            fun h => hrmax ((UScalar.lt_equiv _ _).mpr h)
          omega
        by_cases hcmax : num_cols > hom_poly.kernel.TEMPORAL_BLOCK_MAX_DIM
        · simp [hcmax] at h_ok
        · rw [if_neg hcmax] at h_ok
          have hcols_le : num_cols.val ≤ 4096 := by
            have : ¬ (hom_poly.kernel.TEMPORAL_BLOCK_MAX_DIM.val < num_cols.val) :=
              fun h => hcmax ((UScalar.lt_equiv _ _).mpr h)
            omega
          simp only [lift, bind_tc_ok] at h_ok
          have hcm_spec := Usize.checked_mul_bv_spec num_rows num_cols
          cases hcm : Usize.checked_mul num_rows num_cols with
          | none =>
            simp [hcm] at h_ok
          | some prod =>
            rw [hcm] at h_ok hcm_spec
            dsimp only at h_ok hcm_spec
            have hprod_val : prod.val = num_rows.val * num_cols.val := hcm_spec.2.1
            by_cases hlen_ne : Slice.len block_bounds != prod
            · simp [hlen_ne] at h_ok
            · rw [if_neg hlen_ne] at h_ok
              have hlen_eq : block_bounds.val.length = num_rows.val * num_cols.val := by
                have h1 : Slice.len block_bounds = prod := by
                  by_contra hne
                  exact hlen_ne (bne_iff_ne.mpr hne)
                have h2 : (Slice.len block_bounds).val = prod.val := congrArg UScalar.val h1
                simpa [Slice.len, hprod_val] using h2
              obtain ⟨st, hst_call, hst_post⟩ := spec_imp_exists
                (check_temporal_block_majorant_loop_spec num_rows num_cols block_bounds z_bound
                  require_strict hrows_le hcols_le hlen_eq)
              rw [hst_call] at h_ok
              have hst_ok : st = hom_poly.kernel.HomStatus.Ok := ok.inj h_ok
              exact ⟨hrows_pos, hrows_le, hcols_pos, hcols_le, hlen_eq, hst_post hst_ok⟩

/-- **Batch 10 Bridge (`check_temporal_block_majorant` → Induced `l^1` & `l^1(ℤ; H)` Operator Bounds):**
Composes `check_temporal_block_majorant_sound` directly with Batch 10's
`mixed_l1_h2_coercive_resolvent_and_column_majorant` (parts 3 and 4):
whenever the Charon/Aeneas-extracted K3 kernel returns `ok HomStatus.Ok`, for any positive scale
`D > 0` with `z := (mag4Val z_bound : ℝ) / D`:
1. Every real matrix `b : Fin num_rows → Fin num_cols → ℝ` dominated entrywise by
   `sliceMag4Val block_bounds (m * num_cols + n) / D` satisfies the induced `l^1` bound
   `∑ m, |∑ n, b m n * x n| ≤ z * ∑ n, |x n|`.
2. Every countable `ℤ`-indexed block operator family `B : ℤ → ℤ → (H →L[ℝ] H)` supported on
   `[0, num_rows) × [0, num_cols)` and dominated in operator norm by
   `sliceMag4Val block_bounds (m * num_cols + n) / D` maps every `l^1(ℤ; H)` sequence `x` into
   `l^1(ℤ; H)` with `∑' m, ‖∑' n, B m n (x n)‖ ≤ z * ∑' n, ‖x n‖`. -/
theorem aeneas_temporal_block_majorant_to_l1_operator_bound.{u}
    (num_rows num_cols : Usize)
    (block_bounds : Slice (Array U64 4#usize))
    (z_bound : Array U64 4#usize) (require_strict : Bool)
    (h_ok : hom_poly.kernel.check_temporal_block_majorant num_rows num_cols block_bounds z_bound
      require_strict = ok hom_poly.kernel.HomStatus.Ok)
    {D : ℝ} (hD : 0 < D) :
    let z : ℝ := (mag4Val z_bound : ℝ) / D
    (∀ (b : Fin num_rows.val → Fin num_cols.val → ℝ) (x : Fin num_cols.val → ℝ),
      (∀ m n, |b m n| ≤ (sliceMag4Val block_bounds (m.val * num_cols.val + n.val) : ℝ) / D) →
      (∑ m : Fin num_rows.val, |∑ n : Fin num_cols.val, b m n * x n|) ≤
        z * ∑ n : Fin num_cols.val, |x n|) ∧
    (∀ {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (B : ℤ → ℤ → (H →L[ℝ] H)) (x : ℤ → H),
      Summable (fun n : ℤ => ‖x n‖) →
      (∀ m n : ℤ,
        if 0 ≤ m ∧ m < num_rows.val then
          if 0 ≤ n ∧ n < num_cols.val then
            ‖B m n‖ ≤ (sliceMag4Val block_bounds (m.toNat * num_cols.val + n.toNat) : ℝ) / D
          else B m n = 0
        else B m n = 0) →
      (∀ m : ℤ, Summable (fun n : ℤ => B m n (x n))) ∧
      Summable (fun m : ℤ => ‖∑' n : ℤ, B m n (x n)‖) ∧
      (∑' m : ℤ, ‖∑' n : ℤ, B m n (x n)‖) ≤ z * ∑' n : ℤ, ‖x n‖) := by
  intro z
  obtain ⟨_, _, _, _, _, hcols⟩ :=
    check_temporal_block_majorant_sound num_rows num_cols block_bounds z_bound require_strict h_ok
  have hcol_le : ∀ n < num_cols.val,
      (∑ m ∈ Finset.range num_rows.val,
        (sliceMag4Val block_bounds (m * num_cols.val + n) : ℝ) / D) ≤ z := by
    intro n hn
    have hnat : (∑ m ∈ Finset.range num_rows.val,
        sliceMag4Val block_bounds (m * num_cols.val + n)) ≤ mag4Val z_bound := by
      have h := hcols n hn
      cases require_strict with
      | true => exact Nat.le_of_lt (by simpa using h)
      | false => simpa using h
    have hR : (∑ m ∈ Finset.range num_rows.val,
        (sliceMag4Val block_bounds (m * num_cols.val + n) : ℝ)) ≤ (mag4Val z_bound : ℝ) := by
      exact_mod_cast hnat
    calc (∑ m ∈ Finset.range num_rows.val,
            (sliceMag4Val block_bounds (m * num_cols.val + n) : ℝ) / D)
        = (∑ m ∈ Finset.range num_rows.val,
            (sliceMag4Val block_bounds (m * num_cols.val + n) : ℝ)) / D :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (mag4Val z_bound : ℝ) / D := div_le_div_of_nonneg_right hR hD.le
  refine ⟨?_, ?_⟩
  · intro b x hdom
    refine Navier.HilbertTailSmoothingAndTameMetric.mixed_l1_h2_coercive_resolvent_and_column_majorant.{0, 0, 0, 0, 0}.2.2.1
      b x z fun n => ?_
    calc (∑ m : Fin num_rows.val, |b m n|)
        ≤ ∑ m : Fin num_rows.val,
            (sliceMag4Val block_bounds (m.val * num_cols.val + n.val) : ℝ) / D :=
          Finset.sum_le_sum fun m _ => hdom m n
      _ = ∑ m ∈ Finset.range num_rows.val,
            (sliceMag4Val block_bounds (m * num_cols.val + n.val) : ℝ) / D :=
          Fin.sum_univ_eq_sum_range (fun m => (sliceMag4Val block_bounds (m * num_cols.val + n.val) : ℝ) / D) num_rows.val
      _ ≤ z := hcol_le n.val n.isLt
  · intro H _ _ _ B x hx hB
    have hz_nn : 0 ≤ z := by dsimp [z]; positivity
    refine Navier.HilbertTailSmoothingAndTameMetric.mixed_l1_h2_coercive_resolvent_and_column_majorant.{0, 0, 0, 0, u}.2.2.2
      B x z hz_nn hx fun n => ?_
    let sRows : Finset ℤ := (Finset.range num_rows.val).image (fun m : ℕ => (m : ℤ))
    have hsupp : ∀ m : ℤ, m ∉ sRows → ‖B m n‖ = 0 := by
      intro m hm
      have hnot : ¬ (0 ≤ m ∧ m < num_rows.val) := by
        intro h
        apply hm
        refine Finset.mem_image.mpr ⟨m.toNat, Finset.mem_range.mpr (by omega), by omega⟩
      have h0 := hB m n
      rw [if_neg hnot] at h0
      simp [h0]
    have hsum : Summable (fun m : ℤ => ‖B m n‖) :=
      summable_of_ne_finset_zero hsupp
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_sum hsupp]
    by_cases hn : 0 ≤ n ∧ n < num_cols.val
    · dsimp only [sRows]
      rw [Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h)]
      calc (∑ m ∈ Finset.range num_rows.val, ‖B (m : ℤ) n‖)
          ≤ ∑ m ∈ Finset.range num_rows.val,
              (sliceMag4Val block_bounds (m * num_cols.val + n.toNat) : ℝ) / D := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_lt : m < num_rows.val := Finset.mem_range.mp hm
            have h0 := hB (m : ℤ) n
            rw [if_pos ⟨Int.natCast_nonneg m, Int.ofNat_lt.mpr hm_lt⟩, if_pos hn] at h0
            simpa using h0
        _ ≤ z := hcol_le n.toNat (by omega)
    · have hzero : ∀ m ∈ sRows, ‖B m n‖ = 0 := by
        intro m _
        have h0 := hB m n
        by_cases hm : 0 ≤ m ∧ m < num_rows.val
        · rw [if_pos hm, if_neg hn] at h0; simp [h0]
        · rw [if_neg hm] at h0; simp [h0]
      rw [Finset.sum_eq_zero hzero]
      exact hz_nn

/-! ## 4. Exact Refinement of `check_weighted_matrix_contraction_2x2` (F1) & Product-Space Bridge -/

private theorem check_weighted_row_2_spec
    (k_a k_b v0 v1 denom v_self : Array U64 4#usize) :
    hom_poly.kernel.check_weighted_row_2 k_a k_b v0 v1 denom v_self ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        mag4Val k_a * mag4Val v0 + mag4Val k_b * mag4Val v1 <
          mag4Val denom * mag4Val v_self ⦄ := by
  unfold hom_poly.kernel.check_weighted_row_2
  obtain ⟨a0, ha0_call, ha0_eq⟩ := spec_imp_exists (mul_mag4_full_spec k_a v0)
  obtain ⟨a1, ha1_call, ha1_eq⟩ := spec_imp_exists (mul_mag4_full_spec k_b v1)
  obtain ⟨a2, ha2_call, ha2_eq⟩ := spec_imp_exists (mul_mag4_full_spec denom v_self)
  rw [ha0_call, bind_tc_ok, ha1_call, bind_tc_ok, ha2_call, bind_tc_ok]
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_add_spec { limbs := a0 } { limbs := a1 })
  rw [ho_call, bind_tc_ok]
  cases o with
  | none =>
    rw [WP.spec_ok]; intro h; cases h
  | some lhs =>
    dsimp only at ho_post ⊢
    obtain ⟨ord, hord_call, hord_lt, hord_eq, hord_gt⟩ :=
      spec_imp_exists (u512_cmp_spec lhs { limbs := a2 })
    rw [hord_call, bind_tc_ok]
    by_cases hlt0 : ord < 0#i8
    · rw [if_pos hlt0, WP.spec_ok]
      intro _
      have h1 : ord.val < 0 := (IScalar.lt_equiv _ _).mp hlt0
      have hlt_u : u512Val lhs.limbs < u512Val a2 := by
        by_contra hnotlt
        push Not at hnotlt
        rcases Nat.eq_or_lt_of_le hnotlt with heq | hgt
        · have := hord_eq.mpr heq.symm; omega
        · have := hord_gt.mpr hgt; omega
      rw [ho_post, ha0_eq, ha1_eq, ha2_eq] at hlt_u
      exact hlt_u
    · rw [if_neg hlt0, WP.spec_ok]; intro h; cases h

/-- **End-to-end Rust-to-`ℕ` refinement of `hom_poly.kernel.check_weighted_matrix_contraction_2x2` (F1):**
whenever the Charon/Aeneas-extracted F1 gate returns `ok HomStatus.Ok`, `v0 > 0`, `v1 > 0`,
`denom > 0`, and both strict componentwise inequalities `(K v)_0 < denom * v0` and
`(K v)_1 < denom * v1` hold over `ℕ`. -/
theorem check_weighted_matrix_contraction_2x2_sound
    (input : hom_poly.kernel.WeightedMatrix2x2Input)
    (h_ok : hom_poly.kernel.check_weighted_matrix_contraction_2x2 input =
      ok hom_poly.kernel.HomStatus.Ok) :
    0 < mag4Val input.v0 ∧ 0 < mag4Val input.v1 ∧ 0 < mag4Val input.denom ∧
    mag4Val input.k00 * mag4Val input.v0 + mag4Val input.k01 * mag4Val input.v1 <
      mag4Val input.denom * mag4Val input.v0 ∧
    mag4Val input.k10 * mag4Val input.v0 + mag4Val input.k11 * mag4Val input.v1 <
      mag4Val input.denom * mag4Val input.v1 := by
  unfold hom_poly.kernel.check_weighted_matrix_contraction_2x2 at h_ok
  dsimp only at h_ok
  obtain ⟨c0, hc0_call, _, hc0_eq, _⟩ :=
    spec_imp_exists (cmp_mag4_spec input.v0 (Array.repeat 4#usize 0#u64))
  rw [hc0_call, bind_tc_ok] at h_ok
  by_cases h0 : c0 = 0#i8
  · simp [h0] at h_ok
  · rw [if_neg h0] at h_ok
    have hv0_pos : 0 < mag4Val input.v0 := by
      have hne : mag4Val input.v0 ≠ 0 := fun hz =>
        h0 (IScalar.eq_of_val_eq (by simpa [zero4_mag4Val] using hc0_eq.mpr (by rw [hz, zero4_mag4Val])))
      omega
    obtain ⟨c1, hc1_call, _, hc1_eq, _⟩ :=
      spec_imp_exists (cmp_mag4_spec input.v1 (Array.repeat 4#usize 0#u64))
    rw [hc1_call, bind_tc_ok] at h_ok
    by_cases h1 : c1 = 0#i8
    · simp [h1] at h_ok
    · rw [if_neg h1] at h_ok
      have hv1_pos : 0 < mag4Val input.v1 := by
        have hne : mag4Val input.v1 ≠ 0 := fun hz =>
          h1 (IScalar.eq_of_val_eq (by simpa [zero4_mag4Val] using hc1_eq.mpr (by rw [hz, zero4_mag4Val])))
        omega
      obtain ⟨c2, hc2_call, _, hc2_eq, _⟩ :=
        spec_imp_exists (cmp_mag4_spec input.denom (Array.repeat 4#usize 0#u64))
      rw [hc2_call, bind_tc_ok] at h_ok
      by_cases h2 : c2 = 0#i8
      · simp [h2] at h_ok
      · rw [if_neg h2] at h_ok
        have hd_pos : 0 < mag4Val input.denom := by
          have hne : mag4Val input.denom ≠ 0 := fun hz =>
            h2 (IScalar.eq_of_val_eq (by simpa [zero4_mag4Val] using hc2_eq.mpr (by rw [hz, zero4_mag4Val])))
          omega
        obtain ⟨s0, hs0_call, hs0_post⟩ := spec_imp_exists
          (check_weighted_row_2_spec input.k00 input.k01 input.v0 input.v1 input.denom input.v0)
        rw [hs0_call, bind_tc_ok] at h_ok
        cases s0 with
        | Ok =>
          dsimp only at h_ok
          obtain ⟨s1, hs1_call, hs1_post⟩ := spec_imp_exists
            (check_weighted_row_2_spec input.k10 input.k11 input.v0 input.v1 input.denom input.v1)
          rw [hs1_call] at h_ok
          have hs1_ok : s1 = hom_poly.kernel.HomStatus.Ok := ok.inj h_ok
          exact ⟨hv0_pos, hv1_pos, hd_pos, hs0_post rfl, hs1_post hs1_ok⟩
        | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
          simp at h_ok

/-- **F1 Product-Space Weighted Contraction Bridge (`check_weighted_matrix_contraction_2x2` → Unique Fixed Point):**
Whenever the Charon/Aeneas-extracted `2 x 2` F1 gate returns `ok HomStatus.Ok`, there is an
explicit contraction constant `0 ≤ κ < 1` such that for ANY two complete real normed spaces
`E0, E1` and ANY coupled map `Φ : E0 × E1 → E0 × E1` satisfying the componentwise Lipschitz
matrix bound `‖(Φ u).1 - (Φ w).1‖ ≤ (k00/d) ‖u.1 - w.1‖ + (k01/d) ‖u.2 - w.2‖` and
`‖(Φ u).2 - (Φ w).2‖ ≤ (k10/d) ‖u.1 - w.1‖ + (k11/d) ‖u.2 - w.2‖`:
1. `Φ` is a strict `κ`-contraction in the weighted max norm `max (‖x.1‖ / v0) (‖x.2‖ / v1)`.
2. `Φ` admits a UNIQUE fixed point `xStar : E0 × E1`! -/
theorem aeneas_weighted_matrix_2x2_to_product_banach_fixed_point
    (input : hom_poly.kernel.WeightedMatrix2x2Input)
    (h_ok : hom_poly.kernel.check_weighted_matrix_contraction_2x2 input =
      ok hom_poly.kernel.HomStatus.Ok)
    {E0 E1 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0] [CompleteSpace E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [CompleteSpace E1]
    (Φ : E0 × E1 → E0 × E1)
    (hL0 : ∀ u w : E0 × E1,
      ‖(Φ u).1 - (Φ w).1‖ ≤
        ((mag4Val input.k00 : ℝ) / (mag4Val input.denom : ℝ)) * ‖u.1 - w.1‖ +
        ((mag4Val input.k01 : ℝ) / (mag4Val input.denom : ℝ)) * ‖u.2 - w.2‖)
    (hL1 : ∀ u w : E0 × E1,
      ‖(Φ u).2 - (Φ w).2‖ ≤
        ((mag4Val input.k10 : ℝ) / (mag4Val input.denom : ℝ)) * ‖u.1 - w.1‖ +
        ((mag4Val input.k11 : ℝ) / (mag4Val input.denom : ℝ)) * ‖u.2 - w.2‖) :
    let v0 : ℝ := (mag4Val input.v0 : ℝ)
    let v1 : ℝ := (mag4Val input.v1 : ℝ)
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
      (∀ u w : E0 × E1,
        max (‖(Φ u).1 - (Φ w).1‖ / v0) (‖(Φ u).2 - (Φ w).2‖ / v1) ≤
          κ * max (‖u.1 - w.1‖ / v0) (‖u.2 - w.2‖ / v1)) ∧
      ∃! xStar : E0 × E1, Φ xStar = xStar := by
  intro v0 v1
  obtain ⟨hv0_nat, hv1_nat, hd_nat, hrow0_nat, hrow1_nat⟩ :=
    check_weighted_matrix_contraction_2x2_sound input h_ok
  have hv0 : 0 < v0 := by dsimp [v0]; exact_mod_cast hv0_nat
  have hv1 : 0 < v1 := by dsimp [v1]; exact_mod_cast hv1_nat
  set d : ℝ := (mag4Val input.denom : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hd_nat
  set k00 : ℝ := (mag4Val input.k00 : ℝ)
  set k01 : ℝ := (mag4Val input.k01 : ℝ)
  set k10 : ℝ := (mag4Val input.k10 : ℝ)
  set k11 : ℝ := (mag4Val input.k11 : ℝ)
  have hrow0 : k00 * v0 + k01 * v1 < d * v0 := by dsimp [k00, k01, d, v0, v1]; exact_mod_cast hrow0_nat
  have hrow1 : k10 * v0 + k11 * v1 < d * v1 := by dsimp [k10, k11, d, v0, v1]; exact_mod_cast hrow1_nat
  set κ0 : ℝ := (k00 * v0 + k01 * v1) / (d * v0)
  set κ1 : ℝ := (k10 * v0 + k11 * v1) / (d * v1)
  set κ : ℝ := max κ0 κ1
  have hκ0_nn : 0 ≤ κ0 := by dsimp [κ0]; positivity
  have hκ1_nn : 0 ≤ κ1 := by dsimp [κ1]; positivity
  have hκ_nn : 0 ≤ κ := le_trans hκ0_nn (le_max_left _ _)
  have hκ0_lt : κ0 < 1 := (div_lt_one (mul_pos hd hv0)).mpr hrow0
  have hκ1_lt : κ1 < 1 := (div_lt_one (mul_pos hd hv1)).mpr hrow1
  have hκ_lt : κ < 1 := max_lt hκ0_lt hκ1_lt
  have hcontr_pt : ∀ u w : E0 × E1,
      max (‖(Φ u).1 - (Φ w).1‖ / v0) (‖(Φ u).2 - (Φ w).2‖ / v1) ≤
        κ * max (‖u.1 - w.1‖ / v0) (‖u.2 - w.2‖ / v1) := by
    intro u w
    set M : ℝ := max (‖u.1 - w.1‖ / v0) (‖u.2 - w.2‖ / v1)
    have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    have h1 : ‖u.1 - w.1‖ ≤ v0 * M := by
      have := (div_le_iff₀ hv0).mp (le_max_left (‖u.1 - w.1‖ / v0) (‖u.2 - w.2‖ / v1))
      linarith
    have h2 : ‖u.2 - w.2‖ ≤ v1 * M := by
      have := (div_le_iff₀ hv1).mp (le_max_right (‖u.1 - w.1‖ / v0) (‖u.2 - w.2‖ / v1))
      linarith
    refine max_le ?_ ?_
    · have hb0 : ‖(Φ u).1 - (Φ w).1‖ ≤ (k00 / d) * (v0 * M) + (k01 / d) * (v1 * M) := by
        have h := hL0 u w
        have hk00 : 0 ≤ k00 / d := by positivity
        have hk01 : 0 ≤ k01 / d := by positivity
        nlinarith
      have hdiv0 : ‖(Φ u).1 - (Φ w).1‖ / v0 ≤ κ0 * M := by
        rw [div_le_iff₀ hv0]
        have heq : κ0 * M * v0 = (k00 / d) * (v0 * M) + (k01 / d) * (v1 * M) := by
          dsimp [κ0]; field_simp [hd.ne', hv0.ne']
        linarith
      exact le_trans hdiv0 (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn)
    · have hb1 : ‖(Φ u).2 - (Φ w).2‖ ≤ (k10 / d) * (v0 * M) + (k11 / d) * (v1 * M) := by
        have h := hL1 u w
        have hk10 : 0 ≤ k10 / d := by positivity
        have hk11 : 0 ≤ k11 / d := by positivity
        nlinarith
      have hdiv1 : ‖(Φ u).2 - (Φ w).2‖ / v1 ≤ κ1 * M := by
        rw [div_le_iff₀ hv1]
        have heq : κ1 * M * v1 = (k10 / d) * (v0 * M) + (k11 / d) * (v1 * M) := by
          dsimp [κ1]; field_simp [hd.ne', hv1.ne']
        linarith
      exact le_trans hdiv1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn)
  refine ⟨κ, hκ_nn, hκ_lt, hcontr_pt, ?_⟩
  -- Conjugate `Φ` by diagonal scaling `S(y0, y1) = (v0 • y0, v1 • y1)` to obtain a standard
  -- `ContractingWith` map on the complete product space `E0 × E1` (whose `dist` is `max`).
  let S : E0 × E1 → E0 × E1 := fun y => (v0 • y.1, v1 • y.2)
  let Sinv : E0 × E1 → E0 × E1 := fun x => (v0⁻¹ • x.1, v1⁻¹ • x.2)
  have hS_Sinv : ∀ x : E0 × E1, S (Sinv x) = x := by
    intro x; ext <;> simp [S, Sinv, smul_smul, mul_inv_cancel₀ hv0.ne', mul_inv_cancel₀ hv1.ne']
  have hSinv_S : ∀ y : E0 × E1, Sinv (S y) = y := by
    intro y; ext <;> simp [S, Sinv, smul_smul, inv_mul_cancel₀ hv0.ne', inv_mul_cancel₀ hv1.ne']
  let Ψ : E0 × E1 → E0 × E1 := fun y => Sinv (Φ (S y))
  let Knn : NNReal := ⟨κ, hκ_nn⟩
  have hKnn_lt : Knn < 1 := by exact_mod_cast hκ_lt
  have hlip : LipschitzWith Knn Ψ := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    change dist (Ψ y) (Ψ z) ≤ κ * dist y z
    have hdist_lhs : dist (Ψ y) (Ψ z) =
        max (‖(Φ (S y)).1 - (Φ (S z)).1‖ / v0) (‖(Φ (S y)).2 - (Φ (S z)).2‖ / v1) := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      dsimp [Ψ, Sinv]
      rw [← smul_sub, ← smul_sub, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0),
        abs_of_pos (inv_pos.mpr hv1), inv_mul_eq_div, inv_mul_eq_div]
    have hdist_rhs : max (‖(S y).1 - (S z).1‖ / v0) (‖(S y).2 - (S z).2‖ / v1) = dist y z := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      dsimp [S]
      rw [← smul_sub, ← smul_sub, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv0, abs_of_pos hv1,
        mul_div_cancel_left₀ _ hv0.ne', mul_div_cancel_left₀ _ hv1.ne']
    rw [hdist_lhs, ← hdist_rhs]
    exact hcontr_pt (S y) (S z)
  have hcontr : ContractingWith Knn Ψ := ⟨hKnn_lt, hlip⟩
  obtain ⟨yStar, hyStar_fix, _, _⟩ := hcontr.exists_fixedPoint (0 : E0 × E1) (edist_ne_top _ _)
  refine ⟨S yStar, ?_, ?_⟩
  · have h1 : S (Ψ yStar) = S yStar := congrArg S hyStar_fix
    simpa [Ψ, hS_Sinv] using h1
  · intro x hx
    have hy_fix : Ψ (Sinv x) = Sinv x := by
      dsimp [Ψ]; rw [hS_Sinv, hx]
    have hy_eq : Sinv x = yStar :=
      (hcontr.fixedPoint_unique hy_fix).trans (hcontr.fixedPoint_unique hyStar_fix).symm
    have h1 := congrArg S hy_eq
    simpa [hS_Sinv] using h1

/-! ## 5. Exact Refinement of `check_parametric_continuation_gate` & Batch 11/12 Bridges -/

private theorem pcg_check_vertical_damping_spec
    (input : hom_poly.kernel.ParametricContinuationGateInput) :
    hom_poly.kernel.pcg_check_vertical_damping input ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        input.nu_scaled.val * input.g_bound.val +
            input.quad_coeff.val * (input.g_bound.val * input.g_bound.val) <
          input.nu_scaled.val * input.nu_scaled.val * (input.n_vert.val * input.n_vert.val) ⦄ := by
  unfold hom_poly.kernel.pcg_check_vertical_damping
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.nu_scaled)
  rw [hu_call, bind_tc_ok]
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_mul_u128_spec u input.nu_scaled)
  rw [ho_call, bind_tc_ok]
  cases o with
  | none => rw [WP.spec_ok]; intro h; cases h
  | some v =>
    dsimp only at ho_post ⊢
    have hv_eq : u512Val v.limbs = input.nu_scaled.val * input.nu_scaled.val := by
      rw [ho_post, hu_val]
    have hcast_eq : (UScalar.cast .U128 input.n_vert : U128).val = input.n_vert.val := by scalar_tac
    have hnsq_le : (UScalar.cast .U128 input.n_vert : U128).val *
        (UScalar.cast .U128 input.n_vert : U128).val ≤ U128.max := by
      have hn : input.n_vert.val < 2 ^ 64 := input.n_vert.hBounds
      rw [hcast_eq]
      have : input.n_vert.val * input.n_vert.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      scalar_tac
    obtain ⟨n_sq, hnsq_call, hnsq_val⟩ := spec_imp_exists
      (U128.mul_spec (x := UScalar.cast .U128 input.n_vert) (y := UScalar.cast .U128 input.n_vert) hnsq_le)
    simp only [lift, bind_tc_ok]
    rw [hnsq_call, bind_tc_ok]
    obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_mul_u128_spec v n_sq)
    rw [ho1_call, bind_tc_ok]
    cases o1 with
    | none => rw [WP.spec_ok]; intro h; cases h
    | some v1 =>
      dsimp only at ho1_post ⊢
      obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_mul_u128_spec u input.g_bound)
      rw [ho2_call, bind_tc_ok]
      cases o2 with
      | none => rw [WP.spec_ok]; intro h; cases h
      | some v2 =>
        dsimp only at ho2_post ⊢
        obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.g_bound)
        rw [hu1_call, bind_tc_ok]
        obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.g_bound)
        rw [ho3_call, bind_tc_ok]
        cases o3 with
        | none => rw [WP.spec_ok]; intro h; cases h
        | some v3 =>
          dsimp only at ho3_post ⊢
          obtain ⟨o4, ho4_call, ho4_post⟩ := spec_imp_exists (u512_mul_u64_spec v3 input.quad_coeff)
          rw [ho4_call, bind_tc_ok]
          cases o4 with
          | none => rw [WP.spec_ok]; intro h; cases h
          | some v4 =>
            dsimp only at ho4_post ⊢
            obtain ⟨o5, ho5_call, ho5_post⟩ := spec_imp_exists (u512_add_spec v2 v4)
            rw [ho5_call, bind_tc_ok]
            cases o5 with
            | none => rw [WP.spec_ok]; intro h; cases h
            | some v5 =>
              dsimp only at ho5_post ⊢
              obtain ⟨ord, hord_call, _, _, hord_gt⟩ := spec_imp_exists (u512_cmp_spec v1 v5)
              rw [hord_call, bind_tc_ok]
              by_cases hle0 : ord ≤ 0#i8
              · rw [if_pos hle0, WP.spec_ok]; intro h; cases h
              · rw [if_neg hle0, WP.spec_ok]
                intro _
                have hgt_u : u512Val v5.limbs < u512Val v1.limbs := by
                  have h1 : 0 < ord.val := by
                    have : ¬ ord.val ≤ 0 := fun h => hle0 ((IScalar.le_equiv _ _).mpr h)
                    omega
                  by_contra hnotgt
                  push Not at hnotgt
                  obtain ⟨ord', hord'_call, hlt', heq', _⟩ := spec_imp_exists (u512_cmp_spec v1 v5)
                  rw [hord_call] at hord'_call
                  rcases Nat.eq_or_lt_of_le hnotgt with heq | hlt
                  · have : ord.val = 0 := by rw [ok.inj hord'_call]; exact heq'.mpr heq
                    omega
                  · have : ord.val = -1 := by rw [ok.inj hord'_call]; exact hlt'.mpr hlt
                    omega
                rw [ho5_post, ho2_post, hu_val, ho4_post, ho3_post, hu1_val, ho1_post, hv_eq,
                  hnsq_val, hcast_eq] at hgt_u
                have hcomm : input.g_bound.val * input.g_bound.val * input.quad_coeff.val =
                    input.quad_coeff.val * (input.g_bound.val * input.g_bound.val) := by ring
                omega

private theorem pcg_check_radii_and_lip_spec
    (input : hom_poly.kernel.ParametricContinuationGateInput)
    (hg : input.grid_shift.val ≤ 64) :
    hom_poly.kernel.pcg_check_radii_and_lip input ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ((input.y0.val * 2 ^ input.grid_shift.val + input.y_eps.val * input.eps_scaled.val) *
            2 ^ input.grid_shift.val +
          (input.z0.val * 2 ^ input.grid_shift.val + input.z_eps.val * input.eps_scaled.val) *
            input.radius.val +
          input.radius.val * input.radius.val * input.z2.val <
            input.radius.val * 2 ^ (2 * input.grid_shift.val)) ∧
        ((input.z0.val * 2 ^ input.grid_shift.val + input.z_eps.val * input.eps_scaled.val) +
          input.z2.val * input.radius.val * 2 < 2 ^ (2 * input.grid_shift.val)) ⦄ := by
  unfold hom_poly.kernel.pcg_check_radii_and_lip
  obtain ⟨g2, hg2_call, hg2_val⟩ :=
    spec_imp_exists (U32.mul_spec (x := input.grid_shift) (y := 2#u32) (by scalar_tac))
  have hg2_eq : g2.val = 2 * input.grid_shift.val := by
    rw [hg2_val]; change input.grid_shift.val * 2 = 2 * input.grid_shift.val; ring
  rw [hg2_call, bind_tc_ok]
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.y0)
  rw [hu_call, bind_tc_ok]
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_shl_spec u input.grid_shift)
  rw [ho_call, bind_tc_ok]
  cases o with
  | none => rw [WP.spec_ok]; intro h; cases h
  | some v =>
    dsimp only at ho_post ⊢
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.y_eps)
    rw [hu1_call, bind_tc_ok]
    obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.eps_scaled)
    rw [ho1_call, bind_tc_ok]
    cases o1 with
    | none => rw [WP.spec_ok]; intro h; cases h
    | some v1 =>
      dsimp only at ho1_post ⊢
      obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_add_spec v v1)
      rw [ho2_call, bind_tc_ok]
      cases o2 with
      | none => rw [WP.spec_ok]; intro h; cases h
      | some v2 =>
        dsimp only at ho2_post ⊢
        obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_shl_spec v2 input.grid_shift)
        rw [ho3_call, bind_tc_ok]
        cases o3 with
        | none => rw [WP.spec_ok]; intro h; cases h
        | some v3 =>
          dsimp only at ho3_post ⊢
          obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.z0)
          rw [hu2_call, bind_tc_ok]
          obtain ⟨o4, ho4_call, ho4_post⟩ := spec_imp_exists (u512_shl_spec u2 input.grid_shift)
          rw [ho4_call, bind_tc_ok]
          cases o4 with
          | none => rw [WP.spec_ok]; intro h; cases h
          | some v4 =>
            dsimp only at ho4_post ⊢
            obtain ⟨u3, hu3_call, hu3_val⟩ := spec_imp_exists (u512_from_u128_spec input.z_eps)
            rw [hu3_call, bind_tc_ok]
            obtain ⟨o5, ho5_call, ho5_post⟩ := spec_imp_exists (u512_mul_u128_spec u3 input.eps_scaled)
            rw [ho5_call, bind_tc_ok]
            cases o5 with
            | none => rw [WP.spec_ok]; intro h; cases h
            | some v5 =>
              dsimp only at ho5_post ⊢
              obtain ⟨o6, ho6_call, ho6_post⟩ := spec_imp_exists (u512_add_spec v4 v5)
              rw [ho6_call, bind_tc_ok]
              cases o6 with
              | none => rw [WP.spec_ok]; intro h; cases h
              | some v6 =>
                dsimp only at ho6_post ⊢
                obtain ⟨o7, ho7_call, ho7_post⟩ := spec_imp_exists (u512_mul_u128_spec v6 input.radius)
                rw [ho7_call, bind_tc_ok]
                cases o7 with
                | none => rw [WP.spec_ok]; intro h; cases h
                | some v7 =>
                  dsimp only at ho7_post ⊢
                  obtain ⟨u4, hu4_call, hu4_val⟩ := spec_imp_exists (u512_from_u128_spec input.radius)
                  rw [hu4_call, bind_tc_ok]
                  obtain ⟨o8, ho8_call, ho8_post⟩ := spec_imp_exists (u512_mul_u128_spec u4 input.radius)
                  rw [ho8_call, bind_tc_ok]
                  cases o8 with
                  | none => rw [WP.spec_ok]; intro h; cases h
                  | some v8 =>
                    dsimp only at ho8_post ⊢
                    obtain ⟨o9, ho9_call, ho9_post⟩ := spec_imp_exists (u512_mul_u128_spec v8 input.z2)
                    rw [ho9_call, bind_tc_ok]
                    cases o9 with
                    | none => rw [WP.spec_ok]; intro h; cases h
                    | some v9 =>
                      dsimp only at ho9_post ⊢
                      obtain ⟨o10, ho10_call, ho10_post⟩ := spec_imp_exists (u512_add_spec v3 v7)
                      rw [ho10_call, bind_tc_ok]
                      cases o10 with
                      | none => rw [WP.spec_ok]; intro h; cases h
                      | some v10 =>
                        dsimp only at ho10_post ⊢
                        obtain ⟨o11, ho11_call, ho11_post⟩ := spec_imp_exists (u512_add_spec v10 v9)
                        rw [ho11_call, bind_tc_ok]
                        cases o11 with
                        | none => rw [WP.spec_ok]; intro h; cases h
                        | some v11 =>
                          dsimp only at ho11_post ⊢
                          obtain ⟨o12, ho12_call, ho12_post⟩ := spec_imp_exists (u512_shl_spec u4 g2)
                          rw [ho12_call, bind_tc_ok]
                          cases o12 with
                          | none => rw [WP.spec_ok]; intro h; cases h
                          | some v12 =>
                            dsimp only at ho12_post ⊢
                            obtain ⟨ord1, hord1_call, _, hord1_eq, hord1_gt⟩ :=
                              spec_imp_exists (u512_cmp_spec v11 v12)
                            rw [hord1_call, bind_tc_ok]
                            by_cases hge1 : ord1 ≥ 0#i8
                            · rw [if_pos hge1, WP.spec_ok]; intro h; cases h
                            · rw [if_neg hge1]
                              have hlt_rad : u512Val v11.limbs < u512Val v12.limbs := by
                                have hneg : ord1.val < 0 := by
                                  have : ¬ 0 ≤ ord1.val := fun h => hge1 ((IScalar.le_equiv _ _).mpr h)
                                  omega
                                by_contra hnotlt
                                push Not at hnotlt
                                rcases Nat.eq_or_lt_of_le hnotlt with heq | hgt
                                · have := hord1_eq.mpr heq.symm; omega
                                · have := hord1_gt.mpr hgt; omega
                              obtain ⟨u5, hu5_call, hu5_val⟩ := spec_imp_exists (u512_from_u128_spec input.z2)
                              rw [hu5_call, bind_tc_ok]
                              obtain ⟨o13, ho13_call, ho13_post⟩ :=
                                spec_imp_exists (u512_mul_u128_spec u5 input.radius)
                              rw [ho13_call, bind_tc_ok]
                              cases o13 with
                              | none => rw [WP.spec_ok]; intro h; cases h
                              | some v13 =>
                                dsimp only at ho13_post ⊢
                                obtain ⟨o14, ho14_call, ho14_post⟩ := spec_imp_exists (u512_shl_spec v13 1#u32)
                                rw [ho14_call, bind_tc_ok]
                                cases o14 with
                                | none => rw [WP.spec_ok]; intro h; cases h
                                | some v14 =>
                                  dsimp only at ho14_post ⊢
                                  obtain ⟨o15, ho15_call, ho15_post⟩ := spec_imp_exists (u512_add_spec v6 v14)
                                  rw [ho15_call, bind_tc_ok]
                                  cases o15 with
                                  | none => rw [WP.spec_ok]; intro h; cases h
                                  | some v15 =>
                                    dsimp only at ho15_post ⊢
                                    obtain ⟨u6, hu6_call, hu6_val⟩ := spec_imp_exists (u512_from_u128_spec 1#u128)
                                    rw [hu6_call, bind_tc_ok]
                                    obtain ⟨o16, ho16_call, ho16_post⟩ := spec_imp_exists (u512_shl_spec u6 g2)
                                    rw [ho16_call, bind_tc_ok]
                                    cases o16 with
                                    | none => rw [WP.spec_ok]; intro h; cases h
                                    | some v16 =>
                                      dsimp only at ho16_post ⊢
                                      obtain ⟨ord2, hord2_call, _, hord2_eq, hord2_gt⟩ :=
                                        spec_imp_exists (u512_cmp_spec v15 v16)
                                      rw [hord2_call, bind_tc_ok]
                                      by_cases hge2 : ord2 ≥ 0#i8
                                      · rw [if_pos hge2, WP.spec_ok]; intro h; cases h
                                      · rw [if_neg hge2, WP.spec_ok]
                                        intro _
                                        have hlt_lip : u512Val v15.limbs < u512Val v16.limbs := by
                                          have hneg : ord2.val < 0 := by
                                            have : ¬ 0 ≤ ord2.val := fun h => hge2 ((IScalar.le_equiv _ _).mpr h)
                                            omega
                                          by_contra hnotlt
                                          push Not at hnotlt
                                          rcases Nat.eq_or_lt_of_le hnotlt with heq | hgt
                                          · have := hord2_eq.mpr heq.symm; omega
                                          · have := hord2_gt.mpr hgt; omega
                                        rw [ho11_post, ho10_post, ho3_post, ho2_post, ho_post, hu_val,
                                          ho1_post, hu1_val, ho7_post, ho6_post, ho4_post, hu2_val,
                                          ho5_post, hu3_val, ho9_post, ho8_post, ho12_post,
                                          hu4_val, hg2_eq] at hlt_rad
                                        rw [ho15_post, ho6_post, ho4_post, hu2_val, ho5_post, hu3_val,
                                          ho14_post, ho13_post, hu5_val, ho16_post, hu6_val, hg2_eq] at hlt_lip
                                        have h1val : (1#u32).val = 1 := rfl
                                        have h1u128 : (1#u128).val = 1 := rfl
                                        rw [h1val, h1u128, pow_one, one_mul] at hlt_lip
                                        exact ⟨hlt_rad, hlt_lip⟩

private theorem pcg_check_transversality_spec
    (input : hom_poly.kernel.ParametricContinuationGateInput) :
    hom_poly.kernel.pcg_check_transversality input ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        input.beta_r.val * input.radius.val + input.beta_eps.val * input.eps_scaled.val <
          input.beta0.val * 2 ^ input.grid_shift.val ⦄ := by
  unfold hom_poly.kernel.pcg_check_transversality
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.beta_r)
  rw [hu_call, bind_tc_ok]
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_mul_u128_spec u input.radius)
  rw [ho_call, bind_tc_ok]
  cases o with
  | none => rw [WP.spec_ok]; intro h; cases h
  | some v =>
    dsimp only at ho_post ⊢
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.beta_eps)
    rw [hu1_call, bind_tc_ok]
    obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.eps_scaled)
    rw [ho1_call, bind_tc_ok]
    cases o1 with
    | none => rw [WP.spec_ok]; intro h; cases h
    | some v1 =>
      dsimp only at ho1_post ⊢
      obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_add_spec v v1)
      rw [ho2_call, bind_tc_ok]
      cases o2 with
      | none => rw [WP.spec_ok]; intro h; cases h
      | some v2 =>
        dsimp only at ho2_post ⊢
        obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.beta0)
        rw [hu2_call, bind_tc_ok]
        obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_shl_spec u2 input.grid_shift)
        rw [ho3_call, bind_tc_ok]
        cases o3 with
        | none => rw [WP.spec_ok]; intro h; cases h
        | some v3 =>
          dsimp only at ho3_post ⊢
          obtain ⟨ord, hord_call, _, hord_eq, hord_gt⟩ := spec_imp_exists (u512_cmp_spec v2 v3)
          rw [hord_call, bind_tc_ok]
          by_cases hge : ord ≥ 0#i8
          · rw [if_pos hge, WP.spec_ok]; intro h; cases h
          · rw [if_neg hge, WP.spec_ok]
            intro _
            have hlt_u : u512Val v2.limbs < u512Val v3.limbs := by
              have hneg : ord.val < 0 := by
                have : ¬ 0 ≤ ord.val := fun h => hge ((IScalar.le_equiv _ _).mpr h)
                omega
              by_contra hnotlt
              push Not at hnotlt
              rcases Nat.eq_or_lt_of_le hnotlt with heq | hgt
              · have := hord_eq.mpr heq.symm; omega
              · have := hord_gt.mpr hgt; omega
            rw [ho2_post, ho_post, hu_val, ho1_post, hu1_val, ho3_post, hu2_val] at hlt_u
            exact hlt_u

/-- **End-to-end Rust-to-`ℝ` refinement of `hom_poly.kernel.check_parametric_continuation_gate`:**
whenever the Charon/Aeneas-extracted continuation gate returns `ok HomStatus.Ok`, all five
exact real inequalities (domain signs, vertical damping with `quad_coeff ≥ 5`, strict
parametric radii invariance, strict contraction, and strict transversality) hold. -/
theorem check_parametric_continuation_gate_sound
    (input : hom_poly.kernel.ParametricContinuationGateInput)
    (h_ok : hom_poly.kernel.check_parametric_continuation_gate input =
      ok hom_poly.kernel.HomStatus.Ok) :
    let S : ℝ := (2 : ℝ) ^ input.grid_shift.val
    let nu : ℝ := (input.nu_scaled.val : ℝ) / S
    let G : ℝ := (input.g_bound.val : ℝ) / S
    let eps : ℝ := (input.eps_scaled.val : ℝ) / S
    let r : ℝ := (input.radius.val : ℝ) / S
    let Y0 : ℝ := (input.y0.val : ℝ) / S
    let Yeps : ℝ := (input.y_eps.val : ℝ) / S
    let Z0 : ℝ := (input.z0.val : ℝ) / S
    let Zeps : ℝ := (input.z_eps.val : ℝ) / S
    let Z2 : ℝ := (input.z2.val : ℝ) / S
    let beta0 : ℝ := (input.beta0.val : ℝ) / S
    let betaR : ℝ := (input.beta_r.val : ℝ) / S
    let betaEps : ℝ := (input.beta_eps.val : ℝ) / S
    input.grid_shift.val ≤ 64 ∧ 0 < nu ∧ 0 < r ∧ 0 < input.n_vert.val ∧ 5 ≤ input.quad_coeff.val ∧
    G + (input.quad_coeff.val : ℝ) * G ^ 2 / nu < nu * (input.n_vert.val : ℝ) ^ 2 ∧
    0 < r - ((Y0 + Yeps * eps) + (Z0 + Zeps * eps) * r + Z2 * r ^ 2) ∧
    0 < 1 - ((Z0 + Zeps * eps) + 2 * Z2 * r) ∧
    0 < beta0 - betaR * r - betaEps * eps := by
  intro S nu G eps r Y0 Yeps Z0 Zeps Z2 beta0 betaR betaEps
  unfold hom_poly.kernel.check_parametric_continuation_gate at h_ok
  by_cases hg64 : input.grid_shift > 64#u32
  · simp [hg64] at h_ok
  · rw [if_neg hg64] at h_ok
    have hg_le : input.grid_shift.val ≤ 64 := by
      have : ¬ (64 < input.grid_shift.val) := fun h => hg64 ((UScalar.lt_equiv _ _).mpr h)
      omega
    by_cases hnu0 : input.nu_scaled = 0#u128
    · simp [hnu0] at h_ok
    · rw [if_neg hnu0] at h_ok
      have hnu_nat : 0 < input.nu_scaled.val := by
        have : input.nu_scaled.val ≠ 0 := fun h => hnu0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      by_cases hr0 : input.radius = 0#u128
      · simp [hr0] at h_ok
      · rw [if_neg hr0] at h_ok
        have hr_nat : 0 < input.radius.val := by
          have : input.radius.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by simpa using h))
          omega
        by_cases hn0 : input.n_vert = 0#u64
        · simp [hn0] at h_ok
        · rw [if_neg hn0] at h_ok
          have hn_nat : 0 < input.n_vert.val := by
            have : input.n_vert.val ≠ 0 := fun h => hn0 (UScalar.eq_of_val_eq (by simpa using h))
            omega
          by_cases hq5 : input.quad_coeff < 5#u64
          · simp [hq5] at h_ok
          · rw [if_neg hq5] at h_ok
            have hq_ge5 : 5 ≤ input.quad_coeff.val := by
              have : ¬ (input.quad_coeff.val < 5) := fun h => hq5 ((UScalar.lt_equiv _ _).mpr h)
              omega
            obtain ⟨sv, hsv_call, hsv_post⟩ := spec_imp_exists (pcg_check_vertical_damping_spec input)
            rw [hsv_call, bind_tc_ok] at h_ok
            cases sv with
            | Ok =>
              dsimp only at h_ok
              obtain ⟨sr, hsr_call, hsr_post⟩ :=
                spec_imp_exists (pcg_check_radii_and_lip_spec input hg_le)
              rw [hsr_call, bind_tc_ok] at h_ok
              cases sr with
              | Ok =>
                dsimp only at h_ok
                obtain ⟨st, hst_call, hst_post⟩ := spec_imp_exists (pcg_check_transversality_spec input)
                rw [hst_call] at h_ok
                have hst_ok : st = hom_poly.kernel.HomStatus.Ok := ok.inj h_ok
                have hvert_nat := hsv_post rfl
                obtain ⟨hrad_nat, hlip_nat⟩ := hsr_post rfl
                have htr_nat := hst_post hst_ok
                have hS : 0 < S := by dsimp [S]; positivity
                have hnu_pos : 0 < nu := div_pos (by exact_mod_cast hnu_nat) hS
                have hr_pos : 0 < r := div_pos (by exact_mod_cast hr_nat) hS
                refine ⟨hg_le, hnu_pos, hr_pos, hn_nat, hq_ge5, ?_, ?_, ?_, ?_⟩
                · have hvertR : (input.nu_scaled.val : ℝ) * (input.g_bound.val : ℝ) +
                      (input.quad_coeff.val : ℝ) * ((input.g_bound.val : ℝ) * (input.g_bound.val : ℝ)) <
                      (input.nu_scaled.val : ℝ) * (input.nu_scaled.val : ℝ) *
                        ((input.n_vert.val : ℝ) * (input.n_vert.val : ℝ)) := by exact_mod_cast hvert_nat
                  have hdiv : (G + (input.quad_coeff.val : ℝ) * G ^ 2 / nu) * (nu * S ^ 2) <
                      (nu * (input.n_vert.val : ℝ) ^ 2) * (nu * S ^ 2) := by
                    have hlhs : (G + (input.quad_coeff.val : ℝ) * G ^ 2 / nu) * (nu * S ^ 2) =
                        (input.nu_scaled.val : ℝ) * (input.g_bound.val : ℝ) +
                        (input.quad_coeff.val : ℝ) * ((input.g_bound.val : ℝ) * (input.g_bound.val : ℝ)) := by
                      dsimp [nu, G]; field_simp [hS.ne', hnu_pos.ne']
                    have hrhs : (nu * (input.n_vert.val : ℝ) ^ 2) * (nu * S ^ 2) =
                        (input.nu_scaled.val : ℝ) * (input.nu_scaled.val : ℝ) *
                          ((input.n_vert.val : ℝ) * (input.n_vert.val : ℝ)) := by
                      dsimp [nu]; field_simp [hS.ne']
                    rw [hlhs, hrhs]; exact hvertR
                  exact lt_of_mul_lt_mul_right hdiv (by positivity)
                · have hradR : ((input.y0.val : ℝ) * S + (input.y_eps.val : ℝ) * (input.eps_scaled.val : ℝ)) * S +
                      ((input.z0.val : ℝ) * S + (input.z_eps.val : ℝ) * (input.eps_scaled.val : ℝ)) * (input.radius.val : ℝ) +
                      (input.radius.val : ℝ) * (input.radius.val : ℝ) * (input.z2.val : ℝ) <
                      (input.radius.val : ℝ) * S ^ 2 := by
                    have h2g : ((2 ^ (2 * input.grid_shift.val) : ℕ) : ℝ) = S ^ 2 := by
                      dsimp [S]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm 2, pow_mul]
                    have hcast : (((input.y0.val * 2 ^ input.grid_shift.val + input.y_eps.val * input.eps_scaled.val) *
                        2 ^ input.grid_shift.val +
                        (input.z0.val * 2 ^ input.grid_shift.val + input.z_eps.val * input.eps_scaled.val) *
                        input.radius.val +
                        input.radius.val * input.radius.val * input.z2.val : ℕ) : ℝ) <
                        ((input.radius.val * 2 ^ (2 * input.grid_shift.val) : ℕ) : ℝ) := by
                      exact_mod_cast hrad_nat
                    simpa [S, h2g] using hcast
                  have hscaled : ((Y0 + Yeps * eps) + (Z0 + Zeps * eps) * r + Z2 * r ^ 2) * S ^ 3 <
                      r * S ^ 3 := by
                    have hlhs : ((Y0 + Yeps * eps) + (Z0 + Zeps * eps) * r + Z2 * r ^ 2) * S ^ 3 =
                        ((input.y0.val : ℝ) * S + (input.y_eps.val : ℝ) * (input.eps_scaled.val : ℝ)) * S +
                        ((input.z0.val : ℝ) * S + (input.z_eps.val : ℝ) * (input.eps_scaled.val : ℝ)) * (input.radius.val : ℝ) +
                        (input.radius.val : ℝ) * (input.radius.val : ℝ) * (input.z2.val : ℝ) := by
                      dsimp [Y0, Yeps, Z0, Zeps, Z2, eps, r]; field_simp [hS.ne']
                    have hrhs : r * S ^ 3 = (input.radius.val : ℝ) * S ^ 2 := by
                      dsimp [r]; field_simp [hS.ne']
                    rw [hlhs, hrhs]; exact hradR
                  have hlt := lt_of_mul_lt_mul_right hscaled (by positivity)
                  linarith
                · have hlipR : ((input.z0.val : ℝ) * S + (input.z_eps.val : ℝ) * (input.eps_scaled.val : ℝ)) +
                      (input.z2.val : ℝ) * (input.radius.val : ℝ) * 2 < S ^ 2 := by
                    have h2g : ((2 ^ (2 * input.grid_shift.val) : ℕ) : ℝ) = S ^ 2 := by
                      dsimp [S]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm 2, pow_mul]
                    have hcast : (((input.z0.val * 2 ^ input.grid_shift.val + input.z_eps.val * input.eps_scaled.val) +
                        input.z2.val * input.radius.val * 2 : ℕ) : ℝ) <
                        ((2 ^ (2 * input.grid_shift.val) : ℕ) : ℝ) := by
                      exact_mod_cast hlip_nat
                    simpa [S, h2g] using hcast
                  have hscaled : ((Z0 + Zeps * eps) + 2 * Z2 * r) * S ^ 2 < 1 * S ^ 2 := by
                    have hlhs : ((Z0 + Zeps * eps) + 2 * Z2 * r) * S ^ 2 =
                        ((input.z0.val : ℝ) * S + (input.z_eps.val : ℝ) * (input.eps_scaled.val : ℝ)) +
                        (input.z2.val : ℝ) * (input.radius.val : ℝ) * 2 := by
                      dsimp [Z0, Zeps, Z2, eps, r]; field_simp [hS.ne']
                    rw [hlhs, one_mul]; exact hlipR
                  have hlt := lt_of_mul_lt_mul_right hscaled (by positivity)
                  linarith
                · have htrR : (input.beta_r.val : ℝ) * (input.radius.val : ℝ) +
                      (input.beta_eps.val : ℝ) * (input.eps_scaled.val : ℝ) <
                      (input.beta0.val : ℝ) * S := by
                    have hcast : ((input.beta_r.val * input.radius.val +
                        input.beta_eps.val * input.eps_scaled.val : ℕ) : ℝ) <
                        ((input.beta0.val * 2 ^ input.grid_shift.val : ℕ) : ℝ) := by
                      exact_mod_cast htr_nat
                    simpa [S] using hcast
                  have hscaled : (betaR * r + betaEps * eps) * S ^ 2 < beta0 * S ^ 2 := by
                    have hlhs : (betaR * r + betaEps * eps) * S ^ 2 =
                        (input.beta_r.val : ℝ) * (input.radius.val : ℝ) +
                        (input.beta_eps.val : ℝ) * (input.eps_scaled.val : ℝ) := by
                      dsimp [betaR, betaEps, r, eps]; field_simp [hS.ne']
                    have hrhs : beta0 * S ^ 2 = (input.beta0.val : ℝ) * S := by
                      dsimp [beta0]; field_simp [hS.ne']
                    rw [hlhs, hrhs]; exact htrR
                  have hlt := lt_of_mul_lt_mul_right hscaled (by positivity)
                  linarith
              | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                simp at h_ok
            | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
              simp at h_ok

/-- **Batch 11 + Batch 12 Bridge (`check_parametric_continuation_gate` → Vertical Damping,
Uniform Continuation Segment, & Classical Forced 3D Navier-Stokes Branch):**
Composes `check_parametric_continuation_gate_sound` with Batch 11's
`vertical_damping_split_and_sharpened_gates` and
`parametric_continuation_gate_log2_and_negative_radius_refutation`, AND with Batch 12's
`two_space_banach_radii_polynomial`, `concrete_steady_3d_ns_residual_iff`, and
`steady_wiener2_to_classical_forced_3d_ns`:
1. Certifies the sharpened horizontal-Ladyzhenskaya vertical-damping inequality
   `G * (E + pi * sqrt 2 * sqrt E * Dh) ≤ nu * N^2 * E + nu * Dh^2` for all `E, Dh ≥ 0`
   (and with `(nu / 2) * Dh^2` whenever `10 ≤ input.quad_coeff.val`).
2. Certifies strict radii-polynomial contraction and strict transversality across EVERY
   `eps' ∈ [0, eps]`.
3. Given any parametric family of steady forced 3D Navier-Stokes operators on `PhysicalWienerSpace`
   (indexed by `eps' ∈ [0, eps]`) whose residual and linearization errors are dominated by
   `Y0 + Yeps * eps'`, `Z0 + Zeps * eps'`, `Z2`, produces a UNIQUE classical jointly `C^{1,2}`
   forced 3D Navier-Stokes solution `uStar(eps') ∈ closedBall (uBar eps') r` at EVERY `eps' ∈ [0, eps]`. -/
theorem aeneas_parametric_continuation_gate_to_classical_3d_ns_branch
    (input : hom_poly.kernel.ParametricContinuationGateInput)
    (h_ok : hom_poly.kernel.check_parametric_continuation_gate input =
      ok hom_poly.kernel.HomStatus.Ok) :
    let S : ℝ := (2 : ℝ) ^ input.grid_shift.val
    let nu : ℝ := (input.nu_scaled.val : ℝ) / S
    let G : ℝ := (input.g_bound.val : ℝ) / S
    let eps : ℝ := (input.eps_scaled.val : ℝ) / S
    let r : ℝ := (input.radius.val : ℝ) / S
    let Y0 : ℝ := (input.y0.val : ℝ) / S
    let Yeps : ℝ := (input.y_eps.val : ℝ) / S
    let Z0 : ℝ := (input.z0.val : ℝ) / S
    let Zeps : ℝ := (input.z_eps.val : ℝ) / S
    let Z2 : ℝ := (input.z2.val : ℝ) / S
    let beta0 : ℝ := (input.beta0.val : ℝ) / S
    let betaR : ℝ := (input.beta_r.val : ℝ) / S
    let betaEps : ℝ := (input.beta_eps.val : ℝ) / S
    -- 1. Sharpened vertical-damping Ladyzhenskaya absorption (and `nu/2`-split when `10 ≤ quad_coeff`):
    (∀ E Dh : ℝ, 0 ≤ E → 0 ≤ Dh →
      G * (E + Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) ≤
        nu * (input.n_vert.val : ℝ) ^ 2 * E + nu * Dh ^ 2) ∧
    (10 ≤ input.quad_coeff.val → ∀ E Dh : ℝ, 0 ≤ E → 0 ≤ Dh →
      G * (E + Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) ≤
        nu * (input.n_vert.val : ℝ) ^ 2 * E + (nu / 2) * Dh ^ 2) ∧
    -- 2. Uniform strict contraction & transversality across `[0, eps]`:
    (∀ eps' : ℝ, 0 ≤ eps' → eps' ≤ eps →
      (Y0 + Yeps * eps') + (Z0 + Zeps * eps') * r + Z2 * r ^ 2 < r ∧
      (Z0 + Zeps * eps') + 2 * Z2 * r < 1 ∧
      0 < beta0 - betaR * r - betaEps * eps') ∧
    -- 3. Batch 12 parametric branch of unique classical `C^{1,2}` steady forced 3D NS solutions:
    (∀ (hnu : 0 < nu) {t0 t1 : ℝ} (_ht01 : t0 < t1)
      (f : ℝ → Navier.BanachRadiiPolynomialBridge.PhysicalWienerSpace 0)
      (A : ℝ → Navier.BanachRadiiPolynomialBridge.PhysicalWienerSpace 0 →L[ℝ]
        Navier.BanachRadiiPolynomialBridge.PhysicalWienerSpace 2)
      (uBar : ℝ → Navier.BanachRadiiPolynomialBridge.PhysicalWienerSpace 2),
      (∀ eps', 0 ≤ eps' → eps' ≤ eps → Function.Injective (A eps')) →
      (∀ eps', 0 ≤ eps' → eps' ≤ eps →
        ‖A eps' (Navier.BanachRadiiPolynomialBridge.stokesOp nu hnu (uBar eps') +
          Navier.BanachRadiiPolynomialBridge.lerayConvOp (uBar eps') (uBar eps') -
          f eps')‖ ≤ Y0 + Yeps * eps') →
      (∀ eps', 0 ≤ eps' → eps' ≤ eps →
        ‖ContinuousLinearMap.id ℝ (Navier.BanachRadiiPolynomialBridge.PhysicalWienerSpace 2) -
          (A eps').comp (Navier.BanachRadiiPolynomialBridge.stokesOp nu hnu +
            Navier.BanachRadiiPolynomialBridge.lerayConvOp (uBar eps') +
            Navier.BanachRadiiPolynomialBridge.lerayConvOp.flip (uBar eps'))‖ ≤
          Z0 + Zeps * eps') →
      (∀ eps', 0 ≤ eps' → eps' ≤ eps →
        ∀ h₁ h₂ : Navier.BanachRadiiPolynomialBridge.PhysicalWienerSpace 2,
          ‖A eps' (Navier.BanachRadiiPolynomialBridge.lerayConvOp h₁ h₂)‖ ≤
            Z2 * ‖h₁‖ * ‖h₂‖) →
      ∀ eps' : ℝ, 0 ≤ eps' → eps' ≤ eps →
        ∃! uStar : Navier.BanachRadiiPolynomialBridge.PhysicalWienerSpace 2,
          uStar ∈ Metric.closedBall (uBar eps') r ∧
          (∀ k i, ((nu * Navier.FourierClassicalSynthesisHypotheses.qNormSq k : ℝ) : ℂ) *
              Navier.BanachRadiiPolynomialBridge.toCoeff 2 uStar.1 k i +
            Navier.FourierClassicalSynthesisHypotheses.lerayProj
              (Navier.FourierClassicalSynthesisHypotheses.convectionCoeff
                (Navier.BanachRadiiPolynomialBridge.toCoeff 2 uStar.1)) k i =
            Navier.BanachRadiiPolynomialBridge.toCoeff 0 (f eps').1 k i) ∧
          Navier.BanachRadiiPolynomialBridge.IsClassicalForced3DNSSolution nu t0 t1
            (fun _ => Navier.BanachRadiiPolynomialBridge.toCoeff 2 uStar.1)
            (fun _ => Navier.BanachRadiiPolynomialBridge.toCoeff 0 (f eps').1)) := by
  intro S nu G eps r Y0 Yeps Z0 Zeps Z2 beta0 betaR betaEps
  obtain ⟨_, hnu_pos, hr_pos, _, hq5, hvert, hrad, hlip, htr⟩ :=
    check_parametric_continuation_gate_sound input h_ok
  change G + (input.quad_coeff.val : ℝ) * G ^ 2 / nu < nu * (input.n_vert.val : ℝ) ^ 2 at hvert
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hG_nn : 0 ≤ G := by dsimp [G]; positivity
  have heps_nn : 0 ≤ eps := by dsimp [eps]; positivity
  have hY0_nn : 0 ≤ Y0 := by dsimp [Y0]; positivity
  have hYeps_nn : 0 ≤ Yeps := by dsimp [Yeps]; positivity
  have hZ0_nn : 0 ≤ Z0 := by dsimp [Z0]; positivity
  have hZeps_nn : 0 ≤ Zeps := by dsimp [Zeps]; positivity
  have hZ2_nn : 0 ≤ Z2 := by dsimp [Z2]; positivity
  have hbr_nn : 0 ≤ betaR := by dsimp [betaR]; positivity
  have hbe_nn : 0 ≤ betaEps := by dsimp [betaEps]; positivity
  have hseg :=
    Navier.GlobalOccupationTailAnd3DChaosFrontier.parametric_continuation_gate_log2_and_negative_radius_refutation.1
      r eps Y0 Yeps Z0 Zeps Z2 beta0 betaR betaEps
      hr_pos heps_nn hY0_nn hYeps_nn hZ0_nn hZeps_nn hZ2_nn hbr_nn hbe_nn hrad hlip htr
  refine ⟨?_, ?_, hseg, ?_⟩
  · intro E Dh hE hDh
    have hv :=
      Navier.GlobalOccupationTailAnd3DChaosFrontier.vertical_damping_split_and_sharpened_gates
        (nu := nu) (G := G) (E := E) (Dh := Dh) hnu_pos hG_nn hE hDh
    have hq_real : (5 : ℝ) ≤ (input.quad_coeff.val : ℝ) := by exact_mod_cast hq5
    have hcoeff : G + (Real.pi ^ 2 / 2) * G ^ 2 / nu ≤ nu * (input.n_vert.val : ℝ) ^ 2 := by
      have h1 : (Real.pi ^ 2 / 2) * (G ^ 2 / nu) ≤ (input.quad_coeff.val : ℝ) * (G ^ 2 / nu) :=
        mul_le_mul_of_nonneg_right (by linarith [hv.2.2.2]) (by positivity)
      have h2 : (Real.pi ^ 2 / 2) * G ^ 2 / nu = (Real.pi ^ 2 / 2) * (G ^ 2 / nu) := by ring
      have h3 : (input.quad_coeff.val : ℝ) * G ^ 2 / nu = (input.quad_coeff.val : ℝ) * (G ^ 2 / nu) := by ring
      linarith
    have hE_mul : (G + (Real.pi ^ 2 / 2) * G ^ 2 / nu) * E ≤ nu * (input.n_vert.val : ℝ) ^ 2 * E :=
      mul_le_mul_of_nonneg_right hcoeff hE
    linarith [hv.2.1, hE_mul]
  · intro hq10 E Dh hE hDh
    have hv :=
      Navier.GlobalOccupationTailAnd3DChaosFrontier.vertical_damping_split_and_sharpened_gates
        (nu := nu) (G := G) (E := E) (Dh := Dh) hnu_pos hG_nn hE hDh
    have hq_real : (10 : ℝ) ≤ (input.quad_coeff.val : ℝ) := by exact_mod_cast hq10
    have hcoeff : G + Real.pi ^ 2 * G ^ 2 / nu ≤ nu * (input.n_vert.val : ℝ) ^ 2 := by
      have h1 : Real.pi ^ 2 * (G ^ 2 / nu) ≤ (input.quad_coeff.val : ℝ) * (G ^ 2 / nu) :=
        mul_le_mul_of_nonneg_right (by linarith [hv.2.2.1]) (by positivity)
      have h2 : Real.pi ^ 2 * G ^ 2 / nu = Real.pi ^ 2 * (G ^ 2 / nu) := by ring
      have h3 : (input.quad_coeff.val : ℝ) * G ^ 2 / nu = (input.quad_coeff.val : ℝ) * (G ^ 2 / nu) := by ring
      linarith
    have hE_mul : (G + Real.pi ^ 2 * G ^ 2 / nu) * E ≤ nu * (input.n_vert.val : ℝ) ^ 2 * E :=
      mul_le_mul_of_nonneg_right hcoeff hE
    linarith [hv.1, hE_mul]
  · intro hnu t0 t1 ht01 f A uBar hA_inj hY_bd hZ1_bd hZ2_bd eps' heps'0 heps'le
    obtain ⟨hrad', hlip', _⟩ := hseg eps' heps'0 heps'le
    have hY_nn' : 0 ≤ Y0 + Yeps * eps' := by positivity
    have hZ_nn' : 0 ≤ Z0 + Zeps * eps' := by positivity
    have hbanach :=
      Navier.BanachRadiiPolynomialBridge.two_space_banach_radii_polynomial
        (Navier.BanachRadiiPolynomialBridge.stokesOp nu hnu)
        Navier.BanachRadiiPolynomialBridge.lerayConvOp
        (f eps') (A eps') (uBar eps')
        hr_pos hY_nn' hZ_nn' hZ2_nn
        (hY_bd eps' heps'0 heps'le) (hZ1_bd eps' heps'0 heps'le) (hZ2_bd eps' heps'0 heps'le)
        hrad'.le hlip'
    obtain ⟨uStar, ⟨huStar_mem, huStar_zero⟩, huStar_uniq⟩ := hbanach.2.1 (hA_inj eps' heps'0 heps'le)
    have huStar_pde :=
      (Navier.BanachRadiiPolynomialBridge.concrete_steady_3d_ns_residual_iff
        hnu uStar (f eps')).mp huStar_zero
    have hclassical :=
      Navier.BanachRadiiPolynomialBridge.steady_wiener2_to_classical_forced_3d_ns
        hnu.le ht01 uStar.1 (f eps').1 uStar.2.1 uStar.2.2.1 (f eps').2.1 (f eps').2.2.1 huStar_pde
    refine ⟨uStar, ⟨huStar_mem, huStar_pde, hclassical⟩, ?_⟩
    rintro v ⟨hv_mem, hv_pde, _⟩
    exact huStar_uniq v
      ⟨hv_mem,
        (Navier.BanachRadiiPolynomialBridge.concrete_steady_3d_ns_residual_iff
          hnu v (f eps')).mpr hv_pde⟩

/-! ## 6. Exact Refinement of `check_sym_matrix_factor_dd_deg0` (`dim ≤ 200`, `O(1)` Stack) & Batch 9 Bridge -/

private theorem sym_dd_slot_spec (a b : Usize) (ha : a.val < 200) (hb : b.val < 200) :
    hom_poly.kernel.sym_dd_slot a b ⦃ sl => sl.val = symDdSlot a.val b.val ⦄ := by
  unfold hom_poly.kernel.sym_dd_slot symDdSlot
  by_cases hle : a ≤ b
  · rw [if_pos hle]
    have hle_nat : a.val ≤ b.val := (UScalar.le_equiv _ _).mp hle
    rw [if_pos hle_nat]
    obtain ⟨i0, hi0_call, hi0_val⟩ := spec_imp_exists (usize_add_one_spec b (by scalar_tac))
    rw [hi0_call, bind_tc_ok]
    obtain ⟨i1, hi1_call, hi1_val⟩ :=
      spec_imp_exists (Usize.mul_spec (x := b) (y := i0) (by
        have : b.val * i0.val ≤ 200 * 200 := Nat.mul_le_mul (by omega) (by omega)
        scalar_tac))
    rw [hi1_call, bind_tc_ok]
    obtain ⟨i2, hi2_call, hi2_val⟩ :=
      spec_imp_exists (Usize.div_spec (x := i1) (y := 2#usize) (by scalar_tac))
    rw [hi2_call, bind_tc_ok]
    have hsum_le : i2.val + a.val ≤ Usize.max := by
      have h2v : (2#usize).val = 2 := by scalar_tac
      have : i2.val ≤ 200 * 201 / 2 := by
        rw [hi2_val, h2v, hi1_val, hi0_val]
        exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      scalar_tac
    obtain ⟨i3, hi3_call, hi3_val⟩ := spec_imp_exists (Usize.add_spec (x := i2) (y := a) hsum_le)
    rw [hi3_call, WP.spec_ok]
    have h2v : (2#usize).val = 2 := by scalar_tac
    rw [hi3_val, hi2_val, h2v, hi1_val, hi0_val]
  · rw [if_neg hle]
    have hnot : ¬ a.val ≤ b.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
    rw [if_neg hnot]
    obtain ⟨i0, hi0_call, hi0_val⟩ := spec_imp_exists (usize_add_one_spec a (by scalar_tac))
    rw [hi0_call, bind_tc_ok]
    obtain ⟨i1, hi1_call, hi1_val⟩ :=
      spec_imp_exists (Usize.mul_spec (x := a) (y := i0) (by
        have : a.val * i0.val ≤ 200 * 200 := Nat.mul_le_mul (by omega) (by omega)
        scalar_tac))
    rw [hi1_call, bind_tc_ok]
    obtain ⟨i2, hi2_call, hi2_val⟩ :=
      spec_imp_exists (Usize.div_spec (x := i1) (y := 2#usize) (by scalar_tac))
    rw [hi2_call, bind_tc_ok]
    have hsum_le : i2.val + b.val ≤ Usize.max := by
      have h2v : (2#usize).val = 2 := by scalar_tac
      have : i2.val ≤ 200 * 201 / 2 := by
        rw [hi2_val, h2v, hi1_val, hi0_val]
        exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      scalar_tac
    obtain ⟨i3, hi3_call, hi3_val⟩ := spec_imp_exists (Usize.add_spec (x := i2) (y := b) hsum_le)
    rw [hi3_call, WP.spec_ok]
    have h2v : (2#usize).val = 2 := by scalar_tac
    rw [hi3_val, hi2_val, h2v, hi1_val, hi0_val]

private theorem sym_dd_validate_canonical_slice_spec (xs : Slice hom_poly.kernel.I256) :
    hom_poly.kernel.sym_dd_validate_canonical_slice xs ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ idx < xs.val.length, i256Canonical (sliceI256At xs idx) ⦄ := by
  unfold hom_poly.kernel.sym_dd_validate_canonical_slice
    hom_poly.kernel.sym_dd_validate_canonical_slice_loop
  have hlen_le : xs.val.length ≤ Usize.max := by have := xs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, idx, kg) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      2 * (xs.val.length - idx.val) + if kg then 1 else 0)
    (inv := fun ((st, idx, kg) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      idx.val ≤ xs.val.length ∧
      (kg = true → st = hom_poly.kernel.HomStatus.Ok) ∧
      (kg = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok → ∀ k < idx.val, i256Canonical (sliceI256At xs k)))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ idx < xs.val.length, i256Canonical (sliceI256At xs idx))
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize, true) ?_ ?_
  · rintro ⟨st, idx, kg⟩ ⟨hidx_le, hkg_t, hkg_f, hinv⟩
    unfold hom_poly.kernel.sym_dd_validate_canonical_slice_loop.body
    dsimp only
    have hlen_val : (Slice.len xs).val = xs.val.length := by simp [Slice.len]
    by_cases hlt : idx < Slice.len xs
    · rw [if_pos hlt]
      have hidx_lt : idx.val < xs.val.length := by
        have := (UScalar.lt_equiv _ _).mp hlt; omega
      cases kg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro hok; exact absurd hok (hkg_f rfl)
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := hkg_t rfl
        rw [slice_index_usize_eq xs idx hidx_lt, bind_tc_ok]
        obtain ⟨b, hb_call, hb_iff⟩ := spec_imp_exists (i256_is_canonical_spec (xs.val[idx.val]'hidx_lt))
        rw [hb_call, bind_tc_ok]
        cases b with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨idx1, hidx1_call, hidx1_val⟩ := spec_imp_exists (usize_add_one_spec idx (by omega))
          rw [hidx1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, (fun _ => hst_ok), (fun h => by cases h), ?_⟩,
            by simp only [↓reduceIte, hidx1_val]; omega⟩
          intro _ k hk
          rw [hidx1_val] at hk
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt' | rfl
          · exact hinv hst_ok k hlt'
          · rw [sliceI256At_eq_getElem xs hidx_lt]
            exact hb_iff.mp rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨⟨hidx_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
            by simp⟩
    · rw [if_neg hlt, WP.spec_ok]
      have hidx_eq : idx.val = xs.val.length := by
        have : ¬ idx.val < xs.val.length := fun h => hlt ((UScalar.lt_equiv _ _).mpr (by omega))
        omega
      intro hok
      rw [← hidx_eq]
      exact hinv hok
  · exact ⟨by scalar_tac, (fun _ => rfl), (fun h => by cases h), (fun _ k hk => by scalar_tac)⟩

private theorem sym_dd_validate_nonneg_slice_spec
    (xs : Slice hom_poly.kernel.I256) (require_strict : Bool) :
    hom_poly.kernel.sym_dd_validate_nonneg_slice xs require_strict ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ idx < xs.val.length,
          i256Canonical (sliceI256At xs idx) ∧
          (sliceI256At xs idx).negative = false ∧
          0 ≤ i256Val (sliceI256At xs idx) ∧
          (require_strict = true → 0 < i256Val (sliceI256At xs idx)) ⦄ := by
  unfold hom_poly.kernel.sym_dd_validate_nonneg_slice
    hom_poly.kernel.sym_dd_validate_nonneg_slice_loop
  have hlen_le : xs.val.length ≤ Usize.max := by have := xs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, idx, kg) : Bool × hom_poly.kernel.HomStatus × Usize × Bool) =>
      2 * (xs.val.length - idx.val) + if kg then 1 else 0)
    (inv := fun ((rs, st, idx, kg) : Bool × hom_poly.kernel.HomStatus × Usize × Bool) =>
      rs = require_strict ∧
      idx.val ≤ xs.val.length ∧
      (kg = true → st = hom_poly.kernel.HomStatus.Ok) ∧
      (kg = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok → ∀ k < idx.val,
        i256Canonical (sliceI256At xs k) ∧
        (sliceI256At xs k).negative = false ∧
        0 ≤ i256Val (sliceI256At xs k) ∧
        (require_strict = true → 0 < i256Val (sliceI256At xs k))))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ idx < xs.val.length,
          i256Canonical (sliceI256At xs idx) ∧
          (sliceI256At xs idx).negative = false ∧
          0 ≤ i256Val (sliceI256At xs idx) ∧
          (require_strict = true → 0 < i256Val (sliceI256At xs idx)))
    _ (require_strict, hom_poly.kernel.HomStatus.Ok, 0#usize, true) ?_ ?_
  · rintro ⟨rs, st, idx, kg⟩ ⟨hrs, hidx_le, hkg_t, hkg_f, hinv⟩
    unfold hom_poly.kernel.sym_dd_validate_nonneg_slice_loop.body
    dsimp only
    rw [hrs]
    have hlen_val : (Slice.len xs).val = xs.val.length := by simp [Slice.len]
    by_cases hlt : idx < Slice.len xs
    · rw [if_pos hlt]
      have hidx_lt : idx.val < xs.val.length := by
        have := (UScalar.lt_equiv _ _).mp hlt; omega
      cases kg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro hok; exact absurd hok (hkg_f rfl)
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := hkg_t rfl
        rw [slice_index_usize_eq xs idx hidx_lt, bind_tc_ok]
        set v := xs.val[idx.val]'hidx_lt
        obtain ⟨b, hb_call, hb_iff⟩ := spec_imp_exists (i256_is_canonical_spec v)
        rw [hb_call, bind_tc_ok]
        cases b with
        | false =>
          rw [if_neg Bool.false_ne_true, WP.spec_ok]
          dsimp only
          refine ⟨⟨rfl, hidx_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
            by simp⟩
        | true =>
          rw [if_pos rfl]
          have hv_can : i256Canonical v := hb_iff.mp rfl
          cases hv_neg : v.negative with
          | true =>
            rw [if_pos rfl, WP.spec_ok]
            dsimp only
            refine ⟨⟨rfl, hidx_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
              by simp⟩
          | false =>
            rw [if_neg Bool.false_ne_true]
            have hv_nn : 0 ≤ i256Val v := (i256Val_nonneg_iff hv_can).mp hv_neg
            cases require_strict with
            | false =>
              rw [if_neg Bool.false_ne_true]
              obtain ⟨idx1, hidx1_call, hidx1_val⟩ := spec_imp_exists (usize_add_one_spec idx (by omega))
              rw [hidx1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨rfl, by omega, (fun _ => hst_ok), (fun h => by cases h), ?_⟩,
                by simp only [↓reduceIte, hidx1_val]; omega⟩
              intro _ k hk
              rw [hidx1_val] at hk
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt' | rfl
              · exact hinv hst_ok k hlt'
              · rw [sliceI256At_eq_getElem xs hidx_lt]
                exact ⟨hv_can, hv_neg, hv_nn, fun h => by cases h⟩
            | true =>
              rw [if_pos rfl]
              obtain ⟨b1, hb1_call, hb1_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec v)
              rw [hb1_call, bind_tc_ok]
              cases b1 with
              | true =>
                rw [if_pos rfl, WP.spec_ok]
                dsimp only
                refine ⟨⟨rfl, hidx_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
                  by simp⟩
              | false =>
                rw [if_neg Bool.false_ne_true]
                have hv_pos : 0 < i256Val v := by
                  have hnz : mag4Val v.limbs ≠ 0 := fun hz => by cases (hb1_iff.mpr hz)
                  unfold i256Val
                  rw [hv_neg]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  omega
                obtain ⟨idx1, hidx1_call, hidx1_val⟩ := spec_imp_exists (usize_add_one_spec idx (by omega))
                rw [hidx1_call, bind_tc_ok, WP.spec_ok]
                dsimp only
                refine ⟨⟨rfl, by omega, (fun _ => hst_ok), (fun h => by cases h), ?_⟩,
                  by simp only [↓reduceIte, hidx1_val]; omega⟩
                intro _ k hk
                rw [hidx1_val] at hk
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt' | rfl
                · exact hinv hst_ok k hlt'
                · rw [sliceI256At_eq_getElem xs hidx_lt]
                  exact ⟨hv_can, hv_neg, hv_nn, fun _ => hv_pos⟩
    · rw [if_neg hlt, WP.spec_ok]
      have hidx_eq : idx.val = xs.val.length := by
        have : ¬ idx.val < xs.val.length := fun h => hlt ((UScalar.lt_equiv _ _).mpr (by omega))
        omega
      intro hok
      rw [← hidx_eq]
      exact hinv hok
  · exact ⟨rfl, by scalar_tac, (fun _ => rfl), (fun h => by cases h), (fun _ k hk => by scalar_tac)⟩

/-- Exact integer residual entry `scale * M_{i,j} - ∑_{k < rank} w_k * V_{k,i} * V_{k,j}`. -/
def symDdResidualInt
    (dim rank i j : ℕ)
    (scale : hom_poly.kernel.I256)
    (target_upper factor_rows weights : Slice hom_poly.kernel.I256) : ℤ :=
  i256Val scale * i256Val (sliceI256At target_upper (symDdSlot i j)) -
    ∑ k ∈ Finset.range rank,
      i256Val (sliceI256At weights k) *
        i256Val (sliceI256At factor_rows (k * dim + i)) *
        i256Val (sliceI256At factor_rows (k * dim + j))

private theorem sym_dd_entry_residual_loop_spec
    (dim rank i j : Usize)
    (factor_rows weights : Slice hom_poly.kernel.I256)
    (init_acc : hom_poly.kernel.I320)
    (hdim_le : dim.val ≤ 200) (hrank_le : rank.val ≤ 200)
    (hi : i.val < dim.val) (hj : j.val < dim.val)
    (hflen : factor_rows.val.length = rank.val * dim.val)
    (hwlen : weights.val.length = rank.val) :
    hom_poly.kernel.sym_dd_entry_residual_loop dim rank i j factor_rows weights init_acc 0#usize true
      ⦃ p =>
        p.2 = true →
          i320Val p.1 = i320Val init_acc -
            ∑ k ∈ Finset.range rank.val,
              i256Val (sliceI256At weights k) *
                i256Val (sliceI256At factor_rows (k * dim.val + i.val)) *
                i256Val (sliceI256At factor_rows (k * dim.val + j.val)) ⦄ := by
  unfold hom_poly.kernel.sym_dd_entry_residual_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, k, ok_cur) : hom_poly.kernel.I320 × Usize × Bool) =>
      2 * (rank.val - k.val) + if ok_cur then 1 else 0)
    (inv := fun ((acc, k, ok_cur) : hom_poly.kernel.I320 × Usize × Bool) =>
      k.val ≤ rank.val ∧
      (ok_cur = true →
        i320Val acc = i320Val init_acc -
          ∑ r ∈ Finset.range k.val,
            i256Val (sliceI256At weights r) *
              i256Val (sliceI256At factor_rows (r * dim.val + i.val)) *
              i256Val (sliceI256At factor_rows (r * dim.val + j.val))))
    (post := fun (p : hom_poly.kernel.I320 × Bool) =>
      p.2 = true →
        i320Val p.1 = i320Val init_acc -
          ∑ r ∈ Finset.range rank.val,
            i256Val (sliceI256At weights r) *
              i256Val (sliceI256At factor_rows (r * dim.val + i.val)) *
              i256Val (sliceI256At factor_rows (r * dim.val + j.val)))
    _ (init_acc, 0#usize, true) ?_ ?_
  · rintro ⟨acc, k, ok_cur⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.sym_dd_entry_residual_loop.body
    dsimp only
    by_cases hlt : k < rank
    · rw [if_pos hlt]
      have hk_lt : k.val < rank.val := (UScalar.lt_equiv _ _).mp hlt
      cases ok_cur with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        have hacc_eq := hinv rfl
        rw [slice_index_usize_eq weights k (by omega), bind_tc_ok]
        set wk := weights.val[k.val]'(by omega)
        obtain ⟨bwz, hbwz_call, hbwz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec wk)
        rw [hbwz_call, bind_tc_ok]
        cases bwz with
        | true =>
          rw [if_pos rfl]
          obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, fun _ => ?_⟩, by simp only [↓reduceIte, hk1_val]; omega⟩
          have hwk_zero : i256Val wk = 0 := by
            have hmag : mag4Val wk.limbs = 0 := hbwz_iff.mp rfl
            unfold i256Val
            rw [hmag]
            simp
          have hwk : sliceI256At weights k.val = wk :=
            sliceI256At_eq_getElem weights (by omega)
          rw [hk1_val, Finset.sum_range_succ, hacc_eq, hwk, hwk_zero]
          ring
        | false =>
          rw [if_neg Bool.false_ne_true]
          have hbase_le : k.val * dim.val ≤ Usize.max := by
            have : k.val * dim.val ≤ 200 * 200 := Nat.mul_le_mul (by omega) hdim_le
            scalar_tac
          obtain ⟨base, hbase_call, hbase_val⟩ :=
            spec_imp_exists (Usize.mul_spec (x := k) (y := dim) hbase_le)
          rw [hbase_call, bind_tc_ok]
          have hstep : (k.val + 1) * dim.val ≤ rank.val * dim.val := Nat.mul_le_mul_right _ (by omega)
          have hflen_max : factor_rows.val.length ≤ Usize.max := by have := factor_rows.property; scalar_tac
          have hi_idx_lt : base.val + i.val < factor_rows.val.length := by
            rw [hflen, hbase_val]; nlinarith
          have hj_idx_lt : base.val + j.val < factor_rows.val.length := by
            rw [hflen, hbase_val]; nlinarith
          obtain ⟨idx_i, hidx_i_call, hidx_i_val⟩ :=
            spec_imp_exists (Usize.add_spec (x := base) (y := i) (by omega))
          rw [hidx_i_call, bind_tc_ok]
          rw [slice_index_usize_eq factor_rows idx_i (by omega), bind_tc_ok]
          obtain ⟨idx_j, hidx_j_call, hidx_j_val⟩ :=
            spec_imp_exists (Usize.add_spec (x := base) (y := j) (by omega))
          rw [hidx_j_call, bind_tc_ok]
          rw [slice_index_usize_eq factor_rows idx_j (by omega), bind_tc_ok]
          set vi := factor_rows.val[idx_i.val]'(by omega)
          set vj := factor_rows.val[idx_j.val]'(by omega)
          obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (i320_from_product_spec vi vj)
          rw [ho_call, bind_tc_ok]
          cases o with
          | none =>
            rw [WP.spec_ok]
            refine ⟨⟨hk_le, (fun h => by cases h)⟩, by dsimp only; simp⟩
          | some prod =>
            dsimp only at ho_post ⊢
            obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (i320_mul_i256_spec prod wk)
            rw [ho1_call, bind_tc_ok]
            cases o1 with
            | none =>
              rw [WP.spec_ok]
              refine ⟨⟨hk_le, (fun h => by cases h)⟩, by dsimp only; simp⟩
            | some wp =>
              dsimp only at ho1_post ⊢
              obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (i320_sub_spec acc wp)
              rw [ho2_call, bind_tc_ok]
              cases o2 with
              | none =>
                rw [WP.spec_ok]
                refine ⟨⟨hk_le, (fun h => by cases h)⟩, by dsimp only; simp⟩
              | some next =>
                dsimp only at ho2_post ⊢
                obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
                rw [hk1_call, bind_tc_ok, WP.spec_ok]
                dsimp only
                refine ⟨⟨by omega, fun _ => ?_⟩, by simp only [↓reduceIte, hk1_val]; omega⟩
                rw [hk1_val, Finset.sum_range_succ, ho2_post, hacc_eq, ho1_post.2, ho_post.2]
                have hvi : sliceI256At factor_rows (k.val * dim.val + i.val) = vi := by
                  have heq : idx_i.val = k.val * dim.val + i.val := by rw [hidx_i_val, hbase_val]
                  rw [← heq]; exact sliceI256At_eq_getElem factor_rows (by omega)
                have hvj : sliceI256At factor_rows (k.val * dim.val + j.val) = vj := by
                  have heq : idx_j.val = k.val * dim.val + j.val := by rw [hidx_j_val, hbase_val]
                  rw [← heq]; exact sliceI256At_eq_getElem factor_rows (by omega)
                have hwk : sliceI256At weights k.val = wk :=
                  sliceI256At_eq_getElem weights (by omega)
                rw [hvi, hvj, hwk]
                ring
    · rw [if_neg hlt, WP.spec_ok]
      have hk_eq : k.val = rank.val := by
        have : ¬ k.val < rank.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      rw [← hk_eq]
      exact hinv hok
  · exact ⟨by scalar_tac, fun _ => by simp⟩

private theorem sym_dd_entry_residual_spec
    (dim rank i j : Usize)
    (scale : hom_poly.kernel.I256)
    (target_upper factor_rows weights : Slice hom_poly.kernel.I256)
    (hdim_le : dim.val ≤ 200) (hrank_le : rank.val ≤ 200)
    (hi : i.val < dim.val) (hj : j.val < dim.val)
    (htlen : target_upper.val.length = dim.val * (dim.val + 1) / 2)
    (hflen : factor_rows.val.length = rank.val * dim.val)
    (hwlen : weights.val.length = rank.val) :
    hom_poly.kernel.sym_dd_entry_residual dim rank i j scale target_upper factor_rows weights ⦃ o =>
      match o with
      | none => True
      | some r => i320Val r = symDdResidualInt dim.val rank.val i.val j.val scale target_upper factor_rows weights ⦄ := by
  unfold hom_poly.kernel.sym_dd_entry_residual
  obtain ⟨sl, hsl_call, hsl_val⟩ := spec_imp_exists (sym_dd_slot_spec i j (by omega) (by omega))
  rw [hsl_call, bind_tc_ok]
  have hsl_lt : sl.val < target_upper.val.length := by
    rw [htlen, hsl_val]; exact symDdSlot_lt_tri hi hj
  rw [slice_index_usize_eq target_upper sl hsl_lt, bind_tc_ok]
  obtain ⟨o0, ho0_call, ho0_post⟩ :=
    spec_imp_exists (i320_from_product_spec scale (target_upper.val[sl.val]'hsl_lt))
  rw [ho0_call, bind_tc_ok]
  cases o0 with
  | none => rw [WP.spec_ok]; trivial
  | some v =>
    dsimp only at ho0_post ⊢
    obtain ⟨⟨acc, ok1⟩, hloop_call, hloop_post⟩ := spec_imp_exists
      (sym_dd_entry_residual_loop_spec dim rank i j factor_rows weights v hdim_le hrank_le hi hj hflen hwlen)
    rw [hloop_call, bind_tc_ok]
    change (if ok1 = true then ok (some acc) else ok none) ⦃ _ ⦄
    cases ok1 with
    | false =>
      rw [if_neg Bool.false_ne_true, WP.spec_ok]; trivial
    | true =>
      rw [if_pos rfl, WP.spec_ok]
      dsimp only
      rw [hloop_post rfl, ho0_post.2]
      unfold symDdResidualInt
      rw [← hsl_val, sliceI256At_eq_getElem target_upper hsl_lt]

private theorem sym_dd_check_row_loop_spec
    (dim rank i : Usize)
    (scale : hom_poly.kernel.I256)
    (target_upper factor_rows weights : Slice hom_poly.kernel.I256)
    (hdim_le : dim.val ≤ 200) (hrank_le : rank.val ≤ 200)
    (hi : i.val < dim.val)
    (htlen : target_upper.val.length = dim.val * (dim.val + 1) / 2)
    (hflen : factor_rows.val.length = rank.val * dim.val)
    (hwlen : weights.val.length = rank.val) :
    hom_poly.kernel.sym_dd_check_row_loop dim rank i scale target_upper factor_rows weights
      hom_poly.kernel.I320_ZERO (Array.repeat 5#usize 0#u64) hom_poly.kernel.HomStatus.Ok 0#usize true
      ⦃ res =>
        res.2.2 = hom_poly.kernel.HomStatus.Ok →
          i320Val res.1 = symDdResidualInt dim.val rank.val i.val i.val scale target_upper factor_rows weights ∧
          (mag5Val res.2.1 : ℤ) =
            ∑ j ∈ (Finset.range dim.val).erase i.val,
              |symDdResidualInt dim.val rank.val i.val j scale target_upper factor_rows weights| ⦄ := by
  unfold hom_poly.kernel.sym_dd_check_row_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, _, _, j, kg) : hom_poly.kernel.I320 × Array U64 5#usize ×
        hom_poly.kernel.HomStatus × Usize × Bool) =>
      2 * (dim.val - j.val) + if kg then 1 else 0)
    (inv := fun ((diag, off_sum, st, j, kg) : hom_poly.kernel.I320 × Array U64 5#usize ×
        hom_poly.kernel.HomStatus × Usize × Bool) =>
      j.val ≤ dim.val ∧
      (kg = true → st = hom_poly.kernel.HomStatus.Ok) ∧
      (kg = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        (i.val < j.val → i320Val diag =
          symDdResidualInt dim.val rank.val i.val i.val scale target_upper factor_rows weights) ∧
        (mag5Val off_sum : ℤ) =
          ∑ col ∈ (Finset.range j.val).erase i.val,
            |symDdResidualInt dim.val rank.val i.val col scale target_upper factor_rows weights|))
    (post := fun (res : hom_poly.kernel.I320 × Array U64 5#usize × hom_poly.kernel.HomStatus) =>
      res.2.2 = hom_poly.kernel.HomStatus.Ok →
        i320Val res.1 = symDdResidualInt dim.val rank.val i.val i.val scale target_upper factor_rows weights ∧
        (mag5Val res.2.1 : ℤ) =
          ∑ j ∈ (Finset.range dim.val).erase i.val,
            |symDdResidualInt dim.val rank.val i.val j scale target_upper factor_rows weights|)
    _ (hom_poly.kernel.I320_ZERO, Array.repeat 5#usize 0#u64, hom_poly.kernel.HomStatus.Ok, 0#usize, true)
    ?_ ?_
  · rintro ⟨diag, off_sum, st, j, kg⟩ ⟨hj_le, hkg_t, hkg_f, hinv⟩
    unfold hom_poly.kernel.sym_dd_check_row_loop.body
    dsimp only
    by_cases hlt : j < dim
    · rw [if_pos hlt]
      have hj_lt : j.val < dim.val := (UScalar.lt_equiv _ _).mp hlt
      cases kg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro hok; exact absurd hok (hkg_f rfl)
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := hkg_t rfl
        obtain ⟨hdiag_inv, hoff_inv⟩ := hinv hst_ok
        obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists
          (sym_dd_entry_residual_spec dim rank i j scale target_upper factor_rows weights
            hdim_le hrank_le hi hj_lt htlen hflen hwlen)
        rw [ho_call, bind_tc_ok]
        cases o with
        | none =>
          rw [WP.spec_ok]
          refine ⟨⟨hj_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
            by dsimp only; simp⟩
        | some entry =>
          dsimp only at ho_post ⊢
          by_cases hji : j = i
          · rw [if_pos hji]
            have hji_val : j.val = i.val := congrArg UScalar.val hji
            obtain ⟨j1, hj1_call, hj1_val⟩ := spec_imp_exists (usize_add_one_spec j (by scalar_tac))
            rw [hj1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            refine ⟨⟨by omega, (fun _ => hst_ok), (fun h => by cases h), ?_⟩,
              by simp only [↓reduceIte, hj1_val]; omega⟩
            intro _
            refine ⟨fun _ => by rw [ho_post, hji_val], ?_⟩
            have hset_eq : (Finset.range j1.val).erase i.val = (Finset.range j.val).erase i.val := by
              ext x
              simp only [Finset.mem_erase, Finset.mem_range]
              omega
            rw [hset_eq, hoff_inv]
          · rw [if_neg hji]
            have hji_ne : j.val ≠ i.val := fun h => hji (UScalar.eq_of_val_eq h)
            obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (add_mag5_spec off_sum entry.limbs)
            rw [ho1_call, bind_tc_ok]
            cases o1 with
            | none =>
              rw [WP.spec_ok]
              dsimp only
              refine ⟨⟨hj_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
                by simp⟩
            | some next =>
              dsimp only at ho1_post ⊢
              obtain ⟨j1, hj1_call, hj1_val⟩ := spec_imp_exists (usize_add_one_spec j (by scalar_tac))
              rw [hj1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨by omega, (fun _ => hst_ok), (fun h => by cases h), ?_⟩,
                by simp only [↓reduceIte, hj1_val]; omega⟩
              intro _
              refine ⟨fun hi_lt => hdiag_inv (by rw [hj1_val] at hi_lt; omega), ?_⟩
              have hmem_not : j.val ∉ (Finset.range j.val).erase i.val := by simp
              have herase : (Finset.range (j.val + 1)).erase i.val =
                  insert j.val ((Finset.range j.val).erase i.val) := by
                ext x
                simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
                omega
              rw [hj1_val, herase, Finset.sum_insert hmem_not, ← hoff_inv, ho1_post,
                Nat.cast_add, ← i320Val_abs_eq_mag5Val entry, ho_post, add_comm]
    · rw [if_neg hlt, WP.spec_ok]
      have hj_eq : j.val = dim.val := by
        have : ¬ j.val < dim.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hd, ho⟩ := hinv hok
      rw [hj_eq] at hd ho
      exact ⟨hd hi, ho⟩
  · refine ⟨by scalar_tac, (fun _ => rfl), (fun h => by cases h), fun _ => ⟨(fun h => by scalar_tac), ?_⟩⟩
    have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
    simp [hz]

private theorem sym_dd_check_row_spec
    (dim rank i : Usize)
    (scale : hom_poly.kernel.I256)
    (target_upper factor_rows weights : Slice hom_poly.kernel.I256)
    (margin : hom_poly.kernel.I256)
    (hdim_le : dim.val ≤ 200) (hrank_le : rank.val ≤ 200)
    (hi : i.val < dim.val)
    (htlen : target_upper.val.length = dim.val * (dim.val + 1) / 2)
    (hflen : factor_rows.val.length = rank.val * dim.val)
    (hwlen : weights.val.length = rank.val)
    (hm_neg : margin.negative = false) :
    hom_poly.kernel.sym_dd_check_row dim rank i scale target_upper factor_rows weights margin ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        i256Val margin +
          ∑ j ∈ (Finset.range dim.val).erase i.val,
            |symDdResidualInt dim.val rank.val i.val j scale target_upper factor_rows weights| ≤
          symDdResidualInt dim.val rank.val i.val i.val scale target_upper factor_rows weights ⦄ := by
  unfold hom_poly.kernel.sym_dd_check_row
  obtain ⟨⟨diag, off_sum1, status⟩, hloop_call, hloop_post⟩ := spec_imp_exists
    (sym_dd_check_row_loop_spec dim rank i scale target_upper factor_rows weights
      hdim_le hrank_le hi htlen hflen hwlen)
  change (do
    let (diag, off_sum1, status) ← hom_poly.kernel.sym_dd_check_row_loop dim rank i scale
      target_upper factor_rows weights hom_poly.kernel.I320_ZERO
      (Array.repeat 5#usize 0#u64) hom_poly.kernel.HomStatus.Ok 0#usize true
    match status with
    | hom_poly.kernel.HomStatus.Ok =>
      if diag.negative = true then ok hom_poly.kernel.HomStatus.SignFailed
      else do
        let i1 ← Array.index_usize margin.limbs 0#usize
        let i2 ← Array.index_usize margin.limbs 1#usize
        let i3 ← Array.index_usize margin.limbs 2#usize
        let i4 ← Array.index_usize margin.limbs 3#usize
        let o ← hom_poly.kernel.add_mag5 off_sum1 (Array.make 5#usize [i1, i2, i3, i4, 0#u64])
        match o with
        | none => ok hom_poly.kernel.HomStatus.WidthLimit
        | some v => do
          let i5 ← hom_poly.kernel.cmp_mag5 diag.limbs v
          if i5 < 0#i8 then ok hom_poly.kernel.HomStatus.SignFailed
          else ok hom_poly.kernel.HomStatus.Ok
    | hom_poly.kernel.HomStatus.InvalidDegree => ok hom_poly.kernel.HomStatus.InvalidDegree
    | hom_poly.kernel.HomStatus.InvalidWord => ok hom_poly.kernel.HomStatus.InvalidWord
    | hom_poly.kernel.HomStatus.InvalidScale => ok hom_poly.kernel.HomStatus.InvalidScale
    | hom_poly.kernel.HomStatus.WidthLimit => ok hom_poly.kernel.HomStatus.WidthLimit
    | hom_poly.kernel.HomStatus.SignFailed => ok hom_poly.kernel.HomStatus.SignFailed
    | hom_poly.kernel.HomStatus.EqualityFailed => ok hom_poly.kernel.HomStatus.EqualityFailed
    | hom_poly.kernel.HomStatus.BracketFailed => ok hom_poly.kernel.HomStatus.BracketFailed) ⦃ _ ⦄
  rw [hloop_call, bind_tc_ok]
  change (match status with
    | hom_poly.kernel.HomStatus.Ok =>
      if diag.negative = true then ok hom_poly.kernel.HomStatus.SignFailed
      else do
        let i1 ← Array.index_usize margin.limbs 0#usize
        let i2 ← Array.index_usize margin.limbs 1#usize
        let i3 ← Array.index_usize margin.limbs 2#usize
        let i4 ← Array.index_usize margin.limbs 3#usize
        let o ← hom_poly.kernel.add_mag5 off_sum1 (Array.make 5#usize [i1, i2, i3, i4, 0#u64])
        match o with
        | none => ok hom_poly.kernel.HomStatus.WidthLimit
        | some v => do
          let i5 ← hom_poly.kernel.cmp_mag5 diag.limbs v
          if i5 < 0#i8 then ok hom_poly.kernel.HomStatus.SignFailed
          else ok hom_poly.kernel.HomStatus.Ok
    | hom_poly.kernel.HomStatus.InvalidDegree => ok hom_poly.kernel.HomStatus.InvalidDegree
    | hom_poly.kernel.HomStatus.InvalidWord => ok hom_poly.kernel.HomStatus.InvalidWord
    | hom_poly.kernel.HomStatus.InvalidScale => ok hom_poly.kernel.HomStatus.InvalidScale
    | hom_poly.kernel.HomStatus.WidthLimit => ok hom_poly.kernel.HomStatus.WidthLimit
    | hom_poly.kernel.HomStatus.SignFailed => ok hom_poly.kernel.HomStatus.SignFailed
    | hom_poly.kernel.HomStatus.EqualityFailed => ok hom_poly.kernel.HomStatus.EqualityFailed
    | hom_poly.kernel.HomStatus.BracketFailed => ok hom_poly.kernel.HomStatus.BracketFailed) ⦃ _ ⦄
  cases status with
  | Ok =>
    obtain ⟨hdiag_eq, hoff_eq⟩ := hloop_post rfl
    cases hdn : diag.negative with
    | true =>
      rw [if_pos rfl, WP.spec_ok]; intro h; cases h
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hmlen : margin.limbs.val.length = 4 := by have := margin.limbs.property; scalar_tac
      rw [array_index_usize_eq_nat margin.limbs 0#usize 0 (by scalar_tac) (by omega), bind_tc_ok,
        array_index_usize_eq_nat margin.limbs 1#usize 1 (by scalar_tac) (by omega), bind_tc_ok,
        array_index_usize_eq_nat margin.limbs 2#usize 2 (by scalar_tac) (by omega), bind_tc_ok,
        array_index_usize_eq_nat margin.limbs 3#usize 3 (by scalar_tac) (by omega), bind_tc_ok]
      set m5 : Array U64 5#usize := Array.make 5#usize
        [margin.limbs.val[0]'(by omega), margin.limbs.val[1]'(by omega),
         margin.limbs.val[2]'(by omega), margin.limbs.val[3]'(by omega), 0#u64]
      have hm5_val : mag5Val m5 = mag4Val margin.limbs := mag4Val_eq_mag5Val_ext margin.limbs
      obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (add_mag5_spec off_sum1 m5)
      rw [ho_call, bind_tc_ok]
      cases o with
      | none => rw [WP.spec_ok]; intro h; cases h
      | some v =>
        dsimp only at ho_post ⊢
        obtain ⟨ord, hord_call, hord_lt, _, _⟩ := spec_imp_exists (cmp_mag5_spec diag.limbs v)
        rw [hord_call, bind_tc_ok]
        by_cases hlt0 : ord < 0#i8
        · rw [if_pos hlt0, WP.spec_ok]; intro h; cases h
        · rw [if_neg hlt0, WP.spec_ok]
          intro _
          have hge_nat : mag5Val v ≤ mag5Val diag.limbs := by
            by_contra hlt
            push Not at hlt
            have hneg : ord.val = -1 := hord_lt.mpr hlt
            exact hlt0 ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
          have hdiag_val : i320Val diag = (mag5Val diag.limbs : ℤ) := by
            unfold i320Val; rw [hdn]; simp
          have hm_val : i256Val margin = (mag4Val margin.limbs : ℤ) := by
            unfold i256Val; rw [hm_neg]; simp
          have hgeZ : (mag5Val off_sum1 : ℤ) + (mag4Val margin.limbs : ℤ) ≤ (mag5Val diag.limbs : ℤ) := by
            have : mag5Val off_sum1 + mag4Val margin.limbs ≤ mag5Val diag.limbs := by
              rw [← hm5_val, ← ho_post]; exact hge_nat
            exact_mod_cast this
          rw [← hdiag_eq, hdiag_val, hm_val, ← hoff_eq]
          linarith
  | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
    rw [WP.spec_ok]; intro h; cases h

private theorem check_sym_matrix_factor_dd_deg0_loop_spec
    (dim rank : Usize)
    (scale_limbs : Array U64 4#usize)
    (target_upper factor_rows weights margins : Slice hom_poly.kernel.I256)
    (hdim_le : dim.val ≤ 200) (hrank_le : rank.val ≤ 200)
    (htlen : target_upper.val.length = dim.val * (dim.val + 1) / 2)
    (hflen : factor_rows.val.length = rank.val * dim.val)
    (hwlen : weights.val.length = rank.val)
    (hmlen : margins.val.length = dim.val)
    (hm_neg : ∀ i < dim.val, (sliceI256At margins i).negative = false) :
    hom_poly.kernel.check_sym_matrix_factor_dd_deg0_loop dim rank scale_limbs target_upper
      factor_rows weights margins hom_poly.kernel.HomStatus.Ok 0#usize true ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          ∀ i < dim.val,
            i256Val (sliceI256At margins i) +
              ∑ j ∈ (Finset.range dim.val).erase i,
                |symDdResidualInt dim.val rank.val i j
                  { negative := false, limbs := scale_limbs } target_upper factor_rows weights| ≤
              symDdResidualInt dim.val rank.val i i
                { negative := false, limbs := scale_limbs } target_upper factor_rows weights ⦄ := by
  unfold hom_poly.kernel.check_sym_matrix_factor_dd_deg0_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, i, kg) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      2 * (dim.val - i.val) + if kg then 1 else 0)
    (inv := fun ((st, i, kg) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      i.val ≤ dim.val ∧
      (kg = true → st = hom_poly.kernel.HomStatus.Ok) ∧
      (kg = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok → ∀ r < i.val,
        i256Val (sliceI256At margins r) +
          ∑ j ∈ (Finset.range dim.val).erase r,
            |symDdResidualInt dim.val rank.val r j
              { negative := false, limbs := scale_limbs } target_upper factor_rows weights| ≤
          symDdResidualInt dim.val rank.val r r
            { negative := false, limbs := scale_limbs } target_upper factor_rows weights))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ r < dim.val,
          i256Val (sliceI256At margins r) +
            ∑ j ∈ (Finset.range dim.val).erase r,
              |symDdResidualInt dim.val rank.val r j
                { negative := false, limbs := scale_limbs } target_upper factor_rows weights| ≤
            symDdResidualInt dim.val rank.val r r
              { negative := false, limbs := scale_limbs } target_upper factor_rows weights)
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize, true) ?_ ?_
  · rintro ⟨st, i, kg⟩ ⟨hi_le, hkg_t, hkg_f, hinv⟩
    unfold hom_poly.kernel.check_sym_matrix_factor_dd_deg0_loop.body
    dsimp only
    by_cases hlt : i < dim
    · rw [if_pos hlt]
      have hi_lt : i.val < dim.val := (UScalar.lt_equiv _ _).mp hlt
      cases kg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro hok; exact absurd hok (hkg_f rfl)
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := hkg_t rfl
        rw [slice_index_usize_eq margins i (by omega), bind_tc_ok]
        have hmi_neg : (margins.val[i.val]'(by omega)).negative = false := by
          have := hm_neg i.val hi_lt
          rwa [sliceI256At_eq_getElem margins (by omega)] at this
        obtain ⟨s, hs_call, hs_post⟩ := spec_imp_exists
          (sym_dd_check_row_spec dim rank i { negative := false, limbs := scale_limbs }
            target_upper factor_rows weights (margins.val[i.val]'(by omega))
            hdim_le hrank_le hi_lt htlen hflen hwlen hmi_neg)
        rw [hs_call, bind_tc_ok]
        cases s with
        | Ok =>
          dsimp only
          obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
          rw [hi1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, (fun _ => hst_ok), (fun h => by cases h), ?_⟩,
            by simp only [↓reduceIte, hi1_val]; omega⟩
          intro _ r hr
          rw [hi1_val] at hr
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt' | rfl
          · exact hinv hst_ok r hlt'
          · rw [sliceI256At_eq_getElem margins (by omega)]
            exact hs_post rfl
        | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
          dsimp only
          rw [WP.spec_ok]
          refine ⟨⟨hi_le, (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩,
            by dsimp only; simp⟩
    · rw [if_neg hlt, WP.spec_ok]
      have hi_eq : i.val = dim.val := by
        have : ¬ i.val < dim.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok r hr
      exact hinv hok r (by omega)
  · exact ⟨by scalar_tac, (fun _ => rfl), (fun h => by cases h), (fun _ r hr => by scalar_tac)⟩

/-- **End-to-end Rust-to-`ℤ` refinement of `hom_poly.kernel.check_sym_matrix_factor_dd_deg0`:**
whenever the Charon/Aeneas-extracted `O(1)`-stack row-streaming symmetric factor-DD kernel
returns `ok HomStatus.Ok`, the shape caps (`1 ≤ dim ≤ 200`, `rank ≤ 200`), exact slice lengths,
positive `scale`, nonnegative weights, nonnegative (or strictly positive when `require_strict`)
margins, and row-wise diagonally dominant residual inequalities all hold. -/
theorem check_sym_matrix_factor_dd_deg0_sound
    (dim rank : Usize) (require_strict : Bool)
    (scale : hom_poly.kernel.I256)
    (target_upper factor_rows weights margins : Slice hom_poly.kernel.I256)
    (h_ok : hom_poly.kernel.check_sym_matrix_factor_dd_deg0 dim rank require_strict scale
      target_upper factor_rows weights margins = ok hom_poly.kernel.HomStatus.Ok) :
    0 < dim.val ∧ dim.val ≤ 200 ∧ rank.val ≤ 200 ∧
    target_upper.val.length = dim.val * (dim.val + 1) / 2 ∧
    factor_rows.val.length = rank.val * dim.val ∧
    weights.val.length = rank.val ∧
    margins.val.length = dim.val ∧
    0 < i256Val scale ∧
    (∀ k < rank.val, 0 ≤ i256Val (sliceI256At weights k)) ∧
    (∀ i < dim.val, 0 ≤ i256Val (sliceI256At margins i) ∧
      (require_strict = true → 0 < i256Val (sliceI256At margins i))) ∧
    (∀ i < dim.val,
      i256Val (sliceI256At margins i) +
        ∑ j ∈ (Finset.range dim.val).erase i,
          |symDdResidualInt dim.val rank.val i j scale target_upper factor_rows weights| ≤
        symDdResidualInt dim.val rank.val i i scale target_upper factor_rows weights) := by
  unfold hom_poly.kernel.check_sym_matrix_factor_dd_deg0 at h_ok
  by_cases hd0 : dim = 0#usize
  · simp [hd0] at h_ok
  · rw [if_neg hd0] at h_ok
    have hdim_pos : 0 < dim.val := by
      have : dim.val ≠ 0 := fun h => hd0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    by_cases hdmax : dim > hom_poly.kernel.SYM_DD_MAX_DIM
    · simp [hdmax] at h_ok
    · rw [if_neg hdmax] at h_ok
      have hdim_cap : hom_poly.kernel.SYM_DD_MAX_DIM.val = 200 := by
        unfold hom_poly.kernel.SYM_DD_MAX_DIM; scalar_tac
      have hdim_le : dim.val ≤ 200 := by
        have : ¬ (hom_poly.kernel.SYM_DD_MAX_DIM.val < dim.val) :=
          fun h => hdmax ((UScalar.lt_equiv _ _).mpr h)
        omega
      by_cases hrmax : rank > hom_poly.kernel.SYM_DD_MAX_RANK
      · simp [hrmax] at h_ok
      · rw [if_neg hrmax] at h_ok
        have hrank_cap : hom_poly.kernel.SYM_DD_MAX_RANK.val = 200 := by
          unfold hom_poly.kernel.SYM_DD_MAX_RANK; scalar_tac
        have hrank_le : rank.val ≤ 200 := by
          have : ¬ (hom_poly.kernel.SYM_DD_MAX_RANK.val < rank.val) :=
            fun h => hrmax ((UScalar.lt_equiv _ _).mpr h)
          omega
        obtain ⟨i0, hi0_call, hi0_val⟩ := spec_imp_exists (usize_add_one_spec dim (by scalar_tac))
        rw [hi0_call, bind_tc_ok] at h_ok
        obtain ⟨i1, hi1_call, hi1_val⟩ :=
          spec_imp_exists (Usize.mul_spec (x := dim) (y := i0) (by
            have : dim.val * i0.val ≤ 200 * 201 := Nat.mul_le_mul hdim_le (by omega)
            scalar_tac))
        rw [hi1_call, bind_tc_ok] at h_ok
        obtain ⟨tri, htri_call, htri_val⟩ :=
          spec_imp_exists (Usize.div_spec (x := i1) (y := 2#usize) (by scalar_tac))
        rw [htri_call, bind_tc_ok] at h_ok
        have htri_eq : tri.val = dim.val * (dim.val + 1) / 2 := by
          have h2v : (2#usize).val = 2 := by scalar_tac
          rw [htri_val, h2v, hi1_val, hi0_val]
        by_cases htlen_ne : Slice.len target_upper != tri
        · simp [htlen_ne] at h_ok
        · rw [if_neg htlen_ne] at h_ok
          have htlen : target_upper.val.length = dim.val * (dim.val + 1) / 2 := by
            have h1 : Slice.len target_upper = tri := by
              by_contra hne; exact htlen_ne (bne_iff_ne.mpr hne)
            have h2 := congrArg UScalar.val h1
            simpa [Slice.len, htri_eq] using h2
          obtain ⟨rd, hrd_call, hrd_val⟩ :=
            spec_imp_exists (Usize.mul_spec (x := rank) (y := dim) (by
              have : rank.val * dim.val ≤ 200 * 200 := Nat.mul_le_mul hrank_le hdim_le
              scalar_tac))
          rw [hrd_call, bind_tc_ok] at h_ok
          by_cases hflen_ne : Slice.len factor_rows != rd
          · simp [hflen_ne] at h_ok
          · rw [if_neg hflen_ne] at h_ok
            have hflen : factor_rows.val.length = rank.val * dim.val := by
              have h1 : Slice.len factor_rows = rd := by
                by_contra hne; exact hflen_ne (bne_iff_ne.mpr hne)
              have h2 := congrArg UScalar.val h1
              simpa [Slice.len, hrd_val] using h2
            by_cases hwlen_ne : Slice.len weights != rank
            · simp [hwlen_ne] at h_ok
            · rw [if_neg hwlen_ne] at h_ok
              have hwlen : weights.val.length = rank.val := by
                have h1 : Slice.len weights = rank := by
                  by_contra hne; exact hwlen_ne (bne_iff_ne.mpr hne)
                have h2 := congrArg UScalar.val h1
                simpa [Slice.len] using h2
              by_cases hmlen_ne : Slice.len margins != dim
              · simp [hmlen_ne] at h_ok
              · rw [if_neg hmlen_ne] at h_ok
                have hmlen : margins.val.length = dim.val := by
                  have h1 : Slice.len margins = dim := by
                    by_contra hne; exact hmlen_ne (bne_iff_ne.mpr hne)
                  have h2 := congrArg UScalar.val h1
                  simpa [Slice.len] using h2
                obtain ⟨bs, hbs_call, _⟩ := spec_imp_exists (i256_is_canonical_spec scale)
                rw [hbs_call, bind_tc_ok] at h_ok
                cases bs with
                | false => simp at h_ok
                | true =>
                  simp only [↓reduceIte] at h_ok
                  cases hs_neg : scale.negative with
                  | true => simp [hs_neg] at h_ok
                  | false =>
                    rw [hs_neg, if_neg Bool.false_ne_true] at h_ok
                    obtain ⟨bsz, hbsz_call, hbsz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec scale)
                    rw [hbsz_call, bind_tc_ok] at h_ok
                    cases bsz with
                    | true => simp at h_ok
                    | false =>
                      rw [if_neg Bool.false_ne_true] at h_ok
                      have hscale_pos : 0 < i256Val scale := by
                        have hnz : mag4Val scale.limbs ≠ 0 := fun hz => by cases (hbsz_iff.mpr hz)
                        unfold i256Val; rw [hs_neg]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                      have hscale_eq : ({ negative := false, limbs := scale.limbs } : hom_poly.kernel.I256) = scale := by
                        cases scale; simp at hs_neg; subst hs_neg; rfl
                      obtain ⟨vt, hvt_call, _⟩ :=
                        spec_imp_exists (sym_dd_validate_canonical_slice_spec target_upper)
                      rw [hvt_call, bind_tc_ok] at h_ok
                      cases vt with
                      | Ok =>
                        dsimp only at h_ok
                        obtain ⟨vf, hvf_call, _⟩ :=
                          spec_imp_exists (sym_dd_validate_canonical_slice_spec factor_rows)
                        rw [hvf_call, bind_tc_ok] at h_ok
                        cases vf with
                        | Ok =>
                          dsimp only at h_ok
                          obtain ⟨vw, hvw_call, hvw_post⟩ :=
                            spec_imp_exists (sym_dd_validate_nonneg_slice_spec weights false)
                          rw [hvw_call, bind_tc_ok] at h_ok
                          cases vw with
                          | Ok =>
                            dsimp only at h_ok
                            obtain ⟨vm, hvm_call, hvm_post⟩ :=
                              spec_imp_exists (sym_dd_validate_nonneg_slice_spec margins require_strict)
                            rw [hvm_call, bind_tc_ok] at h_ok
                            cases vm with
                            | Ok =>
                              dsimp only at h_ok
                              have hw_all := hvw_post rfl
                              have hm_all := hvm_post rfl
                              obtain ⟨st, hst_call, hst_post⟩ := spec_imp_exists
                                (check_sym_matrix_factor_dd_deg0_loop_spec dim rank scale.limbs
                                  target_upper factor_rows weights margins hdim_le hrank_le
                                  htlen hflen hwlen hmlen fun i hi => (hm_all i (by omega)).2.1)
                              rw [hst_call] at h_ok
                              have hst_ok : st = hom_poly.kernel.HomStatus.Ok := ok.inj h_ok
                              have hdd := hst_post hst_ok
                              rw [hscale_eq] at hdd
                              exact ⟨hdim_pos, hdim_le, hrank_le, htlen, hflen, hwlen, hmlen,
                                hscale_pos,
                                fun k hk => (hw_all k (by omega)).2.2.1,
                                fun i hi => ⟨(hm_all i (by omega)).2.2.1, (hm_all i (by omega)).2.2.2⟩,
                                hdd⟩
                            | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                              simp at h_ok
                          | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                            simp at h_ok
                        | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                          simp at h_ok
                      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                        simp at h_ok

/-- **Batch 9 Bridge (`check_sym_matrix_factor_dd_deg0` → Quantitative SPD/PSD Quadratic-Form Bound):**
Composes `check_sym_matrix_factor_dd_deg0_sound` directly with Batch 9's `integer_factor_dd_sound`
on the shifted target `M' = M - diag(margins / scale)`:
whenever the Charon/Aeneas-extracted `O(1)`-stack row-streaming kernel (`dim ≤ 200`, `rank ≤ 200`)
returns `ok HomStatus.Ok`:
1. For EVERY `x : Fin dim.val → ℝ`,
   `(∑ i, (i256Val (sliceI256At margins i) : ℝ) * (x i)^2) / (i256Val scale : ℝ) ≤ qform M x`,
   and in particular `0 ≤ qform M x` (PSD).
2. When `require_strict = true`, `0 < qform M x` for EVERY nonzero `x : Fin dim.val → ℝ` (SPD)! -/
theorem aeneas_sym_matrix_factor_dd_deg0_to_spd_quadform
    (dim rank : Usize) (require_strict : Bool)
    (scale : hom_poly.kernel.I256)
    (target_upper factor_rows weights margins : Slice hom_poly.kernel.I256)
    (h_ok : hom_poly.kernel.check_sym_matrix_factor_dd_deg0 dim rank require_strict scale
      target_upper factor_rows weights margins = ok hom_poly.kernel.HomStatus.Ok) :
    let M : Matrix (Fin dim.val) (Fin dim.val) ℝ := fun i j =>
      (i256Val (sliceI256At target_upper (symDdSlot i.val j.val)) : ℝ)
    (∀ i j, M i j = M j i) ∧
    (∀ x : Fin dim.val → ℝ,
      (∑ i : Fin dim.val, (i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2) /
          (i256Val scale : ℝ) ≤
        Navier.EquivariantGramSchurAndNonQuadraticBasin.qform M x ∧
      0 ≤ Navier.EquivariantGramSchurAndNonQuadraticBasin.qform M x) ∧
    (require_strict = true → ∀ x : Fin dim.val → ℝ, x ≠ 0 →
      0 < Navier.EquivariantGramSchurAndNonQuadraticBasin.qform M x) := by
  intro M
  obtain ⟨_, _, _, _, _, _, _, hscale_pos, hw_nn, hm_nn, hdd⟩ :=
    check_sym_matrix_factor_dd_deg0_sound dim rank require_strict scale
      target_upper factor_rows weights margins h_ok
  have hMsym : ∀ i j : Fin dim.val, M i j = M j i := by
    intro i j; dsimp [M]; rw [symDdSlot_comm]
  set sR : ℝ := (i256Val scale : ℝ)
  have hsR : 0 < sR := by dsimp [sR]; exact_mod_cast hscale_pos
  -- Apply Batch 9's `integer_factor_dd_sound` to `M'(i, j) = M(i, j) - δ_{ij} * margin_i / scale`!
  let M' : Matrix (Fin dim.val) (Fin dim.val) ℝ := fun i j =>
    M i j - if i = j then (i256Val (sliceI256At margins i.val) : ℝ) / sR else 0
  let V : Matrix (Fin dim.val) (Fin rank.val) ℝ := fun i k =>
    (i256Val (sliceI256At factor_rows (k.val * dim.val + i.val)) : ℝ)
  let w : Fin rank.val → ℝ := fun k => (i256Val (sliceI256At weights k.val) : ℝ)
  have hM'sym : ∀ i j : Fin dim.val, M' i j = M' j i := by
    intro i j
    dsimp [M']
    rw [hMsym i j]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  have hres_eq : ∀ i j : Fin dim.val,
      sR * M i j - (∑ k : Fin rank.val, w k * V i k * V j k) =
        (symDdResidualInt dim.val rank.val i.val j.val scale target_upper factor_rows weights : ℝ) := by
    intro i j
    unfold symDdResidualInt
    dsimp [M, V, w, sR]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (i256Val (sliceI256At weights k) : ℝ) *
        (i256Val (sliceI256At factor_rows (k * dim.val + i.val)) : ℝ) *
        (i256Val (sliceI256At factor_rows (k * dim.val + j.val)) : ℝ)) rank.val]
    push_cast
    rfl
  have hM'_psd : ∀ x : Fin dim.val → ℝ,
      0 ≤ Navier.EquivariantGramSchurAndNonQuadraticBasin.qform M' x := by
    refine Navier.EquivariantGramSchurAndNonQuadraticBasin.integer_factor_dd_sound
      M' V w sR hsR (fun k => by dsimp [w]; exact_mod_cast hw_nn k.val k.isLt) hM'sym fun i => ?_
    have hdiag_eq : sR * M' i i - (∑ k : Fin rank.val, w k * V i k * V i k) =
        (symDdResidualInt dim.val rank.val i.val i.val scale target_upper factor_rows weights : ℝ) -
          (i256Val (sliceI256At margins i.val) : ℝ) := by
      have h1 : sR * M' i i = sR * M i i - (i256Val (sliceI256At margins i.val) : ℝ) := by
        dsimp [M']; rw [if_pos rfl, mul_sub, mul_div_cancel₀ _ hsR.ne']
      rw [h1, ← hres_eq i i]; ring
    have hoff_eq :
        (∑ j ∈ Finset.univ.erase i, |sR * M' i j - ∑ k : Fin rank.val, w k * V i k * V j k|) =
          ∑ j ∈ (Finset.range dim.val).erase i.val,
            |(symDdResidualInt dim.val rank.val i.val j scale target_upper factor_rows weights : ℝ)| := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          |sR * M' i j - ∑ k : Fin rank.val, w k * V i k * V j k| =
            |(symDdResidualInt dim.val rank.val i.val j.val scale target_upper factor_rows weights : ℝ)| := by
        intro j hj
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have h1 : M' i j = M i j := by dsimp [M']; rw [if_neg hne, sub_zero]
        rw [h1, hres_eq i j]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        exact Finset.mem_erase.mpr ⟨fun h => hne (Fin.ext h), Finset.mem_range.mpr j.isLt⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro b hb
        have hne : b ≠ i.val := (Finset.mem_erase.mp hb).1
        have hlt : b < dim.val := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
        exact ⟨⟨b, hlt⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    rw [hdiag_eq, hoff_eq]
    have hdd_i : (i256Val (sliceI256At margins i.val) : ℝ) +
        ∑ j ∈ (Finset.range dim.val).erase i.val,
          |(symDdResidualInt dim.val rank.val i.val j scale target_upper factor_rows weights : ℝ)| ≤
        (symDdResidualInt dim.val rank.val i.val i.val scale target_upper factor_rows weights : ℝ) := by
      have hcast : ((i256Val (sliceI256At margins i.val) +
          ∑ j ∈ (Finset.range dim.val).erase i.val,
            |symDdResidualInt dim.val rank.val i.val j scale target_upper factor_rows weights| : ℤ) : ℝ) ≤
          (symDdResidualInt dim.val rank.val i.val i.val scale target_upper factor_rows weights : ℝ) := by
        exact_mod_cast hdd i.val i.isLt
      simpa using hcast
    linarith
  have hqform_split : ∀ x : Fin dim.val → ℝ,
      Navier.EquivariantGramSchurAndNonQuadraticBasin.qform M' x =
        Navier.EquivariantGramSchurAndNonQuadraticBasin.qform M x -
          (∑ i : Fin dim.val, (i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2) / sR := by
    intro x
    unfold Navier.EquivariantGramSchurAndNonQuadraticBasin.qform
    have hsub : ∀ i : Fin dim.val,
        (∑ j : Fin dim.val, x i * M' i j * x j) =
          (∑ j : Fin dim.val, x i * M i j * x j) -
            ((i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2) / sR := by
      intro i
      have hpt : ∀ j : Fin dim.val,
          x i * M' i j * x j = x i * M i j * x j -
            if j = i then ((i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2) / sR else 0 := by
        intro j
        dsimp [M']
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, if_pos rfl]; ring
        · have hij : i ≠ j := fun h => hji h.symm
          rw [if_neg hij, if_neg hji]; ring
      simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_div]
  refine ⟨hMsym, ?_, ?_⟩
  · intro x
    have hge0 := hM'_psd x
    rw [hqform_split x] at hge0
    have hlow : (∑ i : Fin dim.val, (i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2) / sR ≤
        Navier.EquivariantGramSchurAndNonQuadraticBasin.qform M x := by linarith
    have hsum_nn : 0 ≤ (∑ i : Fin dim.val, (i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2) / sR := by
      refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hsR.le
      exact mul_nonneg (by exact_mod_cast (hm_nn i.val i.isLt).1) (sq_nonneg _)
    exact ⟨hlow, le_trans hsum_nn hlow⟩
  · intro hstrict x hx
    have hne : ∃ i0 : Fin dim.val, x i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i0, hi0⟩ := hne
    have hterm_pos : 0 < (i256Val (sliceI256At margins i0.val) : ℝ) * (x i0) ^ 2 :=
      mul_pos (by exact_mod_cast (hm_nn i0.val i0.isLt).2 hstrict) (sq_pos_of_ne_zero hi0)
    have hsum_pos : 0 < ∑ i : Fin dim.val, (i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2 := by
      have hle := Finset.single_le_sum
        (f := fun i : Fin dim.val => (i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2)
        (fun i _ => mul_nonneg (by exact_mod_cast (hm_nn i.val i.isLt).1) (sq_nonneg _))
        (Finset.mem_univ i0)
      linarith
    have hge0 := hM'_psd x
    rw [hqform_split x] at hge0
    have hdiv_pos : 0 < (∑ i : Fin dim.val, (i256Val (sliceI256At margins i.val) : ℝ) * (x i) ^ 2) / sR :=
      div_pos hsum_pos hsR
    linarith

end Navier.HomPolyCapture.StreamingAndGateRefinement
