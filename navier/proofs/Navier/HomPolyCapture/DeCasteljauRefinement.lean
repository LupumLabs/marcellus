/-
  Navier.HomPolyCapture.DeCasteljauRefinement

  End-to-end refinement of the Charon/Aeneas-extracted degree-12 de Casteljau
  Bernstein subdivision kernel (`hom_poly.kernel.de_casteljau_halves_deg12`), proving:
  - `de_casteljau_halves_deg12_sound_end_to_end`: whenever the extracted Rust kernel
    returns `HomStatus.Ok`, all 13 left controls and all 13 right controls are canonical
    `I256` words and satisfy the exact Bernstein bisection identities over `ℝ`:
      `bernEval 12 left u  = 4096 * bernEval 12 controls (u / 2)`
      `bernEval 12 right u = 4096 * bernEval 12 controls ((1 + u) / 2)`
    for every real `u : ℝ`.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.LinearWronskianRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.ElevateRefinement
open Navier.HomPolyCapture.I320ElevateEqualRefinement
open Navier.HomPolyCapture.MulDerivRefinement
open Navier.HomPolyCapture.LinearWronskianRefinement

namespace Navier.HomPolyCapture.DeCasteljauRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520
set_option maxHeartbeats 1200000

private theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem usize_add_one_spec (k : Usize) (hk : k.val + 1 ≤ Usize.max) :
    k + 1#usize ⦃ k' => k'.val = k.val + 1 ⦄ := by
  have h1 : (1#usize).val = 1 := rfl
  exact Usize.add_spec (x := k) (y := 1#usize) (by omega)

private theorem usize_sub_spec (a b : Usize) (h : b.val ≤ a.val) :
    a - b ⦃ r => r.val = a.val - b.val ⦄ :=
  spec_mono (Usize.sub_spec (x := a) (y := b) h) fun _ hr => hr.1

/-- Totalized access into a 13-element degree-12 control array. -/
def deg12At (a : Array hom_poly.kernel.I256 13#usize) (k : ℕ) : hom_poly.kernel.I256 :=
  (a.val[k]?).getD hom_poly.kernel.I256_ZERO

theorem deg12At_eq_getElem (a : Array hom_poly.kernel.I256 13#usize) {k : ℕ}
    (hk : k < a.val.length) :
    deg12At a k = a.val[k] := by
  unfold deg12At
  simp [List.getElem?_eq_getElem hk]

theorem deg12At_set_same (a a' : Array hom_poly.kernel.I256 13#usize) {k : ℕ}
    {v : hom_poly.kernel.I256} (hk : k < a.val.length) (hset : a'.val = a.val.set k v) :
    deg12At a' k = v := by
  unfold deg12At
  rw [hset, List.getElem?_set_self hk]
  rfl

theorem deg12At_set_ne (a a' : Array hom_poly.kernel.I256 13#usize) {k j : ℕ}
    {v : hom_poly.kernel.I256} (hne : j ≠ k) (hset : a'.val = a.val.set k v) :
    deg12At a' j = deg12At a j := by
  unfold deg12At
  rw [hset, List.getElem?_set_ne (Ne.symm hne)]

/-! ## 1. Pure Mathematics: Normalized Bernstein Evaluation and de Casteljau Subdivision -/

/-- Normalized degree-`d` Bernstein polynomial evaluated at `u : ℝ`. -/
def bernEval (d : ℕ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * c k * u ^ k * (1 - u) ^ (d - k)

/-- Exact division-free de Casteljau triangle: `dcTri c r j` is the `j`-th entry
    at reduction level `r`. -/
def dcTri (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => c j
  | r + 1, j => dcTri c r j + dcTri c r (j + 1)

theorem dcTri_eq_sum (c : ℕ → ℤ) (r : ℕ) :
    ∀ j : ℕ, dcTri c r j = ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℤ) * c (j + i) := by
  induction r with
  | zero =>
    intro j; simp [dcTri]
  | succ r ih =>
    intro j
    simp only [dcTri, ih j, ih (j + 1)]
    have hsplit1 :
        ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℤ) * c (j + i) =
          c j + ∑ i ∈ Finset.range r, (Nat.choose r (i + 1) : ℤ) * c (j + (i + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsplit2 :
        ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℤ) * c (j + 1 + i) =
          (∑ i ∈ Finset.range r, (Nat.choose r i : ℤ) * c (j + (i + 1))) + c (j + (r + 1)) := by
      rw [Finset.sum_range_succ]
      have hcongr :
          ∑ i ∈ Finset.range r, (Nat.choose r i : ℤ) * c (j + 1 + i) =
          ∑ i ∈ Finset.range r, (Nat.choose r i : ℤ) * c (j + (i + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : j + 1 + i = j + (i + 1) := by omega
        rw [this]
      rw [hcongr]
      have hlast : j + 1 + r = j + (r + 1) := by omega
      simp [hlast]
    have hrhs :
        ∑ i ∈ Finset.range (r + 2), (Nat.choose (r + 1) i : ℤ) * c (j + i) =
          c j + (∑ i ∈ Finset.range r, (Nat.choose (r + 1) (i + 1) : ℤ) * c (j + (i + 1))) +
            c (j + (r + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp; ring
    rw [hsplit1, hsplit2, hrhs]
    have hmid :
        (∑ i ∈ Finset.range r, (Nat.choose r (i + 1) : ℤ) * c (j + (i + 1))) +
        (∑ i ∈ Finset.range r, (Nat.choose r i : ℤ) * c (j + (i + 1))) =
        ∑ i ∈ Finset.range r, (Nat.choose (r + 1) (i + 1) : ℤ) * c (j + (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast; ring
    linarith

theorem bernEval_dcTri_left (d : ℕ) (c : ℕ → ℤ) (u : ℝ) :
    bernEval d (fun r => (((2 ^ (d - r) : ℕ) * dcTri c r 0 : ℤ) : ℝ)) u =
      (2 : ℝ) ^ d * bernEval d (fun k => (c k : ℝ)) (u / 2) := by
  unfold bernEval
  have hstep1 :
      ∑ r ∈ Finset.range (d + 1),
        (Nat.choose d r : ℝ) * (((2 ^ (d - r) : ℕ) * dcTri c r 0 : ℤ) : ℝ) *
          u ^ r * (1 - u) ^ (d - r) =
      ∑ r ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (r + 1),
        (Nat.choose d r : ℝ) * (Nat.choose r i : ℝ) * (c i : ℝ) *
          u ^ r * (2 * (1 - u)) ^ (d - r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dcTri_eq_sum]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zero_add, mul_pow]
    ring
  rw [hstep1]
  -- Reindex the double sum `∑_{r=0}^d ∑_{i=0}^r` as `∑_{i=0}^d ∑_{j=0}^{d-i}` with `r = i + j`.
  have hswap :
      (∑ r ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (r + 1),
        (Nat.choose d r : ℝ) * (Nat.choose r i : ℝ) * (c i : ℝ) *
          u ^ r * (2 * (1 - u)) ^ (d - r)) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - i + 1),
        (Nat.choose d (i + j) : ℝ) * (Nat.choose (i + j) i : ℝ) * (c i : ℝ) *
          u ^ (i + j) * (2 * (1 - u)) ^ (d - (i + j)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp1 hp2
      have h1 : p1.2 = p2.2 := congrArg Sigma.fst heq
      have h2 : p1.1 - p1.2 = p2.1 - p2.2 := by
        simpa [h1] using eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      cases p1; cases p2
      dsimp only at h1 h2 hp1 hp2
      ext
      · dsimp only; omega
      · dsimp only; exact heq_of_eq h1
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · ext
        · rfl
        · dsimp only; exact heq_of_eq (by omega)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
      simp only [hadd]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hinner :
      ∑ j ∈ Finset.range (d - i + 1),
        (Nat.choose d (i + j) : ℝ) * (Nat.choose (i + j) i : ℝ) * (c i : ℝ) *
          u ^ (i + j) * (2 * (1 - u)) ^ (d - (i + j)) =
      (Nat.choose d i : ℝ) * (c i : ℝ) * u ^ i *
        ∑ j ∈ Finset.range (d - i + 1),
          u ^ j * (2 * (1 - u)) ^ ((d - i) - j) * (Nat.choose (d - i) j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose : Nat.choose d (i + j) * Nat.choose (i + j) i =
        Nat.choose d i * Nat.choose (d - i) j := by
      have h1 := @Nat.choose_mul d (i + j) i (by omega)
      have hsub : i + j - i = j := by omega
      rw [hsub] at h1
      exact h1
    have hchoose_r : (Nat.choose d (i + j) : ℝ) * (Nat.choose (i + j) i : ℝ) =
        (Nat.choose d i : ℝ) * (Nat.choose (d - i) j : ℝ) := by
      exact_mod_cast hchoose
    have hsub2 : d - (i + j) = d - i - j := by omega
    rw [hsub2, pow_add]
    calc
      (Nat.choose d (i + j) : ℝ) * (Nat.choose (i + j) i : ℝ) * (c i : ℝ) *
          (u ^ i * u ^ j) * (2 * (1 - u)) ^ (d - i - j)
          = ((Nat.choose d (i + j) : ℝ) * (Nat.choose (i + j) i : ℝ)) * (c i : ℝ) *
              u ^ i * u ^ j * (2 * (1 - u)) ^ (d - i - j) := by ring
      _ = ((Nat.choose d i : ℝ) * (Nat.choose (d - i) j : ℝ)) * (c i : ℝ) *
              u ^ i * u ^ j * (2 * (1 - u)) ^ (d - i - j) := by rw [hchoose_r]
      _ = (Nat.choose d i : ℝ) * (c i : ℝ) * u ^ i *
            (u ^ j * (2 * (1 - u)) ^ (d - i - j) * (Nat.choose (d - i) j : ℝ)) := by ring
  rw [hinner, ← add_pow]
  have h2u : u + 2 * (1 - u) = 2 * (1 - u / 2) := by ring
  rw [h2u, mul_pow]
  have hu_pow : u ^ i = (2 : ℝ) ^ i * (u / 2) ^ i := by
    rw [← mul_pow]; congr 1; ring
  rw [hu_pow]
  have hexp : (2 : ℝ) ^ i * (2 : ℝ) ^ (d - i) = (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  calc
    (Nat.choose d i : ℝ) * (c i : ℝ) * ((2 : ℝ) ^ i * (u / 2) ^ i) *
        ((2 : ℝ) ^ (d - i) * (1 - u / 2) ^ (d - i))
        = ((2 : ℝ) ^ i * (2 : ℝ) ^ (d - i)) *
            ((Nat.choose d i : ℝ) * (c i : ℝ) * (u / 2) ^ i * (1 - u / 2) ^ (d - i)) := by ring
    _ = (2 : ℝ) ^ d *
          ((Nat.choose d i : ℝ) * (c i : ℝ) * (u / 2) ^ i * (1 - u / 2) ^ (d - i)) := by rw [hexp]

private theorem dcTri_rev (d : ℕ) (c : ℕ → ℤ) :
    ∀ r j : ℕ, r + j ≤ d → dcTri (fun k => c (d - k)) r j = dcTri c r (d - r - j) := by
  intro r
  induction r with
  | zero =>
    intro j _; simp [dcTri]
  | succ r ih =>
    intro j hj
    simp only [dcTri]
    rw [ih j (by omega), ih (j + 1) (by omega)]
    have h1 : d - r - (j + 1) = d - (r + 1) - j := by omega
    have h2 : d - r - j = d - (r + 1) - j + 1 := by omega
    rw [h1, h2, add_comm]

private theorem bernEval_rev (d : ℕ) (c : ℕ → ℝ) (u : ℝ) :
    bernEval d (fun k => c (d - k)) (1 - u) = bernEval d c u := by
  unfold bernEval
  rw [← Finset.sum_range_reflect (fun k => (Nat.choose d k : ℝ) * c k * u ^ k * (1 - u) ^ (d - k)) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : d + 1 - 1 - k = d - k := by omega
  have hsub2 : d - (d - k) = k := by omega
  dsimp only
  rw [hsub1, hsub2, Nat.choose_symm hk_le]
  have h1u : (1 : ℝ) - (1 - u) = u := by ring
  rw [h1u]; ring

theorem bernEval_dcTri_right (d : ℕ) (c : ℕ → ℤ) (u : ℝ) :
    bernEval d (fun k => (((2 ^ k : ℕ) * dcTri c (d - k) k : ℤ) : ℝ)) u =
      (2 : ℝ) ^ d * bernEval d (fun k => (c k : ℝ)) ((1 + u) / 2) := by
  set c_rev : ℕ → ℤ := fun k => c (d - k)
  have hleft := bernEval_dcTri_left d c_rev (1 - u)
  have hrev_rhs : bernEval d (fun k => (c_rev k : ℝ)) ((1 - u) / 2) =
      bernEval d (fun k => (c k : ℝ)) ((1 + u) / 2) := by
    have h1 : (1 - u) / 2 = 1 - (1 + u) / 2 := by ring
    rw [h1]
    exact bernEval_rev d (fun k => (c k : ℝ)) ((1 + u) / 2)
  have hrev_lhs :
      bernEval d (fun k => (((2 ^ k : ℕ) * dcTri c (d - k) k : ℤ) : ℝ)) u =
      bernEval d (fun r => (((2 ^ (d - r) : ℕ) * dcTri c_rev r 0 : ℤ) : ℝ)) (1 - u) := by
    rw [← bernEval_rev d (fun k => (((2 ^ k : ℕ) * dcTri c (d - k) k : ℤ) : ℝ)) u]
    unfold bernEval
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdc : dcTri c_rev r 0 = dcTri c r (d - r) := by
      simpa using dcTri_rev d c r 0 (by omega)
    have hsub : d - (d - r) = r := by omega
    dsimp only
    rw [hdc, hsub]
  rw [hrev_lhs, hleft, hrev_rhs]

/-! ## 2. Exact Refinement of `i256_mul_u64`, `de_casteljau_reduce_row`, and `de_casteljau_halves_deg12` -/

@[step]
theorem i256_mul_u64_spec (a : hom_poly.kernel.I256) (k : U64) :
    hom_poly.kernel.i256_mul_u64 a k ⦃ o =>
      match o with
      | none => ¬ i256Canonical a ∨ 2 ^ 256 ≤ mag4Val a.limbs * k.val
      | some r => i256Canonical a ∧ i256Canonical r ∧ i256Val r = i256Val a * (k.val : ℤ) ⦄ := by
  unfold hom_poly.kernel.i256_mul_u64
  obtain ⟨bc, hbc_call, hbc_iff⟩ := spec_imp_exists (i256_is_canonical_spec a)
  rw [hbc_call, bind_tc_ok]
  cases bc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact Or.inl fun h => by have := hbc_iff.mpr h; cases this
  | true =>
    simp only [↓reduceIte]
    have ha_can : i256Canonical a := hbc_iff.mp rfl
    by_cases hk0 : k = 0#u64
    · rw [if_pos hk0, WP.spec_ok]
      dsimp only
      refine ⟨ha_can, i256_zero_canonical, ?_⟩
      unfold i256Val hom_poly.kernel.I256_ZERO
      have hkv : k.val = 0 := by rw [hk0]; rfl
      simp [hkv]
    · rw [if_neg hk0]
      have hk_pos : 0 < k.val := by
        have : k.val ≠ 0 := fun h => hk0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec a)
      rw [hbz_call, bind_tc_ok]
      cases bz with
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        have ha0 : mag4Val a.limbs = 0 := hbz_iff.mp rfl
        refine ⟨ha_can, i256_zero_canonical, ?_⟩
        unfold i256Val hom_poly.kernel.I256_ZERO
        simp [ha0]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ha_nz : mag4Val a.limbs ≠ 0 := fun h => Bool.false_ne_true (hbz_iff.mpr h)
        have hlena : a.limbs.val.length = 4 := by have := a.limbs.property; scalar_tac
        have hloop :
            hom_poly.kernel.i256_mul_u64_loop a k (Array.repeat 4#usize 0#u64) 0#u128 0#usize ⦃ p =>
              p.1 = a ∧ mag4Val p.2.1 + p.2.2.val * 2 ^ 256 = mag4Val a.limbs * k.val ⦄ := by
          unfold hom_poly.kernel.i256_mul_u64_loop
          refine loop.spec_decr_nat
            (measure := fun ((_, _, i) : Array U64 4#usize × U128 × Usize) => 4 - i.val)
            (inv := fun ((out, carry, i) : Array U64 4#usize × U128 × Usize) =>
              i.val ≤ 4 ∧ carry.val < 2 ^ 64 ∧
              prefixVal out i.val + carry.val * 2 ^ (64 * i.val) =
                prefixVal a.limbs i.val * k.val)
            (post := fun (p : hom_poly.kernel.I256 × Array U64 4#usize × U128) =>
              p.1 = a ∧ mag4Val p.2.1 + p.2.2.val * 2 ^ 256 = mag4Val a.limbs * k.val)
            _ (Array.repeat 4#usize 0#u64, 0#u128, 0#usize) ?_ ?_
          · rintro ⟨out, carry, i⟩ ⟨hi_le, hc_lt, hinv⟩
            unfold hom_poly.kernel.i256_mul_u64_loop.body
            dsimp only
            have hleno : out.val.length = 4 := by have := out.property; scalar_tac
            by_cases hlt : i < 4#usize
            · rw [if_pos hlt]
              have hi_lt : i.val < 4 := (UScalar.lt_equiv _ _).mp hlt
              rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
              set ai := a.limbs.val[i.val]'(by omega)
              have hai_eq : limbVal a.limbs i.val = ai.val := limbVal_eq_getElem a.limbs (by omega)
              rw [lift_ok, bind_tc_ok, lift_ok, bind_tc_ok]
              have hca : (UScalar.cast .U128 ai).val = ai.val := by
                simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ai (by decide)]
              have hck : (UScalar.cast .U128 k).val = k.val := by
                simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 k (by decide)]
              have hai_lt : ai.val < 2 ^ 64 := by have := ai.hBounds; omega
              have hk_lt : k.val < 2 ^ 64 := by have := k.hBounds; omega
              have hprod_bound : ai.val * k.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
                Nat.mul_le_mul (Nat.le_pred_of_lt hai_lt) (Nat.le_pred_of_lt hk_lt)
              have hmax1 : (2 ^ 64 - 1) * (2 ^ 64 - 1) ≤ U128.max := by scalar_tac
              have hmax2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) ≤ U128.max := by scalar_tac
              obtain ⟨pr, hpr_call, hpr_val⟩ := spec_imp_exists
                (U128.mul_spec (x := UScalar.cast .U128 ai) (y := UScalar.cast .U128 k)
                  (by rw [hca, hck]; exact le_trans hprod_bound hmax1))
              rw [hpr_call, bind_tc_ok]
              obtain ⟨p, hp_call, hp_val⟩ := spec_imp_exists
                (U128.add_spec (x := pr) (y := carry)
                  (by rw [hpr_val, hca, hck]; omega))
              rw [hp_call, bind_tc_ok, lift_ok, bind_tc_ok]
              obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 p) (by omega)
              rw [hupd_call, bind_tc_ok]
              obtain ⟨carry1, hshr_call, hshr_div, hc1_lt⟩ := spec_imp_exists (u128_shr64_eq_div p)
              rw [hshr_call, bind_tc_ok]
              obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
              rw [hi1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              have hp_eq : p.val = limbVal a.limbs i.val * k.val + carry.val := by
                rw [hp_val, hpr_val, hca, hck, hai_eq]
              have hsplit : (UScalar.cast .U64 p).val + carry1.val * 2 ^ 64 = p.val := by
                have h := u128_split_64 p
                rw [Nat.shiftRight_eq_div_pow] at h
                rw [hshr_div]; exact h
              refine ⟨⟨by omega, hc1_lt, ?_⟩, by omega⟩
              rw [hi1_val, prefixVal_succ, prefixVal_succ]
              rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set]
              have hexp : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
                rw [mul_add, mul_one, pow_add, mul_comm]
              rw [hexp]
              have hstep :
                  (UScalar.cast .U64 p).val * 2 ^ (64 * i.val) +
                    carry1.val * (2 ^ 64 * 2 ^ (64 * i.val)) =
                  (limbVal a.limbs i.val * k.val + carry.val) * 2 ^ (64 * i.val) := by
                rw [← hp_eq, ← hsplit]; ring
              nlinarith [hstep, hinv]
            · rw [if_neg hlt, WP.spec_ok]
              dsimp only
              have hi4 : i.val = 4 := by
                have : ¬ i.val < 4 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
                omega
              refine ⟨rfl, ?_⟩
              rw [mag4Val_eq_prefixVal, mag4Val_eq_prefixVal]
              simpa [hi4] using hinv
          · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩
        obtain ⟨⟨a1, out1, carry⟩, hcall, ha1_eq, hpost⟩ := spec_imp_exists hloop
        dsimp only at ha1_eq hpost
        change (do
          let (a1, out1, carry) ← hom_poly.kernel.i256_mul_u64_loop a k (Array.repeat 4#usize 0#u64) 0#u128 0#usize
          if carry != 0#u128 then ok none else ok (some ({ a1 with limbs := out1 } : hom_poly.kernel.I256))) ⦃ _ ⦄
        rw [hcall, bind_tc_ok]
        change (if carry != 0#u128 then ok none else ok (some ({ a1 with limbs := out1 } : hom_poly.kernel.I256))) ⦃ _ ⦄
        by_cases hnz : carry ≠ 0#u128
        · rw [if_pos (bne_iff_ne.mpr hnz), WP.spec_ok]
          dsimp only
          refine Or.inr ?_
          have hc_pos : 1 ≤ carry.val := by
            have : carry.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
            omega
          have hmul : 2 ^ 256 ≤ carry.val * 2 ^ 256 := Nat.le_mul_of_pos_left _ hc_pos
          omega
        · push Not at hnz
          rw [if_neg (by rw [hnz]; decide), WP.spec_ok]
          dsimp only
          have hc0 : carry.val = 0 := by rw [hnz]; rfl
          have hmag_eq : mag4Val out1 = mag4Val a.limbs * k.val := by simpa [hc0] using hpost
          have hout_nz : mag4Val out1 ≠ 0 := by
            rw [hmag_eq]; exact Nat.mul_ne_zero ha_nz (by omega)
          refine ⟨ha_can, Or.inr hout_nz, ?_⟩
          unfold i256Val
          dsimp only
          rw [ha1_eq, hmag_eq]
          have hmul_z : ((mag4Val a.limbs * k.val : ℕ) : ℤ) = (mag4Val a.limbs : ℤ) * (k.val : ℤ) := by
            push_cast; rfl
          rw [hmul_z]
          cases a.negative <;> simp [neg_mul]

theorem de_casteljau_reduce_row_spec
    (tri : Array hom_poly.kernel.I256 13#usize) (limit : Usize)
    (hlim_le : limit.val ≤ 12) :
    hom_poly.kernel.de_casteljau_reduce_row tri limit ⦃ out =>
      out.1 = true →
        (∀ j < limit.val,
          i256Canonical (deg12At out.2 j) ∧
          i256Val (deg12At out.2 j) = i256Val (deg12At tri j) + i256Val (deg12At tri (j + 1))) ⦄ := by
  unfold hom_poly.kernel.de_casteljau_reduce_row hom_poly.kernel.de_casteljau_reduce_row_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, _, j) : Array hom_poly.kernel.I256 13#usize × Bool × Usize) =>
      limit.val - j.val)
    (inv := fun ((cur, ok1, j) : Array hom_poly.kernel.I256 13#usize × Bool × Usize) =>
      j.val ≤ limit.val ∧
      (ok1 = true →
        (∀ t < j.val,
          i256Canonical (deg12At cur t) ∧
          i256Val (deg12At cur t) = i256Val (deg12At tri t) + i256Val (deg12At tri (t + 1))) ∧
        (∀ t, j.val ≤ t → t < 13 → deg12At cur t = deg12At tri t)))
    (post := fun (out : Bool × Array hom_poly.kernel.I256 13#usize) =>
      out.1 = true →
        (∀ j < limit.val,
          i256Canonical (deg12At out.2 j) ∧
          i256Val (deg12At out.2 j) = i256Val (deg12At tri j) + i256Val (deg12At tri (j + 1))))
    _ (tri, true, 0#usize) ?_ ?_
  · rintro ⟨cur, ok1, j⟩ ⟨hj_le, hinv⟩
    unfold hom_poly.kernel.de_casteljau_reduce_row_loop.body
    dsimp only
    have hlenc : cur.val.length = 13 := by have := cur.property; scalar_tac
    by_cases hlt : j < limit
    · rw [if_pos hlt]
      have hj_lt : j.val < limit.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨j1, hj1_call, hj1_val⟩ := spec_imp_exists (usize_add_one_spec j (by scalar_tac))
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hj1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hpref, htail⟩ := hinv rfl
        rw [array_index_usize_eq cur j (by omega), bind_tc_ok]
        rw [hj1_call, bind_tc_ok]
        rw [array_index_usize_eq cur j1 (by omega), bind_tc_ok]
        set cj := cur.val[j.val]'(by omega)
        set cj1 := cur.val[j1.val]'(by omega)
        have hcj_eq : cj = deg12At tri j.val :=
          (deg12At_eq_getElem cur (by omega)).symm.trans (htail j.val (le_refl _) (by omega))
        have hcj1_eq : cj1 = deg12At tri (j.val + 1) := by
          have h1 : deg12At cur j1.val = cj1 := deg12At_eq_getElem cur (by omega)
          rw [← h1, hj1_val]
          exact htail (j.val + 1) (by omega) (by omega)
        obtain ⟨ov, hov_call, hov_post⟩ := spec_imp_exists (i256_add_spec cj cj1)
        rw [hov_call, bind_tc_ok]
        cases ov with
        | none =>
          dsimp only; rw [WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro h; cases h
        | some v =>
          change (do let a ← Array.update cur j v; ok (cont (a, true, j1))) ⦃ _ ⦄
          obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur j v (by omega)
          rw [hupd_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
          · intro t ht
            by_cases htj : t = j.val
            · subst htj
              rw [deg12At_set_same cur cur1 (by omega) hupd_set]
              obtain ⟨_, _, hv_can, hv_val⟩ := hov_post
              refine ⟨hv_can, ?_⟩
              rw [hv_val, hcj_eq, hcj1_eq]
            · rw [deg12At_set_ne cur cur1 htj hupd_set]
              exact hpref t (by omega)
          · intro t htj1 ht13
            rw [deg12At_set_ne cur cur1 (by omega) hupd_set]
            exact htail t (by omega) ht13
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hj_eq : j.val = limit.val := by
        have : ¬ j.val < limit.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      exact fun t ht => (hinv hok).1 t (by omega)
  · exact ⟨by scalar_tac, fun _ => ⟨fun t ht => by scalar_tac, fun _ _ _ => rfl⟩⟩

private theorem u64_one_shl_usize_spec (s : Usize) (hs : s.val ≤ 12) :
    1#u64 <<< s ⦃ r => r.val = 2 ^ s.val ⦄ := by
  have h1 : (1#u64).val = 1 := rfl
  have hlt : s.val < U64.numBits := by simp [U64.numBits, UScalarTy.numBits]; omega
  refine spec_mono (U64.ShiftLeft_spec (x := 1#u64) (y := s) (by simp [U64.numBits, UScalarTy.numBits] at hlt; exact hlt)) fun r hr => ?_
  have hmod : 2 ^ s.val < U64.size := by
    have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits, UScalarTy.numBits]
    have hle : 2 ^ s.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hs
    omega
  rw [hr.1, h1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hmod]

theorem de_casteljau_halves_deg12_loop_spec
    (controls : Array hom_poly.kernel.I256 13#usize)
    (hcan : ∀ j < 13, i256Canonical (deg12At controls j)) :
    hom_poly.kernel.de_casteljau_halves_deg12_loop controls
      (Array.repeat 13#usize hom_poly.kernel.I256_ZERO)
      (Array.repeat 13#usize hom_poly.kernel.I256_ZERO)
      hom_poly.kernel.HomStatus.Ok 0#usize ⦃ out =>
        out.2.2 = hom_poly.kernel.HomStatus.Ok →
          (∀ k < 13,
            i256Canonical (deg12At out.1 k) ∧
            i256Val (deg12At out.1 k) =
              ((2 ^ (12 - k) : ℕ) : ℤ) * dcTri (fun j => i256Val (deg12At controls j)) k 0) ∧
          (∀ k < 13,
            i256Canonical (deg12At out.2.1 k) ∧
            i256Val (deg12At out.2.1 k) =
              ((2 ^ k : ℕ) : ℤ) * dcTri (fun j => i256Val (deg12At controls j)) (12 - k) k) ⦄ := by
  unfold hom_poly.kernel.de_casteljau_halves_deg12_loop
  set c : ℕ → ℤ := fun j => i256Val (deg12At controls j)
  have hdeg12 : hom_poly.kernel.DEG12.val = 12 := by unfold hom_poly.kernel.DEG12; rfl
  refine loop.spec_decr_nat
    (measure := fun ((_, _, _, _, r) :
      Array hom_poly.kernel.I256 13#usize × Array hom_poly.kernel.I256 13#usize ×
      Array hom_poly.kernel.I256 13#usize × hom_poly.kernel.HomStatus × Usize) => 13 - r.val)
    (inv := fun ((tri, left, right, st, r) :
      Array hom_poly.kernel.I256 13#usize × Array hom_poly.kernel.I256 13#usize ×
      Array hom_poly.kernel.I256 13#usize × hom_poly.kernel.HomStatus × Usize) =>
      r.val ≤ 13 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        (∀ j, j + r.val ≤ 12 → i256Canonical (deg12At tri j) ∧ i256Val (deg12At tri j) = dcTri c r.val j) ∧
        (∀ t < r.val,
          i256Canonical (deg12At left t) ∧
          i256Val (deg12At left t) = ((2 ^ (12 - t) : ℕ) : ℤ) * dcTri c t 0) ∧
        (∀ t < r.val,
          i256Canonical (deg12At right (12 - t)) ∧
          i256Val (deg12At right (12 - t)) = ((2 ^ (12 - t) : ℕ) : ℤ) * dcTri c t (12 - t))))
    (post := fun (out :
      Array hom_poly.kernel.I256 13#usize × Array hom_poly.kernel.I256 13#usize ×
      hom_poly.kernel.HomStatus) =>
      out.2.2 = hom_poly.kernel.HomStatus.Ok →
        (∀ k < 13,
          i256Canonical (deg12At out.1 k) ∧
          i256Val (deg12At out.1 k) = ((2 ^ (12 - k) : ℕ) : ℤ) * dcTri c k 0) ∧
        (∀ k < 13,
          i256Canonical (deg12At out.2.1 k) ∧
          i256Val (deg12At out.2.1 k) = ((2 ^ k : ℕ) : ℤ) * dcTri c (12 - k) k))
    _ (controls, Array.repeat 13#usize hom_poly.kernel.I256_ZERO,
       Array.repeat 13#usize hom_poly.kernel.I256_ZERO, hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨tri, left, right, st, r⟩ ⟨hr_le, hinv⟩
    unfold hom_poly.kernel.de_casteljau_halves_deg12_loop.body
    dsimp only
    have hlent : tri.val.length = 13 := by have := tri.property; scalar_tac
    have hlenl : left.val.length = 13 := by have := left.property; scalar_tac
    have hlenr : right.val.length = 13 := by have := right.property; scalar_tac
    by_cases hle : r ≤ hom_poly.kernel.DEG12
    · rw [if_pos hle]
      have hr_le12 : r.val ≤ 12 := by
        have := (UScalar.le_equiv _ _).mp hle; omega
      obtain ⟨r1, hr1_call, hr1_val⟩ := spec_imp_exists (usize_add_one_spec r (by scalar_tac))
      rw [homStatus_eq_ok_spec st, bind_tc_ok]
      cases hst : st with
      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
        EqualityFailed | BracketFailed =>
        simp only [isHomOk, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        change (do let r1 ← r + 1#usize; ok (cont (tri, left, right, _, r1))) ⦃ _ ⦄
        rw [hr1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro h; cases h
      | Ok =>
        simp only [isHomOk, ↓reduceIte]
        obtain ⟨htri, hleft, hright⟩ := hinv hst
        obtain ⟨i, hi_call, hi_val⟩ := spec_imp_exists
          (usize_sub_spec hom_poly.kernel.DEG12 r (by omega))
        have hi_eq : i.val = 12 - r.val := by omega
        rw [hi_call, bind_tc_ok]
        obtain ⟨scale, hsc_call, hsc_val⟩ := spec_imp_exists (u64_one_shl_usize_spec i (by omega))
        rw [hsc_call, bind_tc_ok]
        rw [array_index_usize_eq tri 0#usize (by scalar_tac), bind_tc_ok]
        set t0 := tri.val[(0#usize).val]'(by scalar_tac)
        have ht0_eq : deg12At tri 0 = t0 := deg12At_eq_getElem tri (by omega)
        obtain ⟨ol, hol_call, hol_post⟩ := spec_imp_exists (i256_mul_u64_spec t0 scale)
        rw [hol_call, bind_tc_ok]
        cases ol with
        | none =>
          dsimp only; rw [bind_tc_ok]
          change (do
            let (tri1, left1, right1, status1) ← (do
              let b1 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq
                hom_poly.kernel.HomStatus.WidthLimit hom_poly.kernel.HomStatus.Ok
              let (right2, status3) ← if b1 then do
                  let i2 ← Array.index_usize tri i
                  let o1 ← hom_poly.kernel.i256_mul_u64 i2 scale
                  match o1 with
                  | none => ok (right, hom_poly.kernel.HomStatus.WidthLimit)
                  | some v => do let a ← Array.update right i v; ok (a, hom_poly.kernel.HomStatus.WidthLimit)
                else ok (right, hom_poly.kernel.HomStatus.WidthLimit)
              let b2 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq
                status3 hom_poly.kernel.HomStatus.Ok
              let (a, hs) ← if b2 then
                  if r < hom_poly.kernel.DEG12 then do
                    let (b3, tri2) ← hom_poly.kernel.de_casteljau_reduce_row tri i
                    let hs1 ← if b3 then ok status3 else ok hom_poly.kernel.HomStatus.WidthLimit
                    ok (tri2, hs1)
                  else ok (tri, status3)
                else ok (tri, status3)
              ok (a, left, right2, hs))
            let r1 ← r + 1#usize
            ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
          rw [homStatus_eq_ok_spec, bind_tc_ok]
          simp only [isHomOk, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
          change (do
            let (tri1, left1, right1, status1) ← (do
              let b2 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq
                hom_poly.kernel.HomStatus.WidthLimit hom_poly.kernel.HomStatus.Ok
              let (a, hs) ← if b2 then
                  if r < hom_poly.kernel.DEG12 then do
                    let (b3, tri2) ← hom_poly.kernel.de_casteljau_reduce_row tri i
                    let hs1 ← if b3 then ok hom_poly.kernel.HomStatus.WidthLimit
                              else ok hom_poly.kernel.HomStatus.WidthLimit
                    ok (tri2, hs1)
                  else ok (tri, hom_poly.kernel.HomStatus.WidthLimit)
                else ok (tri, hom_poly.kernel.HomStatus.WidthLimit)
              ok (a, left, right, hs))
            let r1 ← r + 1#usize
            ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
          rw [homStatus_eq_ok_spec, bind_tc_ok]
          simp only [isHomOk, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
          change (do let r1 ← r + 1#usize; ok (cont (tri, left, right, hom_poly.kernel.HomStatus.WidthLimit, r1))) ⦃ _ ⦄
          rw [hr1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro h; cases h
        | some lv =>
          dsimp only; dsimp only at hol_post
          obtain ⟨left2, hlupd_call, hlupd_set⟩ := array_update_eq left r lv (by omega)
          rw [hlupd_call, bind_tc_ok, bind_tc_ok]
          change (do
            let (tri1, left1, right1, status1) ← (do
              let b1 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq
                hom_poly.kernel.HomStatus.Ok hom_poly.kernel.HomStatus.Ok
              let (right2, status3) ← if b1 then do
                  let i2 ← Array.index_usize tri i
                  let o1 ← hom_poly.kernel.i256_mul_u64 i2 scale
                  match o1 with
                  | none => ok (right, hom_poly.kernel.HomStatus.WidthLimit)
                  | some v => do let a ← Array.update right i v; ok (a, hom_poly.kernel.HomStatus.Ok)
                else ok (right, hom_poly.kernel.HomStatus.Ok)
              let b2 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq
                status3 hom_poly.kernel.HomStatus.Ok
              let (a, hs) ← if b2 then
                  if r < hom_poly.kernel.DEG12 then do
                    let (b3, tri2) ← hom_poly.kernel.de_casteljau_reduce_row tri i
                    let hs1 ← if b3 then ok status3 else ok hom_poly.kernel.HomStatus.WidthLimit
                    ok (tri2, hs1)
                  else ok (tri, status3)
                else ok (tri, status3)
              ok (a, left2, right2, hs))
            let r1 ← r + 1#usize
            ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
          rw [homStatus_eq_ok_spec, bind_tc_ok]
          simp only [isHomOk, ↓reduceIte]
          rw [array_index_usize_eq tri i (by omega), bind_tc_ok]
          set ti := tri.val[i.val]'(by omega)
          have hti_eq : deg12At tri (12 - r.val) = ti := by
            rw [← hi_eq]; exact deg12At_eq_getElem tri (by omega)
          obtain ⟨orv, hor_call, hor_post⟩ := spec_imp_exists (i256_mul_u64_spec ti scale)
          rw [hor_call, bind_tc_ok]
          cases orv with
          | none =>
            dsimp only; rw [bind_tc_ok]
            change (do
              let (tri1, left1, right1, status1) ← (do
                let b2 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq
                  hom_poly.kernel.HomStatus.WidthLimit hom_poly.kernel.HomStatus.Ok
                let (a, hs) ← if b2 then
                    if r < hom_poly.kernel.DEG12 then do
                      let (b3, tri2) ← hom_poly.kernel.de_casteljau_reduce_row tri i
                      let hs1 ← if b3 then ok hom_poly.kernel.HomStatus.WidthLimit
                                else ok hom_poly.kernel.HomStatus.WidthLimit
                      ok (tri2, hs1)
                    else ok (tri, hom_poly.kernel.HomStatus.WidthLimit)
                  else ok (tri, hom_poly.kernel.HomStatus.WidthLimit)
                ok (a, left2, right, hs))
              let r1 ← r + 1#usize
              ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
            rw [homStatus_eq_ok_spec, bind_tc_ok]
            simp only [isHomOk, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
            change (do let r1 ← r + 1#usize; ok (cont (tri, left2, right, hom_poly.kernel.HomStatus.WidthLimit, r1))) ⦃ _ ⦄
            rw [hr1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro h; cases h
          | some rv =>
            dsimp only; dsimp only at hor_post
            obtain ⟨right2, hrupd_call, hrupd_set⟩ := array_update_eq right i rv (by omega)
            rw [hrupd_call, bind_tc_ok, bind_tc_ok]
            change (do
              let (tri1, left1, right1, status1) ← (do
                let b2 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq
                  hom_poly.kernel.HomStatus.Ok hom_poly.kernel.HomStatus.Ok
                let (a, hs) ← if b2 then
                    if r < hom_poly.kernel.DEG12 then do
                      let (b3, tri2) ← hom_poly.kernel.de_casteljau_reduce_row tri i
                      let hs1 ← if b3 then ok hom_poly.kernel.HomStatus.Ok
                                else ok hom_poly.kernel.HomStatus.WidthLimit
                      ok (tri2, hs1)
                    else ok (tri, hom_poly.kernel.HomStatus.Ok)
                  else ok (tri, hom_poly.kernel.HomStatus.Ok)
                ok (a, left2, right2, hs))
              let r1 ← r + 1#usize
              ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
            rw [homStatus_eq_ok_spec, bind_tc_ok]
            simp only [isHomOk, ↓reduceIte]
            have hleft_next : ∀ t < r.val + 1,
                i256Canonical (deg12At left2 t) ∧
                i256Val (deg12At left2 t) = ((2 ^ (12 - t) : ℕ) : ℤ) * dcTri c t 0 := by
              intro t ht
              by_cases htr : t = r.val
              · subst htr
                rw [deg12At_set_same left left2 (by omega) hlupd_set]
                refine ⟨hol_post.2.1, ?_⟩
                rw [hol_post.2.2, hsc_val, hi_eq, ← ht0_eq, (htri 0 (by omega)).2]
                ring
              · rw [deg12At_set_ne left left2 htr hlupd_set]
                exact hleft t (by omega)
            have hright_next : ∀ t < r.val + 1,
                i256Canonical (deg12At right2 (12 - t)) ∧
                i256Val (deg12At right2 (12 - t)) = ((2 ^ (12 - t) : ℕ) : ℤ) * dcTri c t (12 - t) := by
              intro t ht
              by_cases htr : t = r.val
              · subst htr
                rw [← hi_eq, deg12At_set_same right right2 (by omega) hrupd_set, hi_eq]
                refine ⟨hor_post.2.1, ?_⟩
                rw [hor_post.2.2, hsc_val, hi_eq, ← hti_eq, (htri (12 - r.val) (by omega)).2]
                ring
              · have hne : 12 - t ≠ i.val := by omega
                rw [deg12At_set_ne right right2 hne hrupd_set]
                exact hright t (by omega)
            by_cases hlt12 : r < hom_poly.kernel.DEG12
            · rw [if_pos hlt12]
              have hr_lt12 : r.val < 12 := by
                have := (UScalar.lt_equiv _ _).mp hlt12; omega
              obtain ⟨⟨b3, tri2⟩, hred_call, hred_post⟩ := spec_imp_exists
                (de_casteljau_reduce_row_spec tri i (by omega))
              rw [hred_call, bind_tc_ok]
              dsimp only at hred_post
              cases b3 with
              | false =>
                change (do
                  let (tri1, left1, right1, status1) ← (do
                    let hs1 ← if false then ok hom_poly.kernel.HomStatus.Ok
                              else ok hom_poly.kernel.HomStatus.WidthLimit
                    let (a, hs) ← ok (tri2, hs1)
                    ok (a, left2, right2, hs))
                  let r1 ← r + 1#usize
                  ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
                simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
                change (do let r1 ← r + 1#usize; ok (cont (tri2, left2, right2, hom_poly.kernel.HomStatus.WidthLimit, r1))) ⦃ _ ⦄
                rw [hr1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                refine ⟨⟨by omega, ?_⟩, by omega⟩
                intro h; cases h
              | true =>
                change (do
                  let (tri1, left1, right1, status1) ← (do
                    let hs1 ← if true then ok hom_poly.kernel.HomStatus.Ok
                              else ok hom_poly.kernel.HomStatus.WidthLimit
                    let (a, hs) ← ok (tri2, hs1)
                    ok (a, left2, right2, hs))
                  let r1 ← r + 1#usize
                  ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
                simp only [↓reduceIte, bind_tc_ok]
                change (do let r1 ← r + 1#usize; ok (cont (tri2, left2, right2, hom_poly.kernel.HomStatus.Ok, r1))) ⦃ _ ⦄
                rw [hr1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                refine ⟨⟨by omega, fun _ => ⟨?_, ?_, ?_⟩⟩, by omega⟩
                · intro j hj
                  have hj_lt : j < i.val := by omega
                  have hstep := hred_post rfl j hj_lt
                  refine ⟨hstep.1, ?_⟩
                  rw [hr1_val, dcTri, hstep.2, (htri j (by omega)).2, (htri (j + 1) (by omega)).2]
                · intro t ht; exact hleft_next t (by omega)
                · intro t ht; exact hright_next t (by omega)
            · rw [if_neg hlt12]
              have hr12 : r.val = 12 := by
                have : ¬ r.val < 12 := fun h => hlt12 ((UScalar.lt_equiv _ _).mpr (by omega))
                omega
              change (do
                let (tri1, left1, right1, status1) ← ok (tri, left2, right2, hom_poly.kernel.HomStatus.Ok)
                let r1 ← r + 1#usize
                ok (cont (tri1, left1, right1, status1, r1))) ⦃ _ ⦄
              rw [bind_tc_ok]
              change (do let r1 ← r + 1#usize; ok (cont (tri, left2, right2, hom_poly.kernel.HomStatus.Ok, r1))) ⦃ _ ⦄
              rw [hr1_call, bind_tc_ok, WP.spec_ok]; dsimp only
              refine ⟨⟨by omega, fun _ => ⟨?_, ?_, ?_⟩⟩, by omega⟩
              · intro j hj; omega
              · intro t ht; exact hleft_next t (by omega)
              · intro t ht; exact hright_next t (by omega)
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hr13 : r.val = 13 := by
        have : ¬ r.val ≤ 12 := fun h => hle ((UScalar.le_equiv _ _).mpr (by omega))
        omega
      intro hok
      obtain ⟨_, hleft, hright⟩ := hinv hok
      refine ⟨fun k hk => hleft k (by omega), fun k hk => ?_⟩
      have h := hright (12 - k) (by omega)
      have hsub : 12 - (12 - k) = k := by omega
      simpa [hsub] using h
  · refine ⟨by scalar_tac, fun _ => ⟨?_, fun t ht => by scalar_tac, fun t ht => by scalar_tac⟩⟩
    intro j hj
    have h0 : (0#usize).val = 0 := rfl
    rw [h0]
    exact ⟨hcan j (by omega), rfl⟩

private theorem validate_deg12_controls_spec
    (controls : Array hom_poly.kernel.I256 13#usize) :
    hom_poly.kernel.validate_deg12_controls controls ⦃ b =>
      b = true → ∀ j < 13, i256Canonical (deg12At controls j) ⦄ := by
  unfold hom_poly.kernel.validate_deg12_controls hom_poly.kernel.validate_deg12_controls_loop
  have hslots : hom_poly.kernel.DEG12_SLOTS = ok 13#usize := by
    unfold hom_poly.kernel.DEG12_SLOTS hom_poly.kernel.DEG12
    have h := usize_add_one_spec 12#usize (by scalar_tac)
    obtain ⟨r, hr_call, hr_val⟩ := spec_imp_exists h
    have h12 : (12#usize).val = 12 := rfl
    have h13 : r = 13#usize := UScalar.eq_of_val_eq (by rw [hr_val, h12]; rfl)
    rw [hr_call, h13]
  have hlenc : controls.val.length = 13 := by have := controls.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, i) : Bool × Usize) => 13 - i.val)
    (inv := fun ((ok1, i) : Bool × Usize) =>
      i.val ≤ 13 ∧ (ok1 = true → ∀ j < i.val, i256Canonical (deg12At controls j)))
    (post := fun b => b = true → ∀ j < 13, i256Canonical (deg12At controls j))
    _ (true, 0#usize) ?_ ?_
  · rintro ⟨ok1, i⟩ ⟨hi_le, hinv⟩
    unfold hom_poly.kernel.validate_deg12_controls_loop.body
    dsimp only
    rw [hslots, bind_tc_ok]
    by_cases hlt : i < 13#usize
    · rw [if_pos hlt]
      have hi_lt : i.val < 13 := (UScalar.lt_equiv _ _).mp hlt
      rw [array_index_usize_eq controls i (by omega), bind_tc_ok]
      set ci := controls.val[i.val]'(by omega)
      have hci_eq : deg12At controls i.val = ci := deg12At_eq_getElem controls (by omega)
      obtain ⟨bc, hbc_call, hbc_iff⟩ := spec_imp_exists (i256_is_canonical_spec ci)
      rw [hbc_call, bind_tc_ok]
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
      cases bc with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro h; cases h
      | true =>
        simp only [↓reduceIte, bind_tc_ok]
        rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun hok j hj => ?_⟩, by omega⟩
        by_cases hji : j = i.val
        · subst hji; rw [hci_eq]; exact hbc_iff.mp rfl
        · exact hinv hok j (by omega)
    · rw [if_neg hlt, WP.spec_ok]
      have hi13 : i.val = 13 := by
        have : ¬ i.val < 13 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok j hj; exact hinv hok j (by omega)
  · exact ⟨by scalar_tac, fun _ j hj => by scalar_tac⟩

/-- End-to-end Rust-to-real-mathematics Bernstein bisection theorem for
    `hom_poly.kernel.de_casteljau_halves_deg12`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    all 13 left controls and all 13 right controls are canonical `I256` words,
    and for EVERY real `u : ℝ`:
    - `bernEval 12 res.left u  = 4096 * bernEval 12 controls (u / 2)`
    - `bernEval 12 res.right u = 4096 * bernEval 12 controls ((1 + u) / 2)`. -/
theorem de_casteljau_halves_deg12_sound_end_to_end
    (controls : Array hom_poly.kernel.I256 13#usize)
    (res : hom_poly.kernel.Deg12HalvesResult)
    (hcall : hom_poly.kernel.de_casteljau_halves_deg12 controls = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    (∀ k < 13, i256Canonical (deg12At res.left k) ∧ i256Canonical (deg12At res.right k)) ∧
    (∀ u : ℝ,
      bernEval 12 (fun k => (i256Val (deg12At res.left k) : ℝ)) u =
        4096 * bernEval 12 (fun k => (i256Val (deg12At controls k) : ℝ)) (u / 2) ∧
      bernEval 12 (fun k => (i256Val (deg12At res.right k) : ℝ)) u =
        4096 * bernEval 12 (fun k => (i256Val (deg12At controls k) : ℝ)) ((1 + u) / 2)) := by
  unfold hom_poly.kernel.de_casteljau_halves_deg12 at hcall
  obtain ⟨bv, hbv_call, hbv_post⟩ := spec_imp_exists (validate_deg12_controls_spec controls)
  rw [hbv_call, bind_tc_ok] at hcall
  cases hbv : bv with
  | false =>
    rw [hbv, if_neg (by decide)] at hcall; cases hcall; cases hok
  | true =>
    rw [hbv, if_pos rfl] at hcall
    have hcan : ∀ j < 13, i256Canonical (deg12At controls j) := hbv_post hbv
    obtain ⟨⟨l1, r1, st⟩, hloop_call, hloop_post⟩ := spec_imp_exists
      (de_casteljau_halves_deg12_loop_spec controls hcan)
    dsimp only at hcall
    rw [hloop_call, bind_tc_ok] at hcall
    change (do
      let b1 ← core.cmp.PartialEq.ne.trait_default
        hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus st hom_poly.kernel.HomStatus.Ok
      if b1 = true then
        ok { status := st, left := Array.repeat 13#usize hom_poly.kernel.I256_ZERO,
             right := Array.repeat 13#usize hom_poly.kernel.I256_ZERO }
      else ok { status := hom_poly.kernel.HomStatus.Ok, left := l1, right := r1 }) = ok res at hcall
    rw [homStatus_ne_ok_spec st, bind_tc_ok] at hcall
    dsimp only at hloop_post
    cases hst : st with
    | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
      EqualityFailed | BracketFailed =>
      rw [hst] at hcall
      simp only [isHomOk, Bool.not_false, ↓reduceIte] at hcall
      cases hcall; cases hok
    | Ok =>
      rw [hst] at hcall
      simp only [isHomOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      cases hcall
      obtain ⟨hleft, hright⟩ := hloop_post hst
      refine ⟨fun k hk => ⟨(hleft k hk).1, (hright k hk).1⟩, fun u => ⟨?_, ?_⟩⟩
      · have hcongr :
            bernEval 12 (fun k => (i256Val (deg12At l1 k) : ℝ)) u =
            bernEval 12 (fun k => (((2 ^ (12 - k) : ℕ) *
              dcTri (fun j => i256Val (deg12At controls j)) k 0 : ℤ) : ℝ)) u := by
          unfold bernEval
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk13 : k < 13 := Finset.mem_range.mp hk
          dsimp only
          rw [(hleft k hk13).2]
        rw [hcongr, bernEval_dcTri_left 12]
        norm_num
      · have hcongr :
            bernEval 12 (fun k => (i256Val (deg12At r1 k) : ℝ)) u =
            bernEval 12 (fun k => (((2 ^ k : ℕ) *
              dcTri (fun j => i256Val (deg12At controls j)) (12 - k) k : ℤ) : ℝ)) u := by
          unfold bernEval
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk13 : k < 13 := Finset.mem_range.mp hk
          dsimp only
          rw [(hright k hk13).2]
        rw [hcongr, bernEval_dcTri_right 12]
        norm_num

end Navier.HomPolyCapture.DeCasteljauRefinement
