/-
  Navier.HomPolyCapture.MulDerivRefinement

  End-to-end refinement of the Charon/Aeneas-extracted homogeneous Bernstein
  multiplication kernel (`hom_poly.kernel.hom_mul`) and exact real derivative
  kernel (`hom_poly.kernel.hom_deriv`), proving:
  1. `hom_mul_sound_end_to_end`: exact polynomial product identity over `ℝ`
     `homEval (a.degree + b.degree) (hom_mul a b) u = homEval a.degree a u * homEval b.degree b u`
     for every `u : ℝ`.
  2. `hom_deriv_sound_end_to_end`: exact real calculus derivative theorem
     `HasDerivAt (fun t => homEval p.degree p t) (homEval (hom_deriv p).degree (hom_deriv p) u) u`
     for every `u : ℝ`.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.I320ElevateEqualRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.ElevateRefinement
open Navier.HomPolyCapture.I320ElevateEqualRefinement

namespace Navier.HomPolyCapture.MulDerivRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520

private theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem usize_sub_spec (a b : Usize) (h : b.val ≤ a.val) :
    a - b ⦃ z => z.val = a.val - b.val ⦄ := by
  have h1 := Usize.sub_spec (x := a) (y := b) h
  exact spec_mono h1 fun z hz => hz.1

/-! ## 1. Pure Real Polynomial Algebra: Multiplication and Differentiation -/

/-- Cauchy-product identity for homogeneous Bernstein polynomials over `ℝ`. -/
theorem homEval_mul_eq (m n : ℕ) (a b : ℕ → ℝ) (u : ℝ) :
    homEval (m + n) (fun k => ∑ i ∈ Finset.Icc (k - n) (min k m), a i * b (k - i)) u =
      homEval m a u * homEval n b u := by
  unfold homEval
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
      p.1 + p.2 ∈ Finset.range (m + n + 1) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ m + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_nbij (fun i => (i, k - i)) ?_ ?_ ?_ ?_
  · intro i hi
    have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro i1 _ i2 _ heq
    exact (Prod.mk.inj heq).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨p.1, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · ext
      · rfl
      · dsimp only; omega
  · intro i hi
    have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hki : i ≤ k := by omega
    have hi_le_m : i ≤ m := by omega
    have hki_le_n : k - i ≤ n := by omega
    have hexp1 : i + (k - i) = k := by omega
    have hexp2 : (m - i) + (n - (k - i)) = m + n - k := by omega
    calc
      a i * b (k - i) * u ^ k * (1 - u) ^ (m + n - k)
          = a i * b (k - i) * (u ^ i * u ^ (k - i)) *
              ((1 - u) ^ (m - i) * (1 - u) ^ (n - (k - i))) := by
            rw [← pow_add, ← pow_add, hexp1, hexp2]
      _ = a i * u ^ i * (1 - u) ^ (m - i) * (b (k - i) * u ^ (k - i) * (1 - u) ^ (n - (k - i))) := by
            ring

private theorem hasDerivAt_hom_term (m k : ℕ) (hk : k ≤ m) (c : ℝ) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ => c * t ^ k * (1 - t) ^ (m - k))
      ((if k = 0 then 0 else c * (k : ℝ) * u ^ (k - 1) * (1 - u) ^ (m - k)) -
        (if k = m then 0 else c * ((m - k : ℕ) : ℝ) * u ^ k * (1 - u) ^ (m - k - 1)))
      u := by
  have h1 : HasDerivAt (fun t : ℝ => c * t ^ k) (c * ((k : ℝ) * u ^ (k - 1))) u :=
    (hasDerivAt_pow k u).const_mul c
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    simpa [Pi.sub_def] using h
  have h3 : HasDerivAt (fun t : ℝ => (1 - t) ^ (m - k))
      (((m - k : ℕ) : ℝ) * (1 - u) ^ (m - k - 1) * (-1)) u :=
    h2.pow (m - k)
  have hprod : HasDerivAt (fun t : ℝ => c * t ^ k * (1 - t) ^ (m - k))
      (c * ((k : ℝ) * u ^ (k - 1)) * (1 - u) ^ (m - k) +
        c * u ^ k * (((m - k : ℕ) : ℝ) * (1 - u) ^ (m - k - 1) * (-1))) u := by
    simpa [Pi.mul_def] using h1.mul h3
  convert hprod using 1
  by_cases hk0 : k = 0 <;> by_cases hkm : k = m
  · subst hk0; subst hkm; simp
  · subst hk0; rw [if_pos rfl, if_neg hkm]; simp; ring
  · subst hkm; rw [if_neg hk0, if_pos rfl]; simp; ring
  · rw [if_neg hk0, if_neg hkm]; ring

/-- Exact real calculus derivative of a homogeneous Bernstein polynomial over `ℝ`. -/
theorem hasDerivAt_homEval (m : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ => homEval (m + 1) a t)
      (homEval m (fun k => ((k + 1 : ℕ) : ℝ) * a (k + 1) - ((m + 1 - k : ℕ) : ℝ) * a k) u)
      u := by
  have hsum :
      HasDerivAt
        (fun t : ℝ => ∑ k ∈ Finset.range (m + 2), a k * t ^ k * (1 - t) ^ (m + 1 - k))
        (∑ k ∈ Finset.range (m + 2),
          ((if k = 0 then 0 else a k * (k : ℝ) * u ^ (k - 1) * (1 - u) ^ (m + 1 - k)) -
            (if k = m + 1 then 0 else a k * ((m + 1 - k : ℕ) : ℝ) * u ^ k * (1 - u) ^ (m + 1 - k - 1))))
        u := by
    have h := HasDerivAt.fun_sum (u := Finset.range (m + 2))
      (A := fun k t => a k * t ^ k * (1 - t) ^ (m + 1 - k))
      (A' := fun k =>
        (if k = 0 then 0 else a k * (k : ℝ) * u ^ (k - 1) * (1 - u) ^ (m + 1 - k)) -
          (if k = m + 1 then 0 else a k * ((m + 1 - k : ℕ) : ℝ) * u ^ k * (1 - u) ^ (m + 1 - k - 1)))
      fun k hk => hasDerivAt_hom_term (m + 1) k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (a k) u
    exact h
  have heval_eq : (fun t : ℝ => homEval (m + 1) a t) =
      (fun t : ℝ => ∑ k ∈ Finset.range (m + 2), a k * t ^ k * (1 - t) ^ (m + 1 - k)) := rfl
  rw [heval_eq]
  convert hsum using 1
  rw [Finset.sum_sub_distrib]
  have hpos :
      (∑ k ∈ Finset.range (m + 2),
        if k = 0 then (0 : ℝ) else a k * (k : ℝ) * u ^ (k - 1) * (1 - u) ^ (m + 1 - k)) =
      ∑ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℝ) * a (k + 1) * u ^ k * (1 - u) ^ (m - k) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : m + 1 - (k + 1) = m - k := by omega
    rw [hexp]
    push_cast
    ring
  have hneg :
      (∑ k ∈ Finset.range (m + 2),
        if k = m + 1 then (0 : ℝ)
        else a k * ((m + 1 - k : ℕ) : ℝ) * u ^ k * (1 - u) ^ (m + 1 - k - 1)) =
      ∑ k ∈ Finset.range (m + 1),
        ((m + 1 - k : ℕ) : ℝ) * a k * u ^ k * (1 - u) ^ (m - k) := by
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : k ≠ m + 1 := by
      have := Finset.mem_range.mp hk; omega
    have hexp : m + 1 - k - 1 = m - k := by omega
    rw [if_neg hne, hexp]
    ring
  rw [hpos, hneg, ← Finset.sum_sub_distrib]
  unfold homEval
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ## 2. `I320` Product, Zero-Check, Scaling, Negation, and Subtraction Specs -/

private theorem mag5Val_make5_eq_u512Val_of_hi_zero
    (prod : Array U64 8#usize)
    (h5 : prod.val[(5#usize).val]'(by have := prod.property; scalar_tac) = 0#u64)
    (h6 : prod.val[(6#usize).val]'(by have := prod.property; scalar_tac) = 0#u64)
    (h7 : prod.val[(7#usize).val]'(by have := prod.property; scalar_tac) = 0#u64) :
    mag5Val (Array.make 5#usize
      [prod.val[(0#usize).val]'(by have := prod.property; scalar_tac),
       prod.val[(1#usize).val]'(by have := prod.property; scalar_tac),
       prod.val[(2#usize).val]'(by have := prod.property; scalar_tac),
       prod.val[(3#usize).val]'(by have := prod.property; scalar_tac),
       prod.val[(4#usize).val]'(by have := prod.property; scalar_tac)]) =
      u512Val prod := by
  have hlen : prod.val.length = 8 := by have := prod.property; scalar_tac
  have hlo :
      mag5Val (Array.make 5#usize
        [prod.val[(0#usize).val]'(by scalar_tac),
         prod.val[(1#usize).val]'(by scalar_tac),
         prod.val[(2#usize).val]'(by scalar_tac),
         prod.val[(3#usize).val]'(by scalar_tac),
         prod.val[(4#usize).val]'(by scalar_tac)]) =
        (prod.val[(0#usize).val]'(by scalar_tac)).val +
        (prod.val[(1#usize).val]'(by scalar_tac)).val * 2 ^ 64 +
        (prod.val[(2#usize).val]'(by scalar_tac)).val * 2 ^ 128 +
        (prod.val[(3#usize).val]'(by scalar_tac)).val * 2 ^ 192 +
        (prod.val[(4#usize).val]'(by scalar_tac)).val * 2 ^ 256 := by
    unfold mag5Val prefixVal limbVal
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    change ((([prod.val[(0#usize).val]'(by scalar_tac),
               prod.val[(1#usize).val]'(by scalar_tac),
               prod.val[(2#usize).val]'(by scalar_tac),
               prod.val[(3#usize).val]'(by scalar_tac),
               prod.val[(4#usize).val]'(by scalar_tac)][0]?).map (·.val)).getD 0) * 2 ^ (64 * 0) +
      ((([prod.val[(0#usize).val]'(by scalar_tac),
          prod.val[(1#usize).val]'(by scalar_tac),
          prod.val[(2#usize).val]'(by scalar_tac),
          prod.val[(3#usize).val]'(by scalar_tac),
          prod.val[(4#usize).val]'(by scalar_tac)][1]?).map (·.val)).getD 0) * 2 ^ (64 * 1) +
      ((([prod.val[(0#usize).val]'(by scalar_tac),
          prod.val[(1#usize).val]'(by scalar_tac),
          prod.val[(2#usize).val]'(by scalar_tac),
          prod.val[(3#usize).val]'(by scalar_tac),
          prod.val[(4#usize).val]'(by scalar_tac)][2]?).map (·.val)).getD 0) * 2 ^ (64 * 2) +
      ((([prod.val[(0#usize).val]'(by scalar_tac),
          prod.val[(1#usize).val]'(by scalar_tac),
          prod.val[(2#usize).val]'(by scalar_tac),
          prod.val[(3#usize).val]'(by scalar_tac),
          prod.val[(4#usize).val]'(by scalar_tac)][3]?).map (·.val)).getD 0) * 2 ^ (64 * 3) +
      ((([prod.val[(0#usize).val]'(by scalar_tac),
          prod.val[(1#usize).val]'(by scalar_tac),
          prod.val[(2#usize).val]'(by scalar_tac),
          prod.val[(3#usize).val]'(by scalar_tac),
          prod.val[(4#usize).val]'(by scalar_tac)][4]?).map (·.val)).getD 0) * 2 ^ (64 * 4) = _
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some]
    ring
  rw [hlo]
  unfold u512Val prefixVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : (0#usize).val = 0 := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have h2 : (2#usize).val = 2 := by scalar_tac
  have h3 : (3#usize).val = 3 := by scalar_tac
  have h4 : (4#usize).val = 4 := by scalar_tac
  have h5' : (5#usize).val = 5 := by scalar_tac
  have h6' : (6#usize).val = 6 := by scalar_tac
  have h7' : (7#usize).val = 7 := by scalar_tac
  have hv0 : limbVal prod 0 = (prod.val[(0#usize).val]'(by scalar_tac)).val := by
    simp only [h0]; exact limbVal_eq_getElem prod (by omega)
  have hv1 : limbVal prod 1 = (prod.val[(1#usize).val]'(by scalar_tac)).val := by
    simp only [h1]; exact limbVal_eq_getElem prod (by omega)
  have hv2 : limbVal prod 2 = (prod.val[(2#usize).val]'(by scalar_tac)).val := by
    simp only [h2]; exact limbVal_eq_getElem prod (by omega)
  have hv3 : limbVal prod 3 = (prod.val[(3#usize).val]'(by scalar_tac)).val := by
    simp only [h3]; exact limbVal_eq_getElem prod (by omega)
  have hv4 : limbVal prod 4 = (prod.val[(4#usize).val]'(by scalar_tac)).val := by
    simp only [h4]; exact limbVal_eq_getElem prod (by omega)
  have hv5 : limbVal prod 5 = 0 := by
    have heq := limbVal_eq_getElem prod (k := 5) (by omega)
    have hget : prod.val[5]'(by omega) = prod.val[(5#usize).val]'(by scalar_tac) := by simp only [h5']
    rw [heq, hget, h5]; rfl
  have hv6 : limbVal prod 6 = 0 := by
    have heq := limbVal_eq_getElem prod (k := 6) (by omega)
    have hget : prod.val[6]'(by omega) = prod.val[(6#usize).val]'(by scalar_tac) := by simp only [h6']
    rw [heq, hget, h6]; rfl
  have hv7 : limbVal prod 7 = 0 := by
    have heq := limbVal_eq_getElem prod (k := 7) (by omega)
    have hget : prod.val[7]'(by omega) = prod.val[(7#usize).val]'(by scalar_tac) := by simp only [h7']
    rw [heq, hget, h7]; rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  ring

/-- Exact total refinement of `hom_poly.kernel.i320_from_product`. -/
@[step]
theorem i320_from_product_spec (a b : hom_poly.kernel.I256) :
    hom_poly.kernel.i320_from_product a b ⦃ o =>
      match o with
      | none => True
      | some r => i320Canonical r ∧ i320Val r = i256Val a * i256Val b ⦄ := by
  unfold hom_poly.kernel.i320_from_product
  obtain ⟨bz1, hbz1_call, hbz1_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec a)
  rw [hbz1_call, bind_tc_ok]
  cases bz1 with
  | true =>
    simp only [↓reduceIte]
    change ok (some ({ negative := false, limbs := Array.repeat 5#usize 0#u64 } : hom_poly.kernel.I320)) ⦃ _ ⦄
    rw [WP.spec_ok]
    have ha0 : mag4Val a.limbs = 0 := hbz1_iff.mp rfl
    refine ⟨?_, ?_⟩
    · intro h; cases h
    · unfold i320Val i256Val
      have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
      simp [hz, ha0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bz2, hbz2_call, hbz2_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec b)
    rw [hbz2_call, bind_tc_ok]
    cases bz2 with
    | true =>
      simp only [↓reduceIte]
      change ok (some ({ negative := false, limbs := Array.repeat 5#usize 0#u64 } : hom_poly.kernel.I320)) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hb0 : mag4Val b.limbs = 0 := hbz2_iff.mp rfl
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · unfold i320Val i256Val
        have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
        simp [hz, hb0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ha_nz : mag4Val a.limbs ≠ 0 := by intro h; cases (hbz1_iff.mpr h)
      have hb_nz : mag4Val b.limbs ≠ 0 := by intro h; cases (hbz2_iff.mpr h)
      obtain ⟨prod, hmul_call, hmul_eq⟩ := spec_imp_exists (mul_mag4_full_spec a.limbs b.limbs)
      have hlen : prod.val.length = 8 := by have := prod.property; scalar_tac
      rw [hmul_call, bind_tc_ok]
      rw [array_index_usize_eq prod 5#usize (by scalar_tac), bind_tc_ok]
      by_cases h5 : prod.val[(5#usize).val]'(by scalar_tac) ≠ 0#u64
      · rw [if_pos (bne_iff_ne.mpr h5), WP.spec_ok]; trivial
      · push Not at h5
        rw [if_neg (by rw [h5]; decide)]
        rw [array_index_usize_eq prod 6#usize (by scalar_tac), bind_tc_ok]
        by_cases h6 : prod.val[(6#usize).val]'(by scalar_tac) ≠ 0#u64
        · rw [if_pos (bne_iff_ne.mpr h6), WP.spec_ok]; trivial
        · push Not at h6
          rw [if_neg (by rw [h6]; decide)]
          rw [array_index_usize_eq prod 7#usize (by scalar_tac), bind_tc_ok]
          by_cases h7 : prod.val[(7#usize).val]'(by scalar_tac) ≠ 0#u64
          · rw [if_pos (bne_iff_ne.mpr h7), WP.spec_ok]; trivial
          · push Not at h7
            rw [if_neg (by rw [h7]; decide)]
            rw [array_index_usize_eq prod 0#usize (by scalar_tac), bind_tc_ok]
            rw [array_index_usize_eq prod 1#usize (by scalar_tac), bind_tc_ok]
            rw [array_index_usize_eq prod 2#usize (by scalar_tac), bind_tc_ok]
            rw [array_index_usize_eq prod 3#usize (by scalar_tac), bind_tc_ok]
            rw [array_index_usize_eq prod 4#usize (by scalar_tac), bind_tc_ok, WP.spec_ok]
            have hmag :
                mag5Val (Array.make 5#usize
                  [prod.val[(0#usize).val]'(by scalar_tac),
                   prod.val[(1#usize).val]'(by scalar_tac),
                   prod.val[(2#usize).val]'(by scalar_tac),
                   prod.val[(3#usize).val]'(by scalar_tac),
                   prod.val[(4#usize).val]'(by scalar_tac)]) =
                  mag4Val a.limbs * mag4Val b.limbs := by
              rw [mag5Val_make5_eq_u512Val_of_hi_zero prod h5 h6 h7, hmul_eq]
            refine ⟨?_, ?_⟩
            · intro _; dsimp only; rw [hmag]; exact Nat.mul_ne_zero ha_nz hb_nz
            · unfold i320Val i256Val
              dsimp only
              rw [hmag]
              have hmul_z : ((mag4Val a.limbs * mag4Val b.limbs : ℕ) : ℤ) =
                  (mag4Val a.limbs : ℤ) * (mag4Val b.limbs : ℤ) := by push_cast; rfl
              rw [hmul_z]
              cases a.negative <;> cases b.negative <;> simp

private theorem i320_to_i256_inline_spec (acc : hom_poly.kernel.I320) :
    (do
      let i1 ← Array.index_usize acc.limbs 4#usize
      if i1 != 0#u64 then ok none
      else
        let i2 ← Array.index_usize acc.limbs 0#usize
        let i3 ← Array.index_usize acc.limbs 1#usize
        let i4 ← Array.index_usize acc.limbs 2#usize
        let i5 ← Array.index_usize acc.limbs 3#usize
        let b1 ← hom_poly.kernel.i256_mag_is_zero
          ({ negative := acc.negative, limbs := Array.make 4#usize [i2, i3, i4, i5] } : hom_poly.kernel.I256)
        if b1 then ok (some hom_poly.kernel.I256_ZERO)
        else ok (some ({ negative := acc.negative, limbs := Array.make 4#usize [i2, i3, i4, i5] } : hom_poly.kernel.I256)))
      ⦃ o => match o with
        | none => True
        | some r => i256Canonical r ∧ i256Val r = i320Val acc ⦄ :=
  i320_to_i256_spec acc

/-! ## 3. Exact Refinement of `hom_mul_coeff` and `hom_mul` -/

theorem hom_mul_coeff_loop_spec
    (a b : Array hom_poly.kernel.I256 33#usize) (k i_start i_end : Usize)
    (hi_start_le : i_start.val ≤ i_end.val + 1)
    (hi_end_le_k : i_end.val ≤ k.val)
    (hi_end_lt33 : i_end.val < 33)
    (hk_sub_lt33 : k.val - i_start.val < 33) :
    hom_poly.kernel.hom_mul_coeff_loop a b k
      { negative := false, limbs := Array.repeat 5#usize 0#u64 } i_end true i_start ⦃ out =>
        out.2 = true →
          i320Val out.1 =
            ∑ i ∈ Finset.Icc i_start.val i_end.val,
              i256Val (coeffAt a i) * i256Val (coeffAt b (k.val - i)) ⦄ := by
  unfold hom_poly.kernel.hom_mul_coeff_loop
  have hlena : a.val.length = 33 := by have := a.property; scalar_tac
  have hlenb : b.val.length = 33 := by have := b.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, i) : hom_poly.kernel.I320 × Bool × Usize) => i_end.val + 1 - i.val)
    (inv := fun ((acc, ok1, i) : hom_poly.kernel.I320 × Bool × Usize) =>
      i_start.val ≤ i.val ∧ i.val ≤ i_end.val + 1 ∧
      (ok1 = true →
        i320Val acc =
          ∑ t ∈ Finset.Ico i_start.val i.val,
            i256Val (coeffAt a t) * i256Val (coeffAt b (k.val - t))))
    (post := fun (out : hom_poly.kernel.I320 × Bool) =>
      out.2 = true →
        i320Val out.1 =
          ∑ i ∈ Finset.Icc i_start.val i_end.val,
            i256Val (coeffAt a i) * i256Val (coeffAt b (k.val - i)))
    _ ({ negative := false, limbs := Array.repeat 5#usize 0#u64 }, true, i_start) ?_ ?_
  · rintro ⟨acc, ok1, i⟩ ⟨his_le, hi_le, hinv⟩
    unfold hom_poly.kernel.hom_mul_coeff_loop.body
    dsimp only
    by_cases hle : i ≤ i_end
    · rw [if_pos hle]
      have hi_le_end : i.val ≤ i_end.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        change (do let i1 ← i + 1#usize; ok (cont (acc, false, i1))) ⦃ _ ⦄
        rw [hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        exact ⟨⟨by omega, by omega, fun h => by cases h⟩, by omega⟩
      | true =>
        simp only [↓reduceIte]
        have hacc_eq := hinv rfl
        obtain ⟨j, hj_call, hj_val⟩ := spec_imp_exists (usize_sub_spec k i (by omega))
        rw [hj_call, bind_tc_ok]
        rw [array_index_usize_eq a i (by omega), bind_tc_ok]
        rw [array_index_usize_eq b j (by omega), bind_tc_ok]
        set ai := a.val[i.val]'(by omega)
        set bj := b.val[j.val]'(by omega)
        have hai_eq : coeffAt a i.val = ai := coeffAt_eq_getElem a (by omega)
        have hbj_eq : coeffAt b (k.val - i.val) = bj := by
          rw [← hj_val]; exact coeffAt_eq_getElem b (by omega)
        obtain ⟨op, hop_call, hop_post⟩ := spec_imp_exists (i320_from_product_spec ai bj)
        rw [hop_call, bind_tc_ok]
        cases op with
        | none =>
          dsimp only
          rw [bind_tc_ok]
          change (do let i1 ← i + 1#usize; ok (cont (acc, false, i1))) ⦃ _ ⦄
          rw [hi1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          exact ⟨⟨by omega, by omega, fun h => by cases h⟩, by omega⟩
        | some t =>
          dsimp only
          dsimp only at hop_post
          obtain ⟨_, ht_val⟩ := hop_post
          obtain ⟨os, hos_call, hos_post⟩ := spec_imp_exists (i320_add_spec acc t)
          rw [hos_call, bind_tc_ok]
          cases os with
          | none =>
            dsimp only
            rw [bind_tc_ok]
            change (do let i1 ← i + 1#usize; ok (cont (acc, false, i1))) ⦃ _ ⦄
            rw [hi1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            exact ⟨⟨by omega, by omega, fun h => by cases h⟩, by omega⟩
          | some sum =>
            dsimp only
            dsimp only at hos_post
            obtain ⟨_, hsum_val⟩ := hos_post
            rw [bind_tc_ok]
            change (do let i1 ← i + 1#usize; ok (cont (sum, true, i1))) ⦃ _ ⦄
            rw [hi1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            refine ⟨⟨by omega, by omega, fun _ => ?_⟩, by omega⟩
            rw [hi1_val, Finset.sum_Ico_succ_top his_le, hsum_val, hacc_eq, ht_val, hai_eq, hbj_eq]
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hi_eq : i.val = i_end.val + 1 := by
        have : ¬ i.val ≤ i_end.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      have hico := hinv hok
      have hico_eq : Finset.Ico i_start.val (i_end.val + 1) = Finset.Icc i_start.val i_end.val := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hi_eq, hico_eq] at hico
      exact hico
  · refine ⟨le_refl _, hi_start_le, fun _ => ?_⟩
    unfold i320Val
    have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
    simp [hz]

theorem hom_mul_coeff_spec
    (a b : hom_poly.kernel.HomPoly) (k : Usize)
    (ha_deg : a.degree.val ≤ 32) (hb_deg : b.degree.val ≤ 32)
    (hk_le : k.val ≤ a.degree.val + b.degree.val) (hsum_le : a.degree.val + b.degree.val ≤ 32) :
    hom_poly.kernel.hom_mul_coeff a b k ⦃ o =>
      match o with
      | none => True
      | some c =>
        i256Canonical c ∧
        i256Val c =
          ∑ i ∈ Finset.Icc (k.val - b.degree.val) (min k.val a.degree.val),
            i256Val (coeffAt a.coeffs i) * i256Val (coeffAt b.coeffs (k.val - i)) ⦄ := by
  unfold hom_poly.kernel.hom_mul_coeff
  dsimp only
  have hi_start_exists : ∃ i_start : Usize,
      (if k > b.degree then k - b.degree else ok 0#usize) = ok i_start ∧
      i_start.val = k.val - b.degree.val := by
    by_cases hgt : k > b.degree
    · rw [if_pos hgt]
      have hgt_nat : b.degree.val < k.val := (UScalar.lt_equiv _ _).mp hgt
      obtain ⟨s, hs_call, hs_val⟩ := spec_imp_exists (usize_sub_spec k b.degree (by omega))
      exact ⟨s, hs_call, hs_val⟩
    · rw [if_neg hgt]
      have hle_nat : k.val ≤ b.degree.val := by
        have : ¬ b.degree.val < k.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨0#usize, rfl, ?_⟩
      have h0 : (0#usize).val = 0 := rfl
      omega
  obtain ⟨i_start, his_call, his_val⟩ := hi_start_exists
  rw [his_call, bind_tc_ok]
  set i_end : Usize := if k < a.degree then k else a.degree
  have hie_call : (if k < a.degree then ok k else ok a.degree) = ok i_end := by
    by_cases h : k < a.degree <;> simp [i_end, h]
  have hie_val : i_end.val = min k.val a.degree.val := by
    by_cases h : k < a.degree
    · have hlt : k.val < a.degree.val := (UScalar.lt_equiv _ _).mp h
      simp [i_end, h, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · have hge : a.degree.val ≤ k.val := by
        have : ¬ k.val < a.degree.val := fun h' => h ((UScalar.lt_equiv _ _).mpr h')
        omega
      simp [i_end, h, Nat.min_eq_right hge]
  rw [hie_call, bind_tc_ok]
  obtain ⟨⟨acc, ok1⟩, hloop_call, hloop_post⟩ := spec_imp_exists
    (hom_mul_coeff_loop_spec a.coeffs b.coeffs k i_start i_end
      (by omega) (by omega) (by omega) (by omega))
  rw [hloop_call, bind_tc_ok]
  dsimp only at hloop_post
  cases ok1 with
  | false =>
    change ok (none : Option hom_poly.kernel.I256) ⦃ _ ⦄
    rw [WP.spec_ok]; trivial
  | true =>
    change (do
      let i1 ← Array.index_usize acc.limbs 4#usize
      if i1 != 0#u64 then ok none
      else
        let i2 ← Array.index_usize acc.limbs 0#usize
        let i3 ← Array.index_usize acc.limbs 1#usize
        let i4 ← Array.index_usize acc.limbs 2#usize
        let i5 ← Array.index_usize acc.limbs 3#usize
        let b1 ← hom_poly.kernel.i256_mag_is_zero
          ({ negative := acc.negative, limbs := Array.make 4#usize [i2, i3, i4, i5] } : hom_poly.kernel.I256)
        if b1 then ok (some hom_poly.kernel.I256_ZERO)
        else ok (some ({ negative := acc.negative, limbs := Array.make 4#usize [i2, i3, i4, i5] } : hom_poly.kernel.I256)))
      ⦃ _ ⦄
    refine spec_mono (i320_to_i256_inline_spec acc) fun o ho => ?_
    cases o with
    | none => trivial
    | some c =>
      refine ⟨ho.1, ?_⟩
      rw [ho.2, hloop_post rfl, his_val, hie_val]

theorem hom_mul_loop_spec
    (a b : hom_poly.kernel.HomPoly) (out_deg : Usize)
    (ha_deg : a.degree.val ≤ 32) (hb_deg : b.degree.val ≤ 32)
    (hout_eq : out_deg.val = a.degree.val + b.degree.val) (hout_le : out_deg.val ≤ 32)
    (init : Array hom_poly.kernel.I256 33#usize)
    (hinit : ∀ j < 33, coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_mul_loop a.degree a.coeffs b.degree b.coeffs out_deg init
      hom_poly.kernel.HomStatus.Ok 0#usize ⦃ out =>
        out.2 = hom_poly.kernel.HomStatus.Ok →
          (∀ k ≤ out_deg.val,
            i256Canonical (coeffAt out.1 k) ∧
            i256Val (coeffAt out.1 k) =
              ∑ i ∈ Finset.Icc (k - b.degree.val) (min k a.degree.val),
                i256Val (coeffAt a.coeffs i) * i256Val (coeffAt b.coeffs (k - i))) ∧
          (∀ k, out_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO) ⦄ := by
  unfold hom_poly.kernel.hom_mul_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, _, k) : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize) =>
      out_deg.val + 1 - k.val)
    (inv := fun ((cur, st, k) : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize) =>
      k.val ≤ out_deg.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        (∀ j < k.val,
          i256Canonical (coeffAt cur j) ∧
          i256Val (coeffAt cur j) =
            ∑ i ∈ Finset.Icc (j - b.degree.val) (min j a.degree.val),
              i256Val (coeffAt a.coeffs i) * i256Val (coeffAt b.coeffs (j - i))) ∧
        (∀ j, k.val ≤ j → j < 33 → coeffAt cur j = hom_poly.kernel.I256_ZERO)))
    (post := fun (out : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus) =>
      out.2 = hom_poly.kernel.HomStatus.Ok →
        (∀ k ≤ out_deg.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) =
            ∑ i ∈ Finset.Icc (k - b.degree.val) (min k a.degree.val),
              i256Val (coeffAt a.coeffs i) * i256Val (coeffAt b.coeffs (k - i))) ∧
        (∀ k, out_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO))
    _ (init, hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨cur, st, k⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.hom_mul_loop.body
    dsimp only
    have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
    by_cases hle : k ≤ out_deg
    · rw [if_pos hle]
      have hk_le_out : k.val ≤ out_deg.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
      rw [homStatus_eq_ok_spec st, bind_tc_ok]
      cases hst_b : isHomOk st with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        change (do let k1 ← k + 1#usize; ok (cont (cur, st, k1))) ⦃ _ ⦄
        rw [hk1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        refine ⟨⟨by omega, fun hok => ?_⟩, by omega⟩
        have ht := (isHomOk_eq_true_iff st).mpr hok
        rw [hst_b] at ht; cases ht
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff st).mp hst_b
        obtain ⟨hpref, htail⟩ := hinv hst_ok
        have hpa : ({ degree := a.degree, coeffs := a.coeffs } : hom_poly.kernel.HomPoly) = a := by
          cases a; rfl
        have hpb : ({ degree := b.degree, coeffs := b.coeffs } : hom_poly.kernel.HomPoly) = b := by
          cases b; rfl
        obtain ⟨oc, hoc_call, hoc_post⟩ := spec_imp_exists
          (hom_mul_coeff_spec a b k ha_deg hb_deg (by omega) (by omega))
        rw [hpa, hpb, hoc_call, bind_tc_ok]
        cases oc with
        | none =>
          dsimp only
          rw [bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        | some c =>
          dsimp only
          dsimp only at hoc_post
          obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur k c (by omega)
          rw [hupd_call, bind_tc_ok, bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (cur1, st, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
          · intro j hj
            by_cases hjk : j = k.val
            · subst hjk
              rw [coeffAt_set_same cur cur1 (by omega) hupd_set]
              exact hoc_post
            · rw [coeffAt_set_ne cur cur1 hjk hupd_set]
              exact hpref j (by omega)
          · intro j hjk1 hj33
            rw [coeffAt_set_ne cur cur1 (by omega) hupd_set]
            exact htail j (by omega) hj33
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_gt : out_deg.val < k.val := by
        have : ¬ k.val ≤ out_deg.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hpref, htail⟩ := hinv hok
      exact ⟨fun j hj => hpref j (by omega), fun j hjo hj33 => htail j (by omega) hj33⟩
  · exact ⟨by scalar_tac, fun _ => ⟨fun j hj => by scalar_tac, fun j _ hj33 => hinit j hj33⟩⟩

/-- End-to-end Rust-to-`ℝ` polynomial multiplication theorem for
    `hom_poly.kernel.hom_mul`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    `res.poly.degree = a.degree + b.degree ≤ 32`, every coefficient is canonical,
    and `res.poly` evaluates to the exact product `homEval a u * homEval b u`
    at EVERY real point `u : ℝ`. -/
theorem hom_mul_sound_end_to_end
    (a b : hom_poly.kernel.HomPoly) (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_mul a b = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    res.poly.degree.val = a.degree.val + b.degree.val ∧
    res.poly.degree.val ≤ 32 ∧
    (∀ k < 33, i256Canonical (polyCoeff res.poly k)) ∧
    (∀ u : ℝ,
      homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u =
        homEval a.degree.val (fun k => (i256Val (polyCoeff a k) : ℝ)) u *
          homEval b.degree.val (fun k => (i256Val (polyCoeff b k) : ℝ)) u) := by
  unfold hom_poly.kernel.hom_mul at hcall
  obtain ⟨va, hva_call, hva_post⟩ := spec_imp_exists (validate_hom_poly_spec a)
  rw [hva_call, bind_tc_ok, homStatus_ne_ok_spec va, bind_tc_ok] at hcall
  cases hva_b : isHomOk va with
  | false =>
    rw [hva_b] at hcall
    simp only [Bool.not_false, ↓reduceIte] at hcall
    cases hcall
    have ht := (isHomOk_eq_true_iff va).mpr hok
    rw [hva_b] at ht; cases ht
  | true =>
    rw [hva_b] at hcall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    have ha_deg : a.degree.val ≤ 32 := (hva_post ((isHomOk_eq_true_iff va).mp hva_b)).1
    obtain ⟨vb, hvb_call, hvb_post⟩ := spec_imp_exists (validate_hom_poly_spec b)
    rw [hvb_call, bind_tc_ok, homStatus_ne_ok_spec vb, bind_tc_ok] at hcall
    cases hvb_b : isHomOk vb with
    | false =>
      rw [hvb_b] at hcall
      simp only [Bool.not_false, ↓reduceIte] at hcall
      cases hcall
      have ht := (isHomOk_eq_true_iff vb).mpr hok
      rw [hvb_b] at ht; cases ht
    | true =>
      rw [hvb_b] at hcall
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      have hb_deg : b.degree.val ≤ 32 := (hvb_post ((isHomOk_eq_true_iff vb).mp hvb_b)).1
      obtain ⟨out_deg, hadd_call, hout_val⟩ := spec_imp_exists
        (Usize.add_spec (x := a.degree) (y := b.degree) (by scalar_tac))
      rw [hadd_call, bind_tc_ok] at hcall
      by_cases hgt : out_deg > hom_poly.kernel.HOM_MAX_DEGREE
      · rw [if_pos hgt] at hcall; cases hcall; cases hok
      · rw [if_neg hgt] at hcall
        have hmax : hom_poly.kernel.HOM_MAX_DEGREE.val = 32 := by
          unfold hom_poly.kernel.HOM_MAX_DEGREE; scalar_tac
        have hout_le : out_deg.val ≤ 32 := by
          have : ¬ hom_poly.kernel.HOM_MAX_DEGREE.val < out_deg.val :=
            fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
          omega
        have hzero_init : ∀ j < 33, coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs j =
            hom_poly.kernel.I256_ZERO := by
          intro j hj33
          have hlen0 : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
            have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
          rw [coeffAt_eq_getElem _ (by omega)]
          have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
              List.replicate 33 hom_poly.kernel.I256_ZERO := by
            unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
          simp only [hrep, List.getElem_replicate]
        obtain ⟨⟨a1, st⟩, hloop_call, hloop_post⟩ := spec_imp_exists
          (hom_mul_loop_spec a b out_deg ha_deg hb_deg hout_val hout_le
            hom_poly.kernel.HOM_POLY_ZERO.coeffs hzero_init)
        rw [hloop_call, bind_tc_ok] at hcall
        dsimp only at hloop_post
        change (do
          let b3 ← core.cmp.PartialEq.ne.trait_default
            hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus st
            hom_poly.kernel.HomStatus.Ok
          if b3 then ok { status := st, poly := hom_poly.kernel.HOM_POLY_ZERO }
          else ok { status := hom_poly.kernel.HomStatus.Ok, poly := { degree := out_deg, coeffs := a1 } }) =
            ok res at hcall
        rw [homStatus_ne_ok_spec st, bind_tc_ok] at hcall
        cases hst_b : isHomOk st with
        | false =>
          rw [hst_b] at hcall
          simp only [Bool.not_false, ↓reduceIte] at hcall
          cases hcall
          have ht := (isHomOk_eq_true_iff st).mpr hok
          rw [hst_b] at ht; cases ht
        | true =>
          rw [hst_b] at hcall
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
          cases hcall
          obtain ⟨hpref, htail⟩ := hloop_post ((isHomOk_eq_true_iff st).mp hst_b)
          refine ⟨hout_val, hout_le, ?_, ?_⟩
          · intro k hk33
            change i256Canonical (coeffAt a1 k)
            by_cases hko : k ≤ out_deg.val
            · exact (hpref k hko).1
            · rw [htail k (by omega) hk33]
              exact i256_zero_canonical
          · intro u
            dsimp only
            rw [hout_val]
            have hcongr :
                homEval (a.degree.val + b.degree.val)
                  (fun k => (i256Val (polyCoeff { degree := out_deg, coeffs := a1 } k) : ℝ)) u =
                homEval (a.degree.val + b.degree.val)
                  (fun k => ∑ i ∈ Finset.Icc (k - b.degree.val) (min k a.degree.val),
                    (i256Val (polyCoeff a i) : ℝ) * (i256Val (polyCoeff b (k - i)) : ℝ)) u := by
              unfold homEval
              refine Finset.sum_congr rfl fun k hk => ?_
              have hko : k ≤ out_deg.val := by
                have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
              dsimp only
              have hc : (i256Val (polyCoeff { degree := out_deg, coeffs := a1 } k) : ℝ) =
                  ∑ i ∈ Finset.Icc (k - b.degree.val) (min k a.degree.val),
                    (i256Val (polyCoeff a i) : ℝ) * (i256Val (polyCoeff b (k - i)) : ℝ) := by
                change (i256Val (coeffAt a1 k) : ℝ) = _
                rw [(hpref k hko).2]
                push_cast
                rfl
              rw [hc]
            rw [hcongr]
            exact homEval_mul_eq a.degree.val b.degree.val
              (fun i => (i256Val (polyCoeff a i) : ℝ))
              (fun j => (i256Val (polyCoeff b j) : ℝ)) u

/-! ## 4. Exact Refinement of `i256_to_i320`, `i320_is_zero`, `i320_mul_u64`, `i320_sub`, and `hom_deriv` -/

private theorem mag5Val_eq_zero_iff' (a : Array U64 5#usize) :
    mag5Val a = 0 ↔
      limbVal a 0 = 0 ∧ limbVal a 1 = 0 ∧ limbVal a 2 = 0 ∧ limbVal a 3 = 0 ∧ limbVal a 4 = 0 := by
  unfold mag5Val prefixVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : 0 < 2 ^ (64 * 0) := by positivity
  have h1 : 0 < 2 ^ (64 * 1) := by positivity
  have h2 : 0 < 2 ^ (64 * 2) := by positivity
  have h3 : 0 < 2 ^ (64 * 3) := by positivity
  have h4 : 0 < 2 ^ (64 * 4) := by positivity
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨c0, c1, c2, c3, c4⟩; simp [c0, c1, c2, c3, c4]

@[step]
theorem i256_to_i320_spec (a : hom_poly.kernel.I256) :
    hom_poly.kernel.i256_to_i320 a ⦃ r => i320Val r = i256Val a ⦄ := by
  unfold hom_poly.kernel.i256_to_i320
  have hlen : a.limbs.val.length = 4 := by have := a.limbs.property; scalar_tac
  rw [array_index_usize_eq a.limbs 0#usize (by scalar_tac), bind_tc_ok]
  rw [array_index_usize_eq a.limbs 1#usize (by scalar_tac), bind_tc_ok]
  rw [array_index_usize_eq a.limbs 2#usize (by scalar_tac), bind_tc_ok]
  rw [array_index_usize_eq a.limbs 3#usize (by scalar_tac), bind_tc_ok, WP.spec_ok]
  unfold i320Val i256Val
  dsimp only
  have hmag :
      mag5Val (Array.make 5#usize
        [a.limbs.val[(0#usize).val]'(by scalar_tac), a.limbs.val[(1#usize).val]'(by scalar_tac),
         a.limbs.val[(2#usize).val]'(by scalar_tac), a.limbs.val[(3#usize).val]'(by scalar_tac),
         0#u64]) = mag4Val a.limbs := by
    set l0 := a.limbs.val[(0#usize).val]'(by scalar_tac)
    set l1 := a.limbs.val[(1#usize).val]'(by scalar_tac)
    set l2 := a.limbs.val[(2#usize).val]'(by scalar_tac)
    set l3 := a.limbs.val[(3#usize).val]'(by scalar_tac)
    set arr5 : Array U64 5#usize := Array.make 5#usize [l0, l1, l2, l3, 0#u64]
    have hlen5 : arr5.val.length = 5 := by have := arr5.property; scalar_tac
    have ha0 : limbVal arr5 0 = l0.val := by
      rw [limbVal_eq_getElem arr5 (by omega)]; rfl
    have ha1 : limbVal arr5 1 = l1.val := by
      rw [limbVal_eq_getElem arr5 (by omega)]; rfl
    have ha2 : limbVal arr5 2 = l2.val := by
      rw [limbVal_eq_getElem arr5 (by omega)]; rfl
    have ha3 : limbVal arr5 3 = l3.val := by
      rw [limbVal_eq_getElem arr5 (by omega)]; rfl
    have ha4 : limbVal arr5 4 = 0 := by
      rw [limbVal_eq_getElem arr5 (by omega)]; rfl
    have hb0 : limbVal a.limbs 0 = l0.val := limbVal_eq_getElem a.limbs (by omega)
    have hb1 : limbVal a.limbs 1 = l1.val := limbVal_eq_getElem a.limbs (by omega)
    have hb2 : limbVal a.limbs 2 = l2.val := limbVal_eq_getElem a.limbs (by omega)
    have hb3 : limbVal a.limbs 3 = l3.val := limbVal_eq_getElem a.limbs (by omega)
    rw [mag4Val_eq_prefixVal]
    unfold mag5Val prefixVal
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3]
    ring
  rw [hmag]

@[step]
theorem i320_is_zero_spec (a : hom_poly.kernel.I320) :
    hom_poly.kernel.i320_is_zero a ⦃ b => b = true ↔ mag5Val a.limbs = 0 ⦄ := by
  unfold hom_poly.kernel.i320_is_zero
  have hlen : a.limbs.val.length = 5 := by have := a.limbs.property; scalar_tac
  have h0' : (0#usize).val = 0 := by scalar_tac
  have h1' : (1#usize).val = 1 := by scalar_tac
  have h2' : (2#usize).val = 2 := by scalar_tac
  have h3' : (3#usize).val = 3 := by scalar_tac
  have h4' : (4#usize).val = 4 := by scalar_tac
  have hv0 : limbVal a.limbs 0 = (a.limbs.val[(0#usize).val]'(by scalar_tac)).val := by
    simp only [h0']; exact limbVal_eq_getElem a.limbs (by omega)
  have hv1 : limbVal a.limbs 1 = (a.limbs.val[(1#usize).val]'(by scalar_tac)).val := by
    simp only [h1']; exact limbVal_eq_getElem a.limbs (by omega)
  have hv2 : limbVal a.limbs 2 = (a.limbs.val[(2#usize).val]'(by scalar_tac)).val := by
    simp only [h2']; exact limbVal_eq_getElem a.limbs (by omega)
  have hv3 : limbVal a.limbs 3 = (a.limbs.val[(3#usize).val]'(by scalar_tac)).val := by
    simp only [h3']; exact limbVal_eq_getElem a.limbs (by omega)
  have hv4 : limbVal a.limbs 4 = (a.limbs.val[(4#usize).val]'(by scalar_tac)).val := by
    simp only [h4']; exact limbVal_eq_getElem a.limbs (by omega)
  rw [array_index_usize_eq a.limbs 0#usize (by scalar_tac), bind_tc_ok]
  by_cases c0 : a.limbs.val[(0#usize).val]'(by scalar_tac) = 0#u64
  · rw [if_pos c0, array_index_usize_eq a.limbs 1#usize (by scalar_tac), bind_tc_ok]
    by_cases c1 : a.limbs.val[(1#usize).val]'(by scalar_tac) = 0#u64
    · rw [if_pos c1, array_index_usize_eq a.limbs 2#usize (by scalar_tac), bind_tc_ok]
      by_cases c2 : a.limbs.val[(2#usize).val]'(by scalar_tac) = 0#u64
      · rw [if_pos c2, array_index_usize_eq a.limbs 3#usize (by scalar_tac), bind_tc_ok]
        by_cases c3 : a.limbs.val[(3#usize).val]'(by scalar_tac) = 0#u64
        · rw [if_pos c3, array_index_usize_eq a.limbs 4#usize (by scalar_tac), bind_tc_ok, WP.spec_ok]
          rw [mag5Val_eq_zero_iff', hv0, hv1, hv2, hv3, hv4, c0, c1, c2, c3]
          constructor
          · intro h4
            have hc4 : a.limbs.val[(4#usize).val]'(by scalar_tac) = 0#u64 := of_decide_eq_true h4
            rw [hc4]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · rintro ⟨_, _, _, _, h40⟩
            exact decide_eq_true (UScalar.eq_of_val_eq (by simpa using h40))
        · rw [if_neg c3, WP.spec_ok]
          constructor
          · intro h; cases h
          · intro hz
            have h30 := ((mag5Val_eq_zero_iff' a.limbs).mp hz).2.2.2.1
            rw [hv3] at h30
            exact False.elim (c3 (UScalar.eq_of_val_eq (by simpa using h30)))
      · rw [if_neg c2, WP.spec_ok]
        constructor
        · intro h; cases h
        · intro hz
          have h20 := ((mag5Val_eq_zero_iff' a.limbs).mp hz).2.2.1
          rw [hv2] at h20
          exact False.elim (c2 (UScalar.eq_of_val_eq (by simpa using h20)))
    · rw [if_neg c1, WP.spec_ok]
      constructor
      · intro h; cases h
      · intro hz
        have h10 := ((mag5Val_eq_zero_iff' a.limbs).mp hz).2.1
        rw [hv1] at h10
        exact False.elim (c1 (UScalar.eq_of_val_eq (by simpa using h10)))
  · rw [if_neg c0, WP.spec_ok]
    constructor
    · intro h; cases h
    · intro hz
      have h00 := ((mag5Val_eq_zero_iff' a.limbs).mp hz).1
      rw [hv0] at h00
      exact False.elim (c0 (UScalar.eq_of_val_eq (by simpa using h00)))

@[step]
theorem i320_neg_spec (a : hom_poly.kernel.I320) :
    hom_poly.kernel.i320_neg a ⦃ r => i320Val r = -i320Val a ⦄ := by
  unfold hom_poly.kernel.i320_neg
  obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i320_is_zero_spec a)
  rw [hbz_call, bind_tc_ok]
  cases bz with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    have ha0 : mag5Val a.limbs = 0 := hbz_iff.mp rfl
    unfold i320Val
    have hz : mag5Val hom_poly.kernel.I320_ZERO.limbs = 0 := by
      unfold hom_poly.kernel.I320_ZERO; exact prefixVal_repeat_zero 5
    have hneg : hom_poly.kernel.I320_ZERO.negative = false := by
      unfold hom_poly.kernel.I320_ZERO; rfl
    simp [hz, hneg, ha0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    unfold i320Val
    cases a.negative <;> simp

@[step]
theorem i320_sub_spec (a b : hom_poly.kernel.I320) :
    hom_poly.kernel.i320_sub a b ⦃ o =>
      match o with
      | none => True
      | some r => i320Val r = i320Val a - i320Val b ⦄ := by
  unfold hom_poly.kernel.i320_sub
  obtain ⟨nb, hnb_call, hnb_val⟩ := spec_imp_exists (i320_neg_spec b)
  rw [hnb_call, bind_tc_ok]
  refine spec_mono (i320_add_spec a nb) fun o ho => ?_
  cases o with
  | none => trivial
  | some r => dsimp only; rw [ho.2, hnb_val]; ring

@[step]
theorem i320_mul_u64_spec (a : hom_poly.kernel.I320) (k : U64) :
    hom_poly.kernel.i320_mul_u64 a k ⦃ o =>
      match o with
      | none => True
      | some r => i320Val r = i320Val a * (k.val : ℤ) ⦄ := by
  unfold hom_poly.kernel.i320_mul_u64
  by_cases hk0 : k = 0#u64
  · rw [if_pos hk0, WP.spec_ok]
    unfold i320Val
    have hz : mag5Val hom_poly.kernel.I320_ZERO.limbs = 0 := by
      unfold hom_poly.kernel.I320_ZERO; exact prefixVal_repeat_zero 5
    have hneg : hom_poly.kernel.I320_ZERO.negative = false := by
      unfold hom_poly.kernel.I320_ZERO; rfl
    have hkv : k.val = 0 := by rw [hk0]; rfl
    simp [hz, hneg, hkv]
  · rw [if_neg hk0]
    obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i320_is_zero_spec a)
    rw [hbz_call, bind_tc_ok]
    cases bz with
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      have ha0 : mag5Val a.limbs = 0 := hbz_iff.mp rfl
      unfold i320Val
      have hz : mag5Val hom_poly.kernel.I320_ZERO.limbs = 0 := by
        unfold hom_poly.kernel.I320_ZERO; exact prefixVal_repeat_zero 5
      have hneg : hom_poly.kernel.I320_ZERO.negative = false := by
        unfold hom_poly.kernel.I320_ZERO; rfl
      simp [hz, hneg, ha0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlena : a.limbs.val.length = 5 := by have := a.limbs.property; scalar_tac
      have hloop :
          hom_poly.kernel.i320_mul_u64_loop a k (Array.repeat 5#usize 0#u64) 0#u128 0#usize ⦃ p =>
            p.1 = a ∧ mag5Val p.2.1 + p.2.2.val * 2 ^ 320 = mag5Val a.limbs * k.val ⦄ := by
        unfold hom_poly.kernel.i320_mul_u64_loop
        refine loop.spec_decr_nat
          (measure := fun ((_, _, i) : Array U64 5#usize × U128 × Usize) => 5 - i.val)
          (inv := fun ((out, carry, i) : Array U64 5#usize × U128 × Usize) =>
            i.val ≤ 5 ∧ carry.val < 2 ^ 64 ∧
            prefixVal out i.val + carry.val * 2 ^ (64 * i.val) =
              prefixVal a.limbs i.val * k.val)
          (post := fun (p : hom_poly.kernel.I320 × Array U64 5#usize × U128) =>
            p.1 = a ∧ mag5Val p.2.1 + p.2.2.val * 2 ^ 320 = mag5Val a.limbs * k.val)
          _ (Array.repeat 5#usize 0#u64, 0#u128, 0#usize) ?_ ?_
        · rintro ⟨out, carry, i⟩ ⟨hi_le, hc_lt, hinv⟩
          unfold hom_poly.kernel.i320_mul_u64_loop.body
          dsimp only
          have hleno : out.val.length = 5 := by have := out.property; scalar_tac
          by_cases hlt : i < 5#usize
          · rw [if_pos hlt]
            have hi_lt : i.val < 5 := (UScalar.lt_equiv _ _).mp hlt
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
            have hi5 : i.val = 5 := by
              have : ¬ i.val < 5 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
              omega
            refine ⟨rfl, ?_⟩
            unfold mag5Val
            simpa [hi5] using hinv
        · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩
      obtain ⟨⟨a1, out1, carry⟩, hcall, ha1_eq, hpost⟩ := spec_imp_exists hloop
      dsimp only at ha1_eq hpost
      change (do
        let (a1, out1, carry) ← hom_poly.kernel.i320_mul_u64_loop a k (Array.repeat 5#usize 0#u64) 0#u128 0#usize
        if carry != 0#u128 then ok none else ok (some { a1 with limbs := out1 })) ⦃ _ ⦄
      rw [hcall, bind_tc_ok]
      change (if carry != 0#u128 then ok none else ok (some ({ a1 with limbs := out1 } : hom_poly.kernel.I320))) ⦃ _ ⦄
      by_cases hnz : carry ≠ 0#u128
      · rw [if_pos (bne_iff_ne.mpr hnz), WP.spec_ok]; trivial
      · push Not at hnz
        rw [if_neg (by rw [hnz]; decide), WP.spec_ok]
        have hc0 : carry.val = 0 := by rw [hnz]; rfl
        have hmag_eq : mag5Val out1 = mag5Val a.limbs * k.val := by simpa [hc0] using hpost
        unfold i320Val
        dsimp only
        rw [ha1_eq, hmag_eq]
        have hmul_z : ((mag5Val a.limbs * k.val : ℕ) : ℤ) = (mag5Val a.limbs : ℤ) * (k.val : ℤ) := by
          push_cast; rfl
        rw [hmul_z]
        cases a.negative <;> simp [neg_mul]

theorem hom_deriv_loop_spec
    (m : Usize) (hm_pos : 0 < m.val) (hm_le : m.val ≤ 32)
    (src init : Array hom_poly.kernel.I256 33#usize)
    (hinit : ∀ j < 33, coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_deriv_loop m src init hom_poly.kernel.HomStatus.Ok 0#usize ⦃ out =>
      out.2 = hom_poly.kernel.HomStatus.Ok →
        (∀ k < m.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) =
            ((k + 1 : ℕ) : ℤ) * i256Val (coeffAt src (k + 1)) -
              ((m.val - k : ℕ) : ℤ) * i256Val (coeffAt src k)) ∧
        (∀ k, m.val ≤ k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO) ⦄ := by
  unfold hom_poly.kernel.hom_deriv_loop
  have hlens : src.val.length = 33 := by have := src.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, k) : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize) =>
      m.val - k.val)
    (inv := fun ((cur, st, k) : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize) =>
      k.val ≤ m.val ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        (∀ j < k.val,
          i256Canonical (coeffAt cur j) ∧
          i256Val (coeffAt cur j) =
            ((j + 1 : ℕ) : ℤ) * i256Val (coeffAt src (j + 1)) -
              ((m.val - j : ℕ) : ℤ) * i256Val (coeffAt src j)) ∧
        (∀ j, k.val ≤ j → j < 33 → coeffAt cur j = hom_poly.kernel.I256_ZERO)))
    (post := fun (out : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus) =>
      out.2 = hom_poly.kernel.HomStatus.Ok →
        (∀ k < m.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) =
            ((k + 1 : ℕ) : ℤ) * i256Val (coeffAt src (k + 1)) -
              ((m.val - k : ℕ) : ℤ) * i256Val (coeffAt src k)) ∧
        (∀ k, m.val ≤ k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO))
    _ (init, hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨cur, st, k⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.hom_deriv_loop.body
    dsimp only
    have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
    by_cases hlt : k < m
    · rw [if_pos hlt]
      have hk_lt : k.val < m.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
      cases st with
      | Ok =>
        dsimp only
        obtain ⟨hpref, htail⟩ := hinv rfl
        rw [hk1_call, bind_tc_ok]
        rw [array_index_usize_eq src k1 (by omega), bind_tc_ok]
        set sk1 := src.val[k1.val]'(by omega)
        have hsk1_eq : coeffAt src (k.val + 1) = sk1 := by
          rw [← hk1_val]; exact coeffAt_eq_getElem src (by omega)
        obtain ⟨w1, hw1_call, hw1_val⟩ := spec_imp_exists (i256_to_i320_spec sk1)
        rw [hw1_call, bind_tc_ok, lift_ok, bind_tc_ok]
        have hck1 : (UScalar.cast .U64 k1).val = k.val + 1 := by
          have hlt64 : k1.val < 2 ^ 64 := by omega
          have h := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 k1 (by simp [UScalarTy.numBits]; omega)
          rw [h, hk1_val]
        obtain ⟨ot1, hot1_call, hot1_post⟩ := spec_imp_exists (i320_mul_u64_spec w1 (UScalar.cast .U64 k1))
        rw [hot1_call, bind_tc_ok]
        cases ot1 with
        | none =>
          dsimp only; rw [bind_tc_ok]
          change (do let k1' ← ok k1; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, k1'))) ⦃ _ ⦄
          rw [bind_tc_ok, WP.spec_ok]; dsimp only
          exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        | some t1 =>
          dsimp only; dsimp only at hot1_post
          rw [array_index_usize_eq src k (by omega), bind_tc_ok]
          set sk := src.val[k.val]'(by omega)
          have hsk_eq : coeffAt src k.val = sk := coeffAt_eq_getElem src (by omega)
          obtain ⟨w2, hw2_call, hw2_val⟩ := spec_imp_exists (i256_to_i320_spec sk)
          rw [hw2_call, bind_tc_ok]
          obtain ⟨mk, hmk_call, hmk_val⟩ := spec_imp_exists (usize_sub_spec m k (by omega))
          rw [hmk_call, bind_tc_ok, lift_ok, bind_tc_ok]
          have hcmk : (UScalar.cast .U64 mk).val = m.val - k.val := by
            have hlt64 : mk.val < 2 ^ 64 := by omega
            have h := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 mk (by simp [UScalarTy.numBits]; omega)
            rw [h, hmk_val]
          obtain ⟨ot2, hot2_call, hot2_post⟩ := spec_imp_exists (i320_mul_u64_spec w2 (UScalar.cast .U64 mk))
          rw [hot2_call, bind_tc_ok]
          cases ot2 with
          | none =>
            dsimp only; rw [bind_tc_ok]
            change (do let k1' ← ok k1; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, k1'))) ⦃ _ ⦄
            rw [bind_tc_ok, WP.spec_ok]; dsimp only
            exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | some t2 =>
            dsimp only; dsimp only at hot2_post
            obtain ⟨od, hod_call, hod_post⟩ := spec_imp_exists (i320_sub_spec t1 t2)
            rw [hod_call, bind_tc_ok]
            cases od with
            | none =>
              dsimp only; rw [bind_tc_ok]
              change (do let k1' ← ok k1; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, k1'))) ⦃ _ ⦄
              rw [bind_tc_ok, WP.spec_ok]; dsimp only
              exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
            | some diff =>
              dsimp only; dsimp only at hod_post
              obtain ⟨onw, honw_call, honw_post⟩ := spec_imp_exists (i320_to_i256_spec diff)
              rw [honw_call, bind_tc_ok]
              cases onw with
              | none =>
                dsimp only; rw [bind_tc_ok]
                change (do let k1' ← ok k1; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, k1'))) ⦃ _ ⦄
                rw [bind_tc_ok, WP.spec_ok]; dsimp only
                exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
              | some narrow =>
                dsimp only; dsimp only at honw_post
                obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur k narrow (by omega)
                rw [hupd_call, bind_tc_ok, bind_tc_ok]
                change (do let k1' ← ok k1; ok (cont (cur1, hom_poly.kernel.HomStatus.Ok, k1'))) ⦃ _ ⦄
                rw [bind_tc_ok, WP.spec_ok]
                dsimp only
                refine ⟨⟨by omega, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
                · intro j hj
                  by_cases hjk : j = k.val
                  · subst hjk
                    rw [coeffAt_set_same cur cur1 (by omega) hupd_set]
                    refine ⟨honw_post.1, ?_⟩
                    rw [honw_post.2, hod_post, hot1_post, hot2_post, hw1_val, hw2_val,
                      hck1, hcmk, hsk1_eq, hsk_eq]
                    ring
                  · rw [coeffAt_set_ne cur cur1 hjk hupd_set]
                    exact hpref j (by omega)
                · intro j hjk1 hj33
                  rw [coeffAt_set_ne cur cur1 (by omega) hupd_set]
                  exact htail j (by omega) hj33
      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
        EqualityFailed | BracketFailed =>
        dsimp only; rw [bind_tc_ok]
        change (do let k1 ← k + 1#usize; ok (cont (cur, _, k1))) ⦃ _ ⦄
        rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hk_eq : k.val = m.val := by
        have : ¬ k.val < m.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hpref, htail⟩ := hinv hok
      exact ⟨fun j hj => hpref j (by omega), fun j hjm hj33 => htail j (by omega) hj33⟩
  · exact ⟨by scalar_tac, fun _ => ⟨fun j hj => by scalar_tac, fun j _ hj33 => hinit j hj33⟩⟩

/-- End-to-end Rust-to-real-calculus derivative theorem for
    `hom_poly.kernel.hom_deriv`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    every output coefficient is canonical and `res.poly` is the EXACT real
    derivative (`HasDerivAt`) of `p` at EVERY real point `u : ℝ`. -/
theorem hom_deriv_sound_end_to_end
    (p : hom_poly.kernel.HomPoly) (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_deriv p = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    (∀ k < 33, i256Canonical (polyCoeff res.poly k)) ∧
    (∀ u : ℝ,
      HasDerivAt
        (fun t : ℝ => homEval p.degree.val (fun k => (i256Val (polyCoeff p k) : ℝ)) t)
        (homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u)
        u) := by
  unfold hom_poly.kernel.hom_deriv at hcall
  obtain ⟨vst, hv_call, hv_post⟩ := spec_imp_exists (validate_hom_poly_spec p)
  rw [hv_call, bind_tc_ok] at hcall
  cases hv_st : vst with
  | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
    EqualityFailed | BracketFailed =>
    rw [hv_st] at hcall; cases hcall; cases hok
  | Ok =>
    rw [hv_st] at hcall
    have hp_deg : p.degree.val ≤ 32 := (hv_post hv_st).1
    by_cases hdeg0 : p.degree = 0#usize
    · rw [if_pos hdeg0] at hcall
      cases hcall
      dsimp only
      have h0 : p.degree.val = 0 := by rw [hdeg0]; rfl
      have hres_deg : hom_poly.kernel.HOM_POLY_ZERO.degree.val = 0 := by
        unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
      refine ⟨?_, ?_⟩
      · intro k hk33
        change i256Canonical (coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs k)
        have hlen0 : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
          have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
        rw [coeffAt_eq_getElem _ (by omega)]
        have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
            List.replicate 33 hom_poly.kernel.I256_ZERO := by
          unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
        simp only [hrep, List.getElem_replicate]
        exact i256_zero_canonical
      · intro u
        have hconst : (fun t : ℝ => homEval p.degree.val (fun k => (i256Val (polyCoeff p k) : ℝ)) t) =
            fun _ => (i256Val (polyCoeff p 0) : ℝ) := by
          ext t; unfold homEval; rw [h0]; simp
        have hzero_val : homEval hom_poly.kernel.HOM_POLY_ZERO.degree.val
            (fun k => (i256Val (polyCoeff hom_poly.kernel.HOM_POLY_ZERO k) : ℝ)) u = 0 := by
          unfold homEval; rw [hres_deg]
          have hc0 : polyCoeff hom_poly.kernel.HOM_POLY_ZERO 0 = hom_poly.kernel.I256_ZERO := by
            change coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs 0 = hom_poly.kernel.I256_ZERO
            have hlen0 : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
              have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
            rw [coeffAt_eq_getElem _ (by omega)]
            have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
                List.replicate 33 hom_poly.kernel.I256_ZERO := by
              unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
            simp only [hrep, List.getElem_replicate]
          have hi0 : i256Val hom_poly.kernel.I256_ZERO = 0 := by
            unfold i256Val hom_poly.kernel.I256_ZERO; decide
          simp [hc0, hi0]
        rw [hconst, hzero_val]
        exact hasDerivAt_const u _
    · rw [if_neg hdeg0] at hcall
      have hdeg_pos : 0 < p.degree.val := by
        have : p.degree.val ≠ 0 := fun h => hdeg0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      obtain ⟨m1, hm1_call, hm1_val⟩ := spec_imp_exists
        (usize_sub_spec p.degree 1#usize (by scalar_tac))
      have hm1_eq : m1.val + 1 = p.degree.val := by
        have h1v : (1#usize).val = 1 := rfl; omega
      rw [hm1_call, bind_tc_ok] at hcall
      have hzero_init : ∀ j < 33, coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs j =
          hom_poly.kernel.I256_ZERO := by
        intro j hj33
        have hlen0 : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
          have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
        rw [coeffAt_eq_getElem _ (by omega)]
        have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
            List.replicate 33 hom_poly.kernel.I256_ZERO := by
          unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
        simp only [hrep, List.getElem_replicate]
      obtain ⟨⟨a, st⟩, hloop_call, hloop_post⟩ := spec_imp_exists
        (hom_deriv_loop_spec p.degree hdeg_pos hp_deg p.coeffs
          hom_poly.kernel.HOM_POLY_ZERO.coeffs hzero_init)
      rw [hloop_call, bind_tc_ok] at hcall
      dsimp only at hloop_post
      cases hst : st with
      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
        EqualityFailed | BracketFailed =>
        rw [hst] at hcall; cases hcall; cases hok
      | Ok =>
        rw [hst] at hcall
        cases hcall
        obtain ⟨hpref, htail⟩ := hloop_post hst
        refine ⟨?_, ?_⟩
        · intro k hk33
          change i256Canonical (coeffAt a k)
          by_cases hkm : k < p.degree.val
          · exact (hpref k hkm).1
          · rw [htail k (by omega) hk33]
            exact i256_zero_canonical
        · intro u
          dsimp only
          have hcongr :
              homEval m1.val (fun k => (i256Val (polyCoeff { degree := m1, coeffs := a } k) : ℝ)) u =
                homEval m1.val
                  (fun k => ((k + 1 : ℕ) : ℝ) * (i256Val (polyCoeff p (k + 1)) : ℝ) -
                    ((m1.val + 1 - k : ℕ) : ℝ) * (i256Val (polyCoeff p k) : ℝ)) u := by
            unfold homEval
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkm : k < p.degree.val := by
              have := Finset.mem_range.mp hk; omega
            dsimp only
            have hc : (i256Val (polyCoeff { degree := m1, coeffs := a } k) : ℝ) =
                ((k + 1 : ℕ) : ℝ) * (i256Val (polyCoeff p (k + 1)) : ℝ) -
                  ((m1.val + 1 - k : ℕ) : ℝ) * (i256Val (polyCoeff p k) : ℝ) := by
              change (i256Val (coeffAt a k) : ℝ) = _
              rw [(hpref k hkm).2, ← hm1_eq]
              push_cast
              rfl
            rw [hc]
          rw [hcongr, ← hm1_eq]
          exact hasDerivAt_homEval m1.val (fun k => (i256Val (polyCoeff p k) : ℝ)) u

end Navier.HomPolyCapture.MulDerivRefinement
