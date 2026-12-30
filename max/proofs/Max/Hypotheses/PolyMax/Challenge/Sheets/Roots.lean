import Max.Hypotheses.PolyMax.Challenge.Sheets.Moments
import Max.Hypotheses.PolyMax.Challenge.Strengths
import Max.Hypotheses.PolyMax.ComplexDegree.Positive
import Max.Hypotheses.PolyMax.Index.Reduction.Counts

/-! # Many real lifts are unavoidable on a full fiber -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets

open Filter Topology Set
open Electrostatics ComplexDegree

set_option autoImplicit false
noncomputable section

open Index Finset

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem signed_mass (hn : 0 < n) (sums : DistinctSums 1 q) (s : Sheet.Signs n) :
    ∑ i, Sheet.charges q s i ≠ 0 := by
  let f (i : Fin n) : Fin 2 := if s i then 1 else 0
  let g (i : Fin n) : Fin 2 := if s i then 0 else 1
  have eq (i) : Sheet.charges q s i = (f i).val * q i - (g i).val * q i := by
    cases e : s i <;> simp [Sheet.charges,Sheet.polarity,e,f,g]
  intro h
  simp_rw [eq,sum_sub_distrib] at h
  let j : Fin n := ⟨0,hn⟩
  have e := congrFun (sums (show (∑ i, (f i).val * q i) = ∑ i, (g i).val * q i from
    sub_eq_zero.mp h)) j
  cases hj : s j <;> simp [f,g,hj] at e

private theorem imbalance (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sums : DistinctSums 1 q) (full : Full p (fun i => (q i : ℂ))) (s : Sheet.Signs n) :
    |bias q s| ≤ ({x | Nondegenerate p (Sheet.charges q s) x}.ncard : ℝ) + 1 := by
  have active (i) : Sheet.charges q s i ≠ 0 := mul_ne_zero (Sheet.polarity_ne _) (hq i)
  have far := Or.inl (b := (∑ i, Sheet.charges q s i • p i) ≠ 0) (signed_mass hn sums s)
  have reg := fun x hx => full.regular_sign s (x := x) hx
  obtain ⟨T,roots,_⟩ := signed_balance hp active far reg
  have num := signed_card hp active far T roots (fun x hx => reg x ((roots x).mp hx))
  have eq : {x | Nondegenerate p (Sheet.charges q s) x} = (T : Set Space) :=
    Set.ext fun x => ⟨fun hx => (roots x).mpr hx.1,fun hx => reg x ((roots x).mp hx)⟩
  rw [eq,Set.ncard_coe_finset,num]
  unfold bias
  have h := abs_sub_abs_le_abs_sub (∑ i, orientation (Sheet.charges q s i))
    (orientation (∑ i, Sheet.charges q s i))
  rw [abs_sub_comm] at h
  linarith only [h,abs_orientation_le (∑ i, Sheet.charges q s i),
    Nat.cast_nonneg (α := ℝ) (minorityCount p (Sheet.charges q s) T)]

private theorem total (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sums : DistinctSums 1 q) (full : Full p (fun i => (q i : ℂ))) :
    (∑ s, |bias q s|) ≤ ((realFiber p q).ncard : ℝ) + 2^n := by
  have h := sum_le_sum (s := Finset.univ) fun s _ => imbalance hn hp hq sums full s
  rw [real_count]
  simpa [sum_add_distrib,Sheet.Signs] using h

/-- Before imposing positivity, even the real part of the full lift
has at least 2^n (√(n/3) − 1) points. -/
theorem real_lower (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sums : DistinctSums 1 q) (full : Full p (fun i => (q i : ℂ))) :
    (2:ℝ)^n * n ≤ Real.sqrt (3*n) * ((realFiber p q).ncard + (2:ℝ)^n) :=
  (absolute_moment hn hq).trans (mul_le_mul_of_nonneg_left (total hn hp hq sums full)
    (Real.sqrt_nonneg _))

/-- The second moment alone gives a positive fraction for every n ≥ 2. -/
theorem real_fraction (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sums : DistinctSums 1 q) (full : Full p (fun i => (q i : ℂ))) :
    2^n ≤ 3 * (realFiber p q).ncard := by
  have each (s) : bias q s ^ 2 ≤ 1 + ((n:ℝ)+1) *
      {x | Nondegenerate p (Sheet.charges q s) x}.ncard := by
    have h := mul_le_mul_of_nonneg_left (imbalance (by omega) hp hq sums full s)
      (by positivity : 0 ≤ (n:ℝ)+1)
    have le := abs_bias_le q s
    have low : 0 ≤ ({x | Nondegenerate p (Sheet.charges q s) x}.ncard : ℝ) := by positivity
    rcases le_total |bias q s| 1 with small|big
    · nlinarith only [sq_abs (bias q s),abs_nonneg (bias q s),small,
        mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) low]
    nlinarith only [h,sq_abs (bias q s),mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr big)]
  have bound := sum_le_sum (s := Finset.univ) fun s _ => each s
  rw [(moments hq).1,sum_add_distrib,← mul_sum,← Nat.cast_sum,← real_count] at bound
  simp only [sum_const,card_univ,Sheet.Signs,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one] at bound
  have size : (2:ℝ) ≤ n := by exact_mod_cast hn
  suffices (2:ℝ)^n ≤ 3 * (realFiber p q).ncard by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ)-1)
  nlinarith only [bound,mul_nonneg (sub_nonneg.mpr size)
    (Nat.cast_nonneg (α := ℝ) (realFiber p q).ncard)]

end
end Max.Hypotheses.PolyMax.Challenge.Sheets
