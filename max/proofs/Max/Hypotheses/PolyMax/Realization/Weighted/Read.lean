import Max.Hypotheses.PolyMax.Realization.Fourier

/-! # Reading powers of a real coordinate from complex moments

On the unit circle, twice the real part is the sum of the two first
frequencies. A recurrence therefore reads powers of `a - 2 re z` from
the data. We also compute its response to the highest frequency.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted

open Finset Complex
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

abbrev Data (D : ℕ) := ℝ × (Fin D → ℂ)

variable {D : ℕ} {ι : Type*} [Fintype ι]

def data (D : ℕ) (p : ι → ℂ) (w : ι → ℝ) : Data D :=
  (∑ i, w i, fun m => ∑ i, (w i : ℂ) * p i ^ (m.val+1))

private def coeff (D : ℕ) : ℕ → Data D →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.fst ℝ _ _
  | m+1 => if h : m < D then
      reCLM.comp ((ContinuousLinearMap.proj (⟨m,h⟩ : Fin D)).comp (ContinuousLinearMap.snd ℝ _ _))
    else 0

private def prev (k : ℕ) : ℕ := if k = 0 then 1 else k-1

private theorem step {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    2 * z.re * (z^k).re = (z^(k+1)).re + (z^(prev k)).re := by
  cases k with
  | zero => simp [prev]; ring
  | succ k =>
    have hc : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; simp
    have eq : ((2 * z.re : ℝ) : ℂ) * z^(k+1) = z^(k+1+1) + z^k := by
      rw [← add_conj, add_mul, pow_succ' _ (k+1), mul_comm (conj z), pow_succ z k,
        mul_assoc (z^k) z, hc, mul_one]
    simpa only [re_ofReal_mul, add_re, prev, Nat.succ_ne_zero, if_false,
      Nat.add_sub_cancel] using congrArg Complex.re eq

/-- Read the weighted sum of `(a - 2 re z)^n * re (z^k)`. -/
def read (D : ℕ) (a : ℝ) : ℕ → ℕ → Data D →L[ℝ] ℝ
  | 0, k => coeff D k
  | n+1, k => a • read D a n k - read D a n (k+1) - read D a n (prev k)

theorem read_eval {p : ι → ℂ} (unit : ∀ i, ‖p i‖ = 1) (w : ι → ℝ) (a : ℝ)
    (n k : ℕ) (le : n+k ≤ D) :
    read D a n k (data D p w) =
      ∑ i, w i * (a - 2 * (p i).re)^n * (p i ^ k).re := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [read, coeff, data]
    | succ k =>
      rw [read, coeff, dif_pos (by omega)]
      change (∑ i, (w i : ℂ) * p i ^ (k+1)).re = _
      simp [re_sum]
  | succ n ih =>
    have bound : n + prev k ≤ D := by unfold prev; split <;> omega
    rw [read, sub_apply, sub_apply, smul_apply,
      smul_eq_mul, ih k (by omega), ih (k+1) (by omega), ih (prev k) bound,
      mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ _ n]
    linear_combination w i * (a - 2 * (p i).re)^n * step (unit i) k

/-- One additional real input occupies the highest positive frequency. -/
def extend (D : ℕ) : Data D →L[ℝ] (Fin (D+1) → ℂ) :=
  ContinuousLinearMap.pi (Fin.lastCases
    (ofRealCLM.comp (ContinuousLinearMap.fst ℝ _ _))
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem extend_low (x : Data D) (m : Fin D) : extend D x m.castSucc = x.2 m := by
  simp [extend]

theorem extend_high (x : Data D) : extend D x (Fin.last D) = x.1 := by
  simp [extend]

private theorem coeff_high {x : Data D} (hx : x.2 = 0) (k : ℕ) (hk : k ≤ D+1) :
    coeff (D+1) k (0,extend D x) = if k = D+1 then x.1 else 0 := by
  cases k with
  | zero => simp [coeff]
  | succ k =>
    rw [coeff, dif_pos (by omega)]
    change (extend D x ⟨k,by omega⟩).re = _
    by_cases eq : k = D
    · subst k
      rw [if_pos rfl, show (⟨D, _⟩ : Fin (D+1)) = Fin.last D from rfl, extend_high, ofReal_re]
    · let m : Fin D := ⟨k,by omega⟩
      rw [if_neg (by omega), show (⟨k, _⟩ : Fin (D+1)) = m.castSucc from rfl, extend_low, hx]
      simp

private theorem read_high {x : Data D} (hx : x.2 = 0) (n k : ℕ) (hk : n+k ≤ D+1) :
    read (D+1) 0 n k (0,extend D x) =
      if n+k = D+1 then (-1:ℝ)^n * (if k = 0 then 2 else 1) * x.1 else 0 := by
  induction n generalizing k with
  | zero =>
    rw [read, coeff_high hx k (by omega)]
    by_cases e : k = 0 <;> simp [e]
  | succ n ih =>
    have bound : n + prev k ≤ D+1 := by unfold prev; split <;> omega
    rw [read, zero_smul, zero_sub, sub_apply, neg_apply,
      ih (k+1) (by omega), ih (prev k) bound]
    by_cases e : n+1+k = D+1
    · rw [if_pos e, if_pos (by omega), if_neg (by omega : k+1 ≠ 0), pow_succ]
      by_cases z : k = 0
      · rw [if_pos z, show prev k = 1 by simp [prev,z], if_pos (by omega), if_neg one_ne_zero]
        ring
      · rw [if_neg z, if_neg (by unfold prev; split <;> omega : n+prev k ≠ D+1)]
        ring
    · rw [if_neg e, if_neg (by omega : n+(k+1) ≠ D+1),
        if_neg (by unfold prev; split <;> omega : n+prev k ≠ D+1)]
      ring

theorem top {x : Data D} (hx : x.2 = 0) :
    read (D+1) 0 (D+1) 0 (0,extend D x) = (-1:ℝ)^(D+1)*2*x.1 := by
  simpa using read_high hx (D+1) 0 (by omega)

end
end Max.Hypotheses.PolyMax.Realization.Weighted
