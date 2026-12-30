import Mathlib.Analysis.Complex.Basic

/-! # Leading orders in the Euler identities for moving rows

A center i of order lᵢ moves with time power pᵢ, where (lᵢ + 1)pᵢ is
the same integer for all centers. M is the jet of a frozen test against
the moving common weights. T adds one moving denominator at h. A distinct
center affects the row at i only *above* its leading order.

These finite recurrences use raw derivatives, so the shift by p includes
the Leibniz factor. They do not require a common nonzero exponent.
-/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Effect of multiplying by z t^p on a sequence of derivatives at zero. -/
def shift (p : ℕ) (z : ℂ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  if p ≤ k then (k.choose p : ℂ) * p.factorial * (z * f (k - p)) else 0

/-- Group equal centers at equal speeds. -/
structure Clock (y : ι → ℂ) (l p : ι → ℕ) (N : ℕ) : Prop where
  pos : ∀ i, 0 < p i
  same : ∀ i h, y i = y h → p i = p h
  total : ∀ i, (l i + 1) * p i = N

/-- Euler differentiation, multiplication by a missing factor, and
partial fractions between two distinct centers. -/
structure Jets (y : ι → ℂ) (l p : ι → ℕ) (v : ι → ℂ) (a : ι → ℝ)
    (M : ι → ℕ → ℕ → ℂ) (T : ι → ℕ → ι → ℕ → ℂ) : Prop where
  zero : ∀ i m, m < l i → M i m 0 = 0
  exact_order : ∀ i, M i (l i) 0 ≠ 0
  euler : ∀ i m (k : ℕ), (k : ℂ) * M i m k =
    ∑ h, (a h : ℂ) * (T i m h k - M i m k)
  same : ∀ i m h, y i = y h → ∀ k,
    T i m h k - M i m k = shift (p h) (v h) (T i (m+1) h) k
  first : ∀ i h, y i ≠ y h → ∀ k,
    (y h - y i) * (T i 0 h k - M i 0 k) =
      shift (p h) (v h) (T i 0 h - T h 0 h) k
  next : ∀ i m h, y i ≠ y h → ∀ k,
    (y h - y i) * (T i (m+1) h k - M i (m+1) k) =
      shift (p h) (v h) (T i (m+1) h) k - (T i m h k - M i m k)

variable {y v : ι → ℂ} {a : ι → ℝ} {l p : ι → ℕ} {N : ℕ}
  {M : ι → ℕ → ℕ → ℂ} {T : ι → ℕ → ι → ℕ → ℂ}

private def ZeroBelow (p : ι → ℕ) (N : ℕ) (M : ι → ℕ → ℕ → ℂ)
    (T : ι → ℕ → ι → ℕ → ℂ) (k : ℕ) : Prop :=
  ∀ i m, k + (m+1)*p i < N → M i m k = 0 ∧ ∀ h, T i m h k = 0

private theorem shift_zero {q k : ℕ} {f : ℕ → ℂ} (z : ℂ)
    (h : q ≤ k → f (k-q) = 0) : shift q z f k = 0 := by
  by_cases le : q ≤ k
  · simp [shift,le,h le]
  simp [shift,le]

namespace Jets

private theorem distinct (r : Jets y l p v a M T) (clock : Clock y l p N)
    (k : ℕ) (ih : ∀ j < k, ZeroBelow p N M T j) (i h) (ne : y i ≠ y h)
    (m : ℕ) (bound : k + (m+1)*p i ≤ N) : T i m h k - M i m k = 0 := by
  have pos := clock.pos i
  have ph := clock.pos h
  induction m with
  | zero =>
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ne.symm)
    rw [r.first i h ne]
    apply shift_zero
    intro le
    simp only [zero_add,one_mul] at bound
    have prev := ih (k-p h) (by omega)
    rw [Pi.sub_apply,(prev i 0 (by simp only [zero_add,one_mul]; omega)).2 h,
      (prev h 0 (by simp only [zero_add,one_mul]; omega)).2 h,sub_zero]
  | succ m hm =>
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ne.symm)
    rw [r.next i m h ne,hm (by rw [Nat.succ_mul (m+1)] at bound; omega),sub_zero]
    apply shift_zero
    intro le
    exact (ih (k-p h) (by omega) i _ (by omega)).2 h

private theorem below (r : Jets y l p v a M T) (clock : Clock y l p N) (k : ℕ) :
    ZeroBelow p N M T k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i m bound
    have eq (h : ι) : T i m h k - M i m k = 0 := by
      by_cases same : y i = y h
      · rw [r.same i m h same,← clock.same i h same]
        apply shift_zero
        intro le
        have pos := clock.pos i
        exact (ih (k-p i) (by omega) i (m+1) (by rw [Nat.succ_mul (m+1)]; omega)).2 h
      exact r.distinct clock k ih i h same m bound.le
    have zero : M i m k = 0 := by
      by_cases hk : k = 0
      · rw [hk]
        apply r.zero
        by_contra! le
        have hh := Nat.mul_le_mul_right (p i) (Nat.succ_le_succ le)
        rw [clock.total] at hh
        exact bound.not_ge (hh.trans (Nat.le_add_left _ _))
      apply (mul_eq_zero.mp _).resolve_left (Nat.cast_ne_zero.mpr hk : (k : ℂ) ≠ 0)
      rw [r.euler]
      exact sum_eq_zero fun h _ => by rw [eq,mul_zero]
    exact ⟨zero,fun h => (sub_eq_zero.mp (eq h)).trans zero⟩

theorem lower (r : Jets y l p v a M T) (clock : Clock y l p N)
    (i h : ι) (k : ℕ) (lt : k < l i * p i) : T i 0 h k = 0 := by
  apply (r.below clock k i 0 ?_).2 h
  rw [← clock.total i,Nat.succ_mul (l i)]
  simp only [zero_add,one_mul]
  omega

/-- If all moving rows at a positive weighted degree vanish in one
cluster, Euler's identity forces the common coefficient to vanish. -/
private theorem common_zero (r : Jets y l p v a M T) (clock : Clock y l p N)
    (nonneg : ∀ h, 0 ≤ a h) (i : ι) (m k : ℕ) (pos : 0 < k)
    (bound : k + (m+1)*p i ≤ N)
    (zero : ∀ h, y i = y h → v h ≠ 0 → T i m h k = 0) : M i m k = 0 := by
  let S := univ.filter fun h => y i = y h ∧ v h ≠ 0
  have eq : (k : ℂ) * M i m k = -(↑(∑ h ∈ S, a h) : ℂ) * M i m k := by
    rw [r.euler,neg_mul,Complex.ofReal_sum,sum_mul,← sum_neg_distrib,sum_filter]
    refine sum_congr rfl fun h _ => ?_
    by_cases same : y i = y h
    · by_cases hv : v h = 0
      · simp [hv,r.same i m h same,shift]
      simp [same,hv,zero h same hv]
    simp [same,r.distinct clock k (fun j _ => r.below clock j) i h same m bound]
  have nz : (k : ℝ) + (∑ h ∈ S, a h) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by exact_mod_cast pos) (sum_nonneg fun h _ => nonneg h)).ne'
  have ne : (k : ℂ) + ↑(∑ h ∈ S, a h) ≠ 0 := by exact_mod_cast nz
  apply (mul_eq_zero.mp _).resolve_left ne
  rw [add_mul,eq,neg_mul,neg_add_cancel]

/-- Descend from a hypothetical vanishing leading system to the first
nonzero frozen moment. Only slots with nonzero velocity need be retained. -/
private theorem moving (r : Jets y l p v a M T) (clock : Clock y l p N)
    (nonneg : ∀ h, 0 ≤ a h) (i : ι) (vi : v i ≠ 0)
    (q m : ℕ) (size : m + q = l i) :
    ∃ h, y i = y h ∧ v h ≠ 0 ∧ T i m h (q * p i) ≠ 0 := by
  have pos := clock.pos i
  induction q generalizing m with
  | zero =>
    rw [Nat.add_zero] at size
    subst m
    refine ⟨i,rfl,vi,?_⟩
    have e := r.same i (l i) i rfl 0
    simp only [shift,if_neg pos.not_ge] at e
    rw [zero_mul,sub_eq_zero.mp e]
    exact r.exact_order i
  | succ q ih =>
    obtain ⟨h,hy,hv,top⟩ := ih (m+1) (by omega)
    by_contra! bad
    have bound : (q+1)*p i + (m+1)*p i ≤ N := by
      rw [← add_mul,← clock.total i,show q+1+(m+1)=l i+1 by omega]
    have mzero := r.common_zero clock nonneg i m _ (Nat.mul_pos (Nat.succ_pos q) pos)
      bound bad
    have step := r.same i m h hy ((q+1)*p i)
    have le : p i ≤ (q+1)*p i := by rw [Nat.succ_mul]; omega
    rw [bad h hy hv,mzero,sub_zero,← clock.same i h hy,shift,if_pos le,
      show (q+1)*p i - p i = q*p i by rw [Nat.succ_mul,Nat.add_sub_cancel]] at step
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos le).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')) (mul_ne_zero hv top) step.symm

theorem leading (r : Jets y l p v a M T) (clock : Clock y l p N)
    (nonneg : ∀ h, 0 ≤ a h) (i : ι) (vi : v i ≠ 0) :
    ∃ h, y i = y h ∧ T i 0 h (l i * p i) ≠ 0 := by
  obtain ⟨h,hy,_,top⟩ := r.moving clock nonneg i vi (l i) 0 (zero_add _)
  exact ⟨h,hy,top⟩

end Jets
end
end Max.Hypotheses.PolyMax.Projective.Isolation
