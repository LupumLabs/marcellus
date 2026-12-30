import Max.Hypotheses.PolyMax.Meridian.Interpolation.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real

/-! # Sign alternation of the annihilating strengths

Delete one site and take the interpolant with value one on the next
site and zero on all the others. It cannot vanish anywhere between
the two sites. Applying a relation to this interpolant forces opposite
signs. This local argument only requires continuity on the one gap.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {R : ι → ℝ → ℝ} {D : Set ℝ}
  {n : ℕ} {t q : Fin (n+1) → ℝ}

/-- Sliding the right endpoint into its own gap preserves injectivity
after removal of the left endpoint. -/
private theorem moving_injective (mono : StrictMono t) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    Function.Injective (fun j => if j = i then x else t (i.castSucc.succAbove j)) := by
  have different (j : Fin n) (hj : j ≠ i) : t (i.castSucc.succAbove j) ≠ x := by
    intro eq
    rw [← eq] at hx
    have lo := mono.le_iff_le.mp hx.1
    have hi := mono.le_iff_le.mp hx.2
    have ne := Fin.succAbove_ne i.castSucc j
    have lo' : (i : ℕ) < (i.castSucc.succAbove j).val := (lt_of_le_of_ne lo ne.symm : i.castSucc < i.castSucc.succAbove j)
    have hi' : (i.castSucc.succAbove j).val ≤ (i : ℕ) + 1 := hi
    have e : i.castSucc.succAbove j = i.succ := Fin.ext (le_antisymm hi' lo')
    exact hj (Fin.succAbove_right_injective (e.trans (Fin.succAbove_castSucc_self i).symm))
  intro j k e
  dsimp only at e
  split_ifs at e with hj hk hk
  · exact hj.trans hk.symm
  · exact (different k hk e.symm).elim
  · exact (different j hj e).elim
  · exact Fin.succAbove_right_injective (mono.injective e)

/-- Alternation across one gap also applies on disconnected domains. -/
theorem Independent.alternate_at (h : Independent D R) (size : n = Fintype.card ι)
    (mono : StrictMono t) (inside : ∀ j, t j ∈ D)
    (nz : ∃ j, q j ≠ 0) (null : ∀ r, ∑ j, q j * R r (t j) = 0)
    (i : Fin n) (gap : Set.Icc (t i.castSucc) (t i.succ) ⊆ D)
    (cont : ∀ r, ContinuousOn (R r) (Set.Icc (t i.castSucc) (t i.succ))) :
    q i.castSucc * q i.succ < 0 := by
  let s := t ∘ i.castSucc.succAbove
  have inj : Function.Injective s := mono.injective.comp Fin.succAbove_right_injective
  obtain ⟨c,hc⟩ := (h.square size inj fun _ => inside _).2 (fun j => if j = i then 1 else 0)
  let f := fun x => ∑ r, c r * R r x
  have fit (j) : f (s j) = if j = i then 1 else 0 := congrFun hc j
  have at_right : f (t i.succ) = 1 := by simpa [s] using fit i
  have at_left : 0 < f (t i.castSucc) := by
    by_contra! le
    have co : ContinuousOn f (Set.Icc (t i.castSucc) (t i.succ)) :=
      continuousOn_finsetSum _ fun r _ => continuousOn_const.mul (cont r)
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (mono Fin.castSucc_lt_succ).le co
      (show 0 ∈ Set.Icc _ _ from ⟨le,at_right.symm ▸ zero_le_one⟩)
    let v := fun j => if j = i then x else s j
    have inn (j) : v j ∈ D := by
      unfold v
      split
      · exact gap hx
      · exact inside _
    have eq : c = 0 := (h.square size (moving_injective mono i hx) inn).1 (by
      funext j
      change f (v j) = _
      simp only [Pi.zero_apply, zero_mul, sum_const_zero]
      by_cases e : j = i
      · simpa [v,e] using hz
      · simp [v,e,fit])
    simp [f,eq] at at_right
  have rel : ∑ j, q j * f (t j) = 0 := by
    rw [pairing]
    simp [null]
  rw [Fin.sum_univ_succAbove _ i.castSucc] at rel
  change q i.castSucc * f (t i.castSucc) + ∑ j, q (i.castSucc.succAbove j) * f (s j) = 0 at rel
  simp only [fit, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Fin.succAbove_castSucc_self]
    at rel
  have ne := h.full_support (congrArg Nat.succ size) mono.injective inside nz null i.castSucc
  rw [eq_neg_of_add_eq_zero_right rel, mul_neg, ← mul_assoc, ← sq]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero ne) at_left)

theorem Independent.alternates_on (h : Independent D R) (size : n = Fintype.card ι)
    (interval : D.OrdConnected) (cont : ∀ r, ContinuousOn (R r) D)
    (mono : StrictMono t) (inside : ∀ j, t j ∈ D) (nz : ∃ j, q j ≠ 0)
    (null : ∀ r, ∑ j, q j * R r (t j) = 0) :
    ∀ i : Fin n, q i.castSucc * q i.succ < 0 := by
  intro i
  have gap := interval.out (inside i.castSucc) (inside i.succ)
  exact h.alternate_at size mono inside nz null i gap fun r => (cont r).mono gap

theorem Independent.alternates (h : Independent Set.univ R) (size : n = Fintype.card ι)
    (cont : ∀ r, Continuous (R r)) (mono : StrictMono t) (nz : ∃ j, q j ≠ 0)
    (null : ∀ r, ∑ j, q j * R r (t j) = 0) :
    ∀ i : Fin n, q i.castSucc * q i.succ < 0 :=
  h.alternates_on size Set.ordConnected_univ (fun r => (cont r).continuousOn)
    mono (fun _ => Set.mem_univ _) nz null

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation
