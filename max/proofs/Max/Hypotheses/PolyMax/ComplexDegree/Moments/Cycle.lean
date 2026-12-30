import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Monomial
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # A signed cycle with a polynomial total after normalization -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (Lift.system p) D}

private def choice (s : Fin n → Bool) (i : Fin n) := if s i then finRotate n i else i

private theorem uniform {s : Fin n → Bool} (inj : Function.Injective (choice s)) :
    s = (fun _ => true) ∨ s = (fun _ => false) := by
  by_cases all : ∀ i, s i = false
  · exact Or.inr (funext all)
  obtain ⟨i,hi⟩ := not_forall.mp all
  have start : s i = true := by simpa using hi
  have step (j : Fin n) (hj : s j = true) : s (finRotate n j) = true := by
    by_contra! no
    have eq : j = finRotate n j := inj (by simp only [choice,hj,if_true,if_neg no])
    exact no (eq ▸ hj)
  have reach (k : ℕ) : s ((finRotate n)^[k] i) = true := by
    induction k with
    | zero => exact start
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  left
  funext j
  haveI := i.neZero
  simpa [← finCycle_eq_finRotate_iterate] using reach (j-i).val

private def coefficient (b c : Fin n → ℂ) (s : Fin n → Bool) :=
  ∏ i, if s i then c i else b i

/-- A weighted sum of the two directed choices at every vertex. -/
def ringWeight (e : Equiv.Perm (Fin n)) (b c r : Fin n → ℂ) : ℂ :=
  ∏ i, (b i + c i * (r (e (finRotate n i)) / r (e i)))

private theorem expansion (e : Equiv.Perm (Fin n)) (b c r : Fin n → ℂ) (hr : ∀ i, r i ≠ 0) :
    ringWeight e b c r =
      ∑ s, coefficient b c s * monomial (e ∘ choice s) r := by
  let term (i : Fin n) (d : Bool) :=
    (if d then c i else b i) * (r (e (if d then finRotate n i else i)) / r (e i))
  have each (i) : b i + c i * (r (e (finRotate n i)) / r (e i)) = ∑ d, term i d := by
    rw [Fintype.sum_bool]
    simp [term,div_self (hr (e i)),add_comm]
  unfold ringWeight
  simp_rw [each]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  unfold term coefficient monomial
  rw [prod_mul_distrib,prod_div_distrib,prod_div_distrib,Equiv.prod_comp e r]
  rfl

/-- Only the two constant choices can visit every label. -/
theorem ring_sum (gp : General p) (ha : a ∈ locus h) (hn : 0 < n)
    (e : Equiv.Perm (Fin n)) (b c : Fin n → ℂ) :
    (∑ z ∈ h.fiber a, ringWeight e b c (Lift.radii z)) =
      degree n * ((∏ i, b i) + ∏ i, c i) := by
  let plus := fun _ : Fin n => true
  let minus := fun _ : Fin n => false
  let t : Finset (Fin n → Bool) := {minus,plus}
  have ne : minus ≠ plus := fun eq => Bool.false_ne_true (congrFun eq ⟨0,hn⟩)
  have expand := sum_congr (s₁ := h.fiber a) rfl (fun z hz =>
    expansion e b c _ (Lift.nonzero ((h.mem).mp hz).root))
  rw [expand,sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_subset (subset_univ t) (by
    intro s _ miss
    have bad : ¬ Function.Surjective (e ∘ choice s) := by
      intro onto
      have one := uniform (Function.Injective.of_comp (Finite.injective_iff_surjective.mpr onto))
      exact miss (by rcases one with rfl|rfl <;> simp [t,plus,minus])
    obtain ⟨j,hj⟩ := not_forall.mp bad
    rw [missing gp ha (not_exists.mp hj),mul_zero])]
  have m : e ∘ choice minus = ⇑e := by funext; simp [choice,minus]
  have q : e ∘ choice plus = ⇑((finRotate n).trans e) := by funext; simp [choice,plus]
  rw [show t = {minus,plus} from rfl,sum_pair ne,m,q,permutation gp ha e,
    permutation gp ha ((finRotate n).trans e)]
  simp [coefficient,plus,minus,add_mul,mul_comm]

/-- This weight is at least one on positive real radii. -/
def cycle (e : Equiv.Perm (Fin n)) (r : Fin n → ℂ) :=
  ringWeight e 1 1 r / 2^n

theorem cycle_sum (gp : General p) (ha : a ∈ locus h) (hn : 0 < n)
    (e : Equiv.Perm (Fin n)) :
    (∑ z ∈ h.fiber a, cycle e (Lift.radii z)) = 2 * (degree n : ℂ) / 2^n := by
  unfold cycle
  rw [← sum_div,ring_sum gp ha hn]
  simp
  ring

/-- All exponential factors cancel in the signed trace. -/
theorem cycle_total (gp : General p) (ha : a ∈ locus h) (hn : 0 < n)
    (e : Equiv.Perm (Fin n)) :
    4 * (∑ z ∈ h.fiber a, cycle e (Lift.radii z)) =
      ((n-1 : ℕ) : ℂ) * (9 * (n-1 : ℕ) * (n-2 : ℕ) + 16) := by
  have eq : 8 * (degree n : ℂ) =
      2^n * ((n-1 : ℕ) : ℂ) * (9 * (n-1 : ℕ) * (n-2 : ℕ) + 16) := by
    exact_mod_cast degree_eq n
  rw [cycle_sum gp ha hn,← mul_div_assoc,div_eq_iff (pow_ne_zero _ two_ne_zero)]
  linear_combination eq

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
