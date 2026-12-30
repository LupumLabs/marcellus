import Max.Hypotheses.PolyMax.Bidegree.Interpolation
import Max.Hypotheses.PolyMax.Bidegree.Pair
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Interpolation from a positive diagonal kernel

A relation among the evaluations annihilates every separated term
on one side or the other. Pairing the relation with itself then forces
each coefficient to vanish. No regularity of the other roots is needed.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Finset

set_option autoImplicit false
noncomputable section

variable {α β : Type} {J : Type*} [Fintype J] {x : J → Point α β}
    {cost total d : Degree} {K : Point α β → Point α β → ℝ}

private theorem onto (h : ∀ c : J → ℝ, (∀ f ∈ level α β d, ∑ i, c i * f (x i) = 0) → c = 0) :
    Interpolates x d := by
  classical
  rw [Interpolates,← LinearMap.dualMap_injective_iff,injective_iff_map_eq_zero]
  intro L hL
  let c (i : J) := L (Pi.single i 1)
  have expand (y : J → ℝ) : L y = ∑ i, c i * y i := by
    have eq : y = ∑ i, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp [sum_apply,Pi.single_apply]
    conv => lhs; rw [eq,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hc : c = 0 := by
    refine h _ fun f hf => ?_
    have eq : L (eval x f) = 0 := DFunLike.congr_fun hL ⟨f,hf⟩
    exact (expand (eval x f)).symm.trans eq
  ext y
  simp [expand,hc]

private theorem paired (h : PairBound cost total K)
    (split : ∀ a b : Degree, a + b + cost ≤ total → a ≤ d ∨ b ≤ d)
    (c : J → ℝ) (rel : ∀ f ∈ level α β d, ∑ i, c i * f (x i) = 0) :
    ∑ i, ∑ j, c i * c j * K (x i) (x j) = 0 := by
  induction h with
  | zero => simp
  | add _ _ ha hb =>
    simp only [Pi.add_apply,mul_add,sum_add_distrib,ha,hb,zero_add]
  | @pure a b f g hf hg le =>
    calc
      _ = (∑ i, c i * f (x i)) * ∑ j, c j * g (x j) := by
        rw [sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ac_rfl
      _ = 0 := by
        rcases split _ _ le with l|r
        · rw [rel f (mono l hf),zero_mul]
        · rw [rel g (mono r hg),mul_zero]

/-- Any degree cut hitting at least one factor of every term suffices. -/
theorem PairBound.interpolates (h : PairBound cost total K)
    (split : ∀ a b : Degree, a + b + cost ≤ total → a ≤ d ∨ b ≤ d)
    (off : ∀ i j, i ≠ j → K (x i) (x j) = 0)
    (pos : ∀ i, 0 < K (x i) (x i)) : Interpolates x d := by
  classical
  refine onto fun c rel => ?_
  have diag : ∑ i, (c i)^2 * K (x i) (x i) = 0 := by
    refine Eq.trans ?_ (paired h split c rel)
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i _ (by simp),sq]
    exact fun j _ ne => by rw [off _ _ (Ne.symm ne),mul_zero]
  have h0 := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (sq_nonneg (c i)) (pos i).le)).mp diag
  exact funext fun i => sq_eq_zero_iff.mp ((mul_eq_zero.mp (h0 i (mem_univ i))).resolve_right
    (pos i).ne')

end
end Max.Hypotheses.PolyMax.Bidegree
