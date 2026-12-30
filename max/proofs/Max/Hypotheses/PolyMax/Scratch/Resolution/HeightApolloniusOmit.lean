import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusHilbert

/-! # Three bivariate relations from one low-rank degree

A spatial polynomial of degree ≤N is mapped to its sample and to
one prescribed partial derivative. If the sample rank falls below
the number of degree-N homogeneous monomials, the map cannot be
injective. This works simultaneously for each omitted coordinate,
without any generic projection argument.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOmit

open HeightApolloniusJet HeightApolloniusDimension HeightApolloniusHilbert
open MvPolynomial Module

set_option autoImplicit false
noncomputable section

variable {α : Type*} {y : α → Point} {P Q : Poly} {N d : ℕ}

def Thin (y : α → Point) (N : ℕ) :=
  finrank ℝ (Low N) + HeightApolloniusHilbert.rank y (N+1) < finrank ℝ (Low (N+1))

def partialMap (k : Fin 3) (N : ℕ) : Low (N+1) →ₗ[ℝ] Low N where
  toFun A := ⟨pderiv k A.val,(mem_restrictTotalDegree ..).mpr (by
    by_cases h : pderiv k A.val = 0
    · simp [h]
    exact Nat.le_of_succ_le_succ ((HarmonicForm.partial_degree h).trans
      ((mem_restrictTotalDegree ..).mp A.property)))⟩
  map_add' A B := Subtype.ext (map_add (pderiv k) A.val B.val)
  map_smul' r A := Subtype.ext ((pderiv k).map_smul r A.val)

theorem omit_coord (low : Thin y N) (k : Fin 3) :
    ∃ A : Poly, A ≠ 0 ∧ A.totalDegree ≤ N+1 ∧ pderiv k A = 0 ∧
      ∀ x, eval (y x) A = 0 := by
  let T := values y (N+1)
  let F := (partialMap k N).prod T.rangeRestrict
  have bad : ¬Function.Injective F := by
    intro inj
    have h := LinearMap.finrank_le_finrank_of_injective inj
    rw [finrank_prod] at h
    exact low.not_ge h
  obtain ⟨A,B,eq,ne⟩ := Function.not_injective_iff.mp bad
  have gone := (map_sub F A B).trans (sub_eq_zero.mpr eq)
  refine ⟨(A-B).val,fun h => ne (sub_eq_zero.mp (Subtype.ext h)),
    (mem_restrictTotalDegree ..).mp (A-B).property,?_,?_⟩
  · exact congrArg Subtype.val (congrArg Prod.fst gone)
  exact congrFun (congrArg Subtype.val (congrArg Prod.snd gone))

theorem low_rank (h : HeightApolloniusHilbert.rank y (2*d+1) ≤ d*(2*d+1+2)) :
    Thin y (2*d) := lt_of_le_of_lt (Nat.add_le_add_left h _) (drop d)

theorem thin (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (a : ∀ x, eval (y x) P = 0) (b : ∀ x, eval (y x) Q = 0) :
    Thin y (2*d^2) := by
  apply low_rank
  have le : P.totalDegree + Q.totalDegree ≤ 2*d^2+1 := by nlinarith
  exact (growth hp hq cop a b le).trans (Nat.mul_le_mul_right _ (by
    rw [sq]
    exact Nat.mul_le_mul dp dq))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOmit
