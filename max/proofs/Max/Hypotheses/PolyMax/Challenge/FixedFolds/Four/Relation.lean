import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Resultant

/-! # An integral interpolation test for four points -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

variable {R S : Type}

def relation [CommRing R] (x y : Fin 4 → R) (i : Fin 4) :=
  (x i-x 1)*(x i-x 2)*(x 1-x 2)*y 0 -
  (x i-x 0)*(x i-x 2)*(x 0-x 2)*y 1 +
  (x i-x 0)*(x i-x 1)*(x 0-x 1)*y 2 -
  (x 0-x 1)*(x 0-x 2)*(x 1-x 2)*y i

theorem map_relation [CommRing R] [CommRing S] (σ : R →+* S) (x y : Fin 4 → R) (i : Fin 4) :
    σ (relation x y i) = relation (σ ∘ x) (σ ∘ y) i := by simp [relation]

theorem vanish [CommRing R] [IsDomain R] {x y w : Fin 4 → R} (nz : ∀ i, w i ≠ 0)
    (e₀ : ∑ i, w i = 0) (e₁ : ∑ i, w i * x i = 0)
    (e₂ : ∑ i, w i * (x i)^2 = 0) (ey : ∑ i, w i * y i = 0) :
    ∀ i, relation x y i = 0 := by
  have aux (a b : R) : ∑ i, w i * (x i - a)*(x i - b) = 0 := by
    calc
      _ = ∑ i, (w i * (x i)^2 - w i*x i*(a+b)+w i*(a*b)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
        ← Finset.sum_mul,e₀,e₁,e₂]; ring
  have sum : ∑ i, w i * relation x y i = 0 := by
    calc
      _ = ∑ i,
        (w i * (x i-x 1)*(x i-x 2)*((x 1-x 2)*y 0) -
        w i * (x i-x 0)*(x i-x 2)*((x 0-x 2)*y 1) +
        w i * (x i-x 0)*(x i-x 1)*((x 0-x 1)*y 2) -
        w i * y i * ((x 0-x 1)*(x 0-x 2)*(x 1-x 2))) :=
          Finset.sum_congr rfl fun _ _ => by unfold relation; ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,aux,aux,aux,ey]
        ring
  have three (j : Fin 4) (hj : j ≠ 3) : relation x y j = 0 := by
    have cases : ∀ i : Fin 4, i ≠ 3 → i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases j hj with rfl|rfl|rfl <;> unfold relation <;> ring
  intro i
  by_cases eq : i = 3
  · subst i
    rw [Finset.sum_eq_single 3 (fun j _ hj => by rw [three j hj,mul_zero]) (by simp)] at sum
    exact (mul_eq_zero.mp sum).resolve_left (nz 3)
  exact three i eq

theorem interpolation [Field R] {x y : Fin 4 → R} (ix : Function.Injective x)
    (eq : ∀ i, relation x y i = 0) :
    ∃ a b c : R, ∀ i, y i = a*x i^2+b*x i+c := by
  let D := (x 0-x 1)*(x 0-x 2)*(x 1-x 2)
  have nz : D ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (ix.ne (by decide))) (sub_ne_zero.mpr (ix.ne (by decide))))
    (sub_ne_zero.mpr (ix.ne (by decide)))
  let c₀ := (x 1-x 2)*y 0
  let c₁ := -(x 0-x 2)*y 1
  let c₂ := (x 0-x 1)*y 2
  refine ⟨(c₀+c₁+c₂)/D,(-c₀*(x 1+x 2)-c₁*(x 0+x 2)-c₂*(x 0+x 1))/D,
    (c₀*x 1*x 2+c₁*x 0*x 2+c₂*x 0*x 1)/D,?_⟩
  intro i
  have e := eq i
  unfold relation at e
  field_simp
  unfold c₀ c₁ c₂ D
  linear_combination -e

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
