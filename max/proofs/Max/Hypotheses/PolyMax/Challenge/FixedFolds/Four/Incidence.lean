import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Moments
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Plane

/-! # Two sites in the plane and two outside it -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x y v w : Space} {c : ℝ}

private theorem two_out {f : Fin 4 → Space} {V : Submodule ℝ Space}
    (sum : ∑ i, f i ∈ V) (outside : ∃ i, f i ∉ V) :
    ∃ i j, i ≠ j ∧ f i ∉ V ∧ f j ∉ V := by
  obtain ⟨i,hi⟩ := outside
  by_contra! bad
  apply hi
  have rest : ∑ j ∈ Finset.univ.erase i, f j ∈ V :=
    V.sum_mem fun j hj => bad i j (Finset.mem_erase.mp hj).1.symm hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at sum
  simpa using V.sub_mem sum rest

theorem two_outside (aff : AffineIndependent ℝ p) (hq : ∀ i, q i ≠ 0)
    (left : Equilibrium p q x) {V : Submodule ℝ Space} (dim : Module.finrank ℝ V = 2) :
    ∃ i j, i ≠ j ∧ x-p i ∉ V ∧ x-p j ∉ V := by
  have outside : ∃ i, x-p i ∉ V := by
    by_contra! bad
    rw [full aff bad,finrank_top] at dim
    norm_num [Space] at dim
  have eq (i) : weight p q x i • (x-p i) ∈ V ↔ x-p i ∈ V :=
    V.smul_mem_iff (div_ne_zero (hq i) (pow_ne_zero 3 (dist_ne_zero.mpr (left.1 i))))
  have sum : ∑ i, weight p q x i • (x-p i) ∈ V := by
    change field p q x ∈ V
    rw [left.2]
    exact V.zero_mem
  obtain ⟨i,j,ne,a,b⟩ := two_out sum (by simpa only [eq] using outside)
  exact ⟨i,j,ne,(eq i).not.mp a,(eq j).not.mp b⟩

private theorem total (left : Equilibrium p q x) (right : Equilibrium p q y) (c : ℝ) :
    ∑ i, (weight p q x i * (r (x-p i) (y-p i)-c)) • (y-p i) =
      ((∑ i, weight p q x i)*c) • (x-y) := by
  calc
    _ = ∑ i, (weight p q y i • (y-p i) - c • (weight p q x i • (x-p i)) +
        weight p q x i • (c • (x-y))) := Finset.sum_congr rfl fun i _ => by
      rw [weight_ratio left right]
      module
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.sum_smul]
      change field p q y - c • field p q x + _ = _
      rw [left.2,right.2,smul_zero,sub_zero,zero_add,mul_smul]

theorem two_inside {X Y : Space} (aff : AffineIndependent ℝ p) (hq : ∀ i, q i ≠ 0)
    (left : Equilibrium p q x) (right : Equilibrium p q y)
    (exc : Exceptional (x-y) v w X Y) (out : w ∉ ℝ ∙ (x-y))
    (loc : ∀ i, Site (x-y) v w (x-p i) (y-p i)) :
    ∃ i j, i ≠ j ∧ r (x-p i) (y-p i) ≠ r X Y ∧ r (x-p j) (y-p j) ≠ r X Y := by
  let V := ℝ ∙ (x-y)
  let f (i) := (weight p q x i * (r (x-p i) (y-p i)-r X Y)) • (y-p i)
  have sum : ∑ i, f i = ((∑ i, weight p q x i)*r X Y) • (x-y) := total left right _
  have nz : ∑ i, f i ≠ 0 := by
    rw [sum]
    exact smul_ne_zero (mul_ne_zero (Planar.imbalance aff hq left) exc.rp.ne') exc.ne
  have same (i) : f i ∉ V ↔ r (x-p i) (y-p i) ≠ r X Y := by
    constructor
    · intro h eq
      exact h (by simp [f,eq])
    · intro h
      have ne : weight p q x i ≠ 0 := div_ne_zero (hq i)
        (pow_ne_zero _ (dist_ne_zero.mpr (left.1 i)))
      exact (V.smul_mem_iff (mul_ne_zero ne (sub_ne_zero.mpr h))).not.mpr
        (exc.off_axis out (loc i) h)
  have exists_out : ∃ i, f i ∉ V := by
    by_contra! bad
    apply nz
    exact Finset.sum_eq_zero fun i _ => by simp [f,not_not.mp (mt (same i).mpr (not_not.mpr (bad i)))]
  have mem : ∑ i, f i ∈ V := by rw [sum]; exact V.smul_mem _ (Submodule.mem_span_singleton_self _)
  obtain ⟨i,j,ne,a,b⟩ := two_out mem exists_out
  exact ⟨i,j,ne,(same i).mp a,(same j).mp b⟩

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
