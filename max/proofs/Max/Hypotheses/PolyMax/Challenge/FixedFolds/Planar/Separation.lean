import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Support

/-! # Three distinct sites separate planar conormals -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x y v w : Space}

theorem at_most_two {V : Submodule ℝ Space} (dim : Module.finrank ℝ V = 2)
    (inj : Function.Injective p) (ne : x ≠ y) (nv : v ≠ 0) (nw : w ≠ 0)
    (hx : ∀ i, x ≠ p i) (hy : ∀ i, y ≠ p i) (hv : v ∈ V) (hw : w ∈ V)
    (lx : ∀ i, x-p i ∈ V) (ly : ∀ i, y-p i ∈ V)
    (eq : ∀ i, tidal v (x-p i) = tidal w (y-p i)) : n ≤ 2 := by
  by_cases hn : n = 0
  · omega
  let i : Fin n := ⟨0,by omega⟩
  have he : x-y ∈ V := by
    rw [show x-y = (x-p i)-(y-p i) by abel]
    exact V.sub_mem (lx i) (ly i)
  let E : V := ⟨x-y,he⟩
  let A : V := ⟨v,hv⟩
  let B : V := ⟨w,hw⟩
  let X (j : Fin n) : V := ⟨x-p j,lx j⟩
  have le : Set.range X ⊆ locus E A B := by
    rintro _ ⟨j,rfl⟩
    refine ⟨fun h => sub_ne_zero.mpr (hx j) (Submodule.coe_eq_zero.mpr h),?_,?_⟩
    · intro h
      have g : x-p j-(x-y) = 0 := Submodule.coe_eq_zero.mpr h
      exact sub_ne_zero.mpr (hy j) (by linear_combination (norm := module) g)
    · change tidal v (x-p j) = tidal w (x-p j-(x-y))
      rw [show x-p j-(x-y) = y-p j by abel,eq]
  have ix : Function.Injective X := fun _ _ h =>
    inj (sub_right_inj.mp (show x - p _ = x - p _ from congrArg Subtype.val h))
  obtain ⟨fin,size⟩ := count dim
    (show E ≠ 0 from fun h => (sub_ne_zero.mpr ne) (Submodule.coe_eq_zero.mpr h))
    (show A ≠ 0 from fun h => nv (Submodule.coe_eq_zero.mpr h))
    (show B ≠ 0 from fun h => nw (Submodule.coe_eq_zero.mpr h))
  have h := Set.ncard_le_ncard le fin
  rw [Set.ncard_range_of_injective ix,Nat.card_fin,size] at h
  split at h <;> omega

theorem second (hn : 3 ≤ n) (inj : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (dim : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = 2)
    (unbalanced : ∀ x, Equilibrium p q x → ∑ i, weight p q x i ≠ 0) : Five.Second p q := by
  intro x v y w left right ne c d flat
  have eq := match_of_flat hq left.root.1 right.root.1 flat
  let i : Fin n := ⟨0,by omega⟩
  by_cases hc : c = 0
  · have e := eq i
    rw [Five.scale,Five.scale,hc,zero_smul] at e
    exact ⟨hc,(smul_eq_zero.mp e.symm).resolve_right
      (action_ne (sub_ne_zero.mpr (right.root.1 i)) right.ne)⟩
  have cv := smul_ne_zero hc left.ne
  have dw : d • w ≠ 0 := by
    have e := eq i
    intro h
    rw [h,tidal_eq 0,inner_zero_right,smul_zero,mul_zero,zero_div,zero_smul,sub_self] at e
    exact action_ne (sub_ne_zero.mpr (left.root.1 i)) cv e
  obtain ⟨lx,hv⟩ := supported left (unbalanced _ left.root)
  obtain ⟨ly,hw⟩ := supported right (unbalanced _ right.root)
  have bound := at_most_two dim inj ne cv dw left.root.1 right.root.1
    (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hw) lx ly eq
  omega

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
