import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPopulation
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

/-! # Two explicit obstructions to the population estimate

All but C n (L+W+1)^3 equilibria have either a small full derivative
or a weak eigenvector with both resolved transverse directions and a
small cubic moment. Every component containing three roots at the
specified precision consists, at its equilibria, entirely of these
two kinds. This conclusion does not require a regular array.

An estimate on the remaining exceptional population is open. The two
classes are allowed to overlap.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchDichotomy

open Electrostatics Conditioned BranchCount BranchPhysical BranchEigen BranchCone BranchMoment
open BranchSpectrum Set

set_option autoImplicit false
noncomputable section

variable {n L W j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- A weak eigenaxis with transverse gain and small directional third derivative of potential. -/
def CubicSmall (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L W : ℕ) : Prop :=
  ∃ e, Axis p q x e ∧ Weak p q x e (L+2*W+31) ∧ Transverse p q x e L ∧
    (2:ℝ)^W * (SplitScale.gap p x * |moment p q x e e|) < slope p q x

/-- The two remaining kinds of observation. -/
def Exceptional (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L W : ℕ) : Prop :=
  Flat p q x L ∨ CubicSmall p q x L W

theorem either (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (L W : ℕ) :
    Protected p q x L W ∨ Exceptional p q x L W := by
  rcases alternative root.1 q L with flat | ⟨e,ax,t⟩
  · exact Or.inr (.inl flat)
  by_cases weak : Weak p q x e (L+2*W+31)
  · rcases lt_or_ge ((2:ℝ)^W * (SplitScale.gap p x * |moment p q x e e|))
        (slope p q x) with small | big
    · exact Or.inr (.inr ⟨e,ax,weak,t,small⟩)
    exact Or.inl ⟨root,.inr ⟨e,weak,t,big⟩⟩
  exact Or.inl ⟨root,.inl (BranchEigen.gain (M := L+2*W+31) live root.1 ax t (by omega) weak)⟩

theorem triple (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (fine : 2*L+4*W+86 ≤ 2^j) (high : 2 < (cluster p q x j).encard) :
    Exceptional p q x L W :=
  (either live root L W).resolve_left fun h => high.not_ge (BranchEigen.count live h fine)

/-- The part of the physical population outside both exceptional classes. -/
theorem ordinary :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ L W : ℕ,
      {x | Equilibrium p q x ∧ ¬ Exceptional p q x L W}.encard ≤
        ↑(C*n * (L+W+1)^3 : ℕ) := by
  obtain ⟨C,bd⟩ := BranchPopulation.protected_bound
  refine ⟨C,?_⟩
  intro n _ p q live L W
  exact (encard_le_encard fun _ hx => (either live hx.1 L W).resolve_right hx.2).trans
    (bd p live L W)

/-- Reduction to the exceptional population, with only polynomial overhead. -/
theorem reduction :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ L W : ℕ, (roots p q).encard ≤
        ↑(C*n * (L+W+1)^3 : ℕ) + {x | Equilibrium p q x ∧ Exceptional p q x L W}.encard := by
  obtain ⟨C,bd⟩ := ordinary
  refine ⟨C,?_⟩
  intro n _ p q live L W
  have sub : roots p q ⊆ {x | Equilibrium p q x ∧ ¬ Exceptional p q x L W} ∪
      {x | Equilibrium p q x ∧ Exceptional p q x L W} := by
    intro x hx
    exact (em (Exceptional p q x L W)).elim (fun h => .inr ⟨hx,h⟩) (fun h => .inl ⟨hx,h⟩)
  exact (encard_le_encard sub).trans ((encard_union_le _ _).trans (add_le_add_left
    (bd p live L W) _))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchDichotomy
