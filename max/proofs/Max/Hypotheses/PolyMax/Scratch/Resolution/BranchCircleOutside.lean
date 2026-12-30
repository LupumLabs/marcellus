import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSpan
import Max.Hypotheses.PolyMax.Offplane.Four
import Max.Hypotheses.PolyMax.Offplane.Five

/-! # Small arrays with isolated roots off the affine span

An isolated point off the affine span forces the span to be a plane,
and the sites cannot be on a common circle. This removes the circle
exception from the four- and five-site bounds for isolated roots.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOutside

open Electrostatics AffineSubspace EuclideanGeometry Set
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem plane [NeZero n] (out : x ∉ affineSpan ℝ (range p)) : Coplanar ℝ (range p) := by
  have low : vectorSpan ℝ (range p) ≠ ⊤ := by
    intro eq
    apply out
    rw [← vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ (mem_range_self 0)) x,
      direction_affineSpan,eq]
    exact Submodule.mem_top
  have dim := Submodule.finrank_lt low
  rw [finrank_euclideanSpace_fin] at dim
  exact coplanar_iff_finrank_le_two.mpr (by omega)

theorem beyond [NeZero n] (nc : ¬Collinear ℝ (range p))
    (out : x ∉ affineSpan ℝ (range p)) : ¬Coplanar ℝ (insert x (range p)) := by
  intro planar
  rw [collinear_iff_finrank_le_one] at nc
  rw [coplanar_iff_finrank_le_two] at planar
  have eq := Submodule.eq_of_le_of_finrank_le
    (vectorSpan_mono ℝ (subset_insert x (range p))) (by omega)
  apply out
  rw [← vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ (mem_range_self 0)) x,
    direction_affineSpan,eq]
  exact vsub_mem_vectorSpan ℝ (mem_insert _ _) (mem_insert_of_mem _ (mem_range_self 0))

theorem reduce [NeZero n] {m : ℕ∞}
    (h : Coplanar ℝ (range p) → ¬Collinear ℝ (range p) → ¬Concyclic (range p) →
      (Offplane.outside p q).encard ≤ m) :
    (Challenge.outside q p ∩ isolatedLocus p q).encard ≤ m := by
  rw [Challenge.outside_eq]
  rcases eq_empty_or_nonempty ({x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (range p)} ∩
      isolatedLocus p q) with empty|⟨x,hx,iso⟩
  · simp [empty]
  have line : ¬Collinear ℝ (range p) := fun z => hx.2 (Axial.isolated_on_span z iso)
  have circle : ¬Concyclic (range p) := fun z => hx.2 (BranchCircleSpan.on_span z.1 iso)
  refine le_trans (encard_mono ?_) (h (plane hx.2) line circle)
  exact fun _ hy => ⟨Challenge.mem_iff.mpr hy.1.1,beyond line hy.1.2⟩

theorem four {p : Fin 4 → Space} {q : Fin 4 → ℝ} (nz : ∀ j, q j ≠ 0) :
    (Challenge.outside q p ∩ isolatedLocus p q).encard ≤ 2 :=
  reduce (Offplane.four_bound nz)

theorem five {p : Fin 5 → Space} {q : Fin 5 → ℝ} (nz : ∀ j, q j ≠ 0)
    (three : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬Collinear ℝ {p i, p j, p l}) :
    (Challenge.outside q p ∩ isolatedLocus p q).encard ≤ 8 :=
  reduce (fun h _ => Offplane.five_bound nz h three)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOutside
