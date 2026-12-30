import Max.Hypotheses.PolyMax.Packing.Component
import Max.Hypotheses.PolyMax.Packing.Rotation.Frame
import Max.Hypotheses.PolyMax.Packing.Rotation.Lines

/-! # Signed local packing by rotation

An orthogonal change of frame leaves the selected balls, their radii
and the field equation invariant. It therefore suffices to count zeros
on the coordinate lines of a single separating frame.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Metric Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Transport a local packing estimate back from an orthogonal frame. -/
theorem LocalBound.of_isometry (R : Space ≃ₗᵢ[ℝ] Space) {C : ℝ}
    (bound : LocalBound (R ∘ p) q C) : LocalBound p q C := by
  classical
  intro Z r sel c s pos sub
  have moved : Selection (R ∘ p) q (Z.image R) (r ∘ R.symm) := by
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨off, root⟩ := sel.root x hx
      refine ⟨fun i => R.injective.ne (off i), ?_⟩
      simpa only [field, weight, Function.comp_apply, R.isometry.dist_eq, map_sum, map_smul,
        map_sub, map_zero] using congrArg R root
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      simpa using sel.pos x hx
    · intro y hy i
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      simpa [R.isometry.dist_eq] using sel.size x hx i
    · intro y hy z hz ne
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hz)
      refine Set.disjoint_left.mpr fun w hw hw' => ?_
      obtain ⟨x, rfl⟩ := R.surjective w
      refine Set.disjoint_left.mp (sel.disjoint hu hv (fun eq => ne (congrArg R eq)))
        (show x ∈ ball u (r u) from ?_) ?_
      · simpa [mem_ball, R.isometry.dist_eq] using hw
      simpa [mem_ball, R.isometry.dist_eq] using hw'
  have inside : ∀ y ∈ Z.image R, ball y ((r ∘ R.symm) y) ⊆ ball (R c) s := by
    intro y hy z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨w, rfl⟩ := R.surjective z
    have hw : w ∈ ball x (r x) := by simpa [mem_ball, R.isometry.dist_eq] using hz
    simpa [mem_ball, R.isometry.dist_eq] using sub x hx hw
  simpa [sum_image R.injective.injOn] using bound _ _ moved (R c) s pos inside

/-- The local bound holds for every nontrivial signed configuration,
including neutral arrays. -/
theorem signed_local [NeZero n] (hp : Function.Injective p)
    (act : ∃ i, q i ≠ 0) :
    LocalBound p q (spatialConstant n) := by
  obtain ⟨R, inj⟩ := Rotation.exists_frame hp
  apply LocalBound.of_isometry R
  let v : Space := WithLp.toLp 2 fun _ : Fin 3 => (1 : ℝ)
  exact local_of_component_lines (Rotation.signed_lines (v := v) act inj
    (fun _ => one_ne_zero))

end
end Max.Hypotheses.PolyMax.Packing
