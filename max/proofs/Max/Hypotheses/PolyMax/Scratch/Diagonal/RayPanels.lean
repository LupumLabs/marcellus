import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAngle

/-! # Almost every positive bias ray is transverse

The ordinary two-dimensional Sard theorem on each chart handles all
nongeneric events, including arbitrary singular strata. Transversality
is sufficient to bound the number of incoming regular starts by two.
No simplicity assumption on any critical point is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPanels

open Electrostatics RaySurface RayAtlas RayAngle Set Filter Topology MeasureTheory
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

scoped instance haar : (volume : Measure Plane).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def params {S : Set Space} (A : Atlas S) (j : ℕ) := A.proj j '' A.piece j

theorem represented {S : Set Space} (A : Atlas S) (j : ℕ) (y : Plane)
    (hy : y ∈ params A j) :
    A.param j y ∈ A.piece j ∧ A.proj j (A.param j y) = y ∧
      ContDiffAt ℝ 1 (A.param j) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [(A.charts j).inverse x hx]
  exact ⟨hx,rfl,(A.charts j).smooth x hx⟩

def view (A : Atlas (Domain p q)) (j : ℕ) := plot p q (A.param j)

theorem chart (A : Atlas (Domain p q)) (j : ℕ) (y : Plane) (hy : y ∈ params A j) :
    ContDiffAt ℝ 1 (view A j) y :=
  smooth (A.sub j (represented A j y hy).1) (represented A j y hy).2.2

def Regular (F : Plane → Plane) (D : Set Plane) (a : Plane) :=
  ∀ y ∈ D, F y = a → (fderiv ℝ F y).det ≠ 0

theorem sard {F : Plane → Plane} {D : Set Plane}
    (h : ∀ y ∈ D, ContDiffAt ℝ 1 F y) :
    ∀ᵐ a : Plane ∂volume, Regular F D a := by
  let B := {y ∈ D | (fderiv ℝ F y).det = 0}
  have null : volume (F '' B) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ F) volume
      (fun y hy => ((h y hy.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hy => hy.2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with a ha
  exact fun y hy eq bad => ha ⟨y,⟨hy,bad⟩,eq⟩

theorem generic (A : Atlas (Domain p q)) :
    ∀ᵐ a : Plane ∂volume, RayDirection.Good p q (dir a) := by
  filter_upwards [ae_all_iff.mpr fun j => sard (chart A j)] with a regular
  intro x hx
  obtain ⟨h,rfl⟩ := position.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.cover.symm ▸ h)
  have eq := (A.charts j).inverse x hj
  have reg := regular j (A.proj j x) (mem_image_of_mem _ hj) (by
    simp only [view,plot,Function.comp_apply,eq])
  have hv := transverse (show A.param j (A.proj j x) ∈ Domain p q by rwa [eq])
    ((A.charts j).smooth x hj) reg
  simpa only [plot,Function.comp_apply,eq] using hv

/-- The selected sample is fixed before the direction is drawn. -/
theorem reachable (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (s : Level.Sample p q 0 z) :
    ∀ᵐ a : Plane ∂volume, ∃ P : Finset Space, m ≤ n + 2 * P.card ∧
      ∀ x ∈ P, RayDirection.Accessible (dir a) s x := by
  obtain ⟨A⟩ := exists_atlas hp hq i
  filter_upwards [generic A] with a good
  exact RayDirection.count hp hq s (live a) (fun _ e => good _ (RayDirection.on_ray e))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPanels
