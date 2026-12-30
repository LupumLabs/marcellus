import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCap
import Max.Hypotheses.PolyMax.Discrete.Dilation

/-! # Motions preserving a complete arc

Translations, changes of scale, orthogonal transformations and
common charge rescaling keep infinitely many roots in every ball
whose interior meets the transported reference point. These inputs
are admissible moving baselines for the conical root count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrbit

open Electrostatics BranchCircleInverse BranchCircleFrame BranchCircleCone
open Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u y z : Space} {ρ a : ℝ}

abbrev Rotation := Space ≃ₗᵢ[ℝ] Space

def change (z : Space) (U : Rotation) (a : ℝ) (y : Space) := z+a • U y

def array (p : Fin n → Space) (q : Fin n → ℝ) (z : Space) (U : Rotation) (a b : ℝ) :
    Data n := (change z U a ∘ p,b • q)

theorem injective (z : Space) (U : Rotation) (pos : 0 < a) :
    Function.Injective (change z U a) := by
  intro x y eq
  exact U.injective ((smul_right_injective Space pos.ne') (add_left_cancel eq))

theorem transport (root : Equilibrium p q y) (z : Space) (U : Rotation)
    (pos : 0 < a) (b : ℝ) :
    Equilibrium (change z U a ∘ p) (b • q) (change z U a y) := by
  refine ⟨fun i => (injective z U pos).ne (root.1 i),?_⟩
  have eq : field (U ∘ p) q (U y) = 0 := by
    simpa only [field,weight,Function.comp_apply,U.isometry.dist_eq,map_sum,map_smul,
      map_sub,map_zero] using congrArg U root.2
  have s := field_dilate (U ∘ p) q (U y) pos b
  rw [eq,smul_zero] at s
  simpa only [change,field,weight,Function.comp_apply,Pi.smul_apply,dist_add_left,
    add_sub_add_left_eq_sub] using s

theorem unsplit (h : Frame p x e u) (root : Equilibrium p q x)
    (zero : BranchCircleField.value p q x = 0) (U : Rotation)
    (pos : 0 < a) (b : ℝ) (near : dist y (change z U a x) < ρ) :
    (roots (array p q z U a b) y ρ).Infinite := by
  let g := change z U a ∘ point x e u
  have c : Continuous g := by unfold g change point bump; fun_prop
  have short : ∀ᶠ t in 𝓝 (0:ℝ), dist y (g t) < ρ :=
    (continuous_const.dist c).continuousAt.eventually
      (gt_mem_nhds (by simpa [g,point,bump] using near))
  obtain ⟨r,rp,sub⟩ := Metric.eventually_nhds_iff.mp short
  have inj : Function.Injective g :=
    (injective z U pos).comp (Function.LeftInverse.injective
      (f := point x e u) (g := BranchChart.height x e) (height h))
  have mp : MapsTo g (Ioo (0:ℝ) (min r (1/8))) (roots (array p q z U a b) y ρ) := by
    intro t ht
    have sm : |t| < min r (1/8) := by rw [abs_of_pos ht.1]; exact ht.2
    have eq := (BranchCircleField.equilibrium h root (lt_min_iff.mp sm).2.le).mpr (.inl zero)
    exact ⟨(sub (by rw [Real.dist_eq,sub_zero]; exact (lt_min_iff.mp sm).1)).le,
      transport eq z U pos b⟩
  exact infinite_of_injOn_mapsTo inj.injOn mp (Ioo_infinite (by positivity))

theorem central (h : Frame p x e u) (root : Equilibrium p q x)
    (zero : BranchCircleField.value p q x = 0) (pos : 0 < ρ) :
    (roots (p,q) x ρ).Infinite := by
  have eq : change 0 (LinearIsometryEquiv.refl ℝ Space) 1 ∘ p = p := by
    funext i
    simp [change]
  simpa [array,eq] using unsplit (y := x) (z := 0) h root zero
    (LinearIsometryEquiv.refl ℝ Space) zero_lt_one 1
    (show dist x (change 0 (LinearIsometryEquiv.refl ℝ Space) 1 x) < ρ by simpa [change])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrbit
