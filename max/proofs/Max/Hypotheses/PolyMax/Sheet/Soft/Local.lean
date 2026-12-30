import Max.Hypotheses.PolyMax.Sheet.Soft.Basic
import Max.Hypotheses.PolyMax.Persistence
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Simple zeros and changes of scale -/

namespace Max.Hypotheses.PolyMax.Sheet.Soft

open Electrostatics Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {t : ℝ}

/-- Simplicity refers to the spatial derivative at the given parameter. -/
def Simple (F : Space → Space) (x : Space) : Prop :=
  F x = 0 ∧ Function.Bijective (fderiv ℝ F x)

theorem quotient {f g : ℝ × Space → ℝ} {z : ℝ × Space}
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z) (pos : 0 < g z) :
    ContDiffAt ℝ 1 (fun z => f z / Real.sqrt (g z) ^ 3) z :=
  hf.div ((hg.sqrt pos.ne').pow 3) (pow_ne_zero _ (Real.sqrt_pos.mpr pos).ne')

theorem smooth_square (p : Fin n → Space) (i : Fin n) {z : ℝ × Space} :
    ContDiffAt ℝ 1 (fun u : ℝ × Space => square p u.1 u.2 i) z := by
  simp only [square,dist_eq_norm]
  exact ((contDiffAt_snd.sub contDiffAt_const).norm_sq ℝ).add (contDiffAt_fst.pow 2)

/-- Joint smoothness holds off the old poles at zero parameter, and
at every position at a nonzero parameter. -/
theorem smooth (q : Fin n → ℝ) (j : Fin n) (pos : ∀ i, 0 < square p t x i) :
    ContDiffAt ℝ 1 (Function.uncurry (soft p q j)) (t,x) := by
  unfold Function.uncurry soft
  apply ContDiffAt.sub
  · refine ContDiffAt.sum fun i _ => ?_
    have sm := quotient (z := (t,x)) (f := fun _ => q i) contDiffAt_const
      (smooth_square p i) (pos i)
    exact sm.smul (contDiffAt_snd.sub contDiffAt_const)
  have num : ContDiffAt ℝ 1 (fun u : ℝ × Space => u.1 * ‖u.2 - p j‖ ^ 2) (t,x) :=
    contDiffAt_fst.mul ((contDiffAt_snd.sub contDiffAt_const).norm_sq ℝ)
  exact (quotient num (smooth_square p j) (pos j)).smul contDiffAt_const

theorem differentiable (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (ht : t ≠ 0) (x : Space) : DifferentiableAt ℝ (soft p q j t) x := by
  have h := smooth q j (square_pos p ht x)
  exact (h.comp (f := fun y => (t,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

/-- A simple zero of a rescaled field gives a simple zero of the
original one. Surjectivity transfers through either scalar change. -/
theorem Simple.transfer {F G : Space → Space} {a r : ℝ} {u v : Space}
    (root : Simple G v) (ha : a ≠ 0) (eq : ∀ y, G y = a • F (u + r • y))
    (smooth : DifferentiableAt ℝ F (u + r • v)) : Simple F (u + r • v) := by
  obtain ⟨zero,_,onto⟩ := root
  rw [eq,smul_eq_zero_iff_right ha] at zero
  have h := ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul r).const_add u
  have d := (smooth.hasFDerivAt.comp v h).const_smul a
  have surj : Function.Surjective (fderiv ℝ F (u + r • v)) := by
    intro y
    obtain ⟨z,hz⟩ := onto (a • y)
    rw [show G = a • (F ∘ (fun x => u + (r • (id : Space → Space)) x)) from funext eq,
      d.fderiv] at hz
    exact ⟨r • z, smul_right_injective Space ha hz⟩
  exact ⟨zero, LinearMap.injective_iff_surjective.mpr surj,surj⟩

/-- Every simple physical equilibrium continues on the softened family. -/
theorem original (j : Fin n) (reg : Nondegenerate p q x) :
    ∃ g : ℝ → Space, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Simple (soft p q j t) (g t) := by
  have pos (i) : 0 < square p 0 x i := by
    simpa [square] using sq_pos_of_ne_zero (dist_ne_zero.mpr (reg.1.1 i))
  obtain ⟨g,base,cont,roots⟩ := JetPersistence.persistence_at (smooth q j pos)
    (by rw [soft_zero]; exact reg.1.2) (by rw [soft_zero]; exact reg.2)
  exact ⟨g,base,cont,roots.filter_mono nhdsWithin_le_nhds⟩

end
end Max.Hypotheses.PolyMax.Sheet.Soft
