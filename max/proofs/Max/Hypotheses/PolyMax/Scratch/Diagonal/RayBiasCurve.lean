import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleAxis

/-! # Bias height at a transverse singularity

The parameter chosen by the implicit function theorem has unit
spatial tangent. Projection of the second derivative equation to
the kernel computes the acceleration of the required bias.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCurve

open Electrostatics SignSpread.FoldParameter SignSpread.FoldAcceleration
open RayDipoleAxis RayDipoleCritical RayTransverse

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {d : Space} {b : ℝ}

def force (p : Fin n → Space) (q : Fin n → ℝ) (d : Space) (z : X) :=
  field p q z.2 - z.1 • d

theorem smooth (off : ∀ i, (0:Space) ≠ p i) (q : Fin n → ℝ) (d : Space) (b : ℝ) :
    ContDiffAt ℝ 2 (force p q d) (b,0) := by
  have s : ContDiffAt ℝ 2 (field p q) 0 := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (off i)).pow 3)
      (pow_ne_zero 3 (dist_ne_zero.mpr (off i)))).smul (contDiffAt_id.sub contDiffAt_const)
  exact (s.comp (b,0) contDiffAt_snd).sub (contDiffAt_fst.smul contDiffAt_const)

theorem differential {z : X} (off : ∀ i, z.2 ≠ p i) (q : Fin n → ℝ) (d : Space) (v : X) :
    fderiv ℝ (force p q d) z v = fderiv ℝ (field p q) z.2 v.2 - v.1 • d := by
  have h := ((hasStrictFDerivAt_field (q := q) off).hasFDerivAt.comp z hasFDerivAt_snd).sub
    (hasFDerivAt_fst.smul_const d)
  rw [force_def,h.fderiv,fderiv_field off]
  rfl
where
  force_def : force p q d = (field p q ∘ Prod.snd) - fun z : X => z.1 • d := rfl

theorem parametrized (off : ∀ i, (0:Space) ≠ p i) (base : field p q 0 = b • d)
    (h : Transverse p q d 0) (null : fderiv ℝ (field p q) 0 axis = 0) :
    ∃ A γ, Chart (force p q d) (b,0) axis A γ := by
  apply curve (smooth off q d b) (sub_eq_zero.mpr base) _ (by rw [unit,one_pow])
  · rw [differential off]
    simpa using null
  obtain ⟨L,_,surj⟩ := h
  intro y
  obtain ⟨v,rfl⟩ := surj y
  refine ⟨(-L v,v),?_⟩
  rw [differential off]
  change _ - (-L v) • d = _
  rw [neg_smul,sub_neg_eq_add]
  rfl

theorem height {A : X →L[ℝ] ℝ} {γ : ℝ → X}
    (off : ∀ i, (0:Space) ≠ p i) (flat : ∀ v, fderiv ℝ (field p q) 0 v 2 = 0)
    (h : Chart (force p q d) (b,0) axis A γ) :
    deriv (deriv (Prod.fst ∘ γ)) (A (b,0)) * d 2 =
      (fderiv ℝ (fderiv ℝ (field p q)) 0 axis axis) 2 := by
  have sm := smooth off q d b
  have eq := chain h sm
  have same : fderiv ℝ (fun y => force p q d (b,y)) = fderiv ℝ (field p q) :=
    funext fun _ => fderiv_sub_const (f := field p q) (b • d)
  rw [spatial sm,same,differential off] at eq
  have r := congrArg (fun v : Space => v 2) eq
  have v := coordinate h.smooth (ContinuousLinearMap.fst ℝ ℝ Space)
  change deriv (deriv (Prod.fst ∘ γ)) _ = (acc γ _).1 at v
  rw [v]
  simp [flat] at r
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCurve
