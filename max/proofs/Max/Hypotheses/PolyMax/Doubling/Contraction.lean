import Max.Hypotheses.PolyMax.JetMoments
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Real components of contracted Coulomb jets

Differentiating the potential contraction in the direction `-b` gives
the contraction of the field projected on any fixed real direction `b`.
This is distinct from contracting the output with the input null vector.
-/

namespace Max.Hypotheses.PolyMax.NullDirection

open Complex Electrostatics Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable (z : NullDirection) {ι : Type*} [Fintype ι] {p : ι → Space} {x : Space}

private theorem commute {f : Space → ℂ} (hf : ContDiffAt ℝ ∞ f x) (b : Space) :
    fderiv ℝ (fun y => fderiv ℝ f y z.u + I * fderiv ℝ f y z.v) x b =
      fderiv ℝ (fun y => fderiv ℝ f y b) x z.u +
        I * fderiv ℝ (fun y => fderiv ℝ f y b) x z.v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by
      exact WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) + 1 ≤ ⊤))).differentiableAt one_ne_zero
  have axis (u : Space) : DifferentiableAt ℝ (fun y => fderiv ℝ f y u) x :=
    hd.clm_apply (differentiableAt_const _)
  have symm := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [fderiv_fun_add (axis z.u) ((axis z.v).const_mul I), fderiv_const_mul (axis z.v)]
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply, add_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [symm b z.u, symm b z.v]

private theorem smooth_potential (q : ι → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ ∞ (Kelvin.potential p q) x := by
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
    (dist_ne_zero.mpr (away i))

private theorem smooth_force (q : ι → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ ∞ (field p q) x := by
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow 3)
    (pow_ne_zero 3 (dist_ne_zero.mpr (away i)))).smul (contDiffAt_id.sub contDiffAt_const)

/-- Contract the inputs in the null direction but project the output
onto an independently specified real vector. -/
def realComponent (b : Space) : Space →L[ℝ] ℂ := ofRealCLM.comp (innerSL ℝ b)

/-- A derivative of the contracted potential, expressed in physical jets. -/
theorem contract_component (away : ∀ i, x ≠ p i) (q : ι → ℝ) (b : Space) (k : ℕ) :
    z.contract (realComponent b) k (iteratedFDeriv ℝ k (field p q) x) =
      fderiv ℝ (z.contract ofRealCLM k ∘ iteratedFDeriv ℝ k (Kelvin.potential p q)) x (-b) := by
  induction k generalizing x with
  | zero =>
    rw [z.contract_zero, show z.contract ofRealCLM 0 ∘
        iteratedFDeriv ℝ 0 (Kelvin.potential p q) = ofRealCLM ∘ Kelvin.potential p q from
      funext fun y => z.contract_zero _ _ y,
      fderiv_comp x ofRealCLM.differentiableAt ((smooth_potential q away).differentiableAt
        (by simp)), ofRealCLM.fderiv, fderiv_kelvin_potential away]
    simp [realComponent,real_inner_comm b]
  | succ k ih =>
    let g := z.contract ofRealCLM k ∘ iteratedFDeriv ℝ k (Kelvin.potential p q)
    have smooth : ContDiffAt ℝ ∞ g x := (z.contract ofRealCLM k).contDiff.contDiffAt.comp x
      ((smooth_potential q away).iteratedFDeriv_right (by
        exact WithTop.coe_le_coe.mpr (le_top : (⊤ : ℕ∞) + k ≤ ⊤)))
    have near : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (away i)
    have hv : z.contract ofRealCLM (k+1) ∘ iteratedFDeriv ℝ (k+1) (Kelvin.potential p q) =ᶠ[𝓝 x]
        fun y => fderiv ℝ g y z.u + I * fderiv ℝ g y z.v :=
      near.mono fun _ hy => z.contract_succ _ (smooth_potential q hy) _
    have he : z.contract (realComponent b) k ∘ iteratedFDeriv ℝ k (field p q) =ᶠ[𝓝 x]
        fun y => fderiv ℝ g y (-b) := near.mono fun _ hy => ih hy
    rw [z.contract_succ _ (smooth_force q away), he.fderiv_eq, hv.fderiv_eq, z.commute smooth]

end
end Max.Hypotheses.PolyMax.NullDirection
