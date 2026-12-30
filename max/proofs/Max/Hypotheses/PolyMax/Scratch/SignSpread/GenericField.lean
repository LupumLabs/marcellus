import Max.Hypotheses.PolyMax.Challenge.Folds.Generic
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel

/-! # Regularity for smooth assignments of the strengths

The new strengths may depend arbitrarily and smoothly on all original
strengths. If one new strength is nonzero, varying its site gives full
rank at every off-site observation. Coincident sites, zero strengths
at other labels and zero total strength are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericField

open Challenge Electrostatics Conditioned.WeakSite MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {b : (Fin n → ℝ) → Fin n → ℝ}
variable {a : Path.P n} {x : Space}

theorem onto {q : ℝ} {z : Space} (active : q ≠ 0) (off : z ≠ 0) :
    Function.Surjective (derivative q z) := by
  apply (LinearMap.injective_iff_surjective (f := (derivative q z).toLinearMap)).mp
  intro u v e
  have eq : derivative q z (u-v) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr e)
  have le := derivative_lower q off (u-v)
  rw [eq, norm_zero] at le
  by_contra ne
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have qp := abs_pos.mpr active
  have zp := norm_pos_iff.mpr off
  exact le.not_gt (by positivity)

def force (b : (Fin n → ℝ) → Fin n → ℝ) (z : Path.P n × Space) :=
  field z.1.1 (b z.1.2) z.2

theorem smooth (sm : ContDiff ℝ 1 b) (off : ∀ j, x ≠ a.1 j) :
    ContDiffAt ℝ 1 (force b) (a,x) :=
  Folds.smooth_field (f := fun z : Path.P n × Space => (z.1.1,b z.1.2))
    (contDiffAt_fst.fst.prodMk (sm.contDiffAt.comp _ contDiffAt_fst.snd))
    contDiffAt_snd off

theorem rank (sm : ContDiff ℝ 1 b) (off : ∀ j, x ≠ a.1 j) (live : ∃ i, b a.2 i ≠ 0) :
    Function.Surjective (fderiv ℝ (force b) (a,x)) := by
  obtain ⟨i, active⟩ := live
  let z := x - a.1 i
  let g (v : Space) : Path.P n × Space := ((Function.update a.1 i (x-v),a.2), x)
  have g0 : g z = (a,x) := by simp [g, z]
  have dg : DifferentiableAt ℝ g z := by
    refine DifferentiableAt.prodMk (DifferentiableAt.prodMk (differentiableAt_pi.mpr fun j =>
      ?_) (differentiableAt_const _)) (differentiableAt_const _)
    by_cases eq : j = i
    · simp only [eq, Function.update_self]
      exact (differentiableAt_const _).sub differentiableAt_id
    simp only [Function.update_of_ne eq]
    exact differentiableAt_const _
  let R := ∑ j ∈ Finset.univ.erase i, source (b a.2 j) (x - a.1 j)
  have formula : force b ∘ g = fun v => source (b a.2 i) v + R := by
    funext v
    rw [Function.comp_apply, force, field, ← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
    congr 1
    · simp [g, weight, source]
    apply Finset.sum_congr rfl
    intro j hj
    simp [weight, source, g, Function.update_of_ne (Finset.mem_erase.mp hj).1, dist_eq_norm]
  have d : DifferentiableAt ℝ (force b) (g z) := by
    rw [g0]
    exact (smooth sm off).differentiableAt one_ne_zero
  have nz : z ≠ 0 := sub_ne_zero.mpr (off i)
  have chain := fderiv_comp z d dg
  rw [g0, formula, ((hasFDerivAt_source _ nz).add_const R).fderiv] at chain
  intro y
  obtain ⟨v,hv⟩ := onto active nz y
  exact ⟨fderiv ℝ g z v, (congrArg (fun A : Space →L[ℝ] Space => A v) chain.symm).trans hv⟩

theorem regular (sm : ContDiff ℝ 1 b) :
    ∀ᵐ a : Path.P n ∂volume, (∃ i, b a.2 i ≠ 0) →
      ∀ x, Equilibrium a.1 (b a.2) x → Nondegenerate a.1 (b a.2) x := by
  letI := Folds.volume_haar n
  let U := {z : Path.P n × Space | (∃ i, b z.1.2 i ≠ 0) ∧ ∀ j, z.2 ≠ z.1.1 j}
  have generic := Parametric.ae_regular_joint (F := force b) (U := U) volume
    (fun _ hz => smooth sm hz.2) (fun _ hz _ => rank sm hz.2 hz.1)
  filter_upwards [generic] with a h live x root
  exact ⟨root, h x ⟨live, root.1⟩ root.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericField
