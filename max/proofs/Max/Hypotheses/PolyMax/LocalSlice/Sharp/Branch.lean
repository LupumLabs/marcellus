import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Transfer

/-! # Each regular branch stays on the reflection plane -/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Filter Topology Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ}

private theorem mirror_sub (x y : Space) : mirror x - mirror y = mirror (x-y) := by
  ext j
  fin_cases j <;> simp [mirror]
  ring

private theorem mirror_dist (x y : Space) : dist (mirror x) (mirror y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm, dist_eq_norm, mirror_sub, ← real_inner_self_eq_norm_sq, mirror_inner,
    mirror_mirror, real_inner_self_eq_norm_sq]

private def flipV (x : V) : V := pack.symm (mirror (pack x))

private theorem flip_fixed {v : V} (h : v 1 = 0) : flipV v = v := by
  apply pack.injective
  rw [flipV, pack.apply_symm_apply]
  ext j
  fin_cases j <;> simp [mirror, show pack v 1 = 0 from h]

private theorem flip_continuous : Continuous flipV :=
  pack.symm.continuous.comp (mirror_continuous.comp pack.continuous)

private theorem point_flip (s : ℝ) (x : V) : point s (flipV x) = mirror (point s x) := by
  rw [point, point, flipV, pack.apply_symm_apply]
  ext j
  fin_cases j <;> simp [mirror]

namespace Rule

variable (R : Rule k n β)

theorem field_mirror (P : ℝ[X]) (s : ℝ) (x : Space) :
    field R.p (R.charge P s) (mirror x) = mirror (field R.p (R.charge P s) x) := by
  obtain ⟨e,hp,hw⟩ := R.symmetry
  have hq (i) : R.charge P s (e i) = R.charge P s i := by simp [charge, hw]
  apply ext_inner_left ℝ
  intro u
  rw [mirror_inner, field, ← Equiv.sum_comp e, field, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_smul_right, weight, weight, hq, hp, mirror_dist,
    mirror_sub, mirror_inner]

/-- Local uniqueness of the implicit branch forces the reflected root to
coincide with the original one. -/
theorem branch {P : ℝ[X]} (deg : P.natDegree = k) {x : V} (flat : x 1 = 0)
    (zero : model β P x = 0) (bij : Function.Bijective (fderiv ℝ (model β P) x)) :
    ∃ g : ℝ → V, g 0 = x ∧ ContinuousAt g 0 ∧
      (∀ᶠ z : ℝ × V in 𝓝 (0,x), R.grad P z.1 z.2 = 0 → g z.1 = z.2) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), g s 1 = 0 ∧
        Nondegenerate R.p (R.charge P s) (point s (g s)) := by
  rw [← R.grad_zero deg] at zero bij
  obtain ⟨g,base,cont,reg,uniq⟩ :=
    JetPersistence.persistence_unique_at (R.grad_smooth P x) zero bij
  have near : Tendsto (fun s => (s,g s)) (𝓝 (0 : ℝ)) (𝓝 (0,x)) := by
    rw [← base]
    exact continuousAt_id.prodMk_nhds cont
  have other : Tendsto (fun s => (s,flipV (g s))) (𝓝 (0 : ℝ)) (𝓝 (0,x)) := by
    have h := flip_continuous.continuousAt.tendsto.comp cont.tendsto
    rw [base, flip_fixed flat] at h
    exact tendsto_id.prodMk_nhds h
  refine ⟨g, base, cont, uniq.mono fun _ h => h.mp, ?_⟩
  filter_upwards [reg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (near.eventually (R.restore P x)).filter_mono nhdsWithin_le_nhds,
    (other.eventually (R.compare P x)).filter_mono nhdsWithin_le_nhds,
    (other.eventually uniq).filter_mono nhdsWithin_le_nhds] with s hg hs ht hc hu
  have sn : s ≠ 0 := (show 0 < s from hs).ne'
  have phys := ht sn hg.1 hg.2
  have eq : g s = flipV (g s) := by
    apply hu.mp
    have compare := hc sn
    rw [point_flip, R.field_mirror, phys.1.2] at compare
    have mz : mirror 0 = 0 := by ext i; fin_cases i <;> simp [mirror]
    rw [mz, eq_comm, smul_eq_zero] at compare
    exact pack.map_eq_zero_iff.mp (compare.resolve_left (neg_ne_zero.mpr (pow_ne_zero _ sn)))
  have h : g s 1 = -g s 1 := congrFun eq 1
  exact ⟨by linarith, phys⟩

end Rule
end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
