import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Converse
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rank

/-! # Stability of failure of a two-point certificate

A sign test can be normalized in the compact unit sphere of the dual.
The two observations and the two marks may all move. The sign requirements
pass to limits, even though each test has its own excluded source positions.
Consequently failure is open. No hypothesis about the dimension of the
space of candidate tests occurs here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependLimit

open Jet Cone Limits Exclusion Topology Filter Set Metric Module

set_option autoImplicit false
noncomputable section

abbrev Test := Two →L[ℝ] ℝ

variable {x y a b : V}

/-- Use the operator norm only to normalize scale. -/
theorem normalized (h : ∃ L, Certificate x y a b L) :
    ∃ L : Test, L ∈ sphere (0 : Test) 1 ∧ Certificate x y a b L.toLinearMap := by
  obtain ⟨L, c⟩ := h
  let M := LinearMap.toContinuousLinearMap L
  have ne : M ≠ 0 := fun h => c.ne (LinearMap.ext fun v => DFunLike.congr_fun h v)
  have pos := inv_pos.mpr (norm_pos_iff.mpr ne)
  let N : Test := ‖M‖⁻¹ • M
  have unit : ‖N‖ = 1 := by
    rw [show N = _ from rfl, norm_smul, Real.norm_of_nonneg pos.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  refine ⟨N, by simpa [mem_sphere] using unit, ?_, mul_nonpos_of_nonneg_of_nonpos pos.le c.left,
    mul_nonpos_of_nonneg_of_nonpos pos.le c.right,
    fun p px py pa pb => mul_nonneg pos.le (c.other p px py pa pb)⟩
  intro zero
  have : N = 0 := ContinuousLinearMap.ext fun v => DFunLike.congr_fun zero v
  simp [this] at unit

variable {T : Type*} [TopologicalSpace T] {o : T}
  {X Y A B : T → V} {L : T → Test}

/-- Joint continuity near any allowed position. -/
theorem test_cont {P : T → V} (cx : ContinuousAt X o) (cy : ContinuousAt Y o)
    (cl : ContinuousAt L o) (cp : ContinuousAt P o) (px : P o ≠ X o) (py : P o ≠ Y o) :
    ContinuousAt (fun t => L t (source (X t) (Y t) (P t))) o :=
  cl.clm_apply
    (((continuous_atom (sub_ne_zero.mpr px)).comp (f := fun t => P t - X t) (cp.sub cx)).prodMk
    ((continuous_atom (sub_ne_zero.mpr py)).comp (f := fun t => P t - Y t) (cp.sub cy)))

/-- The limit of normalized tests is a legitimate certificate. -/
theorem limit (opp : Opposite (A o) (B o) (X o) (Y o))
    (ca : ContinuousAt A o) (cb : ContinuousAt B o)
    (cx : ContinuousAt X o) (cy : ContinuousAt Y o)
    (cl : ContinuousAt L o) (unit : L o ∈ sphere (0 : Test) 1)
    (h : ∃ᶠ t in 𝓝 o, Certificate (X t) (Y t) (A t) (B t) (L t).toLinearMap) :
    Certificate (X o) (Y o) (A o) (B o) (L o).toLinearMap := by
  obtain ⟨_, ax, ay, bx, by'⟩ := distinct opp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro zero
    have : L o = 0 := ContinuousLinearMap.ext fun v => DFunLike.congr_fun zero v
    simp [this] at unit
  · exact le_of_tendsto_of_tendsto_of_frequently (test_cont cx cy cl ca ax ay).tendsto
      tendsto_const_nhds (h.mono fun _ c => c.left)
  · exact le_of_tendsto_of_tendsto_of_frequently (test_cont cx cy cl cb bx by').tendsto
      tendsto_const_nhds (h.mono fun _ c => c.right)
  intro p px py _ _
  have near : ∀ᶠ t in 𝓝 o, p ≠ X t ∧ p ≠ Y t :=
    (cx.tendsto.eventually_ne px.symm).and (cy.tendsto.eventually_ne py.symm) |>.mono
      fun _ ht => ⟨Ne.symm ht.1, Ne.symm ht.2⟩
  exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (test_cont cx cy cl (P := fun _ => p) continuousAt_const px py).tendsto
    ((h.and_eventually near).mono fun _ hc => extend hc.1 p hc.2.1 hc.2.2)

/-- If separation fails, it fails throughout a neighborhood of the prescribed
parameters. This applies in particular where the dimension of the annihilator jumps. -/
theorem persists (opp : Opposite (A o) (B o) (X o) (Y o))
    (ca : ContinuousAt A o) (cb : ContinuousAt B o)
    (cx : ContinuousAt X o) (cy : ContinuousAt Y o)
    (bad : ¬∃ L, Certificate (X o) (Y o) (A o) (B o) L) :
    ∀ᶠ t in 𝓝 o, ¬∃ L, Certificate (X t) (Y t) (A t) (B t) L := by
  let S := {z : T × Test | Certificate (X z.1) (Y z.1) (A z.1) (B z.1) z.2.toLinearMap}
  have away : {o} ×ˢ sphere (0 : Test) 1 ⊆ (closure S)ᶜ := by
    rintro ⟨t,M⟩ ⟨(he : t = o), hM⟩ hz
    subst t
    have freq := mem_closure_iff_frequently.mp hz
    have fst : ContinuousAt (@Prod.fst T Test) (o,M) := continuousAt_fst
    exact bad ⟨M.toLinearMap, limit (o := (o,M)) (X := X ∘ Prod.fst) (Y := Y ∘ Prod.fst)
      (A := A ∘ Prod.fst) (B := B ∘ Prod.fst) (L := Prod.snd) opp (ca.comp fst) (cb.comp fst)
      (cx.comp fst) (cy.comp fst) continuousAt_snd hM freq⟩
  obtain ⟨U,W,hu,_,inc,cover,miss⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isClosed_closure.isOpen_compl
      away
  filter_upwards [hu.mem_nhds (inc (mem_singleton o))] with t ht cert
  obtain ⟨M,hM,h⟩ := normalized cert
  exact miss (show (t,M) ∈ U ×ˢ W from ⟨ht,cover hM⟩) (subset_closure h)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependLimit
