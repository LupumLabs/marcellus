import Max.Hypotheses.PolyMax.Realization.Weighted.Chart

/-! # Prescribing weighted moments with alternating signs

For the weights introduced by a sphere inversion, the ordinary constant
moment vanishes identically at zero parameter. One extra positive mode
suffices to restore it at every sufficiently small positive parameter.
The divided system has a C² local right inverse jointly in the parameter and
the new data. The original system has one for each fixed parameter.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {D L : ℕ}

/-- The mass and all positive moments through D may be prescribed in
a neighborhood of zero. This neighborhood can depend on the parameter. -/
theorem realize (h : D+1 < L) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ p : (ℝ × (Fin D → ℂ)) → Fin (2*L) → ℂ,
      (∀ z j, ‖p z j‖ = 1) ∧
      ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 2 p z ∧ Function.Injective (p z) ∧
        (∀ j, (p z j).im ≠ 0) ∧
        (∑ j, Fourier.sign j * weight a (p z j)) = z.1 ∧
        ∀ m : Fin D, ∑ j, ((Fourier.sign j * weight a (p z j) : ℝ) : ℂ) *
          p z j ^ (m.val+1) = z.2 m := by
  obtain ⟨q,unit,solveQ⟩ := chart h
  filter_upwards [solveQ.curry_nhds.filter_mono nhdsWithin_le_nhds, factor D L] with a localQ eq
  -- At fixed parameter, the linear change of outputs must have full
  -- range because the divided system attains a neighborhood of zero.
  have inj : Function.Injective (convertData D a) := by
    apply injective_of_local_range
    filter_upwards [localQ] with z hz
    exact ⟨data D (q (a,z)) (charges a (q (a,z))), (eq _ (unit _)).trans hz.2.2.2⟩
  let f (x : Data D) := (a, convertData D a x)
  have near : Tendsto (convertData D a) (𝓝 0) (𝓝 0) := by
    simpa using (convertData D a).continuous.tendsto 0
  refine ⟨q ∘ f, fun x => unit _, ?_⟩
  filter_upwards [near.eventually localQ] with x hx
  have info : data D (q (f x)) (charges a (q (f x))) = x :=
    inj ((eq _ (unit _)).trans hx.2.2.2)
  have hf : ContDiffAt ℝ 2 f x := contDiffAt_const.prodMk (convertData D a).contDiff.contDiffAt
  exact ⟨hx.1.comp x hf, hx.2.1, hx.2.2.1, congrArg Prod.fst info,
    congrFun (congrArg Prod.snd info)⟩

end
end Max.Hypotheses.PolyMax.Realization.Weighted
