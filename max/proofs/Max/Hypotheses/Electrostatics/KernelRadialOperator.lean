import Max.Hypotheses.Electrostatics.KernelSmallMass

/-! # A finite spherical multiplier on ambient functions -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open Module Finset SphereEnergy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {n j D : ℕ} {f : V → ℝ}

private theorem kernel_action (dim : finrank ℝ V = 3) (x : UnitNode V)
    (hf : HarmonicLayer n f) (hm : f ∈ space V n) (hn : n ≤ D) (hj : j ≤ D) :
    inner ℝ (up hj (kernel dim j x)) (restrict (mono hn hm)) =
      if n ≤ j then f x.val else 0 := by
  split
  · exact reproduce dim x (restrict (mono ‹n ≤ j› hm))
  · cases n with
    | zero => omega
    | succ n =>
      rw [real_inner_comm]
      obtain ⟨_, g, hg, rfl⟩ := kernel dim j x
      exact (show Band.Layer n f from hf).2 g (mono (by omega) hg)

private theorem layer_action (dim : finrank ℝ V = 3) (x : UnitNode V)
    (hf : HarmonicLayer n f) (hm : f ∈ space V n) (hn : n ≤ D) (hj : j ≤ D) :
    inner ℝ (up hj (layerKernel dim x j)) (restrict (mono hn hm)) =
      if j = n then f x.val else 0 := by
  cases j with
  | zero =>
    rw [layerKernel, kernel_action dim x hf hm hn]
    split_ifs <;> first | rfl | omega
  | succ j =>
    rw [layerKernel, map_sub, inner_sub_left, kernel_action dim x hf hm hn]
    have eq : (up hj) (up (Nat.le_succ j) (kernel dim j x)) =
        up (show j ≤ D by omega) (kernel dim j x) := rfl
    rw [eq, kernel_action dim x hf hm hn]
    split_ifs <;> first | omega | ring

private def radialKernel (dim : finrank ℝ V = 3) (r : ℝ) (D : ℕ) (x : UnitNode V) :
    restrictions V D :=
  ∑ i : Fin (D+1), r^i.val • up (Nat.le_of_lt_succ i.isLt) (layerKernel dim x i.val)

private theorem radial_action (dim : finrank ℝ V = 3) (r : ℝ) (x : UnitNode V)
    (hf : HarmonicLayer n f) (hm : f ∈ space V n) (hn : n ≤ D) :
    inner ℝ (radialKernel dim r D x) (restrict (mono hn hm)) = r^n * f x.val := by
  rw [radialKernel, sum_inner, sum_eq_single_of_mem ⟨n, Nat.lt_succ_of_le hn⟩ (mem_univ _)]
  · rw [real_inner_smul_left, layer_action dim x hf hm hn, if_pos rfl]
  · intro j _ ne
    rw [real_inner_smul_left, layer_action dim x hf hm hn, if_neg (fun h => ne (Fin.ext h)),
      mul_zero]

/-- Only the values at unit points on polynomials through degree D are prescribed. -/
theorem exists_multiplier (dim : finrank ℝ V = 3) (r : ℝ) (D : ℕ) :
    ∃ T : (V → ℝ) →ₗ[ℝ] (V → ℝ), (∀ x : UnitNode V, T 1 x.val = 1) ∧ Multipliers T r D := by
  classical
  let A : space V D →ₗ[ℝ] restrictions V D :=
    ⟨⟨fun g => restrict g.property, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ := A.exists_extend
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.pi fun x =>
    if hx : ‖x‖ = 1 then (innerₛₗ ℝ (radialKernel dim r D ⟨x,hx⟩)).comp P else 0
  have act {n : ℕ} {f : V → ℝ} (hf : HarmonicLayer n f) (hm : f ∈ space V n)
      (hn : n ≤ D) (x : UnitNode V) : T f x.val = r^n * f x.val := by
    have eq : P f = restrict (mono hn hm) := LinearMap.congr_fun hP ⟨f, mono hn hm⟩
    unfold T
    rw [LinearMap.pi_apply, dif_pos x.property, LinearMap.comp_apply,
      eq, innerₛₗ_apply_apply]
    exact radial_action dim r x hf hm hn
  refine ⟨T, fun x => ?_, fun n hn g hg => act hg hg.1 hn⟩
  simpa using act (n := 0) (f := 1) (const_mem 1) (const_mem 1) (Nat.zero_le D) x

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
