import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.Comparison

/-! At degrees p=n+2, the minimum physical unit-load mass in the complete native quotient
tends to one. Each minimizing family leaves every fixed cutoff and approaches the registered
minimizer in norm. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass

open Finset Filter RangeCertificate MovingQuotient PhysicalTerminal PhysicalMovingQuotient Comparison
open scoped Topology

noncomputable section

/-- The terminal unit-load fiber orthogonal to every native field has a minimizer at every p=n+2. -/
theorem exists_minimum (n : ℕ) :
    ∃ v ∈ nativeUnitFiber n, ∀ w ∈ nativeUnitFiber n, ‖v‖^2 ≤ ‖w‖^2 := by
  let D := nativeQuotient (n+1) ⊓ (evaluate n).rangeᗮ
  let A := (freeTrace.comp (PhysicalTerminal.trace n)).comp D.subtype
  letI : FiniteDimensional ℝ (evaluate (n+1)).range := LinearMap.finiteDimensional_range _
  letI : FiniteDimensional ℝ D := Submodule.finiteDimensional_of_le
    (S₂ := (evaluate (n+1)).range) (fun _ h => h.1.1)
  let U := A.ker.map D.subtype
  letI : FiniteDimensional ℝ U := Submodule.finiteDimensional_of_le (S₂ := D)
    (by rintro _ ⟨v,_,rfl⟩; exact v.property)
  letI := FiniteDimensional.complete ℝ U
  letI : (A.ker.map D.subtype).HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
  let c : D := ⟨comparisonField n,(comparisonField_mem_native n).1⟩
  obtain ⟨⟨v,hv,e⟩,hmin⟩ := isLeast_traceFiber_mass A D.subtype c
    (show A c=unitLoad from (comparisonField_mem_native n).2)
  refine ⟨v,⟨v.property,hv⟩,fun w hw => ?_⟩
  exact e.le.trans (hmin ⟨⟨w,hw.1⟩,hw.2,rfl⟩)

def minimum (n : ℕ) : PatchField := (exists_minimum n).choose

theorem minimum_spec (n : ℕ) : minimum n ∈ nativeUnitFiber n ∧
    ∀ v ∈ nativeUnitFiber n, ‖minimum n‖^2 ≤ ‖v‖^2 := (exists_minimum n).choose_spec

def mass (n : ℕ) : ℝ := sInf {e : ℝ | ∃ v ∈ nativeUnitFiber n, ‖v‖^2=e}

theorem mass_eq (n : ℕ) : mass n = ‖minimum n‖^2 := by
  have h : IsLeast {e : ℝ | ∃ v ∈ nativeUnitFiber n, ‖v‖^2=e} (‖minimum n‖^2) := by
    refine ⟨⟨_,(minimum_spec n).1,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (minimum_spec n).2 v hv
  exact h.csInf_eq

/-- The divided even coarse moments measured on the actual field. -/
def profile (v : ℕ → PatchField) (n : ℕ) := divided ((raw (read (n+1) (v n))).d 0)

private def patch (v : ℕ → PatchField) (p : ℕ) := raw (read ((p-2)+1) (v (p-2)))

private theorem shift (v : ℕ → PatchField) (n : ℕ) :
    patch v (n+2) = raw (read (n+1) (v n)) := by
  unfold patch
  rw [show n+2-2=n by omega]

private theorem patch_spec {v : ℕ → PatchField} (hv : ∀ n, v n ∈ nativeUnitFiber n) (n : ℕ) :
    InFiber (n+2) (patch v (n+2)) ∧ (patch v (n+2)).mass (n+2) = ‖v n‖^2 := by
  rw [shift]
  obtain ⟨hr,hu⟩ := unitFiber_recovery (nativeUnitFiber_subset n (hv n))
  exact ⟨hu,(norm_raw _).symm.trans (congrArg (fun w : PatchField => ‖w‖^2) hr)⟩

/-- A terminal family orthogonal to every native field, with the prescribed load and mass
bounded by the coarse trial, has both half-mass channel limits and normalized cutoff escape. -/
theorem compared_native_motion (v : ℕ → PatchField) (hv : ∀ n, v n ∈ nativeUnitFiber n)
    (hc : ∀ n, ‖v n‖^2 ≤ ‖comparisonField n‖^2) :
    Tendsto (fun n => ‖v n‖^2) atTop (𝓝 1) ∧
    Tendsto (fun n => aMass (n+2) (profile v n) 0 (lastIndex (n+2))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => dMass (n+2) (profile v n) 0 (lastIndex (n+2)+1)) atTop (𝓝 (1/2)) ∧
    ∀ m, Tendsto (fun n => (‖v n‖^2 - tailMass (n+2) (profile v n) m) / ‖v n‖^2) atTop (𝓝 0) := by
  have cm : Compared (patch v) := by
    filter_upwards [eventually_ge_atTop 4] with p hp
    obtain ⟨n,rfl⟩ : ∃ n, p=n+2 := ⟨p-2,by omega⟩
    refine ⟨(patch_spec hv n).1,((patch_spec hv n).2.le.trans (hc n)).trans ?_⟩
    exact ((norm_cap (n+1) _).trans (comparisonPatch_certificate hp).2).le
  have measured (n : ℕ) : (raw (read (n+1) (v n))).mass (n+2) = ‖v n‖^2 := by
    rw [← shift,(patch_spec hv n).2]
  obtain ⟨ha,hd⟩ := cm.channel_limits
  refine ⟨?_,?_,?_,fun m => ?_⟩
  · simpa only [Function.comp_def,shift,measured] using cm.mass_tendsto.comp (tendsto_add_atTop_nat 2)
  · simpa only [Function.comp_def,shift,profile] using ha.comp (tendsto_add_atTop_nat 2)
  · simpa only [Function.comp_def,shift,profile] using hd.comp (tendsto_add_atTop_nat 2)
  · simpa only [Function.comp_def,shift,profile,measured] using
      (cm.normalized_fixed_cutoff_escape m).comp (tendsto_add_atTop_nat 2)

theorem true_native_mass_tendsto : Tendsto mass atTop (𝓝 1) := by
  change Tendsto (fun n => mass n) atTop (𝓝 1)
  simpa only [mass_eq] using (compared_native_motion minimum (fun n => (minimum_spec n).1)
    (fun n => (minimum_spec n).2 _ (comparisonField_mem_native n))).1

theorem true_native_minimum_escape (m : ℕ) :
    Tendsto (fun n => (‖minimum n‖^2 - tailMass (n+2) (profile minimum n) m) /
      ‖minimum n‖^2) atTop (𝓝 0) :=
  (compared_native_motion minimum (fun n => (minimum_spec n).1)
    (fun n => (minimum_spec n).2 _ (comparisonField_mem_native n))).2.2.2 m

theorem true_mass_gap_nonneg (n : ℕ) : quotientMass (n+2) ≤ mass n := by
  rw [mass_eq]
  exact quotientMass_le_native (minimum_spec n).1

/-- For any field in the registered fiber, the excess mass is exactly its squared physical
distance from the registered orthogonal minimizer. -/
theorem distance_eq_excess {n : ℕ} {v : PatchField} (hv : v ∈ unitFiber n) :
    ‖v - minimumField n‖^2 = ‖v‖^2-quotientMass (n+2) := by
  let x : physicalDomain n := ⟨v,hv.1⟩
  let z : physicalDomain n := ⟨minimumField n,(minimum_mem n).1⟩
  have diff : v - minimumField n ∈ eliminated n := ⟨x-z,by
    change localTrace n (x-z)=0
    rw [map_sub,show localTrace n x=target n from hv.2,
      show localTrace n z=target n from (minimum_mem n).2,sub_self],rfl⟩
  have ortho : minimumField n ∈ (eliminated n)ᗮ := by
    rw [minimumField,← Submodule.starProjection_orthogonal_val]
    exact Submodule.starProjection_apply_mem _ _
  have h := (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero (v-minimumField n)
    (minimumField n)).2 (Submodule.inner_right_of_mem_orthogonal diff ortho)
  rw [sub_add_cancel] at h
  rw [quotientMass_eq_norm]
  linarith

theorem compared_approaches_registered (v : ℕ → PatchField) (hv : ∀ n, v n ∈ nativeUnitFiber n)
    (hc : ∀ n, ‖v n‖^2 ≤ ‖comparisonField n‖^2) :
    Tendsto (fun n => ‖v n - minimumField n‖) atTop (𝓝 0) := by
  have h₁ := (compared_native_motion v hv hc).1
  have h₂ : Tendsto (fun n => quotientMass (n+2)) atTop (𝓝 1) :=
    quotientMass_tendsto.comp (tendsto_add_atTop_nat 2)
  have hs : Tendsto (fun n => ‖v n - minimumField n‖^2) atTop (𝓝 0) := by
    simpa only [fun n => distance_eq_excess (nativeUnitFiber_subset n (hv n)),
      sub_self] using h₁.sub h₂
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hs

theorem true_minimum_approaches_registered :
    Tendsto (fun n => ‖minimum n - minimumField n‖) atTop (𝓝 0) :=
  compared_approaches_registered minimum (fun n => (minimum_spec n).1)
    (fun n => (minimum_spec n).2 _ (comparisonField_mem_native n))

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass
