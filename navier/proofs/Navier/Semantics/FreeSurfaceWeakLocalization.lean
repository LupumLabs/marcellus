import Navier.Semantics.FreeSurfaceWeakEnergy

/-! Original weak time identities and one trace on nested closed intervals. -/

namespace Navier.Semantics.FreeSurfaceWeakLocalization

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceWeakEnergy
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem timeMeasure_mono {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B) :
    timeMeasure a b ≤ timeMeasure A B :=
  Measure.restrict_mono_set volume (Icc_subset_Icc left right)

theorem memL2_localize {E : Type*} [NormedAddCommGroup E] {A a b B : ℝ}
    (left : A ≤ a) (right : b ≤ B) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure A B)) :
    MemLp f 2 (timeMeasure a b) := hf.mono_measure (timeMeasure_mono left right)

theorem ae_localize {E : Type*} {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {f g : ℝ → E} (same : f =ᵐ[timeMeasure A B] g) : f =ᵐ[timeMeasure a b] g :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc left right) same

private theorem test_zero_outside {a b : ℝ} {θ : ℝ → ℝ}
    (support : tsupport θ ⊆ Ioo a b) {t : ℝ} (outside : t ∉ Icc a b) :
    θ t = 0 ∧ deriv θ t = 0 := by
  have notSupport : t ∉ tsupport θ := fun h => outside (Ioo_subset_Icc_self (support h))
  refine ⟨?_, deriv_of_notMem_tsupport notSupport⟩
  by_contra nonzero
  exact notSupport (subset_tsupport θ nonzero)

private theorem integral_localize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B) (f : ℝ → E)
    (zeroOutside : ∀ t ∉ Icc a b, f t = 0) :
    (∫ t, f t ∂timeMeasure A B) = ∫ t, f t ∂timeMeasure a b :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc left right) (fun t h => zeroOutside t h.2)

theorem weak_derivative_localize (p : Point) {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (weak : HasWeakTimeDerivative p A B u g) : HasWeakTimeDerivative p a b u g := by
  intro θ smooth compact support
  have outerSupport : tsupport θ ⊆ Ioo A B := fun _ h =>
    ⟨left.trans_lt (support h).1, (support h).2.trans_le right⟩
  have first := integral_localize left right (fun t => deriv θ t • formPivot p (u t))
    (fun t ht => by rw [(test_zero_outside support ht).2, zero_smul])
  have second := integral_localize left right (fun t => θ t • g t)
    (fun t ht => by rw [(test_zero_outside support ht).1, zero_smul])
  rw [← first, ← second]
  exact weak θ smooth compact outerSupport

theorem localize (p : Point) {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g) :
    MemLp u 2 (timeMeasure a b) ∧ MemLp g 2 (timeMeasure a b) ∧ HasWeakTimeDerivative p a b u g :=
  ⟨memL2_localize left right hu, memL2_localize left right hg, weak_derivative_localize p left right weak⟩

theorem localize_congr (p : Point) {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {u v : ℝ → W p} {g h : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g)
    (uv : u =ᵐ[timeMeasure a b] v) (gh : g =ᵐ[timeMeasure a b] h) :
    MemLp v 2 (timeMeasure a b) ∧ MemLp h 2 (timeMeasure a b) ∧ HasWeakTimeDerivative p a b v h := by
  obtain ⟨localU, localG, localWeak⟩ := localize p left right hu hg weak
  exact ⟨localU.ae_eq uv, localG.ae_eq gh, HasWeakTimeDerivative.congr p localWeak uv gh⟩

theorem global_common_reference (p : Point) {A B : ℝ} (ordered : A < B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc A B) ∧
      (U =ᵐ[timeMeasure A B] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc A B, ∀ t ∈ Icc A B,
        ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ x in s..t, g x (u x)) ∧
      (∀ a b : ℝ, A ≤ a → a < b → b ≤ B →
        ∀ h : ℝ → StrongDual ℝ (W p), (g =ᵐ[timeMeasure a b] h) →
          MemLp u 2 (timeMeasure a b) ∧ MemLp h 2 (timeMeasure a b) ∧
            HasWeakTimeDerivative p a b u h ∧ ContinuousOn U (Icc a b) ∧
            (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
            (∀ V : ℝ → X p, ContinuousOn V (Icc a b) →
              (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn V U (Icc a b))) ∧
      (∀ V : ℝ → X p, ContinuousOn V (Icc A B) →
        (V =ᵐ[timeMeasure A B] fun t => stateInclusion p (u t)) → EqOn V U (Icc A B)) := by
  obtain ⟨U, continuousU, aeU, energy, unique⟩ := weak_energy_representative p ordered hu hg weak
  refine ⟨U, continuousU, aeU, energy, ?_, unique⟩
  intro a b left hab right h aligned
  obtain ⟨localU, localH, localWeak⟩ := localize_congr p left right hu hg weak Filter.EventuallyEq.rfl aligned
  have localContinuous := continuousU.mono (Icc_subset_Icc left right)
  have localAE := ae_localize left right aeU
  exact ⟨localU, localH, localWeak, localContinuous, localAE, fun V hV aeV =>
    continuous_representative_unique p hab u V U hV localContinuous aeV localAE⟩

theorem adjacent_trace_values (p : Point) {A c B : ℝ} (before : A < c) (after : c < B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g) (leftTrace rightTrace : ℝ → X p)
    (leftContinuous : ContinuousOn leftTrace (Icc A c))
    (rightContinuous : ContinuousOn rightTrace (Icc c B))
    (leftAE : leftTrace =ᵐ[timeMeasure A c] fun t => stateInclusion p (u t))
    (rightAE : rightTrace =ᵐ[timeMeasure c B] fun t => stateInclusion p (u t)) :
    leftTrace c = rightTrace c := by
  obtain ⟨U, _, _, _, restrictions, _⟩ := global_common_reference p (before.trans after) hu hg weak
  have left := (restrictions A c le_rfl before after.le g Filter.EventuallyEq.rfl).2.2.2.2.2
    leftTrace leftContinuous leftAE
  have right := (restrictions c B before.le after le_rfl g Filter.EventuallyEq.rfl).2.2.2.2.2
    rightTrace rightContinuous rightAE
  exact (left ⟨before.le, le_rfl⟩).trans (right ⟨le_rfl, after.le⟩).symm

end
end Navier.Semantics.FreeSurfaceWeakLocalization
