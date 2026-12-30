import Max.Hypotheses.PolyMax.LocalDegree.Slices
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Localization of the pullback away from the boundary -/

namespace Max.Hypotheses.PolyMax.LocalDegree

open Filter Topology Set
open MeasureTheory

set_option autoImplicit false
noncomputable section

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {L : Set E} {φ : E → ℝ} {F : ℝ × E → E}

/-- A time change that extends an interval homotopy to all real times. -/
def extend (F : ℝ × E → E) (p : ℝ × E) := F (Real.smoothTransition p.1,p.2)

theorem extend_smooth
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ContDiffAt ℝ 2 F (t,x))
    {p : ℝ × E} (hp : p.2 ∈ L) : ContDiffAt ℝ 2 (extend F) p :=
  (hf _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _ hp).comp p
    ((Real.smoothTransition.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)

private def localize (e : Basis (Fin n) ℝ E) (φ : E → ℝ) (F : ℝ × E → E) (L : Set E) :=
  (Prod.snd ⁻¹' L).indicator (pull e φ F)

private theorem localize_near (e : Basis (Fin n) ℝ E)
    (compact : IsCompact L)
    (collar : ∀ p : ℝ × E, p.2 ∈ L \ interior L → ∀ᶠ q in 𝓝 p, φ (F q) = 0)
    (p : ℝ × E) :
    (p.2 ∈ L ∧ localize e φ F L =ᶠ[𝓝 p] pull e φ F) ∨
      localize e φ F L =ᶠ[𝓝 p] fun _ => 0 := by
  by_cases h : p.2 ∈ interior L
  · refine Or.inl ⟨interior_subset h, ?_⟩
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds h)] with q hq
    exact indicator_of_mem (show q ∈ Prod.snd ⁻¹' L from show q.2 ∈ L from interior_subset hq) (pull e φ F)
  right
  by_cases hp : p.2 ∈ L
  · filter_upwards [collar p ⟨hp,h⟩] with q hq
    unfold localize
    by_cases hx : q.2 ∈ L
    · rw [indicator_of_mem (show q ∈ Prod.snd ⁻¹' L from hx)]
      ext v
      simp [pull, hq]
    · exact indicator_of_notMem (show q ∉ Prod.snd ⁻¹' L from hx) (pull e φ F)
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (compact.isClosed.isOpen_compl.mem_nhds hp)] with q hq
    exact indicator_of_notMem (show q ∉ Prod.snd ⁻¹' L from hq) (pull e φ F)

private theorem localize_regular (e : Basis (Fin n) ℝ E)
    (compact : IsCompact L)
    (smooth : ∀ p : ℝ × E, p.2 ∈ L → ContDiffAt ℝ 2 F p)
    (test : ContDiff ℝ 1 φ)
    (collar : ∀ p : ℝ × E, p.2 ∈ L \ interior L → ∀ᶠ q in 𝓝 p, φ (F q) = 0)
    (p : ℝ × E) :
    DifferentiableAt ℝ (localize e φ F L) p ∧
    (∀ v, ContDiffAt ℝ 1 (fun q => localize e φ F L q v) p) ∧
    extDeriv (localize e φ F L) p = 0 := by
  rcases localize_near e compact collar p with ⟨hp,h⟩|h
  · refine ⟨(pull_diff e (smooth p hp) test).congr_of_eventuallyEq h, fun v => ?_,
      h.extDeriv.eq_of_nhds.trans (pull_closed e (smooth p hp) test)⟩
    exact (pull_smooth e (smooth p hp) test v).congr_of_eventuallyEq
      (h.mono fun q hq => congrArg (fun w => w v) hq)
  · refine ⟨(differentiableAt_const _).congr_of_eventuallyEq h, fun v => ?_,
      h.extDeriv.eq_of_nhds.trans ?_⟩
    · exact contDiffAt_const.congr_of_eventuallyEq
        (h.mono fun q hq => congrArg (fun w => w v) hq)
    · ext v
      rw [extDeriv_apply (differentiableAt_const _)]
      simp

private theorem localize_value (e : Basis (Fin n) ℝ E)
    (smooth : ∀ p : ℝ × E, p.2 ∈ L → ContDiffAt ℝ 2 F p)
    (φ : E → ℝ) (t : ℝ) (x : E) (hx : x ∈ L) :
    localize e φ F L (t,x) (spatial e) =
      (fderiv ℝ (fun y => F (t,y)) x).det * φ (F (t,x)) := by
  let j : E → ℝ × E := fun y => (t,y)
  have hj := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have df := ((smooth (t,x) hx).differentiableAt (by norm_num)).hasFDerivAt.comp x hj
  have eq : (fun i => fderiv ℝ F (t,x) (spatial e i)) =
      fderiv ℝ (F ∘ j) x ∘ e := by
    unfold j
    rw [df.fderiv]
    rfl
  unfold localize
  rw [indicator_of_mem (show (t,x) ∈ Prod.snd ⁻¹' L from hx)]
  change φ (F (t,x)) * form e (fun i => fderiv ℝ F (t,x) (spatial e i)) = _
  rw [eq, form_apply, mul_comm]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The transport identity needs no assumptions on interior critical values. -/
theorem transport (compact : IsCompact L)
    (smooth : ∀ p : ℝ × E, p.2 ∈ L → ContDiffAt ℝ 2 F p)
    (test : ContDiff ℝ 1 φ)
    (collar : ∀ p : ℝ × E, p.2 ∈ L \ interior L → ∀ᶠ q in 𝓝 p, φ (F q) = 0)
    (a b : ℝ) :
    (∫ x in L, (fderiv ℝ (fun y => F (a,y)) x).det * φ (F (a,x)) ∂μ) =
      ∫ x in L, (fderiv ℝ (fun y => F (b,y)) x).det * φ (F (b,x)) ∂μ := by
  let e := finBasis ℝ E
  have h := localize_regular e compact smooth test collar
  have off (t : ℝ) (x : E) (hx : x ∉ L) : localize e φ F L (t,x) = 0 :=
    indicator_of_notMem (show (t,x) ∉ Prod.snd ⁻¹' L from hx) _
  have eq (t : ℝ) : (∫ x, localize e φ F L (t,x) (spatial e) ∂μ) =
      ∫ x in L, (fderiv ℝ (fun y => F (t,y)) x).det * φ (F (t,x)) ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)
      (fun x hx => by rw [off t x hx]; rfl)]
    exact setIntegral_congr_fun compact.measurableSet (localize_value e smooth φ t)
  rw [← eq, ← eq]
  exact slices μ e compact off (fun p => (h p).1)
    (fun v => contDiff_iff_contDiffAt.mpr fun p => (h p).2.1 v)
    (fun p => (h p).2.2) a b

end
end Max.Hypotheses.PolyMax.LocalDegree
