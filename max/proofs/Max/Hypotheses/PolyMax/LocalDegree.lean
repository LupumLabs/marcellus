import Max.Hypotheses.PolyMax.LocalDegree.Localize
import Max.Hypotheses.PolyMax.LocalDegree.Branches
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Conservation of the signed count on a trapped homotopy

A compact subset of the open domain must contain the entire zero fiber
at all times. Only the two endpoint fibers have to be regular.
-/

namespace Max.Hypotheses.PolyMax.LocalDegree

open Filter Topology Set
open MeasureTheory

set_option autoImplicit false
noncomputable section

open Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem test [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : Set E} (hv : V ∈ 𝓝 0) :
    ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ tsupport φ ⊆ V ∧ (∫ x, φ x ∂μ) ≠ 0 := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hv
  let b : ContDiffBump (0 : E) := ⟨r / 4,r / 2,by positivity,by linarith⟩
  refine ⟨b,b.contDiff,?_,?_⟩
  · rw [tsupport,b.support_eq]
    exact Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (show b.rOut < r from half_lt_self hr)).trans sub)
  · exact (b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport (fun _ => b.nonneg) (b.pos_of_mem_ball
        (Metric.mem_ball_self b.rOut_pos)).ne').ne'

/-- A regular zero fiber contained in a compact part of the domain is finite. -/
theorem finite {U K : Set E} {g : E → E} (compact : IsCompact K) (sub : K ⊆ U)
    (trap : ∀ x ∈ U, g x = 0 → x ∈ K) (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 g x)
    (reg : ∀ x ∈ U, g x = 0 → Function.Bijective (fderiv ℝ g x)) :
    {x ∈ U | g x = 0}.Finite :=
  (finite_zeros compact (fun x hx => smooth x (sub hx)) (fun x hx => reg x (sub hx))).subset
    fun x hx => ⟨trap x hx.1 hx.2,hx.2⟩

/-- Signed counts agree across a smooth homotopy, even through singular fibers. -/
theorem invariant {U K : Set E} (op : IsOpen U) {F : ℝ × E → E}
    (smooth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ 2 F (t,x))
    (compact : IsCompact K) (sub : K ⊆ U)
    (trap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, F (t,x) = 0 → x ∈ K)
    {a b : Finset E}
    (za : ∀ x, x ∈ a ↔ x ∈ U ∧ F (0,x) = 0)
    (zb : ∀ x, x ∈ b ↔ x ∈ U ∧ F (1,x) = 0)
    (ra : ∀ x ∈ a, Function.Bijective (fderiv ℝ (fun z => F (0,z)) x))
    (rb : ∀ x ∈ b, Function.Bijective (fderiv ℝ (fun z => F (1,z)) x)) :
    ∑ x ∈ a, orientation (fderiv ℝ (fun z => F (0,z)) x).det =
      ∑ x ∈ b, orientation (fderiv ℝ (fun z => F (1,z)) x).det := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  obtain ⟨L,cL,iL,lU⟩ := exists_compact_between compact op sub
  have reg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ L) :
      ContDiffAt ℝ 1 (fun y => F (t,y)) x :=
    ((smooth t ht x (lU hx)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have locate {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : Finset E}
      (hs : ∀ x, x ∈ s ↔ x ∈ U ∧ F (t,x) = 0) :
      (∀ x, x ∈ s ↔ x ∈ L ∧ F (t,x) = 0) ∧ ∀ x ∈ s, x ∈ interior L := by
    have h : ∀ x ∈ s, x ∈ interior L := fun x hx =>
      iL (trap t ht x ((hs x).mp hx).1 ((hs x).mp hx).2)
    exact ⟨fun x => ⟨fun hx => ⟨interior_subset (h x hx),((hs x).mp hx).2⟩,
      fun hx => (hs x).mpr ⟨lU hx.1,hx.2⟩⟩,h⟩
  have h0 := left_mem_Icc.mpr (zero_le_one' ℝ)
  have h1 := right_mem_Icc.mpr (zero_le_one' ℝ)
  obtain ⟨A,hA,eA⟩ := endpoint μ cL (reg _ h0) (locate h0 za).1 (locate h0 za).2 ra
  obtain ⟨B,hB,eB⟩ := endpoint μ cL (reg _ h1) (locate h1 zb).1 (locate h1 zb).2 rb
  let C := F '' (Icc (0 : ℝ) 1 ×ˢ (L \ interior L))
  have cC : IsCompact C :=
    (isCompact_Icc.prod (cL.diff isOpen_interior)).image_of_continuousOn
      (fun p hp => (smooth _ hp.1 _ (lU hp.2.1)).continuousAt.continuousWithinAt)
  have avoid : Cᶜ ∈ 𝓝 (0 : E) := by
    refine cC.isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨⟨t,x⟩,⟨ht,hx,h⟩,eq⟩
    exact h (iL (trap t ht x (lU hx) eq))
  obtain ⟨φ,hφ,supp,nz⟩ := test μ (inter_mem (inter_mem hA hB) avoid)
  have sf : ∀ p : ℝ × E, p.2 ∈ L → ContDiffAt ℝ 2 (extend F) p :=
    fun _ h => extend_smooth (L := L) (fun t ht x hx => smooth t ht x (lU hx)) h
  have collar (p : ℝ × E) (hp : p.2 ∈ L \ interior L) :
      ∀ᶠ q in 𝓝 p, φ (extend F q) = 0 := by
    have h : extend F p ∉ tsupport φ := fun h => (supp h).2
      ⟨(Real.smoothTransition p.1,p.2),⟨⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩,hp⟩,rfl⟩
    filter_upwards [(sf p hp.1).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with q hq
    exact by_contra fun ne => hq (subset_tsupport _ ne)
  have eq := transport μ cL sf hφ collar 0 1
  simp only [extend, Real.smoothTransition.zero, Real.smoothTransition.one] at eq
  apply mul_right_cancel₀ nz
  rw [← eA φ hφ.continuous (fun _ h => (supp (subset_tsupport _ h)).1.1),
    ← eB φ hφ.continuous (fun _ h => (supp (subset_tsupport _ h)).1.2)]
  exact eq

end
end Max.Hypotheses.PolyMax.LocalDegree
