import Navier.Analysis.ShearFourierTestData
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Countable Fourier expansions give regular moving tests

On each finite set of wave numbers we expand the coefficient vectors
in a real orthonormal basis. The resulting tests use absolutely continuous
scalar coordinates. Their full derivatives agree with the prescribed
rates on the open slab. Only the scalar series used for the fixed-test
primitive needs a time-uniform summable envelope.
-/

namespace Navier.Shear.Nonlinear.Fourier.TestData

open Filter MeasureTheory Set MovingTest
open scoped InnerProductSpace Interval Topology

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {a : MovingTest V H} {T : ℝ}
  {atom : K → Vec →ₗ[ℝ] V} {f g : K → ℝ → Vec}

/-- Finite expansions have a form-valued derivative in the open interval. -/
private def Represents (P : EnergyForms V H) (T : ℝ) (u v : ℝ → V) : Prop :=
  ∃ b : MovingTest V H, Elementary P T b ∧ (∀ s, b.form s = u s) ∧
    (∀ s, b.trace s = P.lift (u s)) ∧
    ∀ s ∈ Ioo 0 T, ∀ x : V, b.dt s x = ⟪P.lift x, P.lift (v s)⟫_ℝ

private theorem represents_sum {ι : Type*} (u v : ι → ℝ → V)
    (h : ∀ i, Represents P T (u i) (v i)) (S : Finset ι) :
    Represents P T (fun s => ∑ i ∈ S, u i s) (fun s => ∑ i ∈ S, v i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨mode P (fun _ => 0) 0, .mode _ _ (by simp [AbsolutelyContinuousOnInterval,
      tendsto_const_nhds]), ?_, ?_, ?_⟩ <;> simp [mode]
  | @insert i S hi ih =>
    obtain ⟨b, hb, bf, bt, bd⟩ := h i
    obtain ⟨c, hc, cf, ct, cd⟩ := ih
    refine ⟨plus b c, .plus hb hc, ?_, ?_, ?_⟩
    · intro s
      simp [plus, bf, cf, hi]
    · intro s
      simp [plus, bt, ct, hi]
    · intro s hs x
      simp [plus, bd s hs, cd s hs, hi, inner_add_right]

private theorem represents_scalar (P : EnergyForms V H) (hT : 0 < T)
    (w : V) (u v : ℝ → ℝ)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (v s) (Icc 0 T) s)
    (hv : ContinuousOn v (Icc 0 T)) :
    Represents P T (fun s => u s • w) (fun s => v s • w) := by
  have hu : AbsolutelyContinuousOnInterval u 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hT.le, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
    refine ⟨fun s hs => (hd s hs).differentiableWithinAt, hv.congr ?_⟩
    exact fun s hs => (hd s hs).derivWithin (uniqueDiffOn_Icc hT s hs)
  refine ⟨mode P u w, .mode u w hu, fun _ => rfl, fun s => (map_smul P.lift _ _).symm, ?_⟩
  intro s hs x
  have he := ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
  simp [mode, he, real_inner_smul_right, real_inner_comm]

private theorem represents_mode (h : TestData P a T atom f g) (hT : 0 < T) (k : K) :
    Represents P T (fun s => atom k (f k s)) (fun s => atom k (g k s)) := by
  let e := stdOrthonormalBasis ℝ Vec
  let u := fun i s => ⟪e i, f k s⟫_ℝ • atom k (e i)
  let v := fun i s => ⟪e i, g k s⟫_ℝ • atom k (e i)
  have one (i) : Represents P T (u i) (v i) := by
    refine represents_scalar P hT (atom k (e i)) (fun s => ⟪e i, f k s⟫_ℝ)
      (fun s => ⟪e i, g k s⟫_ℝ) ?_ (continuousOn_const.inner (h.rate k))
    intro s hs
    simpa using (hasDerivWithinAt_const s (Icc 0 T) (e i)).inner ℝ (h.deriv k s hs)
  have repr (x : Vec) : (∑ i, ⟪e i, x⟫_ℝ • atom k (e i)) = atom k x := by
    simpa only [map_sum, map_smul] using congrArg (atom k) (e.sum_repr' x)
  simpa only [u, v, repr] using represents_sum u v one Finset.univ

private theorem partial_tendsto {E : Type*} [NormedAddCommGroup E]
    {F : K → E} {b : E} (h : HasSum F b) {S : ℕ → Finset K} (hS : Tendsto S atTop atTop) :
    Tendsto (fun n => ∑ k ∈ S n, F k) atTop (𝓝 b) :=
  (show Tendsto (fun s : Finset K => ∑ k ∈ s, F k) atTop (𝓝 b) from h).comp hS

/-- Finite sections converge in the trace and in the two scalar pairings.
The same interior points work simultaneously for all spatial tests. -/
theorem approximable (h : TestData P a T atom f g) (hT : 0 < T) :
    Approximable P a T := by
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset K))
  have expansion (n : ℕ) := represents_sum
    (fun k s => atom k (f k s)) (fun k s => atom k (g k s)) (h.represents_mode hT) (S n)
  unfold Represents at expansion
  choose b hb hf ht hd using expansion
  have dt (n s) (hs : s ∈ Ioo 0 T) (x : V) : (b n).dt s x =
      ∑ k ∈ S n, ⟪P.lift x, P.lift (atom k (g k s))⟫_ℝ := by
    rw [hd n s hs, map_sum, inner_sum]
  have drift (n s) (x : V) : P.drift x ((b n).form s) =
      ∑ k ∈ S n, P.drift x (atom k (f k s)) := by
    rw [hf, map_sum]
  have interior : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ∈ Ioo 0 T := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro t ht'
    simp only [ht, map_sum]
    exact partial_tendsto (h.trace_sum t ht') hS
  · filter_upwards [interior] with s hs
    intro x
    simp only [dt _ s hs, drift]
    exact ⟨partial_tendsto (h.dt_sum x s (Ioo_subset_Icc_self hs)) hS,
      partial_tendsto (h.drift_sum x s (Ioo_subset_Icc_self hs)) hS⟩
  · intro M
    obtain ⟨C, hC⟩ := h.bound M
    refine ⟨fun _ => C, intervalIntegrable_const, ?_⟩
    filter_upwards [interior] with s hs
    intro n x hx
    rw [dt n s hs, drift]
    refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact hC (S n) x hx s (Ioo_subset_Icc_self hs)

/-- At a fixed spatial test the dual derivative is continuous, and its
integral recovers the trace pairing even at the two endpoints. -/
theorem fixed (h : TestData P a T atom f g) (x : V) :
    ContinuousOn (fun s => a.dt s x) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ⟪P.lift x, a.trace t⟫_ℝ =
      ⟪P.lift x, a.trace 0⟫_ℝ + ∫ s in (0 : ℝ)..t, a.dt s x := by
  let A (k : K) : Vec →L[ℝ] ℝ :=
    (innerSL ℝ (P.lift x)).comp (LinearMap.toContinuousLinearMap (P.lift.comp (atom k)))
  let F (k : K) (s : ℝ) := A k (g k s)
  have hc (k) : ContinuousOn (F k) (Icc 0 T) :=
    (A k).continuous.comp_continuousOn (h.rate k)
  obtain ⟨m, hm, hb⟩ := h.majorant x
  have hbound (k) (s) (hs : s ∈ Icc 0 T) : ‖F k s‖ ≤ m k := by
    rw [Real.norm_eq_abs]
    exact hb k s hs
  constructor
  · apply (continuousOn_tsum hc hm hbound).congr
    exact fun s hs => (h.dt_sum x s hs).tsum_eq.symm
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have sub' : Ι (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Icc_self.trans sub
  have hi (k) : IntervalIntegrable (F k) volume 0 t :=
    (hc k |>.mono sub).intervalIntegrable_of_Icc ht.1
  have hs : HasSum (fun k => ∫ s in (0 : ℝ)..t, F k s) (∫ s in (0 : ℝ)..t, a.dt s x) := by
    exact intervalIntegral.hasSum_integral_of_dominated_convergence
      (f := fun s => a.dt s x) (fun k _ => m k)
      (fun k => (hi k).aestronglyMeasurable_restrict_uIoc)
      (fun k => ae_of_all _ fun s hst => hbound k s (sub' hst))
      (ae_of_all _ fun _ _ => hm) intervalIntegrable_const
      (ae_of_all _ fun s hst => h.dt_sum x s (sub' hst))
  have paired (s) (hs : s ∈ Icc 0 T) :
      HasSum (fun k => A k (f k s)) ⟪P.lift x, a.trace s⟫_ℝ :=
    (h.trace_sum s hs).mapL (innerSL ℝ (P.lift x))
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine ((paired t ht).sub (paired 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))).unique ?_
  refine hs.congr_fun fun k => ?_
  symm
  have hd (s) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => A k (f k r)) (F k s) (Icc 0 T) s :=
    (A k).hasFDerivAt.comp_hasDerivWithinAt s (h.deriv k s hs)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((show ContinuousOn (fun r => A k (f k r)) (Icc 0 T) from
      fun s hs => (hd s hs).continuousWithinAt).mono sub) ?_ (hi k)
  intro s hst
  exact (hd s (sub (Ioo_subset_Icc_self hst))).hasDerivAt
    (Icc_mem_nhds hst.1 (hst.2.trans_le ht.2))

theorem regular (h : TestData P a T atom f g) (hT : 0 < T) : Regular P a T := by
  refine ⟨h.continuous, h.traces, h.energy, ?_, h.approximable hT⟩
  intro x
  obtain ⟨hc, he⟩ := h.fixed x
  refine ⟨hc.intervalIntegrable_of_Icc hT.le, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using he t ht

end
end Navier.Shear.Nonlinear.Fourier.TestData

/-- info: 'Navier.Shear.Nonlinear.Fourier.TestData.approximable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.TestData.approximable

/-- info: 'Navier.Shear.Nonlinear.Fourier.TestData.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.TestData.fixed

/-- info: 'Navier.Shear.Nonlinear.Fourier.TestData.regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.TestData.regular
