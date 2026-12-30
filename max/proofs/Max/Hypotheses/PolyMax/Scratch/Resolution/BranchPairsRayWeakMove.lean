import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeak
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Resolving repetitions without losing the transverse chart

Starting from arbitrary nonnegative stereographic coordinates, an
analytic pencil makes all directions distinct with positive first
coordinates. At the far endpoint only the zeroth source contributes
to the transverse moment, so that moment is nonzero on a punctured
neighborhood of the near endpoint.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakMove

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsSource
open BranchArcSystem BranchCircleInverse Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {b : Idx m → ℝ}

def seed (s : ℝ) (i : Idx m) :=
  (1-s)*(2*node i + 1) + (if i = 0 then 1 else 0)

def pencil (b : Idx m → ℝ) (s : ℝ) (i : Idx m) :=
  (1-s)*b i + s*seed s i

def frame (b : Idx m → ℝ) (s : ℝ) (i : Idx m) := stereo (pencil b s i)

def reference (b : Idx m → ℝ) := (base (fun i => stereo (b i)),(0:Space))

theorem distinct (m : ℕ) : Function.Injective (seed (m := m) 0) := by
  intro i j eq
  have hi : i ≠ 0 → 1 ≤ node i := by
    intro ne
    have lt : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun e => ne (Fin.ext e)
    unfold node
    exact_mod_cast lt
  have hj : j ≠ 0 → 1 ≤ node j := by
    intro ne
    have lt : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr fun e => ne (Fin.ext e)
    unfold node
    exact_mod_cast lt
  unfold seed at eq
  apply inj _
  split_ifs at eq with a b b
  · rw [a,b]
  · rw [show node i = 0 by simp [a,node]] at eq
    linarith [hj b]
  · rw [show node j = 0 by simp [b,node]] at eq
    linarith [hi a]
  linarith

theorem separate (b : Idx m → ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective (pencil b s) := by
  suffices h : ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ i j, i ≠ j → pencil b s i ≠ pencil b s j from
    h.mono fun s hs i j eq => by_contra fun ne => hs i j ne eq
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases same : i = j
  · exact Eventually.of_forall fun _ h => (h same).elim
  by_cases tie : b i = b j
  · have ct (l : Idx m) : Continuous (fun s => seed s l) := by unfold seed; fun_prop
    have hs : ∀ᶠ s in 𝓝 (0:ℝ), seed s i ≠ seed s j :=
      ((ct i).continuousAt.ne_iff_eventually_ne (ct j).continuousAt).mp
        ((distinct m).ne same)
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h sp _ e
    rw [pencil,pencil,tie,add_right_inj] at e
    exact h (mul_left_cancel₀ (show 0 < s from sp).ne' e)
  have ct (l : Idx m) : Continuous (fun s => pencil b s l) := by unfold pencil seed; fun_prop
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), pencil b s i ≠ pencil b s j :=
    ((ct i).continuousAt.ne_iff_eventually_ne (ct j).continuousAt).mp (by simpa [pencil])
  exact (hs.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h

theorem strong (b : Idx m → ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∑ i, source 0 i * (frame b s i 0)^2 ≠ 0 := by
  let f := fun s => ∑ i, source 0 i * (frame b s i 0)^2
  have an : AnalyticOnNhd ℝ f univ := by
    intro s _
    apply Finset.analyticAt_fun_sum
    intro i _
    simp only [frame,stereo,Matrix.cons_val_zero]
    unfold pencil seed
    fun_prop (disch := positivity)
  have endp : f 1 ≠ 0 := by
    unfold f
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · norm_num [frame,stereo,pencil,seed]
      exact active _
    intro i _ hi
    simp [frame,stereo,pencil,seed,hi]
  apply Eventually.filter_mono (nhdsGT_le_nhdsNE _)
  refine ((an 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
  intro h
  exact endp (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 0) h (mem_univ 1))

theorem good (nonneg : ∀ i, 0 ≤ b i) : ∀ᶠ s in 𝓝[>] (0:ℝ), Good (frame b s) := by
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [separate b,strong b,small,self_mem_nhdsWithin] with s inj ok h sp
  refine ⟨fun _ => BranchPairsDirections.unit _,?_,?_,?_,ok⟩
  · intro i
    simp [Z,BranchCircleData.e,EuclideanSpace.inner_single_left,frame,stereo,
      Matrix.cons_val_two]
  · intro i
    have pos : 0 < s := sp
    have hp : 0 < 1-s := sub_pos.mpr h
    have pp : 0 < pencil b s i := by
      have := nonneg i
      unfold pencil seed node
      split <;> positivity
    simp only [frame,stereo,Matrix.cons_val_zero]
    positivity
  intro i j eq
  apply inj
  unfold frame at eq
  rw [← recover (pencil b s i),← recover (pencil b s j),eq]

theorem near (b : Idx m → ℝ) :
    Tendsto (fun s => (base (frame b s),(0:Space))) (𝓝[>] (0:ℝ)) (𝓝 (reference b)) := by
  have ct (i) : Continuous (fun s => frame b s i) := by
    unfold frame stereo pencil seed
    fun_prop (disch := intros; positivity)
  have cp : Continuous (fun s => p (frame b s) 0) := by
    apply continuous_pi
    intro i
    obtain ⟨j,k,rfl⟩ := labels i
    fin_cases k <;> simp [fst,snd,BranchPairsData.initial] <;> fun_prop
  have step : ContinuousAt (fun s => (base (frame b s),(0:Space))) 0 :=
    (cp.continuousAt.prodMk_nhds continuousAt_const).prodMk_nhds continuousAt_const
  have e : frame b 0 = fun i => stereo (b i) := by ext; simp [frame,pencil]
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa only [e,reference] using step.tendsto

/-- Any local estimate on the data and observation can be retained. -/
theorem select (nonneg : ∀ i, 0 ≤ b i) {P : Joint (N m) → Prop}
    (bound : ∀ᶠ z in 𝓝 (reference b), P z) :
    ∃ u : Idx m → Space, Good u ∧ ∀ᶠ z in 𝓝 (base u,0), P z := by
  obtain ⟨s,ok,hs⟩ := ((good nonneg).and ((near b).eventually bound.eventually_nhds)).exists
  exact ⟨_,ok,hs⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakMove
