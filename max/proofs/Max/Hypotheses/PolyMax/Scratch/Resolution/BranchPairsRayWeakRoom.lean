import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakDebit

/-! # Fixed separation for the quiet strip

Choose the initial weakness depth before fixing the directions.
Resolving the repetitions once gives a strictly positive separation
common to all sufficiently close data. This choice precedes the
field depth, the two contraction parameters and the observations.
The same rows can therefore be tested at a much smaller tolerance,
chosen using the actual separation of this fixed reference.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRoom

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsGeneric BranchPairsRayBasin BranchPairsRayWeakStrip
open BranchPairsScale (size)
open Filter Topology Metric Finset

set_option autoImplicit false
noncomputable section

variable {m d : ℕ} {u : Idx m → Space} {s R h B δ : ℝ} {a : Data (N m)}

structure Room (s : ℝ) (z : Joint (N m)) : Prop where
  apart : ∀ i j, i ≠ j → s ≤ dist (z.1.1 i) (z.1.1 j)
  near : ∀ i, dist z.2 (z.1.1 i) ≤ 2

def layout (d : ℕ) (s : ℝ) (z : Joint (N m)) := Quiet d z ∧ Room s z

theorem choose (good : Good u) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ᶠ z in 𝓝 (base u,0), Room s z := by
  let f : Fin (N m) × Fin (N m) → ℝ := fun ij =>
    if ij.1 = ij.2 then 1 else dist ((base u).1 ij.1) ((base u).1 ij.2)
  obtain ⟨r,_,best⟩ := exists_min_image univ f univ_nonempty
  have rp : 0 < f r := by
    unfold f
    split
    · exact zero_lt_one
    next h => exact dist_pos.mpr ((distinct good).ne h)
  have le : f r ≤ 1 := by simpa [f] using best (0,0) (mem_univ _)
  have far : ∀ᶠ z in 𝓝 ((base u,0) : Joint (N m)), ∀ i j, i ≠ j →
      f r / 2 ≤ dist (z.1.1 i) (z.1.1 j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i = j
    · exact Eventually.of_forall fun _ h => (h ne).elim
    have t : f r / 2 < dist ((base u).1 i) ((base u).1 j) :=
      (half_lt_self rp).trans_le (by simpa [f,ne] using best (i,j) (mem_univ _))
    have c : Continuous (fun z : Joint (N m) => dist (z.1.1 i) (z.1.1 j)) := by fun_prop
    exact ((c.continuousAt (x := (base u,0))).eventually (lt_mem_nhds t)).mono
      fun _ h _ => le_of_lt h
  have close : ∀ᶠ z in 𝓝 ((base u,0) : Joint (N m)), ∀ i, dist z.2 (z.1.1 i) ≤ 2 := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) := by fun_prop
    have t : dist 0 ((base u).1 i) < 2 := by rw [BranchPairsRayMoment.unit good]; norm_num
    exact ((c.continuousAt (x := (base u,0))).eventually (gt_mem_nhds t)).mono fun _ h => le_of_lt h
  exact ⟨f r / 2,half_pos rp,by linarith,(far.and close).mono fun _ q => ⟨q.1,q.2⟩⟩

theorem family (m d : ℕ) (mp : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ Series (m := m) (layout d s) := by
  have ok : ∀ᶠ z in 𝓝 (BranchPairsRayWeakMove.reference (fun _ : Idx m => 1)), Quiet d z :=
    (BranchPairsRayWeakLocal.uniform mp d).and (BranchPairsRayWeakPlan.cheap mp d)
  obtain ⟨u,good,ev⟩ := BranchPairsRayWeakMove.select (fun _ => zero_le_one) ok
  obtain ⟨s,pos,le,window⟩ := choose good
  exact ⟨s,pos,le,series mp good (ev.and window)⟩

theorem actual (m d : ℕ) (mp : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ B : ℝ, ∃ (a : Data (N m)) (R h δ : ℝ),
      0 < R ∧ 0 < h ∧ 0 < δ ∧ Replay (layout d s) a B R h δ := by
  obtain ⟨s,sp,le,u,_,R,rp,K,kp,main⟩ := family m d mp
  refine ⟨s,sp,le,fun B => ?_⟩
  have near : Tendsto (fun t : ℝ => (t,t)) (𝓝[>] (0:ℝ)) (𝓝 (0 : ℝ × ℝ)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,pass,gt⟩ := ((near.eventually (main B)).and self_mem_nhdsWithin).exists
  have tp : 0 < t := gt
  obtain ⟨a,ha⟩ := (pass tp tp).exists
  exact ⟨a,R,t,_,rp,tp,mul_pos kp (BranchPairsMargin.positive m tp tp),ha⟩

theorem net (test : Replay (layout d s) a B R h δ) : (∑ i, a.2 i) ≠ 0 :=
  test.1.1.regular.2.2.1.good.mass

theorem quiet (test : Replay (layout d s) a B R h δ) : Replay (Quiet d) a B R h δ :=
  ⟨test.1,fun y hy => (test.2 y hy).1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRoom
