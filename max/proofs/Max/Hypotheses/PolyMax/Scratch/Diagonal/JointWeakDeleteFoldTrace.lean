import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCurve
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSafe

/-! # The complete local fiber at a reached merge event

The degree-two trace is pulled back along the actual transfer parameter,
including negative donor strength. One incoming regular root fixes the
sign and forces a second spatial root throughout the nearby earlier slice.
It need not yet be known whether that second root came from an old start.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFoldTrace

open Electrostatics Challenge Folds SignSpread FoldAcceleration FoldParameter TraceSignature
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteArrival JointWeakDeleteDirection
open JointWeakDeleteCurve JointWeakDeleteMultiplicity Topology Filter Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {t : unitInterval} {x y : Space}

def localRoots (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (y : Space)
    (R : ℝ) (s : unitInterval) :=
  {z ∈ Metric.ball y R | Equilibrium p (w q (merge q i j) s) z}

theorem model (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y) :
    ∃ b : ℝ, b ≠ 0 ∧ ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 t,
      (localRoots p q i j y R s).encard =
        if 0 < b*(s.val-t.val) then 2 else if b*(s.val-t.val) < 0 then 0 else 1 := by
  obtain ⟨v,crit⟩ := critical e
  have fold := (r.smooth i j d t ⟨t.2.1,e.1.2⟩).fold _ _ crit
  have axis (k : Fin n) : ContDiff ℝ 2 (Generic.axis k) := by
    apply ContDiff.prodMk contDiff_const
    refine contDiff_pi.mpr fun l => ?_
    by_cases eq : l = k
    · simp only [eq,Pi.single_eq_same]
      exact contDiff_id
    simp only [Pi.single_eq_of_ne eq]
    exact contDiff_const
  have sm : ContDiff ℝ 2 (path p q i j) := contDiff_const.add ((axis j).sub (axis i))
  have sm1 : ContDiff ℝ 1 (path p q i j) := sm.of_le (by norm_num)
  obtain ⟨A,γ,c⟩ := curve (JointWeakDeleteCurve.smooth sm crit.root.1) crit.root.2
    (fold.onto_force sm1 crit.root.1) crit.unit ((force_fixed sm1 crit.root.1 v).trans crit.ker)
  let b := (acc γ (A (t*q i,y))).1
  have nz : b ≠ 0 := turn sm crit i fold c
  obtain ⟨code,mode⟩ := TraceChart.normal c (mul_self_pos.mpr nz)
  have away : ∀ᶠ z in 𝓝 y, ∀ k, z ≠ p k :=
    eventually_all.mpr fun k => continuousAt_id.eventually_ne (e.2.1.1 k)
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp away
  refine ⟨b*q i,mul_ne_zero nz (r.prepared.active i),?_⟩
  filter_upwards [mode,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with R normal tiny
  have ct : Continuous (fun s : unitInterval => s.val*q i) := by fun_prop
  filter_upwards [ct.continuousAt.eventually normal] with s hit
  have sets : localRoots p q i j y R s =
      TraceChart.fiber (force (path p q i j)) (s*q i) R y := by
    ext z
    simp only [localRoots,TraceChart.fiber,mem_setOf_eq,force,JointWeakDeleteDirection.segment]
    exact and_congr_right fun hz => and_iff_right (small (Metric.ball_subset_ball tiny.le hz))
  have scale : b*q i*(s.val-t.val) = b*(s*q i-t*q i) := by ring
  rw [sets,encard_congr (hit.equiv _),scale]
  exact roots _

theorem count (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y)
    (a : Hits p q i j t y x) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 t,
      (localRoots p q i j y R s).encard = if s < t then 2 else if t < s then 0 else 1 := by
  obtain ⟨b,nz,mode⟩ := model r d e
  obtain ⟨h,first⟩ := a
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,e.1.1⟩
  filter_upwards [mode,self_mem_nhdsWithin] with R normal pos
  have neg : b < 0 := by
    by_contra! bad
    obtain ⟨s,⟨close,low⟩,z,hz,on⟩ :=
      (((normal.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] t, s < t)).and
        (JointWeakDeleteApproach.before r d first (Metric.ball_mem_nhds y pos))).exists
    have lt : b*(s.val-t.val) < 0 := mul_neg_of_pos_of_neg
      (lt_of_le_of_ne bad nz.symm) (sub_neg.mpr low)
    rw [if_neg lt.not_gt,if_pos lt] at close
    have nonempty : (localRoots p q i j y R s).Nonempty := ⟨z,hz,(regular on).1⟩
    exact nonempty.ne_empty (encard_eq_zero.mp close)
  filter_upwards [normal] with s eq
  rcases lt_trichotomy s t with lo|same|hi
  · have gt := mul_pos_of_neg_of_neg neg (sub_neg.mpr (show s.val < t.val from lo))
    simpa [lo,gt] using eq
  · subst s
    simpa using eq
  have lt := mul_neg_of_neg_of_pos neg (sub_pos.mpr (show t.val < s.val from hi))
  simpa [hi,hi.not_gt,lt,lt.not_gt] using eq

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFoldTrace
