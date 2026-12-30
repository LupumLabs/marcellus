import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakGap
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRealize

/-! # Simultaneous bright rows on an entire collision packet

Both first tests exceed the same fixed fraction of the unsigned
scale. One coordinate works for every admissible height of a given
label. The selected reference has distinct rays and nonzero planar
derivative, despite the coincidences at the auxiliary layout.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakBright

open BranchPairsMoments BranchPairsData BranchCircleInverse BranchPairsDirections
open BranchPairsRayWeakClasses BranchPairsRayWeakRead BranchPairsRayWeakGap
open BranchPairsRaySigned BranchPairsRayWeakLocal
open Filter Topology Set
open PolyMax.Resolution.SplitScale (gap)

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {H : ℝ}

def Bright (z : Joint (N m)) :=
  ∀ i, ∃ k, ∀ H, Fit z i H → Above z i H k

theorem scale_cont (m : ℕ) :
    ContinuousAt (fun z => BranchPairsRayWeakClasses.scale z) (ref m) := by
  unfold BranchPairsRayWeakClasses.scale Conditioned.slope
  refine (gap_cont m).continuousAt.mul ?_
  have nz (i) : dist (ref m).2 ((ref m).1.1 i) ^ 3 ≠ 0 :=
    pow_ne_zero _ (ne_of_eq_of_ne (BranchPairsRayWeakClasses.unit m i) one_ne_zero)
  fun_prop (disch := exact nz _)

theorem anchor_cont (z : Joint (N m)) (i : Fin (N m)) (hp : 0 < H) (k : Fin 3) :
    ContinuousAt (fun w : Joint (N m) × ℝ => anchor w.1 i w.2 k) (z,H) := by
  unfold anchor
  fun_prop (disch := positivity)

theorem heights (m : ℕ) :
    ∀ᶠ z in 𝓝 (ref m), ∀ i H, Fit z i H → H ∈ band := by
  refine eventually_all.mpr fun i => ?_
  have c : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) := by fun_prop
  have mid : dist (ref m).2 ((ref m).1.1 i) ∈ Ioo (98/100:ℝ) (101/100) := by
    rw [BranchPairsRayWeakClasses.unit]
    norm_num
  filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds mid.1 mid.2)] with z bound H fit
  exact ⟨by linarith only [bound.1,fit.2],fit.1.trans bound.2.le⟩

theorem uniform (mp : 0 < m) : ∀ᶠ z in 𝓝 (ref m), Bright z := by
  have all : ∀ᶠ z in 𝓝 (ref m), ∀ i k, ∀ H ∈ band, Above z (label i k) H (coord i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro H hh
    have hp : 0 < H := by linarith [hh.1]
    have ct := (scale_cont m).comp (x := (ref m,H)) (f := Prod.fst) continuousAt_fst
    have good := detect mp i k hh
    have l := BranchPairsRayWeak.continuous (ref m) (label i k) hp 0 (coord i)
    have r := anchor_cont (ref m) (label i k) hp (coord i)
    exact (ct.eventually_lt (continuousAt_const.mul l.abs) good.1).and
      (ct.eventually_lt (continuousAt_const.mul r.abs) good.2)
  filter_upwards [heights m,all] with z fit ok i
  obtain ⟨j,k,rfl⟩ := labels i
  exact ⟨coord j,fun H h => ok j k H (fit _ _ h)⟩

theorem family (m : ℕ) (mp : 0 < m) :
    BranchPairsRayWeakStrip.Series (m := m) Bright := by
  have nonneg (i : Idx m) : 0 ≤ input i := by unfold input; split <;> norm_num
  obtain ⟨u,good,ok⟩ := BranchPairsRayWeakMove.select nonneg (uniform mp)
  exact BranchPairsRayWeakStrip.series mp good ok

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakBright
