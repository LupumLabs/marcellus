import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchProbe

/-! # All the strict comparisons survive a common perturbation

The anchor data stay fixed. Only the target charge vector varies,
so the continuity here is on a finite dimensional weight space.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchLimit

open Electrostatics Conditioned SignSpread.EventModel Set JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate
open JointMixedSliceMap JointMixedStar JointMixedRegularTest JointOrderPhysical JointOrderCoord
open JointOrderScale JointOrderSign JointOrderStar JointOrderRim JointOrderCurve
open JointBridgeDeparture JointMixedLocus
open JointBatchSection JointBatchThrough
open JointBatchProbe JointBatchSign Filter Topology
open JointBatchCross JointMixedLinear JointOrderSpread JointDosePower
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {x y z : Space} {k : Axis} {h : ℝ → Point} {w : Point}

def hits (p : Fin n → Space) (q Q : Fin n → ℝ) (j : Fin n) (m : ℕ)
    (T : Finset Space) := T.filter (Claim p q Q j m)

omit [NeZero n] in
theorem force (p : Fin n → Space) (x : Space) : Continuous fun b : Fin n → ℝ => field p b x := by
  unfold field Electrostatics.weight
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).div_const _).smul continuous_const

omit [NeZero n] in
theorem signal (p : Fin n → Space) (q : Fin n → ℝ) (k : Axis) (x : Space) :
    Continuous fun Q => projected p q (Q-q) k x :=
  (read (J p q x) k).continuous_of_finiteDimensional.comp
    ((force p x).comp (continuous_id.sub continuous_const))

theorem size (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    Continuous fun Q => magnitude p (Q-q) x := by
  have ct : Continuous fun b : Fin n → ℝ => slope p b x :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).abs.div_const _
  exact ((continuous_const.mul ct).max (force p x).norm).comp
    (continuous_id.sub continuous_const)

theorem persists (hx : Claim p q Q j m x) : ∀ᶠ R in 𝓝 Q, Claim p q R j m x := by
  obtain ⟨i,di,y,pair,k,vi,⟨small,sg⟩,w,hw,high⟩ := hx
  have sx := (signal p q k x).continuousAt (x := Q)
  have sw := (signal p q k w.2).continuousAt (x := Q)
  have mag := (size p q x).continuousAt (x := Q)
  have a := (tendsto_const_nhds.mul mag).eventually_lt sx.abs small
  have b := tendsto_const_nhds.eventually_lt (tendsto_const_nhds.mul sx) sg
  have c := (tendsto_const_nhds.mul (tendsto_const_nhds.mul sw)).eventually_lt
    tendsto_const_nhds high
  filter_upwards [a,b,c] with R a' b' c'
  exact ⟨i,di,y,pair,k,vi,⟨a',b'⟩,w,hw,c'⟩

theorem stable (p : Fin n → Space) (q Q : Fin n → ℝ) (j : Fin n) (m : ℕ) (T : Finset Space) :
    ∀ᶠ R in 𝓝 Q, hits p q Q j m T ⊆ hits p q R j m T := by
  have keep : ∀ᶠ R in 𝓝 Q, ∀ x : ↥(hits p q Q j m T), Claim p q R j m x.val :=
    eventually_all.mpr fun x => persists (Finset.mem_filter.mp x.property).2
  filter_upwards [keep] with R h
  exact fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,h ⟨x,hx⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchLimit
