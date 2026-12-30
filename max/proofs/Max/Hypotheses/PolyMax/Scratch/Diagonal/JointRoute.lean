import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowMark
import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowCrossing
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdArea

/-! # Uniform control of the entire regular lift of a named start

Fix a direction and a depth. A start is lost if some regular route
in this direction reaches the comparison level. The angular exception
applies to every finite sample at once. The threshold is halved to
allow the norm of the direction anywhere in the open square.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRoute

open Electrostatics RayTrace RayAngle RaySurface RayTube RayIntegral FlowMark
open JointThresholdDomain Resolution.SplitScale Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane}
  {x y c : Space} {u : unitInterval} {T : Finset Space}

def stays (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (a : Plane) (x : Space) :=
  ∀ c : Space, 0 < c 0 → angle c = a → ∀ u y, (u,y) ∈ route p q x c →
    field p q y 0 < 1/2^(d+1) * gap p y * Conditioned.slope p q y

def lost (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (a : Plane) (T : Finset Space) :=
  T.filter fun x => ¬stays p q d a x

theorem crossing (hq : ∀ i, q i ≠ 0) (bad : ¬stays p q d a x) :
    visits p q (surface p q (1/2^(d+1))) a x := by
  unfold stays at bad
  push Not at bad
  obtain ⟨c,cp,ea,u,z,hz,high⟩ := bad
  obtain ⟨v,y,i,hy,off,pos,eq⟩ := FlowCrossing.hit hq hz (by positivity) high
  exact ⟨i,y,c,v,⟨⟨off,pos⟩,sub_eq_zero.mpr eq⟩,cp,ea,hy⟩

omit [NeZero n] in
theorem start {S : Fin n → Set Space} (v : visits p q S a x) :
    Equilibrium p q x := by
  obtain ⟨i,y,c,u,_,_,_,hy⟩ := v
  have h : ((0:unitInterval),x) ∈ route p q x c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,hy⟩)
  exact ⟨(FlowCrossing.regular h).off,by simpa using FlowLift.signed h⟩

def price (n d : ℕ) := n * JointDepth.budget n d

theorem exception (hq : ∀ i, q i ≠ 0) (d J : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume {a ∈ RayBudget.square |
      ∃ T : Finset Space, J < (lost p q d a T).card} ≤ price n d := by
  let S := surface p q (1/2^(d+1))
  have sub : {a ∈ RayBudget.square | ∃ T : Finset Space, J < (lost p q d a T).card}
      ⊆ overflow p q S J := by
    rintro a ⟨ha,T,len⟩
    exact ⟨ha,_,len,fun _ h => crossing hq (Finset.mem_filter.mp h).2⟩
  refine (mul_le_mul_right (measure_mono sub) _).trans ?_
  rcases (overflow p q S J).eq_empty_or_nonempty with empty | ⟨a,_,T,len,all⟩
  · simp [empty]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt len)
  have root := start (all z hz)
  have active : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  have up (i) : S i ⊆ JointLimited.Above p q := inter_subset_left
  have atl (i) : Nonempty (RayAtlas.Atlas (S i)) :=
    atlas active root (by positivity) i
  apply (FlowMark.exceptional up atl J).trans
  have e (i) (_ : i ∈ Finset.univ) :
      RayApart.charge p q (S i) ≤ (JointDepth.budget n d : ℝ≥0∞) :=
    JointThresholdArea.charge active root le_rfl i
  simpa [price] using Finset.sum_le_sum e

theorem restrict (outside : ¬∃ T : Finset Space, J < (lost p q d a T).card)
    (U : Finset Space) :
    ∃ V ⊆ U, U.card ≤ J + V.card ∧ ∀ x ∈ V, stays p q d a x := by
  have small : (lost p q d a U).card ≤ J := le_of_not_gt (fun h => outside ⟨U,h⟩)
  exact ⟨U.filter (stays p q d a),Finset.filter_subset ..,by
    have eq := Finset.card_filter_add_card_filter_not (s := U) (stays p q d a)
    unfold lost at small
    omega,fun _ h => (Finset.mem_filter.mp h).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRoute
