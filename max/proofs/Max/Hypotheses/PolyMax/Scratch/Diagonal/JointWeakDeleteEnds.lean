import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRecord
import Max.Hypotheses.PolyMax.Energy.Flux.Limits

/-! # A region adapted to the actual field change

The comparison uses c times the field difference. The rescaled
score has a direction-independent limit at each pole and at infinity.
For a nonneutral input and a net-preserving change every nonpositive
score lies in a bounded set. At a pole the sign of the limiting score
either excludes the whole neighborhood or includes a punctured one.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteEnds

open Electrostatics Energy.Flux Filter Set Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {c : ℝ} {i : Fin n}

def score (p : Fin n → Space) (q Q : Fin n → ℝ) (c : ℝ) (x : Space) :=
  ‖field p q x‖ - c * ‖field p Q x - field p q x‖

def zone (p : Fin n → Space) (q Q : Fin n → ℝ) (c : ℝ) :=
  {x | (∀ i, x ≠ p i) ∧ score p q Q c x < 0}

def tip (q Q : Fin n → ℝ) (c : ℝ) (i : Fin n) := |q i| - c * |Q i - q i|

theorem difference (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :
    field p (Q-q) x = field p Q x - field p q x := by
  simp only [field,weight,Pi.sub_apply,sub_div,sub_smul,Finset.sum_sub_distrib]

theorem pole (hp : Function.Injective p) (q Q : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    Tendsto (fun x => dist x (p i)^2 * score p q Q c x) (𝓝[≠] (p i)) (𝓝 (tip q Q c i)) := by
  refine ((pole_field hp q i).sub ((pole_field hp (Q-q) i).const_mul c)).congr ?_
  intro x
  simp only [difference,score]
  ring

theorem infinity (p : Fin n → Space) (net : (∑ i, Q i) = ∑ i, q i) (c : ℝ) :
    Tendsto (fun x => dist x 0^2 * score p q Q c x) (cocompact Space) (𝓝 |∑ i, q i|) := by
  have change := (far_field p q).sub ((far_field p (Q-q)).const_mul c)
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,net,sub_self,abs_zero,mul_zero,sub_zero]
    at change
  refine change.congr ?_
  intro x
  simp only [difference,score]
  ring

theorem bounded (p : Fin n → Space) (live : (∑ i, q i) ≠ 0)
    (net : (∑ i, Q i) = ∑ i, q i) (c : ℝ) :
    IsCompact (closure (zone p q Q c)) := by
  have hi := (infinity p net c).eventually (lt_mem_nhds (abs_pos.mpr live))
  obtain ⟨K,compact,away⟩ := mem_cocompact.mp hi
  apply compact.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ compact.isClosed
  intro x hx
  by_contra bad
  have pos : 0 < dist x 0^2 * score p q Q c x := away bad
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.2.le)

theorem outside (hp : Function.Injective p) (high : 0 < tip q Q c i) :
    p i ∉ closure (zone p q Q c) := by
  have hi := (pole hp q Q c i).eventually (lt_mem_nhds high)
  intro close
  obtain ⟨x,hx,strict⟩ := (mem_closure_iff_frequently.mp close).and_eventually
    (eventually_nhdsWithin_iff.mp hi) |>.exists
  have pos : 0 < dist x (p i)^2 * score p q Q c x := strict (hx.1 i)
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.2.le)

theorem inside (hp : Function.Injective p) (low : tip q Q c i < 0) :
    zone p q Q c ∈ 𝓝[≠] (p i) := by
  have small := (pole hp q Q c i).eventually (gt_mem_nhds low)
  have off : ∀ᶠ x in 𝓝[≠] (p i), ∀ j, x ≠ p j := by
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · subst j
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (hp.ne (Ne.symm e))).filter_mono nhdsWithin_le_nhds
  filter_upwards [small,off] with x hx away
  exact ⟨away,neg_of_mul_neg_right hx (sq_nonneg _)⟩

theorem opened (p : Fin n → Space) (q Q : Fin n → ℝ) (c : ℝ) :
    IsOpen (zone p q Q c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨off,low⟩
  have a := (analyticAt_field off q).continuousAt
  have b := (analyticAt_field off Q).continuousAt
  have cont : ContinuousAt (score p q Q c) x :=
    a.norm.sub (continuousAt_const.mul (b.sub a).norm)
  have near : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
    eventually_all.mpr fun j => eventually_ne_nhds (off j)
  exact near.and (cont.eventually (gt_mem_nhds low))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteEnds
