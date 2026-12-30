import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBarrier

/-! # Open neighborhoods of the actual projected moving zero set

The relative error in the length test is u. A nonneutral input and a
net-preserving endpoint suffice for compact closure. The scaled test
has a limit at every pole, even one where the final strength vanishes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteChord

open Electrostatics Energy.Flux Filter Set Topology
open JointWeakDeleteEnds

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {u v : ℝ} {i : Fin n} {x : Space}

def gap (p : Fin n → Space) (q Q : Fin n → ℝ) (u : ℝ) (x : Space) :=
  ‖field p q x‖ + ‖field p Q x‖ - (1+u) * ‖field p Q x - field p q x‖

def sweep (p : Fin n → Space) (q Q : Fin n → ℝ) (u : ℝ) :=
  {x | (∀ i, x ≠ p i) ∧ gap p q Q u x < 0}

theorem open_sweep (p : Fin n → Space) (q Q : Fin n → ℝ) (u : ℝ) :
    IsOpen (sweep p q Q u) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨off,low⟩
  have a := (analyticAt_field off q).continuousAt
  have b := (analyticAt_field off Q).continuousAt
  have cont : ContinuousAt (gap p q Q u) x :=
    (a.norm.add b.norm).sub (continuousAt_const.mul (b.sub a).norm)
  have near : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
    eventually_all.mpr fun j => eventually_ne_nhds (off j)
  exact near.and (cont.eventually (gt_mem_nhds low))

theorem mono (p : Fin n → Space) (q Q : Fin n → ℝ) (le : u ≤ v) :
    sweep p q Q u ⊆ sweep p q Q v :=
  fun _ h => ⟨h.1,sub_neg.mpr ((sub_neg.mp h.2).trans_le
    (mul_le_mul_of_nonneg_right (by simpa) (norm_nonneg _)))⟩

theorem subzone (p : Fin n → Space) (q Q : Fin n → ℝ) (u : ℝ) :
    sweep p q Q u ⊆ zone p q Q (1+u) :=
  fun _ h => ⟨h.1,sub_neg.mpr ((le_add_of_nonneg_right
    (norm_nonneg _)).trans_lt (sub_neg.mp h.2))⟩

theorem compact (p : Fin n → Space) (mass : (∑ k, q k) ≠ 0)
    (net : (∑ k, Q k) = ∑ k, q k) (u : ℝ) :
    IsCompact (closure (sweep p q Q u)) :=
  (bounded p mass net _).of_isClosed_subset isClosed_closure
    (closure_mono (subzone _ _ _ u))

theorem pole_limit (hp : Function.Injective p) (q Q : Fin n → ℝ) (u : ℝ) (i : Fin n) :
    Tendsto (fun x => dist x (p i)^2 * gap p q Q u x) (𝓝[≠] (p i))
      (𝓝 (|q i| + |Q i| - (1+u) * |Q i - q i|)) := by
  refine (((pole_field hp q i).add (pole_field hp Q i)).sub
    ((pole_field hp (Q-q) i).const_mul (1+u))).congr ?_
  intro x
  simp only [difference,gap]
  ring

theorem vanishing (hp : Function.Injective p) (old : q i ≠ 0) (new : Q i = 0)
    (big : 0 < u) : sweep p q Q u ∈ 𝓝[≠] (p i) := by
  have small := (pole_limit hp q Q u i).eventually (gt_mem_nhds (show
      |q i| + |Q i| - (1+u) * |Q i - q i| < 0 by
    rw [new,abs_zero,add_zero,zero_sub,abs_neg]
    exact sub_neg.mpr (lt_mul_of_one_lt_left (abs_pos.mpr old) (lt_add_of_pos_right 1 big))))
  have off : ∀ᶠ x in 𝓝[≠] (p i), ∀ j, x ≠ p j := by
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · subst j
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (hp.ne (Ne.symm e))).filter_mono nhdsWithin_le_nhds
  filter_upwards [small,off] with x hx away
  exact ⟨away,neg_of_mul_neg_right hx (sq_nonneg _)⟩

theorem at_pole (hp : Function.Injective p) (touch : p i ∈ closure (sweep p q Q u)) :
    |q i| + |Q i| ≤ (1+u) * |Q i - q i| := by
  by_contra! e
  have hi := (pole_limit hp q Q u i).eventually (lt_mem_nhds (sub_pos.mpr e))
  obtain ⟨z,hz,strict⟩ := (mem_closure_iff_frequently.mp touch).and_eventually
    (eventually_nhdsWithin_iff.mp hi) |>.exists
  have pos : 0 < dist z (p i)^2 * gap p q Q u z := strict (hz.1 i)
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz.2.le)

theorem at_point (off : ∀ i, x ≠ p i) (touch : x ∈ closure (sweep p q Q u)) :
    ‖field p q x‖ + ‖field p Q x‖ ≤ (1+u) * ‖field p Q x - field p q x‖ := by
  have a := (analyticAt_field off q).continuousAt
  have b := (analyticAt_field off Q).continuousAt
  have cont : ContinuousAt (gap p q Q u) x :=
    (a.norm.add b.norm).sub (continuousAt_const.mul (b.sub a).norm)
  by_contra! e
  obtain ⟨z,hz,strict⟩ := ((mem_closure_iff_frequently.mp touch).and_eventually
    (cont.eventually (lt_mem_nhds (sub_pos.mpr e)))).exists
  exact hz.2.not_ge (le_of_lt strict)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteChord
