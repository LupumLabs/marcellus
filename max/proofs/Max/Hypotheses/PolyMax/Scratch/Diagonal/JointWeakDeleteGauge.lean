import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMaximum

/-! # A positive price for a small correction at the target

Scale the sum of the original force norm and the exact transport
difference by the square of the target distance. It has a positive
global lower bound off the sites. This bound may depend on the entire
array and on the chosen edge. The proof does not minimize a function
at its singularities.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGauge

open Electrostatics Energy.Flux Filter Set Topology
open JointWeakDeleteMerge JointWeakDeleteTips

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j k : Fin n} {x : Space}

def gauge (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  dist x (p j)^2 * (‖field p q x‖ + ‖field p (merge q i j) x - field p q x‖)

theorem near (hp : Function.Injective p) (active : ∀ a, q a ≠ 0) (ne : i ≠ j) (x : Space) :
    ∃ h > 0, ∀ᶠ y in 𝓝 x, (∀ a, y ≠ p a) → h ≤ gauge p q i j y := by
  by_cases off : ∀ a, x ≠ p a
  · have ct : ContinuousAt (gauge p q i j) x := by
      have a := (analyticAt_field off q).continuousAt
      have b := (analyticAt_field off (merge q i j)).continuousAt
      exact ((continuousAt_id.dist continuousAt_const).pow 2).mul (a.norm.add (b.sub a).norm)
    have pos : 0 < gauge p q i j x :=
      mul_pos (pow_pos (dist_pos.mpr (off j)) _)
        (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr (live hp ne (active i) off)))
    exact ⟨_,half_pos pos,(ct.eventually (lt_mem_nhds (half_lt_self pos))).mono
      fun _ h _ => le_of_lt h⟩
  push Not at off
  obtain ⟨k,rfl⟩ := off
  have close : ∀ᶠ y in 𝓝 (p k), dist y (p k) ≤ dist y (p j) := by
    by_cases e : k = j
    · subst k
      exact Eventually.of_forall fun _ => le_rfl
    have h : dist (p k) (p k) < dist (p k) (p j) := by
      rw [dist_self]; exact dist_pos.mpr (hp.ne e)
    exact ((continuousAt_id.dist continuousAt_const).eventually_lt
      (continuousAt_id.dist continuousAt_const) h).mono fun _ hi => hi.le
  have value := abs_pos.mpr (active k)
  have low := (pole_field hp q k).eventually (lt_mem_nhds (half_lt_self value))
  refine ⟨_,half_pos value,?_⟩
  filter_upwards [close,eventually_nhdsWithin_iff.mp low] with y hy hit away
  exact (hit (away k)).le.trans
    (mul_le_mul (pow_le_pow_left₀ dist_nonneg hy 2)
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (by positivity))

theorem far (p : Fin n → Space) (mass : (∑ a, q a) ≠ 0) (i j : Fin n) :
    ∀ᶠ x in cocompact Space, |∑ a, q a| / 8 ≤ gauge p q i j x := by
  have lo := (far_field p q).eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr mass)))
  have up := (tendsto_dist_right_cocompact_atTop (p j)).eventually
    (eventually_ge_atTop (dist (p j) 0))
  filter_upwards [lo,up] with x low high
  have d : dist x 0 ≤ 2 * dist x (p j) := by linarith [dist_triangle x (p j) 0]
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg d 2)
    (norm_nonneg (field p q x))
  change |∑ a, q a| / 2 < dist x 0 ^ 2 * ‖field p q x‖ at low
  unfold gauge
  linarith only [low,e,mul_nonneg (sq_nonneg (dist x (p j)))
    (norm_nonneg (field p (merge q i j) x - field p q x))]

theorem floor (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (mass : (∑ a, q a) ≠ 0) (ne : i ≠ j) :
    ∃ h > 0, ∀ x, (∀ a, x ≠ p a) → h ≤ gauge p q i j x := by
  obtain ⟨K,compact,out⟩ := mem_cocompact.mp (far p mass i j)
  have on : ∀ᶠ h in 𝓝 (0:ℝ), ∀ x ∈ K, (∀ a, x ≠ p a) → h ≤ gauge p q i j x := by
    apply compact.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨b,bp,low⟩ := near hp active ne x
    filter_upwards [continuousAt_snd.eventually low,continuousAt_fst.eventually
      (gt_mem_nhds bp)] with z hit small off
    exact (le_of_lt small).trans (hit off)
  have pos : 0 < |∑ a, q a| / 8 := by positivity
  obtain ⟨h,hh,inside,small⟩ := Filter.nonempty_of_mem (inter_mem
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))
    (mem_nhdsWithin_of_mem_nhds (on.and (gt_mem_nhds pos))))
  refine ⟨h,hh,fun x off => ?_⟩
  by_cases h : x ∈ K
  · exact inside _ h off
  exact (le_of_lt small).trans (out h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGauge
