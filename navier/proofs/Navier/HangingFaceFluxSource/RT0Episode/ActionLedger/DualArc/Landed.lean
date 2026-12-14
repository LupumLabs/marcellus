import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Slab

/-! # Landed calibrations against the time-only dual

D8, decided per theorem.

* `PotentialLower.Verified.lower` and its consequences `twoSlab_lower`, `Staged.global_lower`,
  `Staged.timed_diagonal_lower`, and `CornerDominance.corner_lower` with `squares_lower`: time-only
  instances, the last four by their proofs, which apply `Verified.lower` or `twoSlab_lower`. A
  `Verified` slab is a time-only piece whose costate is its slope and whose envelope is minus the
  time derivative of its offset (`verified_envelope`); `verified_chain` chains them with seam
  charges and has `twoSlab_lower` as its two-piece case (`twoSlab_of_chain`). The corner bound uses
  two such slabs with their own state and rate sets. On the timed traversals of the three squares
  the landed global tests reach `97/66` (`Staged.timed_lower`), above `43/33`.
* `StopCalibration.jump_lower`: a time-only instance with constant slab costates `(1/2, 1/4)` and
  `(1/6, 1/4)`, the contact charged on the line `x₁ = 1/2`; re-derived here from
  `weak_duality` (`jump_time_only`).
* `StopCalibration.Lower` (`calibration_length`, `calibration_action`) and its uses in `Boundary`,
  `Interior`, `LandedStop`, `Route` and `Unique`: not time-only. The potential `Φ(x₁) + s x₂` is
  nonlinear in the state and calibrates the metric length; weak duality does not apply to them as
  stated. Within the bounded language a valid certificate prices strictly below an irrational
  least action (`Slab.price_lt_of_irrational`). The uniqueness statements rest on defect identities
  that weak duality does not supply.
* `Contact.contact_lower`: its proof flattens the second coordinate, a state-dependent change of
  variable, so it is not an instance as written; the same bound is one, with the non-polynomial
  costate `(1/6 then 1/3, (√2 - 1)/(6(√2 - (√2 - 1)t)))` (`contact_time_only`).
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Landed

open PotentialLower (Coord dot rate AC)

noncomputable section

/-- Partition `0, 1/4, 1`. -/
def jumpTimes (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then 1 / 4 else 1

/-- Constant costates `(1/2, 1/4)` and `(1/6, 1/4)`. -/
def jumpP (j : ℕ) : Coord := if j = 0 then (1 / 2, 1 / 4) else (1 / 6, 1 / 4)

/-- `H = 2|P|²` for the metric `I/8`. -/
def jumpQ (j : ℕ) : ℝ := if j = 0 then 5 / 8 else 13 / 72

theorem completing (P v : Coord) :
    dot P v - (v.1 ^ 2 + v.2 ^ 2) / 8 ≤ 2 * (P.1 ^ 2 + P.2 ^ 2) := by
  simp only [dot]
  nlinarith [sq_nonneg (v.1 - 4 * P.1), sq_nonneg (v.2 - 4 * P.2)]

theorem jump_env (j : ℕ) (s : ℝ) (x v : Coord) :
    dot (rate (fun _ => jumpP j) s) x + dot (jumpP j) v - (v.1 ^ 2 + v.2 ^ 2) / 8 ≤ jumpQ j := by
  have r0 : rate (fun _ => jumpP j) s = 0 := by simp [rate]
  have := completing (jumpP j) v
  rw [r0]
  simp only [dot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at this ⊢
  by_cases h : j = 0 <;> simp only [jumpP, jumpQ, h, if_true, if_false] at this ⊢ <;>
    norm_num at this ⊢ <;> linarith

theorem jumpTimes_values : jumpTimes 0 = 0 ∧ jumpTimes 1 = 1 / 4 ∧ jumpTimes 2 = 1 := by
  simp [jumpTimes]

/-- `StopCalibration.jump_lower` from `weak_duality`: the class is the same (absolutely
continuous, endpoints, the contact equation, integrable action; no state or rate constraint). -/
theorem jump_time_only {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 4)).1 = 1 / 2)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) (Ioc 0 1)) :
    7 / 24 ≤ ∫ t in (0 : ℝ)..1, ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8 := by
  obtain ⟨t0, t1, t2⟩ := jumpTimes_values
  have mono : ∀ j < 2, jumpTimes j ≤ jumpTimes (j + 1) := by
    intro j hj
    interval_cases j
    · rw [t0, t1]; norm_num
    · rw [t1, t2]; norm_num
  have chargeZ : ∀ x ∈ {x : Coord | x.1 = 1 / 2}, dot (jumpP 1 - jumpP (1 - 1)) x ≤ -1 / 6 := by
    intro x hx
    simp only [mem_setOf_eq] at hx
    simp only [jumpP, Nat.sub_self, if_true, one_ne_zero, if_false, dot, Prod.fst_sub,
      Prod.snd_sub, hx]
    norm_num
  have h := weak_duality (L := fun _ v => (v.1 ^ 2 + v.2 ^ 2) / 8) (R₁ := univ) (R₂ := univ)
    (K₁ := univ) (K₂ := univ) (Z := {x | x.1 = 1 / 2}) (N := 2) (k := 1) one_pos one_lt_two
    (t := jumpTimes) (P := fun j _ => jumpP j) (Q := fun j _ => jumpQ j) (c := fun _ => -1 / 6)
    (r := r) mono
    (fun j _ => ⟨(LipschitzWith.const (jumpP j).1).lipschitzOnWith.absolutelyContinuousOnInterval,
      (LipschitzWith.const (jumpP j).2).lipschitzOnWith.absolutelyContinuousOnInterval⟩)
    (fun j _ => intervalIntegrable_const)
    (fun j _ s _ x _ v _ => jump_env j s x v) (fun j _ _ s _ x _ v _ => jump_env j s x v)
    (fun j hj hj' => absurd hj' (by omega)) (fun j hj hj' => absurd hj' (by omega)) chargeZ
    (by rw [t0, t2]; exact hr) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (by rw [t1]; exact hit) (ae_of_all _ fun _ => mem_univ _) (ae_of_all _ fun _ => mem_univ _)
    (by rw [t0, t2]; exact finite)
  have e : (∑ j ∈ Finset.range 2, ∫ _ in jumpTimes j..jumpTimes (j + 1), jumpQ j) =
      5 / 8 * (1 / 4) + 13 / 72 * (3 / 4) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, t0, t1, Nat.reduceAdd, t2, jumpQ,
      if_true, one_ne_zero, if_false]
    norm_num
  have e' : (∑ j ∈ Finset.Ico 1 2, (fun _ => (-1 / 6 : ℝ)) j) = -1 / 6 := by
    simp [show Finset.Ico 1 2 = {1} by rfl]
  rw [e, e', t0, t2, start, finish] at h
  simp only [Nat.reduceSub, jumpP, one_ne_zero, if_false, if_true, dot] at h
  norm_num at h
  rwa [intervalIntegral.integral_div]

/-! ## The irrational contact by a time-only dual -/

/-- `w(t) = √2 - (√2 - 1)t`. -/
def wK (t : ℝ) : ℝ := Real.sqrt 2 - (Real.sqrt 2 - 1) * t

/-- `P₂(t) = (√2 - 1)/(6w(t))`, the momentum of the optimal height. -/
def P₂ (t : ℝ) : ℝ := (Real.sqrt 2 - 1) / 6 / wK t

/-- First costate coordinate on the two slabs. -/
def p₁ (j : ℕ) : ℝ := if j = 0 then 1 / 6 else 1 / 3

def halfTimes (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then 1 / 2 else 1

theorem sqrt_two_facts : Real.sqrt 2 ^ 2 = 2 ∧ 1 < Real.sqrt 2 := by
  refine ⟨Real.sq_sqrt (by norm_num), ?_⟩
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

theorem wK_pos {t : ℝ} (ht : t ≤ 1) : 1 ≤ wK t := by
  obtain ⟨-, h⟩ := sqrt_two_facts
  unfold wK
  nlinarith

/-- `P₂' = 6P₂²`: the height momentum makes the state coefficient of the envelope vanish. -/
theorem P₂_hasDerivAt {t : ℝ} (ht : t ≤ 1) : HasDerivAt P₂ (6 * P₂ t ^ 2) t := by
  have hw := wK_pos ht
  have d : HasDerivAt wK (-(Real.sqrt 2 - 1)) t :=
    ((((hasDerivAt_id' t).const_mul (Real.sqrt 2 - 1)).const_sub (Real.sqrt 2))).congr_deriv
      (by ring)
  refine ((d.inv (by linarith)).const_mul ((Real.sqrt 2 - 1) / 6)).congr_of_eventuallyEq ?_
    |>.congr_deriv ?_
  · exact Filter.Eventually.of_forall fun u => by simp [P₂, div_eq_mul_inv]
  · simp only [P₂]
    field_simp

theorem P₂_continuousOn : ContinuousOn P₂ (Icc 0 1) := fun _ ht =>
  (P₂_hasDerivAt ht.2).continuousAt.continuousWithinAt

theorem P₂_ac : AbsolutelyContinuousOnInterval P₂ 0 1 := by
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht => P₂_hasDerivAt ht.2) ((P₂_continuousOn.pow 2).const_smul (6 : ℝ))
  rw [← uIcc_of_le zero_le_one] at hK
  exact hK.absolutelyContinuousOnInterval

theorem contact_env (j : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x v : Coord)
    (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    dot (rate (fun t => (p₁ j, P₂ t)) s) x + dot (p₁ j, P₂ s) v -
      PotentialLower.action StopCalibration.Contact.contactCells x v ≤
        2 * p₁ j ^ 2 + 12 * P₂ s ^ 2 := by
  have r : rate (fun t => (p₁ j, P₂ t)) s = (0, 6 * P₂ s ^ 2) := by
    simp only [rate, deriv_const', (P₂_hasDerivAt hs.2.le).deriv]
  rw [r, StopCalibration.Contact.contact_action (by linarith [hx.2.2])]
  have hm : 0 < 2 - x.2 := by linarith [hx.2.2]
  have sq₂ : 0 ≤ (v.2 - 12 * (2 - x.2) * P₂ s) ^ 2 / (24 * (2 - x.2)) := by positivity
  have e : (v.2 - 12 * (2 - x.2) * P₂ s) ^ 2 / (24 * (2 - x.2)) =
      v.2 ^ 2 / (24 * (2 - x.2)) - P₂ s * v.2 + 6 * (2 - x.2) * P₂ s ^ 2 := by
    field_simp
    ring
  simp only [dot]
  nlinarith [sq_nonneg (v.1 - 4 * p₁ j)]

/-- `Contact.contact_lower` from `weak_duality` with a non-polynomial costate: the first
coordinate carries `1/6` then `1/3`, the second the height momentum `(√2 - 1)/(6w(t))`, the
envelope is `2p₁² + 12P₂²`, and the contact is charged `1/18` on `x₁ = 1/3`. Same class as
`contact_lower`. -/
theorem contact_time_only {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 2)).1 = 1 / 3)
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (finite : IntegrableOn (fun t => PotentialLower.action StopCalibration.Contact.contactCells
      (r t) (rate r t)) (Ioc 0 1)) :
    5 / 36 + (Real.sqrt 2 - 1) ^ 2 / 6 ≤
      ∫ t in (0 : ℝ)..1, PotentialLower.action StopCalibration.Contact.contactCells (r t)
        (rate r t) := by
  obtain ⟨b2, b1⟩ := sqrt_two_facts
  have t0 : halfTimes 0 = 0 := by simp [halfTimes]
  have t1 : halfTimes 1 = 1 / 2 := by simp [halfTimes]
  have t2 : halfTimes 2 = 1 := by simp [halfTimes]
  have inside {j : ℕ} (hj : j < 2) {s : ℝ} (hs : s ∈ Ioo (halfTimes j) (halfTimes (j + 1))) :
      s ∈ Ioo (0 : ℝ) 1 := by
    interval_cases j
    · rw [t0, t1] at hs; exact ⟨hs.1, by linarith [hs.2]⟩
    · rw [t1, t2] at hs; exact ⟨by linarith [hs.1], hs.2⟩
  have sub {j : ℕ} (hj : j < 2) : uIcc (halfTimes j) (halfTimes (j + 1)) ⊆ uIcc 0 1 := by
    interval_cases j
    · rw [t0, t1, uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (by norm_num)
    · rw [t1, t2, uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl
  have mono : ∀ j < 2, halfTimes j ≤ halfTimes (j + 1) := by
    intro j hj
    interval_cases j
    · rw [t0, t1]; norm_num
    · rw [t1, t2]; norm_num
  have Qint : ∀ j < 2, IntervalIntegrable (fun s => 2 * p₁ j ^ 2 + 12 * P₂ s ^ 2) volume
      (halfTimes j) (halfTimes (j + 1)) := fun j hj =>
    ((continuousOn_const.add (continuousOn_const.mul (P₂_continuousOn.pow 2))).mono
      (by rw [← uIcc_of_le zero_le_one]; exact sub hj)).intervalIntegrable
  have chargeZ : ∀ x ∈ {x : Coord | x.1 = 1 / 3},
      dot ((p₁ 1, P₂ (halfTimes 1)) - (p₁ (1 - 1), P₂ (halfTimes 1))) x ≤ 1 / 18 := by
    intro x hx
    simp only [mem_setOf_eq] at hx
    simp only [p₁, Nat.sub_self, if_true, one_ne_zero, if_false, dot, Prod.fst_sub,
      Prod.snd_sub, sub_self, zero_mul, add_zero, hx]
    norm_num
  have h := weak_duality (L := PotentialLower.action StopCalibration.Contact.contactCells)
    (R₁ := univ) (R₂ := univ) (K₁ := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (K₂ := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Z := {x | x.1 = 1 / 3}) (N := 2) (k := 1) one_pos
    one_lt_two (t := halfTimes) (P := fun j t => (p₁ j, P₂ t))
    (Q := fun j s => 2 * p₁ j ^ 2 + 12 * P₂ s ^ 2) (c := fun _ => 1 / 18) (r := r) mono
    (fun j hj => ⟨(LipschitzWith.const (p₁ j)).lipschitzOnWith.absolutelyContinuousOnInterval,
      P₂_ac.mono (sub hj)⟩) Qint
    (fun j hj s hs x hx v _ => contact_env j (inside (by omega) hs) x v hx)
    (fun j _ hj s hs x hx v _ => contact_env j (inside hj hs) x v hx)
    (fun j hj hj' => absurd hj' (by omega)) (fun j hj hj' => absurd hj' (by omega)) chargeZ
    (by rw [t0, t2]; exact hr)
    (fun s hs => states s (by rw [t0, t1] at hs; exact ⟨hs.1, by linarith [hs.2]⟩))
    (fun s hs => states s (by rw [t1, t2] at hs; exact ⟨by linarith [hs.1], hs.2⟩))
    (by rw [t1]; exact hit) (ae_of_all _ fun _ => mem_univ _) (ae_of_all _ fun _ => mem_univ _)
    (by rw [t0, t2]; exact finite)
  -- `∫ 12P₂² = 2[P₂]` on each slab
  have ftc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ∫ s in a..b, (2 * p₁ 0 ^ 2 * 0 + 12 * P₂ s ^ 2) = 2 * (P₂ b - P₂ a) := by
    have h' := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => 2 * P₂ s)
      (f' := fun s => 2 * p₁ 0 ^ 2 * 0 + 12 * P₂ s ^ 2) (a := a) (b := b) (fun s hs => by
        rw [uIcc_of_le hab] at hs
        exact ((P₂_hasDerivAt (hs.2.trans hb)).const_mul 2).congr_deriv (by ring))
      ((continuousOn_const.add (continuousOn_const.mul
        ((P₂_continuousOn.mono (Icc_subset_Icc ha hb)).pow 2))).intervalIntegrable_of_Icc hab)
    rw [h']
    ring
  have split (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ∫ s in a..b, (2 * p₁ j ^ 2 + 12 * P₂ s ^ 2) = 2 * p₁ j ^ 2 * (b - a) + 2 * (P₂ b - P₂ a) := by
    have c : IntervalIntegrable (fun s => 12 * P₂ s ^ 2) volume a b :=
      (continuousOn_const.mul ((P₂_continuousOn.mono (Icc_subset_Icc ha hb)).pow 2)
        ).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add intervalIntegrable_const c, intervalIntegral.integral_const,
      smul_eq_mul, ← ftc ha hab hb]
    simp only [mul_zero, zero_add]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, show Finset.Ico 1 2 = {1} by rfl,
    Finset.sum_singleton, t0, t1, t2, split 0 le_rfl (by norm_num) (by norm_num),
    split 1 (by norm_num) (by norm_num) le_rfl, start, finish] at h
  have w0 : P₂ 0 = (Real.sqrt 2 - 1) / 6 / Real.sqrt 2 := by simp [P₂, wK]
  have w1 : P₂ 1 = (Real.sqrt 2 - 1) / 6 := by simp [P₂, wK]
  rw [w0, w1] at h
  simp only [p₁, Nat.reduceSub, one_ne_zero, if_false, if_true, dot] at h
  have hb : Real.sqrt 2 ≠ 0 := by linarith
  have eq : (Real.sqrt 2 - 1) / 6 / Real.sqrt 2 = (Real.sqrt 2 - 1) / 6 * Real.sqrt 2 / 2 := by
    field_simp
    linear_combination (1 - Real.sqrt 2) * b2
  rw [eq] at h
  nlinarith [h, b2]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Landed
