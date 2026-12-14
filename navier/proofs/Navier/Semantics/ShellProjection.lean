import Navier.Semantics.RadialPreparation

/-! Sharp information loss for conservative shell observations, before dynamic reduction. -/

namespace Navier.Semantics.ShellProjection

open Finset MovingRadial RadialPreparation

noncomputable section

def lower (volume remainder amount : ℝ) : ℝ := max 0 ((amount - remainder) / volume)

def upper (volume amount : ℝ) : ℝ := min 1 (amount / volume)

/-- The remainder is an aggregate amount constrained by its unsaturated capacity. -/
theorem feasible_iff (v w m x : ℝ) (hv : 0 < v) :
    x ∈ Set.Icc (lower v w m) (upper v m) ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ m - v * x ∈ Set.Icc (0 : ℝ) w := by
  simp only [Set.mem_Icc, lower, upper, max_le_iff, le_min_iff,
    div_le_iff₀ hv, le_div_iff₀ hv]
  constructor
  · rintro ⟨⟨h0, hw⟩, ⟨h1, hm⟩⟩
    exact ⟨⟨h0, h1⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨h0, h1⟩, ⟨hm, hw⟩⟩
    exact ⟨⟨h0, by nlinarith⟩, ⟨h1, by nlinarith⟩⟩

theorem bounds_ordered (v w m : ℝ) (hv : 0 < v) (hw : 0 ≤ w)
    (hm : m ∈ Set.Icc (0 : ℝ) (v + w)) : lower v w m ≤ upper v m := by
  unfold lower upper
  refine max_le (le_min zero_le_one (div_nonneg hm.1 hv.le)) (le_min ?_ ?_)
  · apply (div_le_iff₀ hv).2
    linarith [hm.2]
  · exact div_le_div_of_nonneg_right (by linarith) hv.le

theorem lower_attainable (v w m : ℝ) (hv : 0 < v) (hw : 0 ≤ w)
    (hm : m ∈ Set.Icc (0 : ℝ) (v + w)) :
    lower v w m ∈ Set.Icc (0 : ℝ) 1 ∧
      m - v * lower v w m ∈ Set.Icc (0 : ℝ) w :=
  (feasible_iff v w m _ hv).1 ⟨le_rfl, bounds_ordered v w m hv hw hm⟩

theorem upper_attainable (v w m : ℝ) (hv : 0 < v) (hw : 0 ≤ w)
    (hm : m ∈ Set.Icc (0 : ℝ) (v + w)) :
    upper v m ∈ Set.Icc (0 : ℝ) 1 ∧
      m - v * upper v m ∈ Set.Icc (0 : ℝ) w :=
  (feasible_iff v w m _ hv).1 ⟨bounds_ordered v w m hv hw hm, le_rfl⟩

/-- A nonempty remainder realizes any admitted aggregate amount by a uniform concentration. -/
theorem remainder_realization {n : ℕ} (volumes : Fin n → ℝ) (amount : ℝ)
    (capacity : 0 < ∑ i, volumes i) (admitted : amount ∈ Set.Icc (0 : ℝ) (∑ i, volumes i)) :
    amount / (∑ i, volumes i) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∑ i, volumes i * (amount / (∑ j, volumes j))) = amount := by
  refine ⟨⟨div_nonneg admitted.1 capacity.le, (div_le_iff₀ capacity).2 (by simpa using admitted.2)⟩, ?_⟩
  rw [← sum_mul]
  exact mul_div_cancel₀ _ (ne_of_gt capacity)

/-- Signed internal redistribution connects equal-amount representatives in the face ledger. -/
theorem representative_transfer (stock escaped v m x y : ℝ) :
    advance (account stock ![v * x, m - v * x] escaped) ![0, -(v * (y - x)), 0] =
      account stock ![v * y, m - v * y] escaped := by
  have first : v * x + v * (y - x) = v * y := by ring
  have second : m - v * x - v * (y - x) = m - v * y := by ring
  rw [internal_redistribution, first, second]

theorem representative_total (stock escaped v m x y : ℝ) :
    (∑ i, account stock ![v * x, m - v * x] escaped i) =
      ∑ i, account stock ![v * y, m - v * y] escaped i := by
  rw [← representative_transfer stock escaped v m x y, advance_total]

theorem frozen_rate_interval (k d lo hi x : ℝ) (hk : 0 ≤ k) (hd : 0 < d)
    (hx : x ∈ Set.Icc lo hi) :
    frozenTransfer k d x ∈ Set.Icc (frozenTransfer k d hi) (frozenTransfer k d lo) := by
  have hden : k + d ≠ 0 := ne_of_gt (by linarith)
  have high := frozen_transfer_difference k d x hi hden
  have low := frozen_transfer_difference k d lo x hden
  have a : 0 ≤ k * d * (hi - x) / (k + d) :=
    div_nonneg (mul_nonneg (mul_nonneg hk hd.le) (sub_nonneg.mpr hx.2)) (by linarith)
  have b : 0 ≤ k * d * (x - lo) / (k + d) :=
    div_nonneg (mul_nonneg (mul_nonneg hk hd.le) (sub_nonneg.mpr hx.1)) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Equal retained observations force one prediction, irrespective of its implementation. -/
theorem observation_error_floor {State Observed : Type*} (observe : State → Observed)
    (rate : State → ℝ) (predict : Observed → ℝ) (a b : State)
    (same : observe a = observe b) :
    |rate a - rate b| / 2 ≤
      max (|predict (observe a) - rate a|) (|predict (observe b) - rate b|) := by
  rw [← same]
  have triangle := abs_add_le (rate a - predict (observe a)) (predict (observe a) - rate b)
  rw [sub_add_sub_cancel] at triangle
  rw [abs_sub_comm (rate a) (predict (observe a))] at triangle
  have first := le_max_left (|predict (observe a) - rate a|) (|predict (observe a) - rate b|)
  have second := le_max_right (|predict (observe a) - rate a|) (|predict (observe a) - rate b|)
  linarith

theorem midpoint_error (lo hi x : ℝ) (hx : x ∈ Set.Icc lo hi) :
    |(lo + hi) / 2 - x| ≤ (hi - lo) / 2 := by
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2]

/-- The endpoint lower bound and a midpoint predictor coincide on the entire feasible interval. -/
theorem frozen_minimax (k d lo hi prediction : ℝ) (hk : 0 ≤ k) (hd : 0 < d)
    (ordered : lo ≤ hi) :
    (frozenTransfer k d lo - frozenTransfer k d hi) / 2 ≤
      max (|prediction - frozenTransfer k d lo|) (|prediction - frozenTransfer k d hi|) ∧
    ∀ x ∈ Set.Icc lo hi,
      |(frozenTransfer k d lo + frozenTransfer k d hi) / 2 - frozenTransfer k d x| ≤
        (frozenTransfer k d lo - frozenTransfer k d hi) / 2 := by
  have order := (frozen_rate_interval k d lo hi lo hk hd ⟨le_rfl, ordered⟩).1
  have floor := observation_error_floor (fun _ : ℝ => ()) id (fun _ => prediction)
    (frozenTransfer k d lo) (frozenTransfer k d hi) rfl
  dsimp at floor
  rw [abs_of_nonneg (sub_nonneg.mpr order)] at floor
  refine ⟨floor, ?_⟩
  intro x hx
  simpa [add_comm] using midpoint_error _ _ _ (frozen_rate_interval k d lo hi x hk hd hx)

/-- The earlier exact equal-inventory example now gives a quantitative unavoidable error. -/
theorem total_only_error_floor (predict : ℝ → ℝ) :
    (3 / 16 : ℝ) ≤ max (|predict (19 / 10) - frozenTransfer 1 3 0|)
      (|predict (19 / 10) - frozenTransfer 1 3 (1 / 2)|) := by
  have result := observation_error_floor
    (fun p : ℝ × ℝ => (7 / 3) * p.1 + (19 / 3) * p.2)
    (fun p : ℝ × ℝ => frozenTransfer 1 3 p.1) predict
    (0, 3 / 10) (1 / 2, 11 / 95) (by norm_num)
  norm_num [frozenTransfer, MovingKinetics.diffusiveTrace] at result ⊢
  exact result

end

end Navier.Semantics.ShellProjection

/-- info: 'Navier.Semantics.ShellProjection.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.feasible_iff

/-- info: 'Navier.Semantics.ShellProjection.bounds_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.bounds_ordered

/-- info: 'Navier.Semantics.ShellProjection.lower_attainable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.lower_attainable

/-- info: 'Navier.Semantics.ShellProjection.upper_attainable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.upper_attainable

/-- info: 'Navier.Semantics.ShellProjection.remainder_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.remainder_realization

/-- info: 'Navier.Semantics.ShellProjection.representative_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.representative_transfer

/-- info: 'Navier.Semantics.ShellProjection.representative_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.representative_total

/-- info: 'Navier.Semantics.ShellProjection.frozen_rate_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.frozen_rate_interval

/-- info: 'Navier.Semantics.ShellProjection.observation_error_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.observation_error_floor

/-- info: 'Navier.Semantics.ShellProjection.midpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.midpoint_error

/-- info: 'Navier.Semantics.ShellProjection.total_only_error_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.total_only_error_floor

/-- info: 'Navier.Semantics.ShellProjection.frozen_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellProjection.frozen_minimax
