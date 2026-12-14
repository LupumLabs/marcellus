import Navier.Endpoint.Uniformization
import Navier.Endpoint.Stability

/-! The normalized finite series approximates the same stored-rate exponential. -/

namespace Navier.Endpoint.Uniformization

noncomputable section

def Kernel.stiffness (kernel : Kernel) (duration : ℚ) (time : 0 ≤ duration) : Stiffness :=
  ⟨duration * kernel.val.outgoing, mul_nonneg time kernel.property.le⟩

theorem Kernel.incoming_step (kernel : Kernel) (q : Vector kernel) (i : Fin kernel.val.cells) :
    kernel.val.incoming (fun j => (q j : ℝ)) i =
      (kernel.val.outgoing : ℝ) * (kernel.step q i : ℝ) := by
  rw [Ring.incoming_apply]
  simp only [Kernel.step, Kernel.right, Kernel.left, Rat.cast_add, Rat.cast_mul, Rat.cast_div]
  have positive : (0 : ℝ) < kernel.val.outgoing := by exact_mod_cast kernel.property
  field_simp

theorem Kernel.incoming_iterate (kernel : Kernel) (q : Vector kernel) (k : Nat) :
    (kernel.val.incoming ^ k) (fun j => (q j : ℝ)) =
      fun i => (kernel.val.outgoing : ℝ) ^ k * (kernel.iterate q k i : ℝ) := by
  induction k with
  | zero => simp [Kernel.iterate]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change kernel.val.incoming ((kernel.val.outgoing : ℝ) ^ k •
      (fun i => (kernel.iterate q k i : ℝ))) = _
    rw [map_smul]
    funext i
    change (kernel.val.outgoing : ℝ) ^ k * kernel.val.incoming (fun j => (kernel.iterate q k j : ℝ)) i = _
    rw [kernel.incoming_step]
    simp only [Kernel.iterate, pow_succ]
    ring

theorem Kernel.series_term (kernel : Kernel) (duration : ℚ) (time : 0 ≤ duration)
    (q : Vector kernel) (k : Nat) (i : Fin kernel.val.cells) :
    (((k.factorial : ℝ)⁻¹) • ((duration : ℝ) • kernel.val.incoming) ^ k) (fun j => (q j : ℝ)) i =
      (weight (kernel.stiffness duration time) k * kernel.iterate q k i : ℚ) := by
  rw [smul_pow, smul_apply, smul_apply, kernel.incoming_iterate]
  simp only [Pi.smul_apply, smul_eq_mul, weight, Kernel.stiffness]
  push_cast
  ring

theorem Kernel.weighted_le_exp (kernel : Kernel) (duration : ℚ) (time : 0 ≤ duration)
    (q : Vector kernel) (nonnegative : ∀ i, 0 ≤ q i) (k : Nat) (i : Fin kernel.val.cells) :
    (kernel.weighted (kernel.stiffness duration time) q k i : ℝ) ≤
      (NormedSpace.exp ((duration : ℝ) • kernel.val.incoming)) (fun j => (q j : ℝ)) i := by
  let operator := (duration : ℝ) • kernel.val.incoming
  let evaluation := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.apply ℝ (State kernel.val) (fun j => (q j : ℝ)))
  have summable := (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator).map evaluation evaluation.continuous
  have terms (n : Nat) : evaluation (((n.factorial : ℝ)⁻¹) • operator ^ n) =
      (weight (kernel.stiffness duration time) n * kernel.iterate q n i : ℚ) :=
    kernel.series_term duration time q n i
  have positive (n : Nat) : 0 ≤ evaluation (((n.factorial : ℝ)⁻¹) • operator ^ n) := by
    rw [terms]
    exact_mod_cast mul_nonneg (weight_nonneg _ _) (kernel.iterate_nonnegative q nonnegative n i)
  have below := summable.sum_le_tsum (Finset.range (k + 1)) (fun n _ => positive n)
  rw [NormedSpace.exp_eq_tsum ℝ]
  change _ ≤ evaluation (∑' n : Nat, ((n.factorial : ℝ)⁻¹) • operator ^ n)
  rw [evaluation.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator)]
  simpa only [terms, Kernel.weighted, Rat.cast_sum] using below

/-- Unnormalized truncation is componentwise below the positive exponential. -/
theorem Kernel.truncated_below (kernel : Kernel) (duration : ℚ) (time : 0 ≤ duration)
    (q : Vector kernel) (nonnegative : ∀ i, 0 ≤ q i) (k : Nat) (i : Fin kernel.val.cells) :
    Real.exp (-((kernel.stiffness duration time).val : ℝ)) *
        (kernel.weighted (kernel.stiffness duration time) q k i : ℝ) ≤
      kernel.val.endpoint duration (fun j => (q j : ℝ)) i := by
  rw [Ring.endpoint, kernel.val.exp_factor]
  change _ ≤ Real.exp (-((duration : ℝ) * (kernel.val.outgoing : ℝ))) * _
  have same : ((kernel.stiffness duration time).val : ℝ) = (duration : ℝ) * kernel.val.outgoing := by
    simp [Kernel.stiffness]
  rw [same]
  exact mul_le_mul_of_nonneg_left (kernel.weighted_le_exp duration time q nonnegative k i)
    (Real.exp_pos _).le

def retainedWeight (theta : Stiffness) (k : Nat) : ℝ :=
  Real.exp (-(theta.val : ℝ)) * (weightSum theta k : ℝ)

theorem retainedWeight_bounds (theta : Stiffness) (k : Nat) :
    0 ≤ retainedWeight theta k ∧ retainedWeight theta k ≤ 1 := by
  have sumPositive : (0 : ℝ) < weightSum theta k := by exact_mod_cast weightSum_positive theta k
  refine ⟨mul_nonneg (Real.exp_pos _).le sumPositive.le, ?_⟩
  have finite : (weightSum theta k : ℝ) ≤ Real.exp (theta.val : ℝ) := by
    simpa [weightSum, weight] using Real.sum_le_exp_of_nonneg (by exact_mod_cast theta.property) (k + 1)
  have scaled := mul_le_mul_of_nonneg_left finite (Real.exp_pos (-(theta.val : ℝ))).le
  simpa [retainedWeight, ← Real.exp_add] using scaled

theorem Kernel.center_tail (kernel : Kernel) (duration : ℚ) (time : 0 ≤ duration)
    (q : Vector kernel) (nonnegative : ∀ i, 0 ≤ q i) (k : Nat) :
    distance (fun i => (kernel.center (kernel.stiffness duration time) q k i : ℝ))
      (kernel.val.endpoint duration (fun i => (q i : ℝ))) ≤
      2 * (∑ i, (q i : ℝ)) * (1 - retainedWeight (kernel.stiffness duration time) k) := by
  let theta := kernel.stiffness duration time
  let center : State kernel.val := fun i => (kernel.center theta q k i : ℝ)
  let truncated : State kernel.val := fun i => Real.exp (-(theta.val : ℝ)) * (kernel.weighted theta q k i : ℝ)
  have centerMass : (∑ i, center i) = ∑ i, (q i : ℝ) := by
    change (∑ i, (kernel.center theta q k i : ℝ)) = _
    exact_mod_cast kernel.center_mass theta q k
  have centerPositive (i : Fin kernel.val.cells) : 0 ≤ center i := by
    change (0 : ℝ) ≤ (kernel.center theta q k i : ℝ)
    exact_mod_cast kernel.center_nonnegative theta q nonnegative k i
  have scaled (i : Fin kernel.val.cells) : truncated i = retainedWeight theta k * center i := by
    dsimp [truncated, center, retainedWeight, Kernel.center]
    push_cast
    field_simp [ne_of_gt (weightSum_positive theta k)]
  have belowCenter (i : Fin kernel.val.cells) : truncated i ≤ center i := by
    rw [scaled]
    exact mul_le_of_le_one_left (centerPositive i) (retainedWeight_bounds theta k).2
  have belowEndpoint (i : Fin kernel.val.cells) :
      truncated i ≤ kernel.val.endpoint duration (fun j => (q j : ℝ)) i :=
    kernel.truncated_below duration time q nonnegative k i
  have truncatedMass : (∑ i, truncated i) = retainedWeight theta k * (∑ i, (q i : ℝ)) := by
    simp only [scaled, ← Finset.mul_sum, centerMass]
  have bound := distance_triangle center truncated (kernel.val.endpoint duration (fun i => (q i : ℝ)))
  rw [distance_of_below center truncated belowCenter,
    distance_symm truncated, distance_of_below _ truncated belowEndpoint,
    kernel.val.endpoint_mass, centerMass, truncatedMass] at bound
  change distance center _ ≤ _
  nlinarith

abbrev TailDegree (theta : Stiffness) := { k : Nat // theta.val < k + 2 }

def TailDegree.ratio {theta : Stiffness} (degree : TailDegree theta) : ℚ :=
  theta.val / (degree.val + 2)

def TailDegree.majorant {theta : Stiffness} (degree : TailDegree theta) : ℚ :=
  weight theta (degree.val + 1) / (1 - degree.ratio)

def TailDegree.fraction {theta : Stiffness} (degree : TailDegree theta) : ℚ :=
  degree.majorant / (weightSum theta degree.val + degree.majorant)

theorem TailDegree.ratio_nonnegative {theta : Stiffness} (degree : TailDegree theta) : 0 ≤ degree.ratio :=
  div_nonneg theta.property (by positivity)

theorem TailDegree.ratio_lt_one {theta : Stiffness} (degree : TailDegree theta) : degree.ratio < 1 :=
  (div_lt_one (by positivity : (0 : ℚ) < degree.val + 2)).mpr degree.property

theorem TailDegree.majorant_nonnegative {theta : Stiffness} (degree : TailDegree theta) : 0 ≤ degree.majorant :=
  div_nonneg (weight_nonneg _ _) (sub_nonneg.mpr degree.ratio_lt_one.le)

theorem TailDegree.fraction_nonneg {theta : Stiffness} (degree : TailDegree theta) : 0 ≤ degree.fraction :=
  div_nonneg degree.majorant_nonnegative
    (add_nonneg (weightSum_positive _ _).le degree.majorant_nonnegative)

theorem TailDegree.fraction_lt_one {theta : Stiffness} (degree : TailDegree theta) : degree.fraction < 1 :=
  (div_lt_one (add_pos_of_pos_of_nonneg (weightSum_positive _ _) degree.majorant_nonnegative)).mpr
    (lt_add_of_pos_left _ (weightSum_positive _ _))

theorem weight_hasSum (theta : Stiffness) :
    HasSum (fun n => (weight theta n : ℝ)) (Real.exp (theta.val : ℝ)) := by
  have series := (NormedSpace.expSeries_summable' (𝕂 := ℝ) (theta.val : ℝ)).hasSum
  have value : (∑' n : Nat, ((n.factorial : ℝ)⁻¹) • (theta.val : ℝ) ^ n) = Real.exp (theta.val : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  rw [value] at series
  have terms : (fun n => (weight theta n : ℝ)) =
      fun n => ((n.factorial : ℝ)⁻¹) • (theta.val : ℝ) ^ n := by
    funext n
    dsimp [weight]
    push_cast
    ring
  rw [terms]
  exact series

theorem TailDegree.weight_bound {theta : Stiffness} (degree : TailDegree theta) (n : Nat) :
    weight theta (n + (degree.val + 1)) ≤ weight theta (degree.val + 1) * degree.ratio ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have index : n + 1 + (degree.val + 1) = (n + (degree.val + 1)) + 1 := by omega
    rw [index, weight_succ, pow_succ]
    have denominator : (degree.val + 2 : ℚ) ≤ (n + (degree.val + 1) : Nat) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
    calc
      theta.val * weight theta (n + (degree.val + 1)) / ((n + (degree.val + 1) : Nat) + 1) ≤
          theta.val * weight theta (n + (degree.val + 1)) / (degree.val + 2) :=
        div_le_div_of_nonneg_left (mul_nonneg theta.property (weight_nonneg _ _)) (by positivity) denominator
      _ = weight theta (n + (degree.val + 1)) * degree.ratio := by unfold TailDegree.ratio; ring
      _ ≤ (weight theta (degree.val + 1) * degree.ratio ^ n) * degree.ratio :=
        mul_le_mul_of_nonneg_right ih degree.ratio_nonnegative
      _ = _ := by ring

theorem TailDegree.exp_remainder {theta : Stiffness} (degree : TailDegree theta) :
    Real.exp (theta.val : ℝ) - (weightSum theta degree.val : ℝ) ≤ (degree.majorant : ℝ) := by
  have shifted := (weight_hasSum theta).summable.sum_add_tsum_nat_add (degree.val + 1)
  rw [(weight_hasSum theta).tsum_eq] at shifted
  have geometric := (hasSum_geometric_of_lt_one
    (by exact_mod_cast degree.ratio_nonnegative : (0 : ℝ) ≤ degree.ratio)
    (by exact_mod_cast degree.ratio_lt_one : (degree.ratio : ℝ) < 1)).mul_left
      (weight theta (degree.val + 1) : ℝ)
  have tails := ((weight_hasSum theta).summable.comp_injective (add_left_injective (degree.val + 1))).tsum_le_tsum
    (fun n => by
      change (weight theta (n + (degree.val + 1)) : ℝ) ≤ _
      exact_mod_cast degree.weight_bound n) geometric.summable
  rw [geometric.tsum_eq] at tails
  have finiteSum : (∑ n ∈ Finset.range (degree.val + 1), (weight theta n : ℝ)) =
      (weightSum theta degree.val : ℝ) := by simp [weightSum]
  rw [finiteSum] at shifted
  have upper : (weight theta (degree.val + 1) : ℝ) * (1 - (degree.ratio : ℝ))⁻¹ =
      (degree.majorant : ℝ) := by simp [TailDegree.majorant, div_eq_mul_inv]
  rw [upper] at tails
  change (∑' n : Nat, (weight theta (n + (degree.val + 1)) : ℝ)) ≤ (degree.majorant : ℝ) at tails
  linarith only [shifted, tails]

theorem TailDegree.retained_error {theta : Stiffness} (degree : TailDegree theta) :
    1 - retainedWeight theta degree.val ≤ (degree.fraction : ℝ) := by
  have denominator : (0 : ℝ) < (weightSum theta degree.val : ℝ) + degree.majorant := by
    exact_mod_cast add_pos_of_pos_of_nonneg (weightSum_positive theta degree.val) degree.majorant_nonnegative
  have inverse : Real.exp (-(theta.val : ℝ)) * Real.exp (theta.val : ℝ) = 1 := by
    rw [← Real.exp_add]; simp
  have bound := mul_le_mul_of_nonneg_left degree.exp_remainder (Real.exp_pos (-(theta.val : ℝ))).le
  rw [mul_sub, inverse] at bound
  have total : (0 : ℝ) < weightSum theta degree.val := by exact_mod_cast weightSum_positive theta degree.val
  have final := mul_le_mul_of_nonneg_left bound total.le
  simp only [TailDegree.fraction, Rat.cast_div, Rat.cast_add]
  apply (le_div_iff₀ denominator).mpr
  dsimp [retainedWeight]
  calc
    _ = (degree.majorant : ℝ) +
        ((weightSum theta degree.val : ℝ) * (1 - Real.exp (-(theta.val : ℝ)) * (weightSum theta degree.val : ℝ)) -
          (weightSum theta degree.val : ℝ) * (Real.exp (-(theta.val : ℝ)) * (degree.majorant : ℝ))) := by ring!
    _ ≤ (degree.majorant : ℝ) + 0 := add_le_add le_rfl (sub_nonpos.mpr final)
    _ = _ := add_zero _

theorem Kernel.center_tail_rational (kernel : Kernel) (duration : ℚ) (time : 0 ≤ duration)
    (q : Vector kernel) (nonnegative : ∀ i, 0 ≤ q i) (degree : TailDegree (kernel.stiffness duration time)) :
    distance (fun i => (kernel.center (kernel.stiffness duration time) q degree.val i : ℝ))
      (kernel.val.endpoint duration (fun i => (q i : ℝ))) ≤
      (2 * (∑ i, q i) * degree.fraction : ℚ) := by
  have mass : (0 : ℝ) ≤ 2 * (∑ i, (q i : ℝ)) := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by exact_mod_cast nonnegative i)
  have bound := mul_le_mul_of_nonneg_left degree.retained_error mass
  push_cast
  exact (kernel.center_tail duration time q nonnegative degree.val).trans bound

end
end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Kernel.stiffness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.stiffness

/-- info: 'Navier.Endpoint.Uniformization.Kernel.incoming_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.incoming_step

/-- info: 'Navier.Endpoint.Uniformization.Kernel.incoming_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.incoming_iterate

/-- info: 'Navier.Endpoint.Uniformization.Kernel.series_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.series_term

/-- info: 'Navier.Endpoint.Uniformization.Kernel.weighted_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.weighted_le_exp

/-- info: 'Navier.Endpoint.Uniformization.Kernel.truncated_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.truncated_below

/-- info: 'Navier.Endpoint.Uniformization.retainedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.retainedWeight

/-- info: 'Navier.Endpoint.Uniformization.retainedWeight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.retainedWeight_bounds

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_tail

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.ratio

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.majorant

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.fraction

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.ratio_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.ratio_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.ratio_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.ratio_lt_one

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.majorant_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.majorant_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.fraction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.fraction_nonneg

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.fraction_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.fraction_lt_one

/-- info: 'Navier.Endpoint.Uniformization.weight_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weight_hasSum

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.weight_bound

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.exp_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.exp_remainder

/-- info: 'Navier.Endpoint.Uniformization.TailDegree.retained_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailDegree.retained_error

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_tail_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_tail_rational
