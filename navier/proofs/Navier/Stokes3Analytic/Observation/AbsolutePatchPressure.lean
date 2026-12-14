import Navier.Stokes3Analytic.Pressure

/-! Complete finite pressure reconstruction for an absolute patch observation. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchPressure

open Bilinear

/-- The ordered pairs of signed input modes whose integer sum is `m`. -/
def orderedPairs (S : Finset Mode) (m : Mode) : Finset (Mode × Mode) :=
  (S ×ˢ S).filter fun pq => pq.1 + pq.2 = m

@[simp] theorem mem_orderedPairs {S : Finset Mode} {m : Mode} {pq : Mode × Mode} :
    pq ∈ orderedPairs S m ↔ pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 + pq.2 = m := by
  simp [orderedPairs, and_assoc]

/-- The complete pair-sum carrier, including keys whose pressure coefficient vanishes. -/
def pressureCarrier (S : Finset Mode) : Finset Mode :=
  (S ×ˢ S).image fun pq => pq.1 + pq.2

@[simp] theorem mem_pressureCarrier {S : Finset Mode} {m : Mode} :
    m ∈ pressureCarrier S ↔ ∃ p ∈ S, ∃ q ∈ S, p + q = m := by
  constructor
  · intro hm
    obtain ⟨⟨p, q⟩, hpq, sum⟩ := Finset.mem_image.mp hm
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    exact ⟨p, hp, q, hq, sum⟩
  · rintro ⟨p, hp, q, hq, sum⟩
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, sum⟩

/-- A product channel of a single field, with both orders included in the convolution. -/
noncomputable def channel (S : Finset Mode) (z : Coeff) (m : Mode) (i j : Fin 3) : ℂ :=
  ∑ pq ∈ orderedPairs S m, z pq.1 i * z pq.2 j

theorem channel_comm (S : Finset Mode) (z : Coeff) (m : Mode) (i j : Fin 3) :
    channel S z m i j = channel S z m j i := by
  unfold channel
  refine Finset.sum_equiv (Equiv.prodComm Mode Mode) ?_ ?_
  · rintro ⟨p, q⟩
    simp only [mem_orderedPairs, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [add_comm q p, and_left_comm]
  · intro pq _
    exact mul_comm _ _

/-- Contract the three diagonal and three upper triangular channels against an output wave
vector. The off-diagonal factor of two is for transposed coordinate indices. -/
noncomputable def sixNumerator (r : Fin 3 → ℂ) (C : Fin 3 → Fin 3 → ℂ) : ℂ :=
  r 0 ^ 2 * C 0 0 + r 1 ^ 2 * C 1 1 + r 2 ^ 2 * C 2 2 +
    2 * (r 0 * r 1 * C 0 1 + r 0 * r 2 * C 0 2 + r 1 * r 2 * C 1 2)

private theorem sum_components_eq_sixNumerator (r : Fin 3 → ℂ) (C : Fin 3 → Fin 3 → ℂ)
    (symmetric : ∀ i j, C j i = C i j) :
    (∑ i, ∑ j, r i * r j * C i j) = sixNumerator r C := by
  simp only [sixNumerator, Fin.sum_univ_three, symmetric 0 1, symmetric 0 2, symmetric 1 2]
  ring

/-- The six channels reconstruct the complete ordered-pair numerator. -/
theorem sum_pairs_eq_sixNumerator (S : Finset Mode) (z : Coeff) (m : Mode) (r : Fin 3 → ℂ) :
    (∑ pq ∈ orderedPairs S m, (∑ i, r i * z pq.1 i) * (∑ j, r j * z pq.2 j)) =
      sixNumerator r (channel S z m) := by
  rw [← sum_components_eq_sixNumerator r (channel S z m) (fun i j => channel_comm S z m j i)]
  simp_rw [channel, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun pq _ => by ring

/-- A finite carrier containing the entire velocity support suffices to replace the analytic
pressure numerator by the finite sum over its ordered pairs. -/
theorem tsum_pair_eq_sum {S : Finset Mode} {z : Coeff} (support : ∀ p ∉ S, z p = 0)
    (L : Lengths) (m : Mode) :
    (∑' q, Pressure.pair L z z m q) =
      ∑ pq ∈ orderedPairs S m, dot L m (z pq.1) * dot L m (z pq.2) := by
  let Q := S.filter fun q => m - q ∈ S
  have outside : ∀ q ∉ Q, Pressure.pair L z z m q = 0 := by
    intro q hq
    have missing : q ∉ S ∨ m - q ∉ S := by
      simpa only [Q, Finset.mem_filter, not_and_or] using hq
    rcases missing with hq | hp
    · simp [Pressure.pair, support _ hq, dot]
    · simp [Pressure.pair, support _ hp, dot]
  rw [tsum_eq_sum outside]
  refine Finset.sum_nbij' (fun q => (m - q, q)) Prod.snd ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro q hq
    obtain ⟨hq, hp⟩ := Finset.mem_filter.mp hq
    exact mem_orderedPairs.mpr ⟨hp, hq, sub_add_cancel m q⟩
  · intro pq hpq
    obtain ⟨hp, hq, sum⟩ := mem_orderedPairs.mp hpq
    exact Finset.mem_filter.mpr ⟨hq, by rwa [← sum, add_sub_cancel_right]⟩
  · intro pq hpq
    exact Prod.ext (by rw [← (mem_orderedPairs.mp hpq).2.2, add_sub_cancel_right]) rfl

/-- The Fourier wave vector without its common factor `2π`, cast to complex coordinates. -/
noncomputable def frequency (L : Lengths) (m : Mode) (i : Fin 3) : ℂ :=
  ((m i : ℝ) / L.L i : ℝ)

private theorem kappa_cast_eq (L : Lengths) (m : Mode) (i : Fin 3) :
    ((kappa L m i : ℝ) : ℂ) = (2 * (Real.pi : ℂ)) * frequency L m i := by
  simp only [kappa_apply, frequency, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem dot_eq_frequency (L : Lengths) (m : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    dot L m v = (2 * (Real.pi : ℂ)) * (∑ i, frequency L m i * v i) := by
  simp only [dot, kappa_cast_eq, Finset.mul_sum, mul_assoc]

private theorem norm_kappa_sq (L : Lengths) (m : Mode) :
    ((‖kappa L m‖ ^ 2 : ℝ) : ℂ) = (2 * (Real.pi : ℂ)) ^ 2 * (∑ i, frequency L m i ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, kappa_cast_eq, mul_pow, Finset.mul_sum]

theorem frequency_sq_sum_ne_zero (L : Lengths) {m : Mode} (hm : m ≠ 0) :
    (∑ i, frequency L m i ^ 2) ≠ 0 := by
  have nonzero : ‖kappa L m‖ ≠ 0 := norm_ne_zero_iff.mpr fun h =>
    hm ((Pressure.kappa_eq_zero_iff L m).mp h)
  have h := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 nonzero)
  rw [norm_kappa_sq] at h
  exact right_ne_zero_of_mul h

/-- The six-channel pressure with the physical anisotropic multiplier and the zero gauge. -/
noncomputable def sixChannelPressure (L : Lengths) (S : Finset Mode) (z : Coeff) (m : Mode) : ℂ :=
  if m = 0 then 0 else
    -sixNumerator (frequency L m) (channel S z m) / (∑ i, frequency L m i ^ 2)

/-- The finite six-channel reconstruction agrees with the analytic pressure at every mode. -/
theorem pressure_eq_sixChannelPressure {S : Finset Mode} {z : Coeff} (support : ∀ p ∉ S, z p = 0)
    (L : Lengths) (m : Mode) : Pressure.pressure L z z m = sixChannelPressure L S z m := by
  by_cases hm : m = 0
  · subst m
    simp [Pressure.pressure_zero, sixChannelPressure]
  have factor : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [sixChannelPressure, if_neg hm, Pressure.pressure, tsum_pair_eq_sum support, norm_kappa_sq]
  have pair_factor (a b : ℂ) :
      (2 * (Real.pi : ℂ) * a) * (2 * (Real.pi : ℂ) * b) = (2 * (Real.pi : ℂ)) ^ 2 * (a * b) := by
    ring
  simp_rw [dot_eq_frequency, pair_factor]
  rw [← Finset.mul_sum, sum_pairs_eq_sixNumerator, ← mul_neg, mul_div_mul_left _ _ factor]

/-- Even if a mode is outside the velocity carrier, it can be inside the pressure carrier.
Outside the complete pair-sum carrier the analytic pressure is exactly zero. -/
theorem pressure_eq_zero_outside {S : Finset Mode} {z : Coeff} (support : ∀ p ∉ S, z p = 0)
    (L : Lengths) {m : Mode} (outside : m ∉ pressureCarrier S) : Pressure.pressure L z z m = 0 := by
  have empty : orderedPairs S m = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pq hpq
    obtain ⟨hp, hq, sum⟩ := mem_orderedPairs.mp hpq
    exact outside (mem_pressureCarrier.mpr ⟨pq.1, hp, pq.2, hq, sum⟩)
  rw [Pressure.pressure, tsum_pair_eq_sum support, empty, Finset.sum_empty, neg_zero, zero_div]

namespace CrossShear

def lengths : Lengths where
  L := ![1, 2, 3]
  positive i := by fin_cases i <;> norm_num [Matrix.cons_val_two]

def xMode : Mode := ![1, 0, 0]
def yMode : Mode := ![0, 1, 0]
def carrier : Finset Mode := {xMode, -xMode, yMode, -yMode}

/-- Two signed cross shear waves on an anisotropic torus. -/
noncomputable def velocity : Coeff := fun p =>
  if p = xMode ∨ p = -xMode then WithLp.toLp 2 ![0, 1, 0]
  else if p = yMode ∨ p = -yMode then WithLp.toLp 2 ![1, 0, 0]
  else 0

theorem velocity_supported : ∀ p ∉ carrier, velocity p = 0 := by
  intro p hp
  have off : ¬ (p = xMode ∨ p = -xMode) ∧ ¬ (p = yMode ∨ p = -yMode) := by
    simpa only [carrier, Finset.mem_insert, Finset.mem_singleton, not_or, and_assoc] using hp
  simp only [velocity, if_neg off.1, if_neg off.2]

private theorem velocity_neg (p : Mode) : velocity (-p) = velocity p := by
  have flip (q : Mode) : (-p = q ∨ -p = -q) ↔ (p = q ∨ p = -q) := by
    simp only [neg_eq_iff_eq_neg, neg_neg, or_comm]
  simp only [velocity, flip]

theorem velocity_real : IsReal velocity := by
  intro p i
  rw [velocity_neg]
  unfold velocity
  split_ifs <;> fin_cases i <;> norm_num [Matrix.cons_val_two]

theorem velocity_mean_zero : MeanZero velocity := velocity_supported 0 (by decide)

theorem velocity_solenoidal : Solenoidal lengths velocity := by
  intro p
  change dot lengths p (velocity p) = 0
  unfold velocity
  split_ifs with hx hy
  · rcases hx with rfl | rfl <;>
      norm_num [dot, kappa_apply, lengths, xMode, Pi.neg_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  · rcases hy with rfl | rfl <;>
      norm_num [dot, kappa_apply, lengths, yMode, Pi.neg_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  · simp [dot]

private theorem velocity_x : velocity xMode = WithLp.toLp 2 ![0, 1, 0] := by
  simp [velocity]

private theorem velocity_y : velocity yMode = WithLp.toLp 2 ![1, 0, 0] := by
  rw [velocity, if_neg (by decide : ¬ (yMode = xMode ∨ yMode = -xMode)), if_pos (Or.inl rfl)]

private theorem pairs_positive :
    orderedPairs carrier (xMode + yMode) = {(xMode, yMode), (yMode, xMode)} := by decide

private theorem pairs_mixed :
    orderedPairs carrier (xMode - yMode) = {(xMode, -yMode), (-yMode, xMode)} := by decide

private theorem channel_positive (i j : Fin 3) :
    channel carrier velocity (xMode + yMode) i j =
      velocity xMode i * velocity yMode j + velocity yMode i * velocity xMode j := by
  rw [channel, pairs_positive, Finset.sum_pair (by decide : (xMode, yMode) ≠ (yMode, xMode))]

private theorem channel_mixed (i j : Fin 3) :
    channel carrier velocity (xMode - yMode) i j = channel carrier velocity (xMode + yMode) i j := by
  rw [channel_positive, channel, pairs_mixed,
    Finset.sum_pair (by decide : (xMode, -yMode) ≠ (-yMode, xMode)), velocity_neg]

/-- The cross-shear pressure has a nonzero positive-diagonal mode beyond the velocity carrier. -/
theorem positive_diagonal_pressure :
    xMode + yMode ∉ carrier ∧ Pressure.pressure lengths velocity velocity (xMode + yMode) = -4 / 5 := by
  refine ⟨by decide, ?_⟩
  rw [pressure_eq_sixChannelPressure velocity_supported, sixChannelPressure,
    if_neg (by decide : xMode + yMode ≠ 0)]
  simp only [sixNumerator, channel_positive, velocity_x, velocity_y]
  norm_num [frequency, lengths, xMode, yMode, Fin.sum_univ_three, Pi.add_apply, Matrix.cons_val_two]

/-- The negative signed input gives a distinct pressure mode with the opposite coefficient. -/
theorem mixed_diagonal_pressure :
    xMode - yMode ∉ carrier ∧ Pressure.pressure lengths velocity velocity (xMode - yMode) = 4 / 5 := by
  refine ⟨by decide, ?_⟩
  rw [pressure_eq_sixChannelPressure velocity_supported, sixChannelPressure,
    if_neg (by decide : xMode - yMode ≠ 0)]
  simp only [sixNumerator, channel_mixed, channel_positive, velocity_x, velocity_y]
  norm_num [frequency, lengths, xMode, yMode, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_two]

/-- Applying an unordered-pair multiplicity to the ordered-pair sum gives the wrong pressure. -/
theorem double_counting_changes_pressure :
    let m := xMode + yMode
    let bad := -(∑ pq ∈ orderedPairs carrier m,
      2 * (dot lengths m (velocity pq.1) * dot lengths m (velocity pq.2))) /
        ((‖kappa lengths m‖ ^ 2 : ℝ) : ℂ)
    bad = -8 / 5 ∧ bad ≠ Pressure.pressure lengths velocity velocity m := by
  dsimp only
  rw [← Finset.mul_sum, ← tsum_pair_eq_sum velocity_supported, ← mul_neg, mul_div_assoc,
    ← Pressure.pressure, positive_diagonal_pressure.2]
  norm_num

end CrossShear

end Navier.Stokes3Analytic.Observation.AbsolutePatchPressure

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.channel_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.channel_comm

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.sum_pairs_eq_sixNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.sum_pairs_eq_sixNumerator

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.tsum_pair_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.tsum_pair_eq_sum

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.pressure_eq_sixChannelPressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.pressure_eq_sixChannelPressure

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.pressure_eq_zero_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.pressure_eq_zero_outside

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.CrossShear.positive_diagonal_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.CrossShear.positive_diagonal_pressure

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.CrossShear.mixed_diagonal_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.CrossShear.mixed_diagonal_pressure

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.CrossShear.double_counting_changes_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchPressure.CrossShear.double_counting_changes_pressure
