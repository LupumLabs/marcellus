import Navier.Semantics.CyclicModes

/-! Physical Fourier phases and the existing barycentric concentration readout. -/

namespace Navier.Semantics.CyclicTransport

open Finset HybridModel CyclicSpectrum
open scoped NNReal Fin.IntCast Topology

noncomputable section

def phase (length : {L : ℝ // 0 < L}) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((-(waveNumber length k * x) : ℝ) : ℂ) * Complex.I)

@[simp] theorem phase_norm (length : {L : ℝ // 0 < L}) (k : ℤ) (x : ℝ) :
    ‖phase length k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_neg (length : {L : ℝ // 0 < L}) (k : ℤ) (x : ℝ) :
    phase length (-k) x = star (phase length k x) := by
  have frequency : waveNumber length (-k) = -waveNumber length k := by
    dsimp [waveNumber]
    push_cast
    ring
  simp only [phase, frequency, neg_mul, neg_neg]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    neg_mul, mul_neg, neg_neg]

theorem phase_add (length : {L : ℝ // 0 < L}) (k j : ℤ) (x : ℝ) :
    phase length (k + j) x = phase length k x * phase length j x := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  unfold waveNumber
  push_cast
  ring

theorem phase_mul_star (length : {L : ℝ // 0 < L}) (k j : ℤ) (x : ℝ) :
    phase length k x * star (phase length j x) = phase length (k - j) x := by
  rw [← phase_neg, ← phase_add]
  simp only [sub_eq_add_neg]

theorem phase_distance (length : {L : ℝ // 0 < L}) (k : ℤ) (x y : ℝ) :
    ‖phase length k x - phase length k y‖ ≤ |waveNumber length k| * |x - y| := by
  apply (exp_leftHalfPlane (by simp) (by simp)).trans_eq
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  rw [show -(waveNumber length k * x) - -(waveNumber length k * y) =
    -(waveNumber length k * (x - y)) by ring, abs_neg, abs_mul]

variable {cells : ℕ} [NeZero cells]

theorem frequency_mesh_phase (length : {L : ℝ // 0 < L}) (k j : ℤ) :
    frequency (k : Fin cells) (-((j : Fin cells))) =
      phase length k ((meshSpacing cells length : ℝ) * j) := by
  have cast_neg : -(j : Fin cells) = ((-j : ℤ) : Fin cells) := by
    apply (ZMod.finEquiv cells).injective
    rw [map_neg]
    have cast (m : ℤ) : ZMod.finEquiv cells (m : Fin cells) = (m : ZMod cells) := by
      cases cells with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl
    rw [cast, cast, Int.cast_neg]
  rw [cast_neg, frequency_intCast_apply]
  unfold phase waveNumber meshSpacing
  congr 2
  push_cast
  have positive := length.property.ne'
  field_simp [Complex.ofReal_ne_zero.mpr positive]

variable {L : ℝ} [Fact (0 < L)]

/-- The phase estimate is uniform in position, including the periodic seam. -/
theorem deposit_phase_error (k : ℤ) (position : AddCircle L) :
    ‖star (coefficient (frequency (k : Fin cells)) (deposit (0 : Field cells) ⟨position, 1⟩)) -
      phase ⟨L, Fact.out⟩ k (AddCircle.equivIco L 0 position : ℝ)‖ ≤
      |waveNumber ⟨L, Fact.out⟩ k| * (meshSpacing cells ⟨L, Fact.out⟩ : ℝ) := by
  let length : {L : ℝ // 0 < L} := ⟨L, Fact.out⟩
  let h : ℝ := meshSpacing cells length
  let z := coordinate cells position
  let f := Int.fract z
  let j : ℤ := ⌊z⌋
  let x : ℝ := AddCircle.equivIco L 0 position
  have positive : 0 < h := (meshSpacing cells length).property
  have lower : 0 ≤ f := Int.fract_nonneg _
  have upper : f ≤ 1 := (Int.fract_lt_one _).le
  have coordinate_eq : h * z = x := by
    dsimp [h, z, x, coordinate, meshSpacing, length]
    field_simp [NeZero.ne cells, (Fact.out : 0 < L).ne']
  have split : z = j + f := (Int.floor_add_fract z).symm
  have left_distance : |h * j - x| ≤ h := by
    rw [← coordinate_eq, split]
    have eq : h * (j : ℝ) - h * (j + f) = -(h * f) := by ring
    rw [eq, abs_neg, abs_of_nonneg (mul_nonneg positive.le lower)]
    exact (mul_le_mul_of_nonneg_left upper positive.le).trans_eq (mul_one h)
  have right_distance : |h * (j + 1 : ℤ) - x| ≤ h := by
    rw [← coordinate_eq, split]
    push_cast
    have eq : h * ((j : ℝ) + 1) - h * (j + f) = h * (1 - f) := by ring
    rw [eq, abs_of_nonneg (mul_nonneg positive.le (sub_nonneg.mpr upper))]
    exact (mul_le_mul_of_nonneg_left (sub_le_self 1 lower) positive.le).trans_eq (mul_one h)
  have formula : star (coefficient (frequency (k : Fin cells))
      (deposit (0 : Field cells) ⟨position, 1⟩)) =
      (1 - (f : ℂ)) * phase length k (h * j) + (f : ℂ) * phase length k (h * (j + 1 : ℤ)) := by
    simp only [deposit, mul_one, zero_add, map_add, coefficient_single, map_mul,
      Complex.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
      finRotate_apply]
    have cast_add : (j : Fin cells) + 1 = ((j + 1 : ℤ) : Fin cells) := by
      apply (ZMod.finEquiv cells).injective
      rw [map_add, map_one]
      have cast (m : ℤ) : ZMod.finEquiv cells (m : Fin cells) = (m : ZMod cells) := by
        cases cells with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ n => rfl
      rw [cast, cast, Int.cast_add, Int.cast_one]
    change (((1 - f : ℝ) : ℂ) * frequency (k : Fin cells) (-(j : Fin cells)) +
      (f : ℂ) * frequency (k : Fin cells) (-((j : Fin cells) + 1))) = _
    rw [cast_add, frequency_mesh_phase, frequency_mesh_phase]
    push_cast
    rfl
  rw [formula]
  change ‖(1 - (f : ℂ)) * phase length k (h * j) + (f : ℂ) * phase length k (h * (j + 1 : ℤ)) -
    phase length k x‖ ≤ |waveNumber length k| * h
  have identity : (1 - (f : ℂ)) * phase length k (h * j) +
      (f : ℂ) * phase length k (h * (j + 1 : ℤ)) - phase length k x =
      (1 - (f : ℂ)) * (phase length k (h * j) - phase length k x) +
      (f : ℂ) * (phase length k (h * (j + 1 : ℤ)) - phase length k x) := by ring
  rw [identity]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg lower,
    abs_of_nonneg (sub_nonneg.mpr upper)]
  have left_bound := (phase_distance length k (h * j) x).trans
    (mul_le_mul_of_nonneg_left left_distance (abs_nonneg _))
  have right_bound := (phase_distance length k (h * (j + 1 : ℤ)) x).trans
    (mul_le_mul_of_nonneg_left right_distance (abs_nonneg _))
  calc
    _ ≤ (1 - f) * (|waveNumber length k| * h) + f * (|waveNumber length k| * h) :=
      add_le_add (mul_le_mul_of_nonneg_left left_bound (sub_nonneg.mpr upper))
        (mul_le_mul_of_nonneg_left right_bound lower)
    _ = _ := by ring

/-- A mesh-independent cap keeps unresolved modes under an absolutely summable majorant. -/
def readoutError (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) (k : ℤ) : ℝ :=
  if |2 * Real.pi * k / (cells : ℝ)| ≤ 1 then
    min 2 ((T : ℝ) * symbolError D v (meshSpacing cells length) (waveNumber length k) +
      |waveNumber length k| * (meshSpacing cells length : ℝ))
  else 2

theorem readoutError_nonnegative (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) (k : ℤ) :
    0 ≤ readoutError cells D v length T k := by
  unfold readoutError
  split
  · exact le_min (by norm_num) (add_nonneg
      (mul_nonneg T.coe_nonneg (symbolError_nonnegative _ _ _ _))
      (mul_nonneg (abs_nonneg _) (meshSpacing cells length).property.le))
  · norm_num

theorem readoutError_le_two (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) (k : ℤ) :
    readoutError cells D v length T k ≤ 2 := by
  unfold readoutError
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem readoutError_tendsto_zero (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) (k : ℤ) :
    Filter.Tendsto (fun n : ℕ => readoutError (n + 1) D v length T k) Filter.atTop (𝓝 0) := by
  have angle : Filter.Tendsto (fun n : ℕ =>
      |(meshSpacing (n + 1) length : ℝ) * waveNumber length k|) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul, abs_zero] using
      ((mesh_spacing_tendsto_zero length).mul_const (waveNumber length k)).abs
  have resolved := (tendsto_order.mp angle).2 1 (by norm_num)
  have bound : Filter.Tendsto (fun n : ℕ =>
      (T : ℝ) * symbolError D v (meshSpacing (n + 1) length) (waveNumber length k) +
        |waveNumber length k| * (meshSpacing (n + 1) length : ℝ)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((mesh_symbolError_limit D v length (waveNumber length k)).const_mul (T : ℝ)).add
        ((mesh_spacing_tendsto_zero length).const_mul |waveNumber length k|)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => readoutError_nonnegative _ D v length T k))
    ?_ bound
  filter_upwards [resolved] with n hn
  rw [mesh_phase] at hn
  rw [readoutError, if_pos hn.le]
  exact min_le_right _ _

private theorem exp_scaled_norm {z : ℂ} (hz : z.re ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp ((t : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonneg_of_nonpos ht hz

/-- Actual barycentric sampling, with the same bound at seam and coincident-node meshes. -/
theorem deposited_multiplier_error (D : ℝ≥0) (v : ℝ) (T : ℝ≥0)
    (position : AddCircle L) (k : ℤ) {t : ℝ} (time : t ∈ Set.Icc 0 (T : ℝ)) :
    ‖Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
        (coefficients D v (meshSpacing cells ⟨L, Fact.out⟩)) (frequency (k : Fin cells))) *
          star (coefficient (frequency (k : Fin cells)) (deposit (0 : Field cells) ⟨position, 1⟩)) -
      Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber ⟨L, Fact.out⟩ k)) *
          phase ⟨L, Fact.out⟩ k (AddCircle.equivIco L 0 position : ℝ)‖ ≤
        readoutError cells D v ⟨L, Fact.out⟩ T k := by
  let length : {L : ℝ // 0 < L} := ⟨L, Fact.out⟩
  let a := Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
    (coefficients D v (meshSpacing cells length)) (frequency (k : Fin cells)))
  let b := Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))
  let w := star (coefficient (frequency (k : Fin cells)) (deposit (0 : Field cells) ⟨position, 1⟩))
  let z := phase length k (AddCircle.equivIco L 0 position : ℝ)
  have an : ‖a‖ ≤ 1 := exp_scaled_norm (symbol_re_nonpositive _ _) time.1
  have bn : ‖b‖ ≤ 1 := exp_scaled_norm (continuumSymbol_re_nonpositive _ _ _) time.1
  have wn : ‖w‖ ≤ 1 := by
    rw [norm_star]
    apply normalized_coefficient_norm
    · exact deposit_nonnegative _ _ (fun _ => le_rfl) (by norm_num)
    · simpa using deposit_mass (0 : Field cells) ⟨position, 1⟩
  have zn : ‖z‖ = 1 := phase_norm _ _ _
  have cap : ‖a * w - b * z‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, zn, mul_one]
    have aw := mul_le_one₀ an (norm_nonneg _) wn
    linarith
  change ‖a * w - b * z‖ ≤ readoutError cells D v length T k
  unfold readoutError
  split
  · rename_i resolved
    apply le_min cap
    have identity : a * w - b * z = (a - b) * w + b * (w - z) := by ring
    rw [identity]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have modal := mesh_multiplier_error D v length k resolved time
    have stencil := deposit_phase_error (cells := cells) k position
    calc
      _ ≤ ‖a - b‖ * 1 + 1 * ‖w - z‖ := add_le_add
        (mul_le_mul_of_nonneg_left wn (norm_nonneg _))
        (mul_le_mul_of_nonneg_right bn (norm_nonneg _))
      _ ≤ _ := by simpa only [mul_one, one_mul] using add_le_add modal stencil
  · exact cap

end
end Navier.Semantics.CyclicTransport

/-- info: 'Navier.Semantics.CyclicTransport.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase

/-- info: 'Navier.Semantics.CyclicTransport.phase_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_norm

/-- info: 'Navier.Semantics.CyclicTransport.phase_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_distance

/-- info: 'Navier.Semantics.CyclicTransport.frequency_mesh_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.frequency_mesh_phase

/-- info: 'Navier.Semantics.CyclicTransport.deposit_phase_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.deposit_phase_error

/-- info: 'Navier.Semantics.CyclicTransport.readoutError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.readoutError

/-- info: 'Navier.Semantics.CyclicTransport.readoutError_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.readoutError_nonnegative

/-- info: 'Navier.Semantics.CyclicTransport.readoutError_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.readoutError_le_two

/-- info: 'Navier.Semantics.CyclicTransport.readoutError_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.readoutError_tendsto_zero

/-- info: 'Navier.Semantics.CyclicTransport.deposited_multiplier_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.deposited_multiplier_error

/-- info: 'Navier.Semantics.CyclicTransport.phase_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_neg

/-- info: 'Navier.Semantics.CyclicTransport.phase_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_add

/-- info: 'Navier.Semantics.CyclicTransport.phase_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_mul_star
