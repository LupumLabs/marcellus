import Navier.Semantics.FourierBackground

/-! Fourier observations of real profiles, including unresolved aliases. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel
open scoped Fin.IntCast

noncomputable section

variable {cells : ℕ} [NeZero cells]

theorem coefficient_mode (ψ φ : AddChar (Fin cells) ℂ) (a : ℂ) :
    (1 / (cells : ℂ)) * coefficient ψ (mode φ a) =
      ((if ψ = φ then a else 0) + (if ψ = -φ then star a else 0)) / 2 := by
  classical
  have formula : coefficient ψ (mode φ a) =
      (a * (∑ j, (ψ - φ) j) + star a * (∑ j, (ψ + φ) j)) / 2 := by
    calc
      _ = ∑ j, (a * (ψ - φ) j + star a * (ψ + φ) j) / 2 := by
        rw [coefficient_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [mode_apply, Complex.re_eq_add_conj]
        simp only [AddChar.sub_apply, AddChar.add_apply, map_mul, Complex.star_def,
          ← AddChar.map_neg_eq_conj, neg_neg]
        ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [formula, AddChar.sum_eq_ite, AddChar.sum_eq_ite]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, Fintype.card_fin]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr (NeZero.ne cells)] <;> ring

theorem coefficient_mode_norm (ψ φ : AddChar (Fin cells) ℂ) (a : ℂ) :
    ‖(1 / (cells : ℂ)) * coefficient ψ (mode φ a)‖ ≤ ‖a‖ := by
  classical
  rw [coefficient_mode, norm_div]
  have first : ‖if ψ = φ then a else 0‖ ≤ ‖a‖ := by split_ifs <;> simp
  have second : ‖if ψ = -φ then star a else 0‖ ≤ ‖a‖ := by split_ifs <;> simp
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans (by linarith)

theorem frequency_neg (j : Fin cells) : frequency (-j) = -frequency j := by
  ext i
  simp [frequency, AddChar.circleEquivComplex, AddChar.zmod, neg_mul, mul_neg]

theorem frequency_intCast_neg (k : ℤ) : frequency ((-k : ℤ) : Fin cells) = -frequency (k : Fin cells) := by
  have cast (z : ℤ) : ZMod.finEquiv cells (z : Fin cells) = (z : ZMod cells) := by
    cases cells with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  have negative : ((-k : ℤ) : Fin cells) = -(k : Fin cells) := by
    apply (ZMod.finEquiv cells).injective
    rw [map_neg, cast, cast, Int.cast_neg]
  rw [negative, frequency_neg]

theorem frequency_intCast_eventually_injective (k j : ℤ) :
    ∀ᶠ n : ℕ in Filter.atTop, frequency (k : Fin (n + 1)) = frequency (j : Fin (n + 1)) ↔ k = j := by
  filter_upwards [Filter.eventually_ge_atTop (j - k).natAbs] with n hn
  rw [frequency.injective.eq_iff]
  constructor
  · intro same
    have cast (z : ℤ) : ZMod.finEquiv (n + 1) (z : Fin (n + 1)) = (z : ZMod (n + 1)) := rfl
    have equality := congrArg (ZMod.finEquiv (n + 1)) same
    rw [cast, cast, ZMod.intCast_eq_intCast_iff_dvd_sub] at equality
    have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs equality (by
      simpa only [Int.natAbs_natCast] using Nat.lt_succ_of_le hn)
    omega
  · rintro rfl
    rfl

end
end Navier.Semantics.CyclicSpectrum

namespace Navier.Semantics.FourierBackground.Profile

open Filter Finset HybridModel CyclicSpectrum CyclicTransport
open scoped Fin.IntCast Topology NNReal

noncomputable section

/-- Taking real parts pairs the two signed amplitudes without assuming conjugate symmetry. -/
def observedAmplitude (p : Profile) (k : ℤ) : ℂ := (p.amplitude k + star (p.amplitude (-k))) / 2

theorem observedAmplitude_neg (p : Profile) (k : ℤ) :
    p.observedAmplitude (-k) = star (p.observedAmplitude k) := by
  simp [observedAmplitude, add_comm]

theorem observedAmplitude_summable_norm (p : Profile) :
    Summable (fun k => ‖p.observedAmplitude k‖) := by
  have reflected := p.summable_norm.comp_injective (show Function.Injective (fun k : ℤ => -k) from neg_injective)
  apply ((p.summable_norm.add reflected).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [observedAmplitude, norm_div]
  norm_num only [Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (by simpa using norm_add_le (p.amplitude k) (star (p.amplitude (-k)))) (by norm_num)

theorem observedAmplitude_zero (p : Profile) :
    p.observedAmplitude 0 = ((p.amplitude 0).re : ℂ) := by
  simp only [observedAmplitude, neg_zero, Complex.re_eq_add_conj, Complex.star_def]

theorem nodes_coefficient_tendsto (p : Profile) (k : ℤ) :
    Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℂ)) *
      coefficient (frequency (k : Fin (n + 1))) p.nodes) atTop (𝓝 (p.observedAmplitude k)) := by
  classical
  let term (n : ℕ) (j : ℤ) := (1 / ((n + 1 : ℕ) : ℂ)) *
    coefficient (frequency (k : Fin (n + 1))) (mode (frequency (j : Fin (n + 1))) (p.amplitude j))
  let limit (j : ℤ) := ((if j = k then p.amplitude j else 0) +
    (if j = -k then star (p.amplitude j) else 0)) / 2
  have pointwise (j : ℤ) : Tendsto (fun n => term n j) atTop (𝓝 (limit j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [frequency_intCast_eventually_injective k j,
      frequency_intCast_eventually_injective k (-j)] with n first second
    dsimp only [term, limit]
    rw [coefficient_mode, ← frequency_intCast_neg]
    have signed : k = -j ↔ j = -k := by omega
    simp only [first, second, signed, eq_comm]
  have limit_sum : (∑' j, limit j) = p.observedAmplitude k := by
    have first : Summable (fun j : ℤ => if j = k then p.amplitude j else 0) :=
      summable_of_ne_finset_zero (s := {k}) (by
        intro j hj
        simp only [Finset.mem_singleton] at hj
        simp [hj])
    have second : Summable (fun j : ℤ => if j = -k then star (p.amplitude j) else 0) :=
      summable_of_ne_finset_zero (s := {-k}) (by
        intro j hj
        simp only [Finset.mem_singleton] at hj
        simp [hj])
    change (∑' j, ((if j = k then p.amplitude j else 0) +
      (if j = -k then star (p.amplitude j) else 0)) / 2) = _
    rw [tsum_div_const]
    rw [first.tsum_add second]
    simp [observedAmplitude]
  have convergence := tendsto_tsum_of_dominated_convergence p.summable_norm pointwise
    (Eventually.of_forall (fun n j => coefficient_mode_norm _ _ _))
  rw [limit_sum] at convergence
  convert! convergence using 1
  funext n
  rw [nodes, (coefficient _).map_tsum p.modes_summable, tsum_mul_left]

theorem initialAmount_coefficient (p : Profile) {cells : ℕ} [NeZero cells]
    (length : {L : ℝ // 0 < L}) (inverseVolume : {γ : ℝ // 0 < γ})
    (volume : (inverseVolume : ℝ) = cells / (length : ℝ)) (k : ℤ) :
    coefficient (frequency (k : Fin cells)) (p.initialAmount inverseVolume) =
      (length : ℂ) * ((1 / (cells : ℂ)) * coefficient (frequency (k : Fin cells)) p.nodes) := by
  rw [initialAmount, map_smul, Complex.real_smul, volume]
  push_cast
  field_simp

theorem initialAmount_coefficient_tendsto (p : Profile) (length : {L : ℝ // 0 < L})
    (inverseVolume : ℕ → {γ : ℝ // 0 < γ})
    (volume : ∀ n, (inverseVolume n : ℝ) = (n + 1 : ℕ) / (length : ℝ)) (k : ℤ) :
    Tendsto (fun n : ℕ => coefficient (frequency (k : Fin (n + 1)))
      (p.initialAmount (inverseVolume n))) atTop (𝓝 ((length : ℂ) * p.observedAmplitude k)) := by
  simpa only [p.initialAmount_coefficient length _ (volume _) k] using
    (p.nodes_coefficient_tendsto k).const_mul (length : ℂ)

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_mode

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_mode_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_mode_norm

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_neg

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_intCast_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_intCast_neg

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_intCast_eventually_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_intCast_eventually_injective

/-- info: 'Navier.Semantics.FourierBackground.Profile.observedAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observedAmplitude

/-- info: 'Navier.Semantics.FourierBackground.Profile.observedAmplitude_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observedAmplitude_zero

/-- info: 'Navier.Semantics.FourierBackground.Profile.nodes_coefficient_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.nodes_coefficient_tendsto

/-- info: 'Navier.Semantics.FourierBackground.Profile.initialAmount_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.initialAmount_coefficient

/-- info: 'Navier.Semantics.FourierBackground.Profile.initialAmount_coefficient_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.initialAmount_coefficient_tendsto

/-- info: 'Navier.Semantics.FourierBackground.Profile.observedAmplitude_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observedAmplitude_neg

/-- info: 'Navier.Semantics.FourierBackground.Profile.observedAmplitude_summable_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observedAmplitude_summable_norm
