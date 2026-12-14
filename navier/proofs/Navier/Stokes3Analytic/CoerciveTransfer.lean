import Navier.Stokes3Analytic.Energy

/-! The coercivity transfer between centres of `decay.rs` (`ReferenceDecay::transfer`).

The energy form is affine in the centre: `Q_(z')(w) - Q_z(w) = strain (z' - z) w`, the
coefficient form of `⟨B(w, z' - z), w⟩`, and `strain_le` bounds it by `H₀(z' - z)/2 E(w)`
(`energyForm_sub_le`). So `Coercive z α` and `H₀(z' - z) ≤ Δ` give `Coercive z' (α - Δ/2)`
(`coercive_translate`). This is the Rust inequality `floor = a_k - Delta_k/2`: `Delta_k` is the
`transfer` of the anchor, an upper bound of `H_0(v(t) - v(t_k))` over its cells, and `H_0 = H 0`
is the norm `AnchorNorm` and `transfer` use, `sum_m |kappa_m| |z_m|`. -/

namespace Navier.Stokes3Analytic.Energy

open Bilinear Lattice

/-- Coercivity is monotone in the level. -/
theorem Coercive.mono {ν : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {z : Coeff} {α β : ℝ}
    (hc : Coercive ν L Λ z α) (le : β ≤ α) : Coercive ν L Λ z β := fun w hw =>
  (mul_le_mul_of_nonneg_right le (energy_nonneg w)).trans (hc w hw)

/-- The coercivity transfer: `Coercive z α` and `H₀(z' - z) ≤ Δ` for finite solenoidal centres
give `Coercive z' (α - Δ/2)`. -/
theorem coercive_translate {ν : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {s t : Finset Mode}
    {z z' : Coeff} {α Δ : ℝ} (hz : FiniteSupport s z) (hz' : FiniteSupport t z')
    (sz : Solenoidal L z) (sz' : Solenoidal L z') (hc : Coercive ν L Λ z α)
    (hd : H 0 L (z' - z) ≤ Δ) : Coercive ν L Λ z' (α - Δ / 2) := by
  intro w hw
  have h1 := hc w hw
  have h2 := (abs_le.mp (energyForm_sub_le (ν := ν) hz' hz sz' sz hw.2.1 hw.2.2.2.2.1)).1
  have h3 : H 0 L (z' - z) / 2 * energy w ≤ Δ / 2 * energy w :=
    mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg w)
  rw [sub_mul]
  linarith

end Navier.Stokes3Analytic.Energy

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.Energy.Coercive.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.Coercive.mono

/-- info: 'Navier.Stokes3Analytic.Energy.coercive_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.coercive_translate
