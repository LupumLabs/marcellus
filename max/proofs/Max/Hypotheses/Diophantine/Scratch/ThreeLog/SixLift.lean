import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRational
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lifting

/-! # Exact valuation loss for a common factor of all exponents

Principal rational units have numerator and denominator prime to p.
Apply integer lifting to these two coprime integers. The condition at
two is imposed before simplifying by the gcd of the exponent vector.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixLift

open SixMatrix OneUnit

set_option autoImplicit false
noncomputable section

variable {d p s n g : ℕ} {γ : Roots d} {c : Keys d} {a : ℚ} [hp : Fact p.Prime]

theorem principal (hs : 0 < s) (units : ∀ i, Principal p s (γ i)) (c : Keys d) :
    Principal p s (form γ c) :=
  Finset.prod_induction _ (Principal p s) (fun _ _ => OneUnit.mul)
    (iff_valuation.mpr (Or.inl rfl)) (fun i _ => power hs (units i) _)

theorem depth (pos : 0 < a) (ne : a ≠ 1) (u : Principal p s a) :
    (p : ℤ) ^ s ∣ a.num - a.den := by
  have v := (iff_valuation.mp u).resolve_left ne
  rw [OneSmall.subtract, padicValRat.div (Int.cast_ne_zero.mpr (OneSmall.numerator pos ne).1)
    (Nat.cast_ne_zero.mpr a.den_ne_zero), padicValRat.of_int, padicValRat.of_nat] at v
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

theorem reduced (hs : 0 < s) (h : (p : ℤ) ^ s ∣ a.num - a.den) :
    ¬(p : ℤ) ∣ a.num ∧ ¬p ∣ a.den := by
  have r : (p : ℤ) ∣ a.num - a.den := (dvd_pow_self _ hs.ne').trans h
  have both (u : (p : ℤ) ∣ a.num) (v : (p : ℤ) ∣ a.den) : False := by
    have t : p ∣ 1 := by
      rw [← a.reduced.gcd_eq_one]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp u) (by exact_mod_cast v)
    exact hp.out.ne_one (Nat.dvd_one.mp t)
  constructor
  · intro u
    exact both u ((dvd_sub_right u).mp r)
  intro v
  have w : (p : ℤ) ∣ a.den := by exact_mod_cast v
  exact both ((dvd_sub_left w).mp r) w

theorem valuation (pos : 0 < a) (ne : a ≠ 1) (unit : ¬p ∣ a.den) :
    padicValRat p (a - 1) = (padicValInt p (a.num - a.den) : ℤ) := by
  rw [OneSmall.subtract, padicValRat.div (Int.cast_ne_zero.mpr (OneSmall.numerator pos ne).1)
    (Nat.cast_ne_zero.mpr a.den_ne_zero), padicValRat.of_int, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd unit, Nat.cast_zero, sub_zero]

theorem exact_loss (hs : 0 < s) (even : p = 2 → 2 ≤ s) (hg : 0 < g) (pos : 0 < a)
    (u : Principal p s a) (nz : a ^ g ≠ 1) :
    padicValRat p (a ^ g - 1) = padicValRat p (a - 1) + (padicValNat p g : ℤ) := by
  have ne : a ≠ 1 := fun h => nz (by rw [h, one_pow])
  have h := depth pos ne u
  obtain ⟨num, den⟩ := reduced hs h
  have unit : ¬p ∣ (a ^ g).den := by
    rw [Rat.den_pow]
    exact fun d => den (hp.out.dvd_of_dvd_pow d)
  have h' := (OneSmall.numerator (pow_pos pos _) nz).1
  rw [Rat.num_pow, Rat.den_pow, Nat.cast_pow] at h'
  rw [valuation (pow_pos pos _) nz unit, valuation pos ne den, Rat.num_pow, Rat.den_pow,
    Nat.cast_pow, Lifting.powers hs even h num (OneSmall.numerator pos ne).1 hg h', Nat.cast_add]

theorem bounded (hg : 0 < g) (le : g ≤ 2 ^ n) : padicValNat p g ≤ n := by
  have dvd := (padicValNat_dvd_iff_le (p := p) hg.ne').mpr (le_refl _)
  have h : 2 ^ padicValNat p g ≤ 2 ^ n :=
    (Nat.pow_le_pow_left hp.out.two_le _).trans ((Nat.le_of_dvd hg dvd).trans le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixLift
