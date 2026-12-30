import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixMatrix
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneUnit

/-! # A rational product on its p-adic exponent line

A valuation bound at one extends to the full line. Removing the last
coordinate by a unit shear gives the product of d principal powers up
to that precision. The denominator clearing factor is carried explicitly.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCharacter

open scoped Padic
open SixMatrix OneUnit Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {d p s V R : ℕ} [Fact p.Prime] {γ : Roots d} {c : Keys d}
variable {b : Fin (d + 1) → ℤ_[p]} {u : ℤ_[p]}

theorem coe_prod {ι : Type*} [Fintype ι] (f : ι → ℤ_[p]) :
    ((∏ i, f i : ℤ_[p]) : ℚ_[p]) = ∏ i, (f i : ℚ_[p]) :=
  map_prod (PadicInt.Coe.ringHom (p := p)) f _

def along (hs : 0 < s) (b : Fin (d + 1) → ℤ_[p]) (c : Keys d) (z : ℤ_[p]) :=
  ∏ i, principalPower hs (b i) (z * c i)

theorem one (hs : 0 < s) (hb : ∀ i, Lift s (γ i) (b i)) (c : Keys d) :
    ((along hs b c 1 - 1 : ℤ_[p]) : ℚ_[p]) = ↑(form γ c - 1) := by
  rw [along, PadicInt.coe_sub, PadicInt.coe_one, coe_prod, form, Rat.cast_sub, Rat.cast_one,
    Rat.cast_prod]
  simp only [one_mul, signed hs (hb _)]

theorem extend (hs : 0 < s) (hb : ∀ i, Lift s (γ i) (b i)) (nz : form γ c ≠ 1)
    (high : (V : ℤ) ≤ padicValRat p (form γ c - 1)) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ V ∣ along hs b c z - 1 := by
  have ct : Continuous (along hs b c) :=
    continuous_finsetProd _ fun i _ => (Power.continuous hs (b i)).comp
      (continuous_id.mul continuous_const)
  refine Power.extend ct ?_ ?_ ((divisibility (one hs hb c) (sub_ne_zero.mpr nz)).mpr high) z
  · simp [along, Power.zero]
  intro x y
  simp only [along, add_mul, Power.add, Finset.prod_mul_distrib]

def ordinate (hs : 0 < s) (b : Fin (d + 1) → ℤ_[p]) (m : Input d) (l : ℕ) :=
  ∏ i, principalPower hs (b i) (l * (m i : ℤ_[p]))

theorem lift_ordinate (hs : 0 < s) (hb : ∀ i, Lift s (γ i) (b i)) (m : Input d) (l : ℕ) :
    (ordinate hs b m l : ℚ_[p]) = ↑(nodes γ m ^ l) := by
  rw [ordinate, coe_prod, nodes, ← Finset.prod_pow, Rat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Nat.cast_mul, natural hs (hb i), ← pow_mul, mul_comm]

theorem paid_eq (hs : 0 < s) (hb : ∀ i, Lift s (γ i) (b i))
    {m : Input d} (bound : ∀ i, m i ≤ R) (l : ℕ) :
    (paid γ R m : ℤ_[p]) ^ l = (den γ R : ℤ_[p]) ^ l * ordinate hs b m l := by
  apply Subtype.ext
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_intCast,
    PadicInt.coe_intCast, lift_ordinate hs hb, ← Rat.cast_intCast, cast_paid γ bound,
    Rat.cast_mul, Rat.cast_intCast, mul_pow, Rat.cast_pow]

def x (u : ℤ_[p]) (c : Keys d) (m : Input d) (i : Fin d) :=
  (m i.castSucc : ℤ_[p]) - u * m (Fin.last d) * c i.castSucc

theorem coord_eq (hu : (c (Fin.last d) : ℤ_[p]) * u = 1) (m : Input d) (i : Fin d) :
    (coord c m i : ℤ_[p]) = c (Fin.last d) * x u c m i := by
  simp only [coord, x, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination m (Fin.last d) * (c i.castSucc : ℤ_[p]) * hu

def base (hs : 0 < s) (b : Fin (d + 1) → ℤ_[p]) (u : ℤ_[p]) (c : Keys d)
    (m : Input d) (l : ℕ) :=
  ∏ i : Fin d, principalPower hs (b i.castSucc) (l * x u c m i)

theorem factor (hs : 0 < s) (b : Fin (d + 1) → ℤ_[p])
    (hu : (c (Fin.last d) : ℤ_[p]) * u = 1) (m : Input d) (l : ℕ) :
    ordinate hs b m l = base hs b u c m l * along hs b c (l * u * m (Fin.last d)) := by
  rw [ordinate, along, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc
    (fun i => principalPower hs (b i) (l * u * m (Fin.last d) * c i)), base,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Power.add]
    congr 1
    unfold x
    ring
  congr 1
  linear_combination -(l * (m (Fin.last d) : ℤ_[p])) * hu

theorem error (hs : 0 < s) (hb : ∀ i, Lift s (γ i) (b i)) (nz : form γ c ≠ 1)
    (hu : (c (Fin.last d) : ℤ_[p]) * u = 1)
    (high : (V : ℤ) ≤ padicValRat p (form γ c - 1)) (m : Input d) (l : ℕ) :
    (p : ℤ_[p]) ^ V ∣ ordinate hs b m l - base hs b u c m l := by
  rw [factor hs b hu, ← mul_sub_one]
  exact dvd_mul_of_dvd_right (extend hs hb nz high _) _

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCharacter
