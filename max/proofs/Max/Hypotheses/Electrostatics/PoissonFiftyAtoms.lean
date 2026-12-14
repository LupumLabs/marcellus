import Max.Hypotheses.Electrostatics.OddSphereFischer

/-! # Fifty weighted directions on the unit sphere

Squared coordinates have denominator 66. Each coordinate with nonzero
square has two possible signs. The ten orbit masses are the perturbed
weights certificate, with common denominator 14095620000.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty

open TwoShell

set_option autoImplicit false
noncomputable section

private def squares : Fin 10 → Exponent :=
  ![(0, 0, 66), (0, 66, 0), (66, 0, 0), (0, 33, 33), (33, 0, 33),
    (33, 33, 0), (22, 22, 22), (6, 6, 54), (6, 54, 6), (54, 6, 6)]

private def mass : Fin 10 → ℕ :=
  ![328242240, 303468480, 303468480, 1287660544, 1287660544,
    1363664384, 2349229473, 2322535105, 2274845375, 2274845375]

private def count (q : ℕ) := if q = 0 then 1 else 2

private abbrev Signs (g : Fin 10) :=
  Fin (count (squares g).1) × Fin (count (squares g).2.1) × Fin (count (squares g).2.2)

abbrev Atom := Σ g, Signs g

private def coordinate (q : ℕ) (i : Fin (count q)) : ℝ :=
  if i.val = 0 then Real.sqrt (q / 66) else -Real.sqrt (q / 66)

def direction (i : Atom) : Point :=
  ![coordinate (squares i.1).1 i.2.1, coordinate (squares i.1).2.1 i.2.2.1,
    coordinate (squares i.1).2.2 i.2.2.2]

def weight (i : Atom) : ℝ :=
  (mass i.1 : ℝ) / 14095620000 / Fintype.card (Signs i.1)

theorem card_atom : Fintype.card Atom = 50 := by
  rw [Fintype.card_sigma]
  simp only [Signs, Fintype.card_prod, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero]
  decide

theorem weight_pos (i : Atom) : 0 < weight i := by
  have hm : ∀ g, 0 < mass g := by decide
  have hc : ∀ g, 0 < Fintype.card (Signs g) := by
    simp only [Signs, Fintype.card_prod, Fintype.card_fin]
    decide
  exact div_pos (div_pos (Nat.cast_pos.mpr (hm i.1)) (by norm_num)) (Nat.cast_pos.mpr (hc i.1))

private theorem coordinate_sq (q : ℕ) (i : Fin (count q)) : coordinate q i ^ 2 = q / 66 := by
  unfold coordinate
  split <;> simp only [neg_sq, Real.sq_sqrt (show (0 : ℝ) ≤ q / 66 by positivity)]

theorem direction_unit (i : Atom) : radiusSq (direction i) = 1 := by
  have h : ∀ g, (squares g).1 + (squares g).2.1 + (squares g).2.2 = 66 := by decide
  simp only [radiusSq, Fin.sum_univ_three, direction, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ∀ u v w : ℝ, ![u,v,w] 2 = w from fun _ _ _ => rfl, coordinate_sq,
    ← add_div, ← Nat.cast_add, h]
  norm_num

private theorem coordinate_injective (q : ℕ) : Function.Injective (coordinate q) := by
  by_cases h : q = 0
  · subst q
    exact fun i j _ => Subsingleton.elim (α := Fin 1) i j
  have hp : 0 < Real.sqrt (q / 66) := Real.sqrt_pos_of_pos (by positivity)
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hc : count q = 2 := if_neg h
  apply Fin.ext
  unfold coordinate at hij
  split_ifs at hij <;> first | omega | linarith

theorem direction_injective : Function.Injective direction := by
  rintro ⟨g, x, y, z⟩ ⟨g', x', y', z'⟩ h
  have sq {q r : ℕ} {i : Fin (count q)} {j : Fin (count r)}
      (h : coordinate q i = coordinate r j) : q = r := by
    have he := congrArg (fun u => u ^ 2) h
    rw [coordinate_sq, coordinate_sq, div_left_inj' (by norm_num : (66 : ℝ) ≠ 0)] at he
    exact_mod_cast he
  have hx : coordinate _ x = coordinate _ x' := congrFun h 0
  have hy : coordinate _ y = coordinate _ y' := congrFun h 1
  have hz : coordinate _ z = coordinate _ z' := congrFun h 2
  have hinj : ∀ i j, squares i = squares j → i = j := by decide
  have hg := hinj g g' (Prod.ext (sq hx) (Prod.ext (sq hy) (sq hz)))
  subst g'
  rw [coordinate_injective _ hx, coordinate_injective _ hy, coordinate_injective _ hz]

private def evenPower (q a : ℕ) : ℕ := if a % 2 = 0 then q ^ (a / 2) else 0

private theorem sign_sum (q a : ℕ) :
    ∑ i : Fin (count q), ((1 / 2 : ℝ) * coordinate q i) ^ a =
      (count q : ℝ) * evenPower q a / 264 ^ (a / 2) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have h (i : Fin (count q)) : ((1 / 2 : ℝ) * coordinate q i) ^ a =
        (q : ℝ) ^ (a / 2) / 264 ^ (a / 2) := by
      conv_lhs => rw [show a = 2 * (a / 2) by omega, pow_mul, mul_pow, coordinate_sq]
      rw [← div_pow]
      congr 1
      ring
    simp only [h, evenPower, if_pos ha, Nat.cast_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  · simp only [evenPower, if_neg (show a % 2 ≠ 0 by omega), Nat.cast_zero, mul_zero, zero_div]
    by_cases hq : q = 0
    · subst q
      simp [coordinate, zero_pow (show a ≠ 0 by omega)]
    have odd : Odd a := ⟨a / 2, by omega⟩
    have hc : count q = 2 := if_neg hq
    unfold coordinate
    rw [hc, Fin.sum_univ_two]
    simp [odd.neg_pow]

private def orbit (g : Fin 10) (e : Exponent) : ℕ :=
  mass g * evenPower (squares g).1 e.1 * evenPower (squares g).2.1 e.2.1 *
    evenPower (squares g).2.2 e.2.2

/-- Common denominator for the scaled monomial across the ten orbits. -/
def atomDen (e : Exponent) : ℕ :=
  14095620000 * 264 ^ (e.1 / 2) * 264 ^ (e.2.1 / 2) * 264 ^ (e.2.2 / 2)

def atomNum (e : Exponent) : ℕ := ∑ g, orbit g e

private theorem orbit_sum (g : Fin 10) (e : Exponent) :
    ∑ s : Signs g, weight ⟨g, s⟩ * monomial ((1 / 2 : ℝ) • direction ⟨g, s⟩) e =
      (orbit g e : ℝ) / atomDen e := by
  have hp (q : ℕ) : (count q : ℝ) ≠ 0 := by
    unfold count
    split <;> norm_num
  simp only [Fintype.sum_prod_type, weight, monomial, Pi.smul_apply, smul_eq_mul, direction,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    show ∀ u v w : ℝ, ![u,v,w] 2 = w from fun _ _ _ => rfl, ← Finset.mul_sum, ← Finset.sum_mul,
    sign_sum, Signs, Fintype.card_prod, Fintype.card_fin, orbit, atomDen, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp [hp]

theorem atom_moment (e : Exponent) :
    ∑ i, weight i * monomial ((1 / 2 : ℝ) • direction i) e = (atomNum e : ℝ) / atomDen e := by
  rw [Fintype.sum_sigma, atomNum, Nat.cast_sum, div_eq_mul_inv _ (atomDen e : ℝ), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (orbit_sum i e).trans (div_eq_mul_inv _ _)

theorem weight_sum : ∑ i, weight i = 1 := by
  have h : atomNum (0, 0, 0) = atomDen (0, 0, 0) := by
    simp only [atomNum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    decide
  simpa [monomial, h, atomDen] using atom_moment (0, 0, 0)

end
end Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty
