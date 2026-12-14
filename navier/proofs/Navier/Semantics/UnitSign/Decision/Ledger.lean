import Navier.Semantics.UnitSign.Decision.Refutation
import Navier.Semantics.UnitSign.Refutations
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! D1 to D3, the smaller refutation languages that fail, and the size remark.

D1: points alone miss the irrational zero of `(2X^2 - 1)^2`. D2: brackets alone miss the
endpoint zero of `X^2`. D3: points and brackets by multiples of `p` itself miss
`(2X^2 - 1)^2` again, whose proper divisor `2X^2 - 1` brackets it on `[0, 1]`. Size: for
`s_q = (qX - 2)^2 - 2` every bracket refuting `Positive` for `s_q^2` has an end of denominator
`> q / 4`, so no finite set of ends serves every polynomial. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

namespace Decision

theorem sq_ne_two (y : ℚ) : y ^ 2 ≠ 2 := by
  intro h
  apply irrational_sqrt_two.ne_rat |y|
  have h' : (y : ℝ) ^ 2 = 2 := by exact_mod_cast h
  rw [Rat.cast_abs, ← h', Real.sqrt_sq_eq_abs]

theorem half_ne (x : ℚ) : 2 * x ^ 2 - 1 ≠ 0 := by
  intro h
  apply sq_ne_two (2 * x)
  linear_combination 2 * h

/-- `(2X^2 - 1)^2` is positive at every rational. -/
theorem irrationalSquare_pos (x : ℚ) : 0 < ((2 * X ^ 2 - 1 : ℚ[X]) ^ 2).eval x := by
  simp only [eval_pow, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
  exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (half_ne x)).symm

theorem irrationalSquare_root : aeval (Real.sqrt 2 / 2) ((2 * X ^ 2 - 1 : ℚ[X]) ^ 2) = 0 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [map_pow, map_sub, map_mul, map_ofNat, aeval_X, map_one]
  rw [div_pow, h]
  norm_num

theorem irrationalSquare_not_positive :
    ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u ((2 * X ^ 2 - 1 : ℚ[X]) ^ 2) := fun h =>
  (h _ ⟨root_half_mem.1.le, root_half_mem.2.le⟩).ne' irrationalSquare_root

theorem irrationalContact_not_firstContact :
    ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u ((1 - X) * (2 * X ^ 2 - 1 : ℚ[X]) ^ 2)) ∧
      aeval (1 : ℝ) ((1 - X) * (2 * X ^ 2 - 1 : ℚ[X]) ^ 2) = 0) := by
  rintro ⟨h, -⟩
  have := h _ ⟨root_half_mem.1.le, root_half_mem.2⟩
  rw [map_mul, irrationalSquare_root, mul_zero] at this
  exact this.false

theorem irrationalContact_eval (x : ℚ) :
    ((1 - X) * (2 * X ^ 2 - 1 : ℚ[X]) ^ 2).eval x =
      (1 - x) * ((2 * X ^ 2 - 1 : ℚ[X]) ^ 2).eval x := by
  simp

/-- No rational point refutes `FirstContact` for `(1 - X) * (2X^2 - 1)^2`. -/
theorem irrationalContact_no_point (x : ℚ) :
    ¬ (Refutation.point x).RefutesFirstContact ((1 - X) * (2 * X ^ 2 - 1) ^ 2) := by
  rintro ⟨-, -, ⟨hlt, hle⟩ | ⟨rfl, hne⟩⟩
  · rw [irrationalContact_eval] at hle
    exact hle.not_gt (mul_pos (sub_pos.mpr hlt) (irrationalSquare_pos x))
  · exact hne (by simp)

/-- The proper divisor `2X^2 - 1` brackets `(2X^2 - 1)^2` on `[0, 1]`. -/
theorem irrationalSquare_bracket :
    (Refutation.bracket (2 * X ^ 2 - 1) (2 * X ^ 2 - 1) 0 1).RefutesPositive
      ((2 * X ^ 2 - 1) ^ 2) :=
  ⟨le_rfl, zero_lt_one, le_rfl, by ring, by norm_num⟩

/-- The same divisor brackets `(1 - X) * (2X^2 - 1)^2` for `FirstContact`. -/
theorem irrationalContact_bracket :
    (Refutation.bracket (2 * X ^ 2 - 1) ((1 - X) * (2 * X ^ 2 - 1)) 0 1).RefutesFirstContact
      ((1 - X) * (2 * X ^ 2 - 1) ^ 2) :=
  ⟨le_rfl, zero_lt_one, le_rfl, by ring, by norm_num⟩

/-- `X ^ 2` fails both `Positive` and `FirstContact` at `0` and has no zero in `(0, 1)`, where
every bracket puts one. -/
theorem square_no_bracket (f g : ℚ[X]) (a b : ℚ) : ¬ BracketValid (X ^ 2) f g a b := by
  intro hv
  obtain ⟨z, hz, hpz⟩ := BracketValid.root hv
  have hz0 : 0 < z := (show (0 : ℝ) ≤ a by exact_mod_cast hv.1).trans_lt hz.1
  simp only [map_pow, aeval_X] at hpz
  exact (pow_pos hz0 2).ne' hpz

/-- If `p ≥ 0` at the rationals of `[0, 1]`, values of `C c * p` at two of them never have
opposite signs: brackets by multiples of `p` itself see nothing. -/
theorem self_bracket_nonneg {p : ℚ[X]} (hnn : ∀ x : ℚ, 0 ≤ x → x ≤ 1 → 0 ≤ p.eval x) (c : ℚ)
    {a b : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ (C c * p).eval a * (C c * p).eval b := by
  simp only [eval_mul, eval_C]
  have e : c * p.eval a * (c * p.eval b) = (c * c) * (p.eval a * p.eval b) := by ring
  rw [e]
  exact mul_nonneg (mul_self_nonneg c) (mul_nonneg (hnn a ha0 ha1) (hnn b hb0 hb1))

/-- The size family: `(qX - 2)^2 - 2`, with zeros `(2 ± √2) / q` for `q ≠ 0`. -/
def cluster (q : ℕ) : ℚ[X] := (C (q : ℚ) * X - 2) ^ 2 - 2

theorem cluster_eval (q : ℕ) (x : ℚ) : (cluster q).eval x = (q * x - 2) ^ 2 - 2 := by
  simp [cluster]

theorem cluster_ne (q : ℕ) (x : ℚ) : (cluster q).eval x ≠ 0 := by
  rw [cluster_eval]
  intro h
  exact sq_ne_two (q * x - 2) (by linarith)

theorem cluster_irreducible {q : ℕ} (hq : q ≠ 0) : Irreducible (cluster q) := by
  have e : cluster q = C ((q : ℚ) ^ 2) * X ^ 2 + C (-4 * (q : ℚ)) * X + C 2 := by
    simp only [cluster, map_pow, map_mul, map_neg, map_ofNat]
    ring
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [e, natDegree_quadratic (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq))]
    decide
  · exact cluster_ne q

/-- `(qX - 2)^2 - 2` is positive at every rational `x ≥ 0` with `4 * den x ≤ q`: such `x` is
`0`, or `q * x ≥ 4`. -/
theorem cluster_pos_of_den {q : ℕ} {x : ℚ} (hx : 0 ≤ x) (hden : 4 * x.den ≤ q) :
    0 < (cluster q).eval x := by
  rw [cluster_eval]
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num
  have hnum : (1 : ℚ) ≤ x.num := by
    have := Rat.num_pos.mpr hx
    exact_mod_cast (show (1 : ℤ) ≤ x.num by omega)
  have hq : (4 * x.den : ℚ) ≤ q := by exact_mod_cast hden
  have h4 : 4 ≤ (q : ℚ) * x :=
    calc (4 : ℚ) ≤ 4 * x.num := by linarith
      _ = 4 * x.den * x := by rw [← Rat.mul_den_eq_num x]; ring
      _ ≤ q * x := mul_le_mul_of_nonneg_right hq hx.le
  nlinarith

theorem cluster_bracket_denominator {q : ℕ} (hq : 1 ≤ q) {f g : ℚ[X]} {a b : ℚ}
    (ha0 : 0 ≤ a) (hab : a < b) (hfg : cluster q ^ 2 = f * g)
    (hneg : f.eval a * f.eval b < 0) : q < 4 * a.den ∨ q < 4 * b.den := by
  by_contra hden
  push Not at hden
  obtain ⟨hda, hdb⟩ := hden
  have hsa := cluster_pos_of_den ha0 hda
  have hsb := cluster_pos_of_den (ha0.trans hab.le) hdb
  have hprime : Prime (cluster q) := (cluster_irreducible (by omega)).prime
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow hprime 2).mp ⟨g, hfg⟩
  obtain ⟨r, -, hru⟩ := Polynomial.isUnit_iff.mp (u⁻¹).isUnit
  have hf : f = cluster q ^ i * C r := by rw [hru, ← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [hf] at hneg
  simp only [eval_mul, eval_pow, eval_C] at hneg
  have e : (cluster q).eval a ^ i * r * ((cluster q).eval b ^ i * r) =
      ((cluster q).eval a * (cluster q).eval b) ^ i * (r * r) := by ring
  rw [e] at hneg
  exact hneg.not_ge (mul_nonneg (pow_nonneg (mul_pos hsa hsb).le _) (mul_self_nonneg r))

end Decision

open Decision

/-- D1, claim `Positive`: rational points are incomplete. `(2X^2 - 1)^2` vanishes at the
irrational `√2 / 2` and is positive at every rational. -/
theorem positive_points_incomplete :
    ¬ ∀ p : ℚ[X], (¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
      ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ p.eval x ≤ 0 := by
  intro h
  obtain ⟨x, -, -, hx⟩ := h _ irrationalSquare_not_positive
  exact hx.not_gt (irrationalSquare_pos x)

/-- D1, claim `FirstContact`: rational points are incomplete, on `(1 - X) * (2X^2 - 1)^2`. -/
theorem firstContact_points_incomplete :
    ¬ ∀ p : ℚ[X], ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) →
      ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ ((x < 1 ∧ p.eval x ≤ 0) ∨ (x = 1 ∧ p.eval x ≠ 0)) := by
  intro h
  obtain ⟨x, hx⟩ := h _ irrationalContact_not_firstContact
  exact irrationalContact_no_point x hx

/-- D2, claim `Positive`: brackets alone are incomplete, on `X ^ 2`. -/
theorem positive_brackets_incomplete :
    ¬ ∀ p : ℚ[X], (¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
      ∃ (f g : ℚ[X]) (a b : ℚ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p = f * g ∧
        f.eval a * f.eval b < 0 := by
  intro h
  obtain ⟨f, g, a, b, hv⟩ := h (X ^ 2) (fun h' => by simpa using h' 0 ⟨le_rfl, zero_le_one⟩)
  exact square_no_bracket f g a b hv

/-- D2, claim `FirstContact`: brackets alone are incomplete, on `X ^ 2`. -/
theorem firstContact_brackets_incomplete :
    ¬ ∀ p : ℚ[X], ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) →
      ∃ (f g : ℚ[X]) (a b : ℚ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p = f * g ∧
        f.eval a * f.eval b < 0 := by
  intro h
  obtain ⟨f, g, a, b, hv⟩ := h (X ^ 2) (fun h' => by
    simpa using h'.1 0 ⟨le_rfl, zero_lt_one⟩)
  exact square_no_bracket f g a b hv

/-- D3, claim `Positive`: points together with brackets whose sign factor is a multiple of `p`
itself are incomplete, on `(2X^2 - 1)^2`; `irrationalSquare_bracket` uses a proper divisor. -/
theorem positive_selfBrackets_incomplete :
    ¬ ∀ p : ℚ[X], (¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
      (∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ p.eval x ≤ 0) ∨
        ∃ (c : ℚ) (g : ℚ[X]) (a b : ℚ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p = C c * p * g ∧
          (C c * p).eval a * (C c * p).eval b < 0 := by
  intro h
  rcases h _ irrationalSquare_not_positive with ⟨x, -, -, hx⟩ | ⟨c, g, a, b, ha0, hab, hb1, -, hs⟩
  · exact hx.not_gt (irrationalSquare_pos x)
  · exact hs.not_ge (self_bracket_nonneg (fun x _ _ => (irrationalSquare_pos x).le) c ha0
      (hab.le.trans hb1) (ha0.trans hab.le) hb1)

/-- D3, claim `FirstContact`: the same, on `(1 - X) * (2X^2 - 1)^2`;
`irrationalContact_bracket` uses a proper divisor. -/
theorem firstContact_selfBrackets_incomplete :
    ¬ ∀ p : ℚ[X], ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0) →
      (∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ ((x < 1 ∧ p.eval x ≤ 0) ∨ (x = 1 ∧ p.eval x ≠ 0))) ∨
        ∃ (c : ℚ) (g : ℚ[X]) (a b : ℚ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p = C c * p * g ∧
          (C c * p).eval a * (C c * p).eval b < 0 := by
  intro h
  rcases h _ irrationalContact_not_firstContact with ⟨x, hx⟩ |
      ⟨c, g, a, b, ha0, hab, hb1, -, hs⟩
  · exact irrationalContact_no_point x hx
  · have hnn (x : ℚ) (_ : 0 ≤ x) (hx1 : x ≤ 1) :
        0 ≤ ((1 - X) * (2 * X ^ 2 - 1 : ℚ[X]) ^ 2).eval x := by
      rw [irrationalContact_eval]
      exact mul_nonneg (sub_nonneg.mpr hx1) (irrationalSquare_pos x).le
    exact hs.not_ge (self_bracket_nonneg hnn c ha0 (hab.le.trans hb1) (ha0.trans hab.le) hb1)

/-- Size remark: for `q ≥ 1` the square of `(qX - 2)^2 - 2` fails `Positive`, is positive at
every rational, and every bracket refuting `Positive` for it has an end of denominator
`> q / 4`. -/
theorem positive_bracket_denominator (q : ℕ) (hq : 1 ≤ q) :
    (¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (((C (q : ℚ) * X - 2) ^ 2 - 2) ^ 2)) ∧
      (∀ x : ℚ, 0 < (((C (q : ℚ) * X - 2) ^ 2 - 2) ^ 2).eval x) ∧
      ∀ (f g : ℚ[X]) (a b : ℚ), 0 ≤ a → a < b → b ≤ 1 →
        ((C (q : ℚ) * X - 2) ^ 2 - 2) ^ 2 = f * g → f.eval a * f.eval b < 0 →
          q < 4 * a.den ∨ q < 4 * b.den := by
  refine ⟨?_, ?_, fun f g a b ha0 hab _ hfg hneg => cluster_bracket_denominator hq ha0 hab hfg hneg⟩
  · have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have hv : BracketValid (cluster q ^ 2) (cluster q) (cluster q) 0 (1 / q) := by
      refine ⟨le_rfl, by positivity, ?_, by ring, ?_⟩
      · rw [div_le_one₀ hq']
        exact_mod_cast hq
      · rw [cluster_eval, cluster_eval]
        field_simp
        norm_num
    exact Refutation.RefutesPositive.sound (r := .bracket _ _ _ _) hv
  · intro x
    rw [eval_pow]
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (cluster_ne q x)).symm

/-- No finite set of bracket ends serves every polynomial: for each finite `S` of rationals
some polynomial fails `Positive`, is positive at every rational, and has no bracket with both
ends in `S`. -/
theorem positive_bracket_ends_unbounded (S : Finset ℚ) :
    ∃ p : ℚ[X], (¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) ∧ (∀ x : ℚ, 0 < p.eval x) ∧
      ∀ (f g : ℚ[X]) (a b : ℚ), a ∈ S → b ∈ S →
        ¬ (0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p = f * g ∧ f.eval a * f.eval b < 0) := by
  obtain ⟨h1, h2, h3⟩ := positive_bracket_denominator (4 * S.sup Rat.den + 1) (by omega)
  refine ⟨_, h1, h2, ?_⟩
  rintro f g a b ha hb ⟨ha0, hab, hb1, hfg, hs⟩
  have hda : a.den ≤ S.sup Rat.den := Finset.le_sup ha
  have hdb : b.den ≤ S.sup Rat.den := Finset.le_sup hb
  rcases h3 f g a b ha0 hab hb1 hfg hs with h | h <;> omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.positive_points_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_points_incomplete

/-- info: 'Navier.Semantics.UnitSign.firstContact_points_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_points_incomplete

/-- info: 'Navier.Semantics.UnitSign.positive_brackets_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_brackets_incomplete

/-- info: 'Navier.Semantics.UnitSign.firstContact_brackets_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_brackets_incomplete

/-- info: 'Navier.Semantics.UnitSign.positive_selfBrackets_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_selfBrackets_incomplete

/-- info: 'Navier.Semantics.UnitSign.firstContact_selfBrackets_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_selfBrackets_incomplete

/-- info: 'Navier.Semantics.UnitSign.Decision.irrationalSquare_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.irrationalSquare_bracket

/-- info: 'Navier.Semantics.UnitSign.Decision.irrationalContact_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.irrationalContact_bracket

/-- info: 'Navier.Semantics.UnitSign.positive_bracket_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_bracket_denominator

/-- info: 'Navier.Semantics.UnitSign.positive_bracket_ends_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_bracket_ends_unbounded
