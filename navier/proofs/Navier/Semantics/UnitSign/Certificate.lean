import Navier.Semantics.UnitSign.Coefficients
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.FieldDivision

/-! The unit-interval sign certificate and the soundness of its three claims (T3).

A certificate for `p : ℚ[X]` records `k * p = X ^ α * (1 - X) ^ β * s ^ 2 * h` with
`k > 0`, a formal degree `n ≥ deg h` and a dyadic tiling of `[0, 1]` on which every leaf
passes the Bernstein test for `h` at degree `n`. `Certificate.Valid` is the specification of
the replay, stated over `ℝ`: a polynomial identity and sign tests on coefficients. An integer
checker clears the denominators of the rational data and the positive factors that dyadic
restriction and Bernstein conversion introduce (powers of two, binomial coefficients); signs
are unchanged because every cleared factor is positive. No such checker is defined here. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

/-- Certificate data; `Valid` specifies the replayed checks. -/
structure Certificate where
  scale : ℚ
  alpha : ℕ
  beta : ℕ
  square : ℚ[X]
  cofactor : ℚ[X]
  degree : ℕ
  leaves : List Leaf

/-- What a replay must establish for the polynomial `p`. -/
structure Certificate.Valid (c : Certificate) (p : ℚ[X]) : Prop where
  scale_pos : 0 < c.scale
  factor : C c.scale * p = X ^ c.alpha * (1 - X) ^ c.beta * c.square ^ 2 * c.cofactor
  degree_le : c.cofactor.natDegree ≤ c.degree
  tiling : DyadicTiling c.leaves
  leaves_pass : ∀ l ∈ c.leaves, LeafPositive c.degree (c.cofactor.map (algebraMap ℚ ℝ)) l

/-- Extra shape checks for the claim `Positive`. -/
def Certificate.PositiveShape (c : Certificate) : Prop :=
  c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0 ∧ c.square ≠ 0

/-- Extra shape checks for the claim `FirstContact`. -/
def Certificate.FirstContactShape (c : Certificate) : Prop :=
  c.alpha = 0 ∧ 1 ≤ c.beta ∧ c.square.natDegree = 0 ∧ c.square ≠ 0

theorem aeval_eq_eval_map (p : ℚ[X]) (u : ℝ) :
    aeval u p = (p.map (algebraMap ℚ ℝ)).eval u := by
  rw [aeval_def, eval_map]

/-- The cofactor of a valid certificate is positive on `[0, 1]`. -/
theorem Certificate.Valid.cofactor_pos {c : Certificate} {p : ℚ[X]} (hc : c.Valid p) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u c.cofactor := by
  intro u hu
  obtain ⟨l, hl, hul⟩ := hc.tiling.covers u hu
  have hdeg : (c.cofactor.map (algebraMap ℚ ℝ)).natDegree ≤ c.degree := by
    rw [natDegree_map]
    exact hc.degree_le
  rw [aeval_eq_eval_map]
  exact passes_pos hdeg (hc.leaves_pass l hl) u hul

theorem Certificate.Valid.aeval_factor {c : Certificate} {p : ℚ[X]} (hc : c.Valid p) (u : ℝ) :
    (c.scale : ℝ) * aeval u p =
      u ^ c.alpha * (1 - u) ^ c.beta * aeval u c.square ^ 2 * aeval u c.cofactor := by
  have h := congrArg (aeval u) hc.factor
  simpa using h

/-- T3, claim `Nonnegative`. -/
theorem Certificate.Valid.nonneg {c : Certificate} {p : ℚ[X]} (hc : c.Valid p) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  intro u hu
  have hk : (0 : ℝ) < c.scale := by exact_mod_cast hc.scale_pos
  have hf := hc.aeval_factor u
  have hh := hc.cofactor_pos u hu
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h0 := hu.1
  have hr : 0 ≤ u ^ c.alpha * (1 - u) ^ c.beta * aeval u c.square ^ 2 * aeval u c.cofactor := by
    positivity
  rw [← hf] at hr
  exact nonneg_of_mul_nonneg_right (by linarith) hk

theorem square_aeval_ne {s : ℚ[X]} (hd : s.natDegree = 0) (hs : s ≠ 0) (u : ℝ) :
    aeval u s ≠ 0 := by
  rw [eq_C_of_natDegree_eq_zero hd, aeval_C]
  have h0 : s.coeff 0 ≠ 0 := by
    intro h
    apply hs
    rw [eq_C_of_natDegree_eq_zero hd, h, C_0]
  exact (map_ne_zero_iff _ (algebraMap ℚ ℝ).injective).mpr h0

/-- T3, claim `Positive`. -/
theorem Certificate.Valid.pos {c : Certificate} {p : ℚ[X]} (hc : c.Valid p)
    (hs : c.PositiveShape) : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  intro u hu
  obtain ⟨ha, hb, hd, hne⟩ := hs
  have hk : (0 : ℝ) < c.scale := by exact_mod_cast hc.scale_pos
  have hf := hc.aeval_factor u
  rw [ha, hb, pow_zero, pow_zero, one_mul, one_mul] at hf
  have hsq : 0 < aeval u c.square ^ 2 := by
    have := square_aeval_ne hd hne u
    positivity
  have hr := mul_pos hsq (hc.cofactor_pos u hu)
  rw [← hf] at hr
  exact pos_of_mul_pos_right hr hk.le

/-- T3, claim `FirstContact`: positive on `[0, 1)` and zero at `1`. -/
theorem Certificate.Valid.firstContact {c : Certificate} {p : ℚ[X]} (hc : c.Valid p)
    (hs : c.FirstContactShape) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0 := by
  obtain ⟨ha, hb, hd, hne⟩ := hs
  have hk : (0 : ℝ) < c.scale := by exact_mod_cast hc.scale_pos
  constructor
  · intro u hu
    have hf := hc.aeval_factor u
    rw [ha, pow_zero, one_mul] at hf
    have hsq : 0 < aeval u c.square ^ 2 := by
      have := square_aeval_ne hd hne u
      positivity
    have h1 : 0 < (1 - u) ^ c.beta := pow_pos (sub_pos.mpr hu.2) _
    have hr := mul_pos (mul_pos h1 hsq) (hc.cofactor_pos u ⟨hu.1, hu.2.le⟩)
    rw [← hf] at hr
    exact pos_of_mul_pos_right hr hk.le
  · have hf := hc.aeval_factor 1
    rw [sub_self, zero_pow (by omega : c.beta ≠ 0), mul_zero, zero_mul, zero_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_left hk.ne'

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Certificate.Valid.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Certificate.Valid.nonneg

/-- info: 'Navier.Semantics.UnitSign.Certificate.Valid.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Certificate.Valid.pos

/-- info: 'Navier.Semantics.UnitSign.Certificate.Valid.firstContact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Certificate.Valid.firstContact
