import Navier.HomPolyCapture.StreamingAndGateRefinement
import Navier.Analysis.HallTrial

/-!
# Captured strict product for the Hall trial

Each sample uses four unsigned 256-bit operands on a common dyadic grid.
The capture checks their shifted products. The caller supplies the outward
bounds at the actual node and the common gain polynomial. No interval
evaluation, physical Fourier reduction or file decoder is assumed verified.
-/

namespace Navier.HomPolyCapture.Meaning.Hall

open Aeneas Aeneas.Std NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness (mag4Val)
open Navier.HomPolyCapture.StreamingAndGateRefinement (check_u512_product_lt_shifted_sound)
open Navier.Analysis.Hall Polynomial

set_option autoImplicit false

abbrev Word := Array U64 4#usize

/-- Operands for one mode. Clearing the denominators in (7.6) puts
a factor of 64 on the right product. -/
structure Receipt where
  bits : U32
  gainSq : Word
  load : Word
  lowerMargin : Word
  upperMargin : Word

namespace Receipt

variable (r : Receipt) {l h g : ℝ}

def Accepted : Prop :=
  hom_poly.kernel.check_u512_product_lt_shifted r.gainSq r.load 0#u32
    r.lowerMargin r.upperMargin 6#u32 true = Result.ok hom_poly.kernel.HomStatus.Ok

noncomputable def value (x : Word) : ℝ := (mag4Val x : ℝ) / 2 ^ r.bits.val

private theorem value_nonneg (x : Word) : 0 ≤ r.value x := by
  unfold value
  positivity

/-- Two upper bounds and two lower bounds. Separating the right factors
allows strict acceptance to certify both open gain constraints. -/
def Encloses (l h g : ℝ) : Prop :=
  15 * g ^ 2 ≤ r.value r.gainSq ∧
  4 * (7 / 5 - g) + h * (g - 1) ≤ r.value r.load ∧
  r.value r.lowerMargin ≤ l * h * (g - 1) ∧
  r.value r.upperMargin ≤ l * h * (7 / 5 - g)

theorem accepted_real (ok : r.Accepted) :
    r.value r.gainSq * r.value r.load < r.value r.lowerMargin * r.value r.upperMargin * 64 := by
  have cmp := check_u512_product_lt_shifted_sound _ _ _ _ _ _ true ok
  simp only [if_true, show (0#u32).val = 0 from rfl, show (6#u32).val = 6 from rfl,
    pow_zero, mul_one, show (2 : ℕ) ^ 6 = 64 from rfl] at cmp
  unfold value
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div]
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  exact_mod_cast cmp

/-- No division by a gain margin occurs until both are strictly positive. -/
theorem cost_lt (hl : 0 < l) (hh : 0 < h) (ok : r.Accepted) (bounds : r.Encloses l h g) :
    1 < g ∧ g < 7 / 5 ∧ cost h g < l ^ 2 := by
  obtain ⟨gain, load, low, high⟩ := bounds
  have cmp := r.accepted_real ok
  have pos := pos_of_mul_pos_left
    ((mul_nonneg (r.value_nonneg _) (r.value_nonneg _)).trans_lt cmp) (by norm_num)
  have a := pos_of_mul_pos_right
    ((pos_of_mul_pos_left pos (r.value_nonneg _)).trans_le low) (mul_pos hl hh).le
  have b := pos_of_mul_pos_right
    ((pos_of_mul_pos_right pos (r.value_nonneg _)).trans_le high) (mul_pos hl hh).le
  refine ⟨sub_pos.mp a, sub_pos.mp b, ?_⟩
  have lhs := mul_le_mul gain load (by positivity) (r.value_nonneg _)
  have rhs := mul_le_mul low high (r.value_nonneg _) (by positivity)
  have strict := lhs.trans_lt (cmp.trans_le (mul_le_mul_of_nonneg_right rhs (by norm_num)))
  unfold cost
  rw [div_add_div _ _ a.ne' (by positivity), div_mul_div_comm, div_lt_iff₀ (by positivity)]
  linarith only [strict]

/-- Outward rounding cannot turn equality in any open test into acceptance. -/
theorem boundary_rejected (hl : 0 < l) (hh : 0 < h) (bounds : r.Encloses l h g)
    (edge : g ≤ 1 ∨ 7 / 5 ≤ g ∨ l ^ 2 ≤ cost h g) : ¬r.Accepted := by
  intro ok
  obtain ⟨a, b, c⟩ := r.cost_lt hl hh ok bounds
  rcases edge with ha | hb | hc
  · exact a.not_ge ha
  · exact b.not_ge hb
  · exact c.not_ge hc

end Receipt

/-- One gain polynomial and one common rate for the entire supplied set.
Each strict mode includes both residual positivity and the storage window. -/
theorem certified {ι : Type*} {I : Finset ι} {s : ι → ℝ} {l : ℝ} {g : ℝ[X]} {d : ℕ}
    (r : ι → Receipt) (hl : 0 < l) (hd : 0 < d) (deg : g.natDegree ≤ d)
    (zero : g.eval 0 = 0) (hs : ∀ i ∈ I, 0 < s i) (hu : ∀ i ∈ I, s i ≤ 1)
    (ok : ∀ i ∈ I, (r i).Accepted)
    (bounds : ∀ i ∈ I, (r i).Encloses l (s i ^ 2) (g.eval (s i ^ 2))) :
    ∃ p : ℝ[X], C (2 * l) * p * X = g ∧ p.natDegree ≤ d - 1 ∧
      (velocityPoly p).natDegree ≤ d ∧ ∀ i ∈ I, StrictMode l (s i) (p.eval (s i ^ 2)) := by
  apply polynomial_trial hl hd deg zero hs hu
  exact fun i hi => (r i).cost_lt hl (sq_pos_of_pos (hs i hi)) (ok i hi) (bounds i hi)

private def small (x : U64) : Word := Array.make 4#usize [x, 0#u64, 0#u64, 0#u64]

private theorem small_val (x : U64) : mag4Val (small x) = x.val := by
  change x.val + 0 * 2 ^ 64 + 0 * 2 ^ 128 + 0 * 2 ^ 192 = x.val
  simp

/-- Exact boundary case shared with the Rust modal test. At eight fractional
bits the two products both equal 1,176,000, so strict acceptance is impossible. -/
theorem exact_tie_rejected :
    let r : Receipt := ⟨8#u32, small 6000#u64, small 196#u64, small 175#u64, small 105#u64⟩
    r.Encloses (875 / 212) (53 / 80) (5 / 4) ∧ ¬r.Accepted := by
  intro r
  have exactBounds : r.Encloses (875 / 212) (53 / 80) (5 / 4) := by
    simp only [Receipt.Encloses, Receipt.value, r, small_val,
      show (8#u32).val = 8 from rfl, show (6000#u64).val = 6000 from rfl,
      show (196#u64).val = 196 from rfl, show (175#u64).val = 175 from rfl,
      show (105#u64).val = 105 from rfl]
    norm_num
  refine ⟨exactBounds, r.boundary_rejected (by norm_num) (by norm_num) exactBounds ?_⟩
  exact .inr (.inr (by norm_num [cost]))

end Navier.HomPolyCapture.Meaning.Hall

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.Receipt.accepted_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.Receipt.accepted_real

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.Receipt.cost_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.Receipt.cost_lt

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.Receipt.boundary_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.Receipt.boundary_rejected

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.certified' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.certified

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.exact_tie_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.exact_tie_rejected
