import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# A two-bubble link in raw coordinates

The endpoint mean and difference have mass block `M = (d,t;t,v)`. The raw
bubbles have stiffness `W = (w,z;z,u)`, also the endpoint-bubble mass block.
All entries share a common scale. Eliminating the endpoints and then the first
bubble fixes the last mass entry from a prescribed sharp remainder.
-/

namespace Mhd.HallLayer.PairMass

noncomputable section

def det (d t v : ℝ) : ℝ := d * v - t * t

/-- Pair two columns against the adjugate of the endpoint block. -/
def adj (d t v a b c e : ℝ) : ℝ := v * a * c - t * (a * e + b * c) + d * b * e

def pivot (d t v w z p : ℝ) : ℝ := det d t v * p - adj d t v w z w z

def mixed (d t v w z u q : ℝ) : ℝ := det d t v * q - adj d t v w z z u

/-- Prescribe one part in 140 of the residual second bubble stiffness. -/
def completion (d t v w z u p q : ℝ) : ℝ :=
  (adj d t v z u z u + mixed d t v w z u q ^ 2 / pivot d t v w z p) / det d t v +
    det w z u / (140 * w)

/-- Final Schur pivot for an arbitrary proposed last entry. -/
def margin (d t v w z u p q l : ℝ) : ℝ :=
  l - (adj d t v z u z u + mixed d t v w z u q ^ 2 / pivot d t v w z p) / det d t v

def mass (d t v w z u p q l x y a b : ℝ) : ℝ :=
  d * x ^ 2 + 2 * t * x * y + v * y ^ 2 +
    2 * ((w * x + z * y) * a + (z * x + u * y) * b) +
    p * a ^ 2 + 2 * q * a * b + l * b ^ 2

def complexMass (d t v w z u p q l : ℝ) (x y a b : ℂ) : ℝ :=
  mass d t v w z u p q l x.re y.re a.re b.re +
    mass d t v w z u p q l x.im y.im a.im b.im

def stiffness (d w z u y a b : ℝ) : ℝ :=
  d * y ^ 2 + (w * a ^ 2 + 2 * z * a * b + u * b ^ 2)

def complexStiffness (d w z u : ℝ) (y a b : ℂ) : ℝ :=
  stiffness d w z u y.re a.re b.re + stiffness d w z u y.im a.im b.im

variable {d t v w z u p q l : ℝ}

theorem margin_completion :
    margin d t v w z u p q (completion d t v w z u p q) = det w z u / (140 * w) := by
  unfold margin completion
  exact add_sub_cancel_left _ _

/-- Two endpoint squares leave the Schur block scaled by `det M`. -/
private theorem endpoints (hd : 0 < d) (hM : 0 < det d t v) (x y a b : ℝ) :
    mass d t v w z u p q l x y a b =
      (d * x + (t * y + w * a + z * b)) ^ 2 / d +
      (det d t v * y + ((d * z - t * w) * a + (d * u - t * z) * b)) ^ 2 / (d * det d t v) +
      (pivot d t v w z p * a ^ 2 + 2 * mixed d t v w z u q * a * b +
        (det d t v * l - adj d t v z u z u) * b ^ 2) / det d t v := by
  field_simp
  unfold mass pivot mixed adj det
  ring

private theorem last_square (D P Q H : ℝ) (hD : 0 < D) (hP : 0 < P) (a b : ℝ) :
    (P * a ^ 2 + 2 * Q * a * b + (D * l - H) * b ^ 2) / D =
      (P * a + Q * b) ^ 2 / (D * P) + (l - (H + Q ^ 2 / P) / D) * b ^ 2 := by
  field_simp
  ring

/-- Triangular factorization, valid even when the last pivot is negative. -/
theorem mass_squares (hd : 0 < d) (hM : 0 < det d t v) (hp : 0 < pivot d t v w z p)
    (x y a b : ℝ) :
    mass d t v w z u p q l x y a b =
      (d * x + (t * y + w * a + z * b)) ^ 2 / d +
      (det d t v * y + ((d * z - t * w) * a + (d * u - t * z) * b)) ^ 2 / (d * det d t v) +
      (pivot d t v w z p * a + mixed d t v w z u q * b) ^ 2 /
        (det d t v * pivot d t v w z p) +
      margin d t v w z u p q l * b ^ 2 := by
  rw [endpoints hd hM, last_square _ _ _ _ hM hp, ← add_assoc]
  rfl

theorem complexMass_lower (hd : 0 < d) (hM : 0 < det d t v)
    (hp : 0 < pivot d t v w z p) (x y a b : ℂ) :
    margin d t v w z u p q l * Complex.normSq b ≤ complexMass d t v w z u p q l x y a b := by
  rw [complexMass, Complex.normSq_apply, mul_add, ← sq, ← sq]
  apply add_le_add <;> rw [mass_squares hd hM hp] <;>
    exact le_add_of_nonneg_left (by positivity)

private theorem solve_row {D : ℝ} (h : 0 < D) (c : ℝ) : D * (-c / D) + c = 0 := by
  rw [mul_div_cancel₀ _ h.ne', neg_add_cancel]

/-- Back substitution makes all three squares vanish with last coordinate one. -/
theorem margin_attained (hd : 0 < d) (hM : 0 < det d t v) (hp : 0 < pivot d t v w z p) :
    ∃ x y a : ℂ, complexMass d t v w z u p q l x y a 1 = margin d t v w z u p q l := by
  let a := -(mixed d t v w z u q * 1) / pivot d t v w z p
  let y := -((d * z - t * w) * a + (d * u - t * z) * 1) / det d t v
  let x := -(t * y + w * a + z * 1) / d
  refine ⟨x, y, a, ?_⟩
  simp only [complexMass, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  rw [mass_squares hd hM hp, solve_row hd, solve_row hM, solve_row hp]
  simp [mass]

/-- The last Schur pivot is the greatest possible weight on the second raw bubble. -/
theorem sharp_margin_iff (hd : 0 < d) (hM : 0 < det d t v) (hp : 0 < pivot d t v w z p)
    {r : ℝ} :
    (∀ x y a b : ℂ, r * Complex.normSq b ≤ complexMass d t v w z u p q l x y a b) ↔
      r ≤ margin d t v w z u p q l := by
  constructor
  · intro h
    obtain ⟨x, y, a, he⟩ := margin_attained (u := u) (q := q) (l := l) hd hM hp
    simpa [he] using h x y a 1
  · intro h x y a b
    exact (mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg b)).trans
      (complexMass_lower hd hM hp x y a b)

/-- The prescribed sharp bound characterizes the completed entry uniquely. -/
theorem completion_unique (hd : 0 < d) (hM : 0 < det d t v) (hp : 0 < pivot d t v w z p) :
    (∀ r : ℝ, (∀ x y a b : ℂ,
      r * Complex.normSq b ≤ complexMass d t v w z u p q l x y a b) ↔
        r ≤ det w z u / (140 * w)) ↔ l = completion d t v w z u p q := by
  simp only [sharp_margin_iff hd hM hp]
  constructor
  · intro h
    have he : margin d t v w z u p q l = det w z u / (140 * w) :=
      le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
    rw [margin, sub_eq_iff_eq_add, add_comm] at he
    exact he
  · intro h
    simp [h, margin_completion]

private theorem mass_pos (hd : 0 < d) (hM : 0 < det d t v) (hp : 0 < pivot d t v w z p)
    (hl : 0 < margin d t v w z u p q l) {x y a b : ℝ}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) :
    0 < mass d t v w z u p q l x y a b := by
  rw [mass_squares hd hM hp]
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      by_cases hy : y = 0
      · subst y
        simp only [ne_eq, not_true_eq_false, or_false] at hne
        simp only [mul_zero, add_zero]
        positivity
      · simp only [mul_zero, add_zero]
        positivity
    · simp only [mul_zero, add_zero]
      positivity
  · positivity

/-- The sign test on the final pivot is necessary and sufficient. -/
theorem complexMass_pos_iff (hd : 0 < d) (hM : 0 < det d t v) (hp : 0 < pivot d t v w z p) :
    (∀ x y a b : ℂ, x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 →
      0 < complexMass d t v w z u p q l x y a b) ↔ 0 < margin d t v w z u p q l := by
  constructor
  · intro h
    obtain ⟨x, y, a, he⟩ := margin_attained (u := u) (q := q) (l := l) hd hM hp
    rw [← he]
    exact h x y a 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
  · intro hl x y a b hne
    have hn (X Y A B : ℝ) : 0 ≤ mass d t v w z u p q l X Y A B := by
      rw [mass_squares hd hM hp]
      positivity
    by_cases h : x.re ≠ 0 ∨ y.re ≠ 0 ∨ a.re ≠ 0 ∨ b.re ≠ 0
    · exact add_pos_of_pos_of_nonneg (mass_pos hd hM hp hl h) (hn _ _ _ _)
    · push Not at h
      apply add_pos_of_nonneg_of_pos (hn _ _ _ _)
      apply mass_pos hd hM hp hl
      by_contra hi
      push Not at hi
      rcases hne with hx | hy | ha | hb
      · exact hx (Complex.ext h.1 hi.1)
      · exact hy (Complex.ext h.2.1 hi.2.1)
      · exact ha (Complex.ext h.2.2.1 hi.2.2.1)
      · exact hb (Complex.ext h.2.2.2 hi.2.2.2)

theorem complexMass_pos (hd : 0 < d) (hM : 0 < det d t v) (hw : 0 < w)
    (hW : 0 < det w z u) (hp : 0 < pivot d t v w z p) {x y a b : ℂ}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) :
    0 < complexMass d t v w z u p q (completion d t v w z u p q) x y a b := by
  apply (complexMass_pos_iff hd hM hp).mpr _ x y a b hne
  rw [margin_completion]
  positivity

/-- Successive restrictions to the first one, two, three and four coordinates
give a converse without any prior assumptions on the observations. -/
theorem pivots_iff :
    (∀ x y a b : ℂ, x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 →
      0 < complexMass d t v w z u p q l x y a b) ↔
    0 < d ∧ 0 < det d t v ∧ 0 < pivot d t v w z p ∧ 0 < margin d t v w z u p q l := by
  constructor
  · intro h
    have hd : 0 < d := by
      simpa [complexMass, mass] using h 1 0 0 0 (Or.inl one_ne_zero)
    have hM : 0 < det d t v := by
      have he : complexMass d t v w z u p q l ↑(-t / d) 1 0 0 = det d t v / d := by
        simp [complexMass, mass, det]
        field_simp
        ring
      exact (div_pos_iff_of_pos_right hd).mp (he ▸ h _ 1 0 0 (Or.inr (Or.inl one_ne_zero)))
    have hp : 0 < pivot d t v w z p := by
      let y := -((d * z - t * w) * 1 + (d * u - t * z) * 0) / det d t v
      let x := -(t * y + w * 1 + z * 0) / d
      have he : complexMass d t v w z u p q l x y 1 0 = pivot d t v w z p / det d t v := by
        simp only [complexMass, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
          Complex.one_im, Complex.zero_re, Complex.zero_im]
        rw [endpoints hd hM, solve_row hd, solve_row hM]
        simp [mass]
      apply (div_pos_iff_of_pos_right hM).mp
      rw [← he]
      exact h _ _ 1 0 (Or.inr (Or.inr (Or.inl one_ne_zero)))
    exact ⟨hd, hM, hp, (complexMass_pos_iff hd hM hp).mp h⟩
  · rintro ⟨hd, hM, hp, hl⟩
    exact (complexMass_pos_iff hd hM hp).mpr hl

/-- A strict lower bound on all four coordinates can be checked by scalar
tests on the shifted diagonal. The cross block and the signed entry stay fixed. -/
theorem strict_bound_iff (r : ℝ) :
    (∀ x y a b : ℂ, x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 →
      r * (Complex.normSq x + Complex.normSq y + Complex.normSq a + Complex.normSq b) <
        complexMass d t v w z u p q l x y a b) ↔
    0 < d - r ∧ 0 < det (d - r) t (v - r) ∧ 0 < pivot (d - r) t (v - r) w z (p - r) ∧
      0 < margin (d - r) t (v - r) w z u (p - r) q (l - r) := by
  rw [← pivots_iff]
  have hs (x y a b : ℂ) :
      complexMass (d - r) t (v - r) w z u (p - r) q (l - r) x y a b =
        complexMass d t v w z u p q l x y a b -
          r * (Complex.normSq x + Complex.normSq y + Complex.normSq a + Complex.normSq b) := by
    simp only [complexMass, mass, Complex.normSq_apply]
    ring
  simp only [hs, sub_pos]

/-- Static elimination leaves the full endpoint stiffness and has a unique minimizer. -/
theorem stiffness_min (d : ℝ) (hw : 0 < w) (hW : 0 < det w z u) (y a b : ℝ) :
    d * y ^ 2 ≤ stiffness d w z u y a b ∧
      (stiffness d w z u y a b = d * y ^ 2 ↔ a = 0 ∧ b = 0) := by
  have hs : stiffness d w z u y a b =
      d * y ^ 2 + ((w * a + z * b) ^ 2 + det w z u * b ^ 2) / w := by
    unfold stiffness det
    field_simp
    ring
  rw [hs]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  by_cases hb : b = 0
  · simp [hb, hw.ne']
  · exact iff_of_false (ne_of_gt (lt_add_of_pos_right _ (by positivity))) fun h => hb h.2

theorem complexStiffness_min (d : ℝ) (hw : 0 < w) (hW : 0 < det w z u) (y a b : ℂ) :
    d * Complex.normSq y ≤ complexStiffness d w z u y a b ∧
      (complexStiffness d w z u y a b = d * Complex.normSq y ↔ a = 0 ∧ b = 0) := by
  obtain ⟨hr, er⟩ := stiffness_min d hw hW y.re a.re b.re
  obtain ⟨hi, ei⟩ := stiffness_min d hw hW y.im a.im b.im
  rw [complexStiffness, Complex.normSq_apply, mul_add, ← sq, ← sq]
  refine ⟨add_le_add hr hi, ?_⟩
  constructor
  · intro h
    have h₁ := er.mp (hr.eq_or_lt.resolve_right fun he =>
      (add_lt_add_of_lt_of_le he hi).ne h.symm).symm
    have h₂ := ei.mp (hi.eq_or_lt.resolve_right fun he =>
      (add_lt_add_of_le_of_lt hr he).ne h.symm).symm
    exact ⟨Complex.ext h₁.1 h₂.1, Complex.ext h₁.2 h₂.2⟩
  · rintro ⟨rfl, rfl⟩
    simp [stiffness]

theorem constant_completion (hd : 0 < d) :
    completion d 0 (d / 12) (d / 12) 0 (d / 720) (d / 120) 0 = d / 30240 := by
  simp [completion, mixed, adj, det]
  field_simp
  ring

/-- Dropping the mixed square can make the full mass negative even with
positive endpoint, stiffness and bubble blocks and a positive first pivot. -/
theorem omitted_mixed_counterexample :
    ∃ d t v w z u p q l : ℝ,
      0 < d ∧ 0 < det d t v ∧ 0 < w ∧ 0 < det w z u ∧
      0 < p ∧ 0 < det p q l ∧ 0 < pivot d t v w z p ∧
      l = adj d t v z u z u / det d t v + det w z u / (140 * w) ∧
      mass d t v w z u p q l 1 (-1) (-1) 1 < 0 := by
  refine ⟨1, 0, 1, 1, 0, 1, 2, 1, 141 / 140, ?_⟩
  norm_num [det, pivot, adj, mass]

end

end Mhd.HallLayer.PairMass
