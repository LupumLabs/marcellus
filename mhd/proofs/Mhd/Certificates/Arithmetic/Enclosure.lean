import Mhd.Certificates.Arithmetic.Band

/-! Compare exact rational endpoints before rounding out to a common grid. -/

namespace Mhd.Certificates.Band

def valid (a : Band) : Bool := decide (0 < a.den ∧ a.lo ≤ a.hi)

def inside (a b : Band) : Bool :=
  a.valid && b.valid && decide (b.lo*a.den ≤ a.lo*b.den ∧ a.hi*b.den ≤ b.hi*a.den)

/-- Integer division rounds toward negative infinity, including below zero. -/
def outward (a : Band) (grid : ℕ) : Band :=
  ⟨a.lo*grid / a.den, -((-a.hi)*grid / a.den), grid⟩

variable {a b : Band} {x y : ℝ}

theorem Holds.valid (h : a.Holds x) : a.valid = true := by
  have hd := h.pos
  have hl := (div_le_div_iff_of_pos_right hd).mp (h.bounds.lo.trans h.bounds.hi)
  simp only [Band.valid, decide_eq_true_eq]
  exact ⟨by exact_mod_cast hd, by exact_mod_cast hl⟩

theorem Holds.widen (h : a.Holds x) (hb : a.inside b = true) : b.Holds x := by
  simp only [inside, Band.valid, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hp : 0 < (b.den : ℝ) := by exact_mod_cast hb.1.2.1
  refine ⟨hp, h.bounds.widen ?_ ?_⟩
  · rw [div_le_div_iff₀ hp h.pos]
    exact_mod_cast hb.2.1
  · rw [div_le_div_iff₀ h.pos hp]
    exact_mod_cast hb.2.2

theorem Holds.outward (h : a.Holds x) {grid : ℕ} (hg : 0 < grid) :
    (a.outward grid).Holds x := by
  have hd : (0 : ℤ) < a.den := by exact_mod_cast h.pos
  have hp : 0 < (grid : ℝ) := by exact_mod_cast hg
  refine ⟨hp, h.bounds.widen ?_ ?_⟩
  · simp only [Band.outward, div_le_div_iff₀ hp h.pos]
    exact_mod_cast Int.ediv_mul_le (a.lo * grid) hd.ne'
  · simp only [Band.outward, div_le_div_iff₀ h.pos hp, Int.cast_neg]
    rw [neg_mul, le_neg, ← neg_mul]
    exact_mod_cast Int.ediv_mul_le (-a.hi * grid) hd.ne'

theorem Holds.sub (hx : a.Holds x) (hy : b.Holds y) : (a.add b.neg).Holds (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Holds.sq (hx : a.Holds x) : (a.mul a).Holds (x^2) := by
  rw [pow_two]
  exact hx.mul hx

end Mhd.Certificates.Band
