import Mhd.Frontiers.HallContrastAttainment
import Mhd.Frontiers.HallDesignLattice

/-! The last subcritical eight-bit ratio and the cost of a common
sixteen-bit design denominator at that ratio. -/

namespace Mhd.HallContrast

/-- The fractions 113/215 and 41/78 are Farey neighbors. Any fraction
strictly between them has denominator at least 293. -/
theorem small_denominator_iff (n d : ℕ) (hd : 0 < d) (hmax : d ≤ 255) :
    (n:ℝ) / d < critical ↔ (n:ℝ) / d ≤ 113/215 := by
  obtain ⟨hl,hu⟩ := critical_bracket
  unfold lo at hl
  unfold hi at hu
  constructor
  · intro h
    have h' : (n:ℝ) / d < 41/78 := h.trans (by linarith only [hu])
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    rw [div_lt_div_iff₀ hd' (by norm_num)] at h'
    rw [div_le_div_iff₀ hd' (by norm_num)]
    have hnat : n * 78 < 41 * d := by exact_mod_cast h'
    exact_mod_cast (show n * 215 ≤ 113 * d by omega)
  · intro h
    linarith only [hl,h]

theorem real_design_rates (n : ℕ) :
    (Common false (113/215) n ↔ 226 ≤ n) ∧
    (Common true (113/215) n ↔ 226 ≤ n) := by
  have lower : Common false (113/215) n → 226 ≤ n := by
    intro h
    by_contra! hlt
    exact rate225_excluded (necessary (h.mono (by exact_mod_cast (show n ≤ 225 by omega))))
  have upper : 226 ≤ n → Common true (113/215) n := by
    intro h
    have h226 := (strict_iff (by norm_num : (0:ℝ) < 226)).mpr rate226_witness
    exact h226.mono (by exact_mod_cast h)
  exact ⟨⟨lower, fun h => (upper h).weak⟩, ⟨fun h => lower h.weak,upper⟩⟩

/-- Preserve the design itself when increasing the rate. Existence of
some other common matrix would not preserve denominator constraints. -/
theorem Strict.raise_rate {p : Design} {c l m : ℝ} (h : Strict p c (l^2)⁻¹)
    (hl : 0 < l) (hm : l ≤ m) : Strict p c (m^2)⁻¹ := by
  have hs := h.weak.mix_rate h hl hl (hl.trans_le hm) zero_lt_one le_rfl
    (by simpa using (pow_le_pow_left₀ hl.le hm 2))
  simpa [blend] using hs

theorem grid_rate_lower {x y z w d : ℤ} {l : ℝ} (hd : 0 < d) (hmax : d ≤ 65535)
    (hl : 0 < l)
    (h : Strict ⟨(x:ℝ)/d,(y:ℝ)/d,(z:ℝ)/d,(w:ℝ)/d⟩ (113/215) (l^2)⁻¹) :
    229 < l := by
  by_contra! hle
  exact lattice_excluded x y z w d hd hmax (h.raise_rate hl hle).weak

end Mhd.HallContrast
