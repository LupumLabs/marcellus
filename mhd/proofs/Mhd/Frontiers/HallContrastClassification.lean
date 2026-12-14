import Mhd.Frontiers.HallContrastDivergence
import Mhd.Frontiers.HallContrastRate
import Mhd.Frontiers.HallModalSeparation

/-! Existence, rate bounds and separation for the fixed-supply Hall pencil. -/

namespace Mhd.HallContrast

variable {c l : ℝ}

theorem common_lt_critical (hc : 0 ≤ c) (h : Common false c l) :
    c < critical := by
  obtain ⟨p,hp⟩ := necessary h
  exact penalized_lt_critical hc (inv_pos.mpr (sq_pos_of_pos h.1)) hp

/-- Coarse constants, matching powers of the distance to contact. -/
theorem common_rate_gap (hc : 1/2 ≤ c) (h : Common false c l) :
    1 ≤ 10^12*l^2*(critical-c) := by
  obtain ⟨p,hp⟩ := necessary h
  exact rate_gap hc h.1 hp

theorem common_at_rate (hc : 0 ≤ c) (hl : 0 < l) (h : 10^12 ≤ l^2*(critical-c)) :
    Common true c l := by
  exact (strict_iff hl).mpr (strict_at_rate hc hl h)

theorem finite_strict_iff (hc : 0 ≤ c) : (∃ l, Common true c l) ↔ c < critical := by
  constructor
  · rintro ⟨l,h⟩
    exact common_lt_critical hc h.weak
  · intro h
    have hd := sub_pos.mpr h
    refine ⟨Real.sqrt (10^12/(critical-c)), common_at_rate hc (by positivity) ?_⟩
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hd.ne']

theorem finite_weak_iff (hc : 0 ≤ c) : (∃ l, Common false c l) ↔ c < critical := by
  constructor
  · rintro ⟨l,h⟩
    exact common_lt_critical hc h
  · intro h
    obtain ⟨l,hl⟩ := (finite_strict_iff hc).mpr h
    exact ⟨l,hl.weak⟩

theorem separation_at_one : Separate true 1 16 ∧ ¬ ∃ l, Common false 1 l := by
  refine ⟨separate_one, ?_⟩
  rw [finite_weak_iff (by norm_num)]
  exact not_lt.mpr (critical_bracket.2.le.trans (by norm_num [hi]))

theorem finite_rate_bracket :
    (∀ l ≤ slowRate, ¬ Common false (13/25) l) ∧
    (∀ l ≥ fastRate, Common true (13/25) l) := by
  refine ⟨fun _ hl h => slow_excluded (necessary (h.mono hl)), fun _ hl => ?_⟩
  exact ((strict_iff (by norm_num [fastRate] : 0 < fastRate)).mpr fast_witness).mono hl

/-- Weak and strict storage have the same first integer rate. -/
theorem integer_rates (n : ℕ) :
    (Common false (13/25) n ↔ 22 ≤ n) ∧ (Common true (13/25) n ↔ 22 ≤ n) := by
  have lo : Common false (13/25) n → 22 ≤ n := by
    intro h
    by_contra! hlt
    have hn : (n : ℝ) ≤ 21 := by exact_mod_cast (show n ≤ 21 by omega)
    exact finite_rate_bracket.1 n (hn.trans (by norm_num [slowRate])) h
  have hi : 22 ≤ n → Common true (13/25) n := by
    intro h
    exact finite_rate_bracket.2 n (le_trans (by norm_num [fastRate] : fastRate ≤ 22)
      (by exact_mod_cast h))
  exact ⟨⟨lo, fun h => (hi h).weak⟩, ⟨fun h => lo h.weak, hi⟩⟩

end Mhd.HallContrast
