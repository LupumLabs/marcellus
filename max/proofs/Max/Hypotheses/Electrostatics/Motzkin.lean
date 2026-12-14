import Max.Hypotheses.Electrostatics.TwoShellPolynomial
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Four-moment obstruction to positive representation -/

namespace Max.Hypotheses.Electrostatics.Motzkin

open TwoShell MeasureTheory Filter Topology

set_option autoImplicit false

/-- AM-GM with the geometric mean specified by its cube. -/
private theorem mean {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : d ^ 3 ≤ a * b * c) : d ≤ (a + b + c) / 3 := by
  have hw : (0 : ℝ) ≤ (↑(3 : ℕ) : ℝ)⁻¹ := by norm_num
  have g := Real.geom_mean_le_arith_mean3_weighted hw hw hw ha hb hc (by norm_num)
  rw [← Real.mul_rpow ha hb, ← Real.mul_rpow (mul_nonneg ha hb) hc] at g
  have le : d ≤ (a * b * c) ^ (↑(3 : ℕ) : ℝ)⁻¹ := by
    apply (pow_le_pow_iff_left₀ hd (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [Real.rpow_inv_natCast_pow (by positivity) (by decide)]
  norm_num at g le
  linarith

/-- A violation separates even when a pure moment vanishes. Enlarge all
three denominators slightly before normalizing. -/
theorem separates_iff {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c < d ^ 3 ↔ ∃ A B C D : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      A * B * C ≤ D ^ 3 ∧ (a / A + b / B + c / C) / 3 < d / D := by
  constructor
  · intro h
    have near : ∀ᶠ t : ℝ in 𝓝 0, (a + t) * (b + t) * (c + t) < d ^ 3 :=
      ContinuousAt.eventually_lt (f := fun t => (a + t) * (b + t) * (c + t))
        (by fun_prop) continuousAt_const (by simpa)
    obtain ⟨t, ht, hlt⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (near.filter_mono nhdsWithin_le_nhds)).exists
    change 0 < t at ht
    have hd' : 0 < d := hd.lt_of_ne fun e => by
      rw [← e] at h
      exact (not_lt_of_ge (by simpa using mul_nonneg (mul_nonneg ha hb) hc)) h
    refine ⟨a+t, b+t, c+t, d, by positivity, by positivity, by positivity, hd', hlt.le, ?_⟩
    rw [div_self hd'.ne']
    have lt (x : ℝ) (hx : 0 ≤ x) : x / (x+t) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    linarith [lt a ha, lt b hb, lt c hc]
  · rintro ⟨A, B, C, D, hA, hB, hC, hD, hprod, hlt⟩
    by_contra! h
    refine hlt.not_ge (mean (by positivity) (by positivity) (by positivity) (by positivity) ?_)
    rw [div_pow, div_mul_div_comm, div_mul_div_comm]
    exact div_le_div₀ (by positivity) h (by positivity) hprod

/-- The moments can be measured on all of real space. No sphere constraint
or finite support is needed. -/
def Represents (μ : Measure Point) (a b c d : ℝ) : Prop :=
  let has := fun e v => Integrable (fun p => monomial p e) μ ∧
    (∫ p, monomial p e ∂μ) = v
  has (4,2,0) a ∧ has (2,4,0) b ∧ has (0,0,6) c ∧ has (2,2,2) d

theorem Represents.bound {μ : Measure Point} {a b c d : ℝ} (rep : Represents μ a b c d) :
    d ^ 3 ≤ a * b * c := by
  rcases rep with ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩, ⟨hc, rfl⟩, ⟨hd, rfl⟩⟩
  by_contra! h
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hprod, hlt⟩ :=
    (separates_iff (by apply integral_nonneg; intro p; simp only [monomial]; positivity)
      (by apply integral_nonneg; intro p; simp only [monomial]; positivity)
      (by apply integral_nonneg; intro p; simp only [monomial]; positivity)
      (by apply integral_nonneg; intro p; simp only [monomial]; positivity)).mp h
  apply hlt.not_ge
  simp only [← integral_div]
  rw [← integral_add (ha.div_const A) (hb.div_const B),
    ← integral_add ((ha.div_const A).fun_add (hb.div_const B)) (hc.div_const C), ← integral_div]
  apply integral_mono (hd.div_const D)
    ((((ha.div_const A).fun_add (hb.div_const B)).fun_add (hc.div_const C)).div_const 3)
  intro p
  simp only [monomial]
  apply mean (by positivity) (by positivity) (by positivity) (by positivity)
  rw [div_pow, div_mul_div_comm, div_mul_div_comm]
  exact div_le_div₀ (by positivity) (by apply le_of_eq; ring) (by positivity) hprod

end Max.Hypotheses.Electrostatics.Motzkin
