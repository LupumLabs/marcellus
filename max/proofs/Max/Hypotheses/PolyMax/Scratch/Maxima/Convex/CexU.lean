import Mathlib

/-! # One far charge: the lobe is not convex in the chart u = (1/r_a, 1/r_b)

Certificate 1 of the claim "(U) is false for m = 1" (section 5 of `reports/Convex.txt`, verdict
U-refuted-finite of `reports/ConvexCheck.txt`: valid). Written by the convexity prover of round two
(fifteenth session, `lean/CexU.lean` of `max.6uwah8D8`), recompiled by its checker
(`max.7QrDMqtq`); moved here with a namespace, `#print axioms` dropped (axioms: propext,
Classical.choice, Quot.sound) and long lines wrapped, the statements and the proofs unchanged.

Sites a = (-1,0), b = (1,0); one positive charge at p = (1, -1/10); x = (ξ, η), η > 0.
By (F1) of the report (the closed form (C1), a Paper claim), x lies in the crest region K iff
`g (1/10) ξ η < 9/2`, where

  g h ξ η = r_a² r_b² / (2 η²) · ( 1/(1-ξ) + h/(h(1+ξ) + 2η) + 2/(ξ² + η² - 1 + hη) ).

Three points with rational u = (1/r_a, 1/r_b):
  u₁ = (89/200, 117/400),  u₂ = (47/80, 419/1250),  u_m = (u₁ + u₂)/2 = (413/800, 6277/20000).
For a point with r_a = 1/u_a, r_b = 1/u_b:  ξ = (r_a² - r_b²)/4 and η² = r_a² - (ξ+1)².
The theorem `cex` says: g < 9/2 at u₁ and u₂, and g > 9/2 at their midpoint u_m.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.CexU

/-- The lobe function of one far charge at (1, -h), in the coordinates (ξ, η) of the point. -/
noncomputable def g (h ξ η : ℝ) : ℝ :=
  (((ξ + 1) ^ 2 + η ^ 2) * ((ξ - 1) ^ 2 + η ^ 2) / (2 * η ^ 2)) *
    (1 / (1 - ξ) + h / (h * (1 + ξ) + 2 * η) + 2 / (ξ ^ 2 + η ^ 2 - 1 + h * η))

/-- ξ of the point with u = (ua, ub). -/
noncomputable def xi (ua ub : ℝ) : ℝ := ((1 / ua) ^ 2 - (1 / ub) ^ 2) / 4

/-- η² of the point with u = (ua, ub). -/
noncomputable def eta2 (ua ub : ℝ) : ℝ := (1 / ua) ^ 2 - (xi ua ub + 1) ^ 2

theorem g_lt {h ξ η e lo : ℝ} (hh : 0 < h) (he : η ^ 2 = e) (hlo : lo < η)
    (hc0 : 0 < ((ξ + 1) ^ 2 + e) * ((ξ - 1) ^ 2 + e) / (2 * e))
    (hd2 : 0 < h * (1 + ξ) + 2 * lo) (hd3 : 0 < ξ ^ 2 + e - 1 + h * lo)
    (hfin : (((ξ + 1) ^ 2 + e) * ((ξ - 1) ^ 2 + e) / (2 * e)) *
      (1 / (1 - ξ) + h / (h * (1 + ξ) + 2 * lo) + 2 / (ξ ^ 2 + e - 1 + h * lo)) ≤ 9 / 2) :
    g h ξ η < 9 / 2 := by
  unfold g
  rw [he]
  have t2 : h / (h * (1 + ξ) + 2 * η) < h / (h * (1 + ξ) + 2 * lo) := by
    apply div_lt_div_of_pos_left hh hd2
    linarith
  have t3 : 2 / (ξ ^ 2 + e - 1 + h * η) < 2 / (ξ ^ 2 + e - 1 + h * lo) := by
    apply div_lt_div_of_pos_left two_pos hd3
    nlinarith
  calc _ < (((ξ + 1) ^ 2 + e) * ((ξ - 1) ^ 2 + e) / (2 * e)) *
        (1 / (1 - ξ) + h / (h * (1 + ξ) + 2 * lo) + 2 / (ξ ^ 2 + e - 1 + h * lo)) := by
        apply mul_lt_mul_of_pos_left _ hc0
        linarith
    _ ≤ 9 / 2 := hfin

theorem lt_g {h ξ η e hi : ℝ} (hh : 0 < h) (he : η ^ 2 = e) (hhi : η < hi)
    (hc0 : 0 < ((ξ + 1) ^ 2 + e) * ((ξ - 1) ^ 2 + e) / (2 * e))
    (hd2 : 0 < h * (1 + ξ) + 2 * η) (hd3 : 0 < ξ ^ 2 + e - 1 + h * η)
    (hfin : 9 / 2 ≤ (((ξ + 1) ^ 2 + e) * ((ξ - 1) ^ 2 + e) / (2 * e)) *
      (1 / (1 - ξ) + h / (h * (1 + ξ) + 2 * hi) + 2 / (ξ ^ 2 + e - 1 + h * hi))) :
    9 / 2 < g h ξ η := by
  unfold g
  rw [he]
  have t2 : h / (h * (1 + ξ) + 2 * hi) < h / (h * (1 + ξ) + 2 * η) := by
    apply div_lt_div_of_pos_left hh hd2
    linarith
  have t3 : 2 / (ξ ^ 2 + e - 1 + h * hi) < 2 / (ξ ^ 2 + e - 1 + h * η) := by
    apply div_lt_div_of_pos_left two_pos hd3
    nlinarith
  calc (9 : ℝ) / 2 ≤ (((ξ + 1) ^ 2 + e) * ((ξ - 1) ^ 2 + e) / (2 * e)) *
        (1 / (1 - ξ) + h / (h * (1 + ξ) + 2 * hi) + 2 / (ξ ^ 2 + e - 1 + h * hi)) := hfin
    _ < _ := by
        apply mul_lt_mul_of_pos_left _ hc0
        linarith

/-- The midpoint relation in the chart u. -/
theorem mid : ((89 : ℝ) / 200 + 47 / 80) / 2 = 413 / 800 ∧
    ((117 : ℝ) / 400 + 419 / 1250) / 2 = 6277 / 20000 := by
  constructor <;> norm_num

/-- Non-convexity of the lobe of the charge at (1, -1/10) in the chart u: the points with u₁ and
u₂ satisfy g < 9/2 (they are in K) and the point whose u is the midpoint satisfies g > 9/2 (it is
not in K). -/
theorem cex (η₁ η₂ ηm : ℝ) (h₁ : 0 < η₁) (h₂ : 0 < η₂) (hm : 0 < ηm)
    (e₁ : η₁ ^ 2 = eta2 (89 / 200) (117 / 400)) (e₂ : η₂ ^ 2 = eta2 (47 / 80) (419 / 1250))
    (em : ηm ^ 2 = eta2 (413 / 800) (6277 / 20000)) :
    g (1 / 10) (xi (89 / 200) (117 / 400)) η₁ < 9 / 2 ∧
    g (1 / 10) (xi (47 / 80) (419 / 1250)) η₂ < 9 / 2 ∧
    9 / 2 < g (1 / 10) (xi (413 / 800) (6277 / 20000)) ηm := by
  have l₁ : (21482 : ℝ) / 10000 < η₁ := by
    apply lt_of_pow_lt_pow_left₀ 2 h₁.le
    rw [e₁]; norm_num [eta2, xi]
  have l₂ : (16268 : ℝ) / 10000 < η₂ := by
    apply lt_of_pow_lt_pow_left₀ 2 h₂.le
    rw [e₂]; norm_num [eta2, xi]
  have lm : ηm < (18418 : ℝ) / 10000 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [em]; norm_num [eta2, xi]
  have lm' : (18417 : ℝ) / 10000 < ηm := by
    apply lt_of_pow_lt_pow_left₀ 2 hm.le
    rw [em]; norm_num [eta2, xi]
  refine ⟨?_, ?_, ?_⟩
  · apply g_lt (by norm_num) e₁ l₁ <;> (norm_num [eta2, xi])
  · apply g_lt (by norm_num) e₂ l₂ <;> (norm_num [eta2, xi])
  · apply lt_g (by norm_num) em lm
    · norm_num [eta2, xi]
    · have : (0 : ℝ) < 1 / 10 * (1 + xi (413 / 800) (6277 / 20000)) + 2 * (18417 / 10000) := by
        norm_num [xi]
      linarith
    · have : (0 : ℝ) < xi (413 / 800) (6277 / 20000) ^ 2 + eta2 (413 / 800) (6277 / 20000) - 1 +
          1 / 10 * (18417 / 10000) := by
        norm_num [eta2, xi]
      nlinarith
    · norm_num [eta2, xi]

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.CexU
