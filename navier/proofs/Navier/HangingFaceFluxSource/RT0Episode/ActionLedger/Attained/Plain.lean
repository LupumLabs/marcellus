import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Polynomial

/-! # Headlines for instances I and I' in plain terms

The action is written out as `(x₁'² + x₂'²)/(1 + c(x₁ + x₂))`, with `c = 3/2` for instance I and
`c = 1/2` for instance I'. A first-slab certificate is written in the normalized per-cell form:
an offset, two slope coefficients and a test `z` with rate test `P·v ≤ 2 z·v` on forward rates
and state test `offset' + P'·x ≤ -m(x)|z|²` on the unit square; the landed cell test is
`(c²/3) z` (`plain_verified`). The price of such a certificate is
`offset(1/2) - offset(0) + P(1/2)·e`.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal

open PotentialLower (Coord dot Cell action Potential Verified rate AC)

noncomputable section

/-- A plain certificate is a landed certificate for the diagonal cell. -/
theorem plain_verified {c : ℝ} (hc : 0 < c) {offset first second : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (h0 : AbsolutelyContinuousOnInterval offset 0 (1 / 2))
    (h1 : AbsolutelyContinuousOnInterval first 0 (1 / 2))
    (h2 : AbsolutelyContinuousOnInterval second 0 (1 / 2))
    (rates : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ v : ℝ × ℝ, 0 ≤ v.1 → 0 ≤ v.2 →
      first t * v.1 + second t * v.2 ≤ 2 * ((z t).1 * v.1 + (z t).2 * v.2))
    (states : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      deriv offset t + deriv first t * x.1 + deriv second t * x.2 ≤
        -((1 + c * (x.1 + x.2)) * ((z t).1 ^ 2 + (z t).2 ^ 2))) :
    Verified (cells c) square {v | 0 ≤ v.1 ∧ 0 ≤ v.2} ⟨offset, first, second⟩
      (fun t _ => (c ^ 2 / 3) • z t) 0 (1 / 2) where
  regular := ⟨h0, h1, h2⟩
  wet _ hx := wet hc hx
  rate_test t ht v hv := by
    have h := rates t ht v hv.1 hv.2
    simp only [Fin.sum_univ_one, cells, tangent_eq, Potential.slope, dot, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    have e : 6 / c ^ 2 * (c ^ 2 / 3 * (z t).1) * v.1 + 6 / c ^ 2 * (c ^ 2 / 3 * (z t).2) * v.2 =
        2 * ((z t).1 * v.1 + (z t).2 * v.2) := by
      field_simp
      ring
    linarith
  state_test t ht x hx := by
    have h := states t ht x hx
    simp only [Fin.sum_univ_one, cells, mass_eq, quadratic_eq, Potential.timePart, dot,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e : (3 / c ^ 2 + 3 / c * (x.1 + x.2)) *
        (3 / c ^ 2 * ((c ^ 2 / 3 * (z t).1) ^ 2 + (c ^ 2 / 3 * (z t).2) ^ 2)) =
        (1 + c * (x.1 + x.2)) * ((z t).1 ^ 2 + (z t).2 ^ 2) := by
      field_simp
    rw [e]
    linarith

/-- The landed action of a route in the square is the plain integrand. -/
theorem plain_integrand {c : ℝ} (hc : 0 < c) {r : ℝ → Coord}
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ square) :
    EqOn (fun t => action (cells c) (r t) (rate r t))
      (fun t => ((deriv (fun u => (r u).1) t) ^ 2 + (deriv (fun u => (r u).2) t) ^ 2) /
        (1 + c * ((r t).1 + (r t).2))) (Icc 0 1) := by
  intro t ht
  have hx := inside t ht
  have : 0 < 1 + c * ((r t).1 + (r t).2) := by
    have := hx.1.1
    have := hx.2.1
    positivity
  exact action_eq hc this (rate r t)

theorem plain_lower {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c)
    (r : ℝ → ℝ × ℝ) (h1 : AbsolutelyContinuousOnInterval (fun t => (r t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (r t).2) 0 1)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (start : r 0 = (0, 0)) (guard : (r (1 / 2)).1 + (r (1 / 2)).2 = 2) (finish : r 1 = (1, 1))
    (finite : IntegrableOn (fun t => ((deriv (fun u => (r u).1) t) ^ 2 +
      (deriv (fun u => (r u).2) t) ^ 2) / (1 + c * ((r t).1 + (r t).2))) (Ioc 0 1)) :
    4 * h ^ 2 / c ^ 2 ≤ ∫ t in (0 : ℝ)..1, ((deriv (fun u => (r u).1) t) ^ 2 +
      (deriv (fun u => (r u).2) t) ^ 2) / (1 + c * ((r t).1 + (r t).2)) := by
  have eq := plain_integrand hc inside
  rw [← intervalIntegral.integral_congr (by rwa [uIcc_of_le zero_le_one])]
  exact lower hc hh hch ⟨h1, h2⟩ inside start guard finish
    (finite.congr_fun (eq.symm.mono Ioc_subset_Icc_self) measurableSet_Ioc)

theorem plain_attained {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c) :
    AbsolutelyContinuousOnInterval (fun t => (route c h t).1) 0 1 ∧
    AbsolutelyContinuousOnInterval (fun t => (route c h t).2) 0 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, route c h t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    route c h 0 = (0, 0) ∧ (route c h (1 / 2)).1 + (route c h (1 / 2)).2 = 2 ∧
    (∀ t ∈ Ico (0 : ℝ) (1 / 2), (route c h t).1 + (route c h t).2 < 2) ∧ route c h 1 = (1, 1) ∧
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ deriv (fun u => (route c h u).1) t ∧ 0 ≤ deriv (fun u => (route c h u).2) t) ∧
    IntegrableOn (fun t => ((deriv (fun u => (route c h u).1) t) ^ 2 +
      (deriv (fun u => (route c h u).2) t) ^ 2) / (1 + c * ((route c h t).1 + (route c h t).2)))
      (Ioc 0 1) ∧
    ∫ t in (0 : ℝ)..1, ((deriv (fun u => (route c h u).1) t) ^ 2 +
      (deriv (fun u => (route c h u).2) t) ^ 2) / (1 + c * ((route c h t).1 + (route c h t).2)) =
      4 * h ^ 2 / c ^ 2 := by
  have inside : ∀ t ∈ Icc (0 : ℝ) 1, route c h t ∈ square := fun t ht => route_mem hc hh hch ht.1
  have eq := plain_integrand hc inside
  obtain ⟨fin, val⟩ := attained hc hh hch
  obtain ⟨ac1, ac2⟩ := route_ac c h 0 1
  refine ⟨ac1, ac2, inside, by rw [route_left (by norm_num), progress_zero],
    (route_strict hc hh hch).1,
    (route_strict hc hh hch).2, route_right hc hch (by norm_num), route_forward hc hh,
    fin.congr_fun (eq.mono Ioc_subset_Icc_self) measurableSet_Ioc, ?_⟩
  rw [← intervalIntegral.integral_congr (by rwa [uIcc_of_le zero_le_one]), val]

/-! ## Instance I: `m = 1 + (3/2)(x₁ + x₂)` -/

theorem instanceI_data : (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 1 ∧ (1 + (1 : ℝ)) ^ 2 = 1 + 2 * (3 / 2) := by
  norm_num

theorem instanceI_route (t : ℝ) :
    route (3 / 2) 1 t = (4 / 3 * (min t (1 / 2) + min t (1 / 2) ^ 2),
      4 / 3 * (min t (1 / 2) + min t (1 / 2) ^ 2)) := by
  simp only [route, progress, Prod.mk.injEq, and_self]
  ring

/-- E1, instance I, lower half: every absolutely continuous route in the unit square from
`(0, 0)` to `(1, 1)` with `x₁ + x₂ = 2` at `t = 1/2` and integrable action costs at least `16/9`.
Rates are not restricted. -/
theorem instanceI_lower (r : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (r t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (r t).2) 0 1)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (start : r 0 = (0, 0)) (guard : (r (1 / 2)).1 + (r (1 / 2)).2 = 2) (finish : r 1 = (1, 1))
    (finite : IntegrableOn (fun t => ((deriv (fun u => (r u).1) t) ^ 2 +
      (deriv (fun u => (r u).2) t) ^ 2) / (1 + 3 / 2 * ((r t).1 + (r t).2))) (Ioc 0 1)) :
    16 / 9 ≤ ∫ t in (0 : ℝ)..1, ((deriv (fun u => (r u).1) t) ^ 2 +
      (deriv (fun u => (r u).2) t) ^ 2) / (1 + 3 / 2 * ((r t).1 + (r t).2)) := by
  have h := plain_lower instanceI_data.1 instanceI_data.2.1 instanceI_data.2.2 r h1 h2 inside start
    guard finish finite
  norm_num at h
  exact h

/-- E1, instance I, attained: the diagonal route `x₁ = x₂ = (4/3)(s + s²)`, `s = min t (1/2)`, is
allowed (forward rates, strict before `τ`) and costs exactly `16/9`. With `instanceI_lower` it is
a minimizer among routes with integrable action and that minimum is `16/9`. -/
theorem instanceI_attained :
    let d : ℝ → ℝ × ℝ := fun t => (4 / 3 * (min t (1 / 2) + min t (1 / 2) ^ 2),
      4 / 3 * (min t (1 / 2) + min t (1 / 2) ^ 2))
    AbsolutelyContinuousOnInterval (fun t => (d t).1) 0 1 ∧
    AbsolutelyContinuousOnInterval (fun t => (d t).2) 0 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, d t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    d 0 = (0, 0) ∧ (d (1 / 2)).1 + (d (1 / 2)).2 = 2 ∧
    (∀ t ∈ Ico (0 : ℝ) (1 / 2), (d t).1 + (d t).2 < 2) ∧ d 1 = (1, 1) ∧
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ deriv (fun u => (d u).1) t ∧ 0 ≤ deriv (fun u => (d u).2) t) ∧
    IntegrableOn (fun t => ((deriv (fun u => (d u).1) t) ^ 2 +
      (deriv (fun u => (d u).2) t) ^ 2) / (1 + 3 / 2 * ((d t).1 + (d t).2))) (Ioc 0 1) ∧
    ∫ t in (0 : ℝ)..1, ((deriv (fun u => (d u).1) t) ^ 2 +
      (deriv (fun u => (d u).2) t) ^ 2) / (1 + 3 / 2 * ((d t).1 + (d t).2)) = 16 / 9 := by
  intro d
  have hd : d = route (3 / 2) 1 := funext fun t => (instanceI_route t).symm
  rw [hd]
  have h := plain_attained instanceI_data.1 instanceI_data.2.1 instanceI_data.2.2
  norm_num at h ⊢
  exact h

/-- The normalized exact evidence of instance I. -/
theorem instanceI_evidence_eq :
    evidence (3 / 2) 1 = ⟨fun t => 16 / 9 / (1 + 2 * t), fun t => 8 / 3 / (1 + 2 * t),
      fun t => 8 / 3 / (1 + 2 * t)⟩ := by
  simp only [evidence, Potential.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext t <;> norm_num [costate]

/-- E5, instance I: the evidence read off the optimizer, offset `(16/9)/(1 + 2t)`, slope
`(8/3)/(1 + 2t)` in both coordinates and normalized test `(4/3)/(1 + 2t)` in both, passes the rate
test with equality at every rate and the state test with equality at every state; its price is
`16/9`. The inner state maximizer is the whole plane at every time of the first slab. -/
theorem instanceI_flat :
    let offset := fun t : ℝ => 16 / 9 / (1 + 2 * t)
    let slope := fun t : ℝ => 8 / 3 / (1 + 2 * t)
    let z := fun t : ℝ => 4 / 3 / (1 + 2 * t)
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ v : ℝ × ℝ,
      slope t * v.1 + slope t * v.2 = 2 * (z t * v.1 + z t * v.2)) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x : ℝ × ℝ,
      deriv offset t + deriv slope t * x.1 + deriv slope t * x.2 =
        -((1 + 3 / 2 * (x.1 + x.2)) * (z t ^ 2 + z t ^ 2))) ∧
    offset (1 / 2) + slope (1 / 2) + slope (1 / 2) - offset 0 = 16 / 9 := by
  intro offset slope z
  refine ⟨fun t ht v => ?_, fun t ht x => ?_, by norm_num [offset, slope]⟩
  · have := denominator_pos (h := 1) zero_le_one ht.1
    simp only [slope, z]
    field_simp
    ring
  · have hd := denominator_pos (h := 1) zero_le_one ht.1
    have d1 := (reciprocal_hasDerivAt (16 / 9) 1 t hd.ne').deriv
    have d2 := (reciprocal_hasDerivAt (8 / 3) 1 t hd.ne').deriv
    simp only [mul_one] at d1 d2 hd
    simp only [offset, slope, z]
    rw [d1, d2]
    field_simp
    ring

/-- E3, instance I: a first-slab certificate passing the rate test on forward rates and the
state test on the unit square, whose slope sum is a real polynomial on `[0, 1/2]`, prices
strictly below the minimum `16/9`. The test `z` and the offset are arbitrary. -/
theorem instanceI_polynomial_gap (offset first second : ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (p : Polynomial ℝ)
    (h0 : AbsolutelyContinuousOnInterval offset 0 (1 / 2))
    (h1 : AbsolutelyContinuousOnInterval first 0 (1 / 2))
    (h2 : AbsolutelyContinuousOnInterval second 0 (1 / 2))
    (poly : ∀ t ∈ Icc (0 : ℝ) (1 / 2), first t + second t = p.eval t)
    (rates : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ v : ℝ × ℝ, 0 ≤ v.1 → 0 ≤ v.2 →
      first t * v.1 + second t * v.2 ≤ 2 * ((z t).1 * v.1 + (z t).2 * v.2))
    (states : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      deriv offset t + deriv first t * x.1 + deriv second t * x.2 ≤
        -((1 + 3 / 2 * (x.1 + x.2)) * ((z t).1 ^ 2 + (z t).2 ^ 2))) :
    offset (1 / 2) + first (1 / 2) + second (1 / 2) - offset 0 < 16 / 9 := by
  have V := plain_verified (c := 3 / 2) (by norm_num) h0 h1 h2 rates states
  have g := polynomial_gap (h := 1) (by norm_num) one_pos (by norm_num) V
    (fun t ht => route_mem (by norm_num) one_pos (by norm_num) ht.1)
    (fun t ht => by
      have : 0 < speed (3 / 2) 1 t := by simp only [speed]; have := ht.1; positivity
      exact ⟨this.le, this.le⟩)
    p (fun t ht => poly t (Ioo_subset_Icc_self ht))
  simp only [Potential.eval, Potential.slope, dot] at g
  norm_num at g
  linarith

/-- E5, instance I, every exact certificate: a certificate as in `instanceI_polynomial_gap`
without the polynomial condition, whose price reaches `16/9`, has a tight state test at every
state of the square at almost every time of the first slab. -/
theorem instanceI_exact_flat (offset first second : ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (h0 : AbsolutelyContinuousOnInterval offset 0 (1 / 2))
    (h1 : AbsolutelyContinuousOnInterval first 0 (1 / 2))
    (h2 : AbsolutelyContinuousOnInterval second 0 (1 / 2))
    (rates : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ v : ℝ × ℝ, 0 ≤ v.1 → 0 ≤ v.2 →
      first t * v.1 + second t * v.2 ≤ 2 * ((z t).1 * v.1 + (z t).2 * v.2))
    (states : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      deriv offset t + deriv first t * x.1 + deriv second t * x.2 ≤
        -((1 + 3 / 2 * (x.1 + x.2)) * ((z t).1 ^ 2 + (z t).2 ^ 2)))
    (reach : 16 / 9 ≤ offset (1 / 2) + first (1 / 2) + second (1 / 2) - offset 0) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (1 / 2)), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      deriv offset t + deriv first t * x.1 + deriv second t * x.2 =
        -((1 + 3 / 2 * (x.1 + x.2)) * ((z t).1 ^ 2 + (z t).2 ^ 2)) := by
  have V := plain_verified (c := 3 / 2) (by norm_num) h0 h1 h2 rates states
  have flat := exact_flat (h := 1) (by norm_num) one_pos (by norm_num) V
    (fun t ht => by
      have : 0 < speed (3 / 2) 1 t := by simp only [speed]; have := ht.1; positivity
      exact ⟨this.le, this.le⟩)
    (by simp only [Potential.eval, Potential.slope, dot]; norm_num; linarith)
  filter_upwards [flat] with t ht x hx
  have := ht x hx
  simp only [stateSlack, Fin.sum_univ_one, cells, mass_eq, quadratic_eq, Potential.timePart, dot,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
  have e : (3 / (3 / 2 : ℝ) ^ 2 + 3 / (3 / 2) * (x.1 + x.2)) *
      (3 / (3 / 2) ^ 2 * (((3 / 2) ^ 2 / 3 * (z t).1) ^ 2 + ((3 / 2) ^ 2 / 3 * (z t).2) ^ 2)) =
      (1 + 3 / 2 * (x.1 + x.2)) * ((z t).1 ^ 2 + (z t).2 ^ 2) := by ring
  rw [e] at this
  linarith

/-! ## Instance I': `m = 1 + (x₁ + x₂)/2`, irrational clock `h = √2 - 1` -/

theorem instancePrime_data :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < Real.sqrt 2 - 1 ∧
      (1 + (Real.sqrt 2 - 1)) ^ 2 = 1 + 2 * (1 / 2 : ℝ) := by
  refine ⟨by norm_num, sub_pos.mpr ?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  · rw [add_sub_cancel, Real.sq_sqrt zero_le_two]
    norm_num

theorem instancePrime_minimum_eq :
    4 * (Real.sqrt 2 - 1) ^ 2 / (1 / 2) ^ 2 = 48 - 32 * Real.sqrt 2 := by
  have h := Real.sq_sqrt (zero_le_two (α := ℝ))
  ring_nf
  rw [h]
  ring

/-- E1, instance I': every absolutely continuous route in the unit square from `(0, 0)` to
`(1, 1)` with `x₁ + x₂ = 2` at `t = 1/2` and integrable action costs at least `48 - 32√2`. -/
theorem instancePrime_lower (r : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (r t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (r t).2) 0 1)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (start : r 0 = (0, 0)) (guard : (r (1 / 2)).1 + (r (1 / 2)).2 = 2) (finish : r 1 = (1, 1))
    (finite : IntegrableOn (fun t => ((deriv (fun u => (r u).1) t) ^ 2 +
      (deriv (fun u => (r u).2) t) ^ 2) / (1 + 1 / 2 * ((r t).1 + (r t).2))) (Ioc 0 1)) :
    48 - 32 * Real.sqrt 2 ≤ ∫ t in (0 : ℝ)..1, ((deriv (fun u => (r u).1) t) ^ 2 +
      (deriv (fun u => (r u).2) t) ^ 2) / (1 + 1 / 2 * ((r t).1 + (r t).2)) := by
  rw [← instancePrime_minimum_eq]
  exact plain_lower instancePrime_data.1 instancePrime_data.2.1 instancePrime_data.2.2 r h1 h2
    inside start guard finish finite

/-- E1, instance I', attained: the diagonal route `x₁ = x₂ = (1 + 2(√2 - 1)s)² - 1`,
`s = min t (1/2)`, is allowed and costs exactly `48 - 32√2`, an irrational minimum. -/
theorem instancePrime_attained :
    let d : ℝ → ℝ × ℝ := fun t => ((1 + 2 * (Real.sqrt 2 - 1) * min t (1 / 2)) ^ 2 - 1,
      (1 + 2 * (Real.sqrt 2 - 1) * min t (1 / 2)) ^ 2 - 1)
    AbsolutelyContinuousOnInterval (fun t => (d t).1) 0 1 ∧
    AbsolutelyContinuousOnInterval (fun t => (d t).2) 0 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, d t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    d 0 = (0, 0) ∧ (d (1 / 2)).1 + (d (1 / 2)).2 = 2 ∧
    (∀ t ∈ Ico (0 : ℝ) (1 / 2), (d t).1 + (d t).2 < 2) ∧ d 1 = (1, 1) ∧
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ deriv (fun u => (d u).1) t ∧ 0 ≤ deriv (fun u => (d u).2) t) ∧
    IntegrableOn (fun t => ((deriv (fun u => (d u).1) t) ^ 2 +
      (deriv (fun u => (d u).2) t) ^ 2) / (1 + 1 / 2 * ((d t).1 + (d t).2))) (Ioc 0 1) ∧
    ∫ t in (0 : ℝ)..1, ((deriv (fun u => (d u).1) t) ^ 2 +
      (deriv (fun u => (d u).2) t) ^ 2) / (1 + 1 / 2 * ((d t).1 + (d t).2)) =
      48 - 32 * Real.sqrt 2 := by
  intro d
  have hd : d = route (1 / 2) (Real.sqrt 2 - 1) := by
    funext t
    simp only [d, route, progress, Prod.mk.injEq, and_self]
    ring
  rw [hd, ← instancePrime_minimum_eq]
  exact plain_attained instancePrime_data.1 instancePrime_data.2.1 instancePrime_data.2.2

/-- E3, instance I': polynomial certificates price strictly below `48 - 32√2`. -/
theorem instancePrime_polynomial_gap (offset first second : ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (p : Polynomial ℝ)
    (h0 : AbsolutelyContinuousOnInterval offset 0 (1 / 2))
    (h1 : AbsolutelyContinuousOnInterval first 0 (1 / 2))
    (h2 : AbsolutelyContinuousOnInterval second 0 (1 / 2))
    (poly : ∀ t ∈ Icc (0 : ℝ) (1 / 2), first t + second t = p.eval t)
    (rates : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ v : ℝ × ℝ, 0 ≤ v.1 → 0 ≤ v.2 →
      first t * v.1 + second t * v.2 ≤ 2 * ((z t).1 * v.1 + (z t).2 * v.2))
    (states : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      deriv offset t + deriv first t * x.1 + deriv second t * x.2 ≤
        -((1 + 1 / 2 * (x.1 + x.2)) * ((z t).1 ^ 2 + (z t).2 ^ 2))) :
    offset (1 / 2) + first (1 / 2) + second (1 / 2) - offset 0 < 48 - 32 * Real.sqrt 2 := by
  have V := plain_verified (c := 1 / 2) (by norm_num) h0 h1 h2 rates states
  obtain ⟨hc, hh, hch⟩ := instancePrime_data
  have g := polynomial_gap hc hh hch V
    (fun t ht => route_mem hc hh hch ht.1)
    (fun t ht => by
      have : 0 < speed (1 / 2) (Real.sqrt 2 - 1) t := by
        simp only [speed]; have := ht.1; positivity
      exact ⟨this.le, this.le⟩)
    p (fun t ht => poly t (Ioo_subset_Icc_self ht))
  rw [instancePrime_minimum_eq] at g
  simp only [Potential.eval, Potential.slope, dot] at g
  linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal
