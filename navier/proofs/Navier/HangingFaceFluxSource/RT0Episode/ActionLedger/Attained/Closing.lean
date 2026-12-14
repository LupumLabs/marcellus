import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Plain

/-! # Polynomial evidence closes the gap geometrically on instance I

In the slab parameter `s = 2t` of the first slab of instance I the exact test is `1/(1 + s)`.
Take its geometric series about the centre `s = 1/2`, truncated at `n` terms:
`pₙ(s) = (2/3) ∑_{k<n} ((1 - 2s)/3)^k = (1 - qⁿ)/(1 + s)`, `q = (1 - 2s)/3`, `|q| ≤ 1/3`, so
`|pₙ - 1/(1 + s)| ≤ δ = 3⁻ⁿ`. Let `Aₙ` be the polynomial antiderivative of `pₙ²` vanishing at
`0`. The certificate has test `pₙ (1, 1)`, slope `b₀ - (8/3) Aₙ` in both coordinates and offset
`-(16/9) Aₙ`, with `b₀ = (8/3)(1 - δ(3 + δ))`, all rational polynomials. The state test holds with
equality at every state; the rate test on forward rates reduces to `b₀ ≤ (8/3)(pₙ + Aₙ)`, which
comparison with `1/(1 + s)` and its antiderivative `s/(1 + s)` gives. The price is
`2b₀ - (64/9) Aₙ(1) ≥ 16/9 - 43·3⁻ⁿ`, and below `16/9` by E3. The proved bound `43·3⁻ⁿ` on the
gap shrinks by a factor `1/3` per series term; for `n ≥ 1` slope and offset have degree at most
`d = 2n - 1`, so in the degree the bound is `43·3^(-(d+1)/2)`, still geometric, while the gap
stays positive at every finite `n`.
-/

open MeasureTheory Set Filter Topology
open scoped Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained

open PotentialLower (Coord dot Cell action Potential Verified rate AC PolynomialPotential)
open ChordTiming (value)

noncomputable section

/-! ## Polynomial antiderivatives -/

/-- The antiderivative vanishing at zero. -/
def prim (p : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k / (k + 1)) * Polynomial.X ^ (k + 1)

theorem derivative_prim (p : ℚ[X]) : Polynomial.derivative (prim p) = p := by
  rw [prim, Polynomial.derivative_sum]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
  congr 1
  congr 1
  push_cast
  field_simp

theorem value_prim_zero (p : ℚ[X]) : value (prim p) 0 = 0 := by
  simp [prim, value, Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem value_prim_hasDerivAt (p : ℚ[X]) (s : ℝ) : HasDerivAt (value (prim p)) (value p s) s := by
  simpa only [derivative_prim] using ActiveControls.value_hasDerivAt (prim p) s

/-! ## The truncated series -/

/-- `(2/3) ∑_{k<n} ((1 - 2s)/3)^k`. -/
def series (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range n,
    Polynomial.C (2 / 3) * (Polynomial.C (1 / 3) - Polynomial.C (2 / 3) * Polynomial.X) ^ k

theorem value_series (n : ℕ) (s : ℝ) :
    value (series n) s = (1 - (1 / 3 - 2 / 3 * s) ^ n) / (1 + s) ∨ 1 + s = 0 := by
  by_cases hs : 1 + s = 0
  · exact Or.inr hs
  left
  have h : value (series n) s = 2 / 3 * ∑ k ∈ Finset.range n, (1 / 3 - 2 / 3 * s) ^ k := by
    simp [series, value, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [h, eq_div_iff hs]
  have g := geom_sum_mul_neg (1 / 3 - 2 / 3 * s) n
  linear_combination g

theorem series_close (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |value (series n) s - 1 / (1 + s)| ≤ (1 / 3) ^ n := by
  have hpos : 0 < 1 + s := by linarith [hs.1]
  have hv := (value_series n s).resolve_right hpos.ne'
  have hq : |1 / 3 - 2 / 3 * s| ≤ 1 / 3 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  rw [hv, show (1 - (1 / 3 - 2 / 3 * s) ^ n) / (1 + s) - 1 / (1 + s) =
    -((1 / 3 - 2 / 3 * s) ^ n / (1 + s)) by field_simp; ring, abs_neg, abs_div, abs_of_pos hpos,
    abs_pow]
  calc |1 / 3 - 2 / 3 * s| ^ n / (1 + s) ≤ |1 / 3 - 2 / 3 * s| ^ n :=
        div_le_self (by positivity) (by linarith [hs.1])
    _ ≤ (1 / 3) ^ n := pow_le_pow_left₀ (abs_nonneg _) hq n

/-! ## Comparison on `[0, 1]` -/

private theorem le_of_deriv_le {f g f' g' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f' s ≤ g' s) (h0 : f 0 ≤ g 0) : ∀ s ∈ Icc (0 : ℝ) 1, f s ≤ g s := by
  have mono : MonotoneOn (fun s => g s - f s) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => g' s - f' s) (convex_Icc 0 1)
      (fun s hs => ((hg s hs).sub (hf s hs)).continuousAt.continuousWithinAt) (fun s hs => ?_)
      (fun s hs => sub_nonneg.mpr (h s (interior_subset hs)))
    exact ((hg s (interior_subset hs)).sub (hf s (interior_subset hs))).hasDerivWithinAt
  intro s hs
  have := mono ⟨le_rfl, zero_le_one⟩ hs hs.1
  simp only at this
  linarith

/-- With `|p - 1/(1+s)| ≤ δ` on `[0, 1]`, the antiderivative of `p²` stays within
`sδ(2 + δ)` of `s/(1 + s)`. -/
theorem antiderivative_close {p : ℚ[X]} {δ : ℝ}
    (close : ∀ s ∈ Icc (0 : ℝ) 1, |value p s - 1 / (1 + s)| ≤ δ) :
    ∀ s ∈ Icc (0 : ℝ) 1, s / (1 + s) - s * (δ * (2 + δ)) ≤ value (prim (p ^ 2)) s ∧
      value (prim (p ^ 2)) s ≤ s / (1 + s) + s * (δ * (2 + δ)) := by
  have hA (s : ℝ) : HasDerivAt (value (prim (p ^ 2))) (value p s ^ 2) s := by
    have h := value_prim_hasDerivAt (p ^ 2) s
    have e : value (p ^ 2) s = value p s ^ 2 := by
      simp only [value, Polynomial.map_pow, Polynomial.eval_pow]
    rwa [e] at h
  have hA0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => u / (1 + u)) ((1 / (1 + s)) ^ 2) s := by
    have hne : 1 + s ≠ 0 := by linarith [hs.1]
    refine ((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1) hne).congr_deriv ?_
    field_simp
    ring
  have sq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |value p s ^ 2 - (1 / (1 + s)) ^ 2| ≤ δ * (2 + δ) := by
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have hle : 1 / (1 + s) ≤ 1 := by rw [div_le_one hpos]; linarith [hs.1]
    have hge : 0 < 1 / (1 + s) := by positivity
    have hc := abs_le.mp (close s hs)
    rw [abs_le]
    constructor <;> nlinarith [hc.1, hc.2]
  intro s hs
  constructor
  · refine le_of_deriv_le (f := fun u => u / (1 + u) - u * (δ * (2 + δ)))
      (f' := fun u => (1 / (1 + u)) ^ 2 - δ * (2 + δ)) (g' := fun u => value p u ^ 2)
      (fun u hu => (hA0 u hu).sub ((hasDerivAt_id' u).mul_const _) |>.congr_deriv (by ring))
      (fun u _ => hA u) (fun u hu => by linarith [(abs_le.mp (sq u hu)).1]) ?_ s hs
    simp [value_prim_zero]
  · refine le_of_deriv_le (g := fun u => u / (1 + u) + u * (δ * (2 + δ)))
      (g' := fun u => (1 / (1 + u)) ^ 2 + δ * (2 + δ)) (f' := fun u => value p u ^ 2)
      (fun u _ => hA u)
      (fun u hu => (hA0 u hu).add ((hasDerivAt_id' u).mul_const _) |>.congr_deriv (by ring))
      (fun u hu => by linarith [(abs_le.mp (sq u hu)).2]) ?_ s hs
    simp [value_prim_zero]

/-! ## The certificate -/

namespace Diagonal

/-- The truncation error bound `3⁻ⁿ`. -/
def gap (n : ℕ) : ℚ := (1 / 3) ^ n

/-- The slope at the start: `(8/3)(1 - δ(3 + δ))`. -/
def start (n : ℕ) : ℚ := 8 / 3 * (1 - gap n * (3 + gap n))

/-- The `n`-term polynomial certificate in the slab parameter. -/
def closing (n : ℕ) : PolynomialPotential :=
  ⟨Polynomial.C (-16 / 9) * prim (series n ^ 2),
    Polynomial.C (start n) - Polynomial.C (8 / 3) * prim (series n ^ 2),
    Polynomial.C (start n) - Polynomial.C (8 / 3) * prim (series n ^ 2)⟩

/-- Its test: `pₙ (1, 1)` in physical time. -/
def closingTest (n : ℕ) (t : ℝ) (_ : Fin 1) : Coord :=
  (value (series n) ((t - 0) / (1 / 2)), value (series n) ((t - 0) / (1 / 2)))

private theorem slab_ac (p : ℚ[X]) :
    AbsolutelyContinuousOnInterval (fun t => value p ((t - 0) / (1 / 2))) 0 (1 / 2) := by
  have smooth : ContDiff ℝ 1 (fun t : ℝ => value p ((t - 0) / (1 / 2))) :=
    (ActiveControls.value_contDiff p).comp (by fun_prop)
  obtain ⟨_, hl⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _)
    isCompact_uIcc
  exact hl.absolutelyContinuousOnInterval

private theorem unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : (t - 0) / (1 / 2) ∈ Icc (0 : ℝ) 1 :=
  ⟨by have := ht.1; positivity, by rw [div_le_one (by norm_num)]; linarith [ht.2]⟩

theorem closing_slope_le (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    value (closing n).first s ≤ 8 / 3 * value (series n) s := by
  have hδ : (0 : ℝ) ≤ (1 / 3) ^ n := by positivity
  have close := series_close n hs
  have anti := (antiderivative_close (fun u hu => series_close n hu) s hs).1
  have hpos : 0 < 1 + s := by linarith [hs.1]
  have split : 1 / (1 + s) + s / (1 + s) = 1 := by field_simp
  have c1 := (abs_le.mp close).1
  have e : value (closing n).first s = 8 / 3 * (1 - (1 / 3) ^ n * (3 + (1 / 3) ^ n)) -
      8 / 3 * value (prim (series n ^ 2)) s := by
    simp only [closing, start, gap, value, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Rat.coe_castHom]
    push_cast
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hs.2
    (by positivity : (0 : ℝ) ≤ (1 / 3) ^ n * (2 + (1 / 3) ^ n))]

theorem closing_verified (n : ℕ) :
    Verified (cells (3 / 2)) square {v | 0 ≤ v.1 ∧ 0 ≤ v.2} ((closing n).onSlab 0 (1 / 2))
      (closingTest n) 0 (1 / 2) where
  regular := ⟨slab_ac _, slab_ac _, slab_ac _⟩
  wet _ hx := wet (by norm_num) hx
  rate_test t ht v hv := by
    have h := closing_slope_le n (unit ht)
    have h1 := mul_le_mul_of_nonneg_right h hv.1
    have h2 := mul_le_mul_of_nonneg_right h hv.2
    change value (closing n).first ((t - 0) / (1 / 2)) * v.1 +
      value (closing n).second ((t - 0) / (1 / 2)) * v.2 ≤ _
    simp only [Fin.sum_univ_one, cells, tangent_eq, closingTest, dot]
    have hs : (closing n).second = (closing n).first := rfl
    have e : 6 / (3 / 2 : ℝ) ^ 2 = 8 / 3 := by norm_num
    rw [hs, e]
    linarith
  state_test t ht x hx := by
    rw [PolynomialPotential.physical_timePart]
    simp only [PolynomialPotential.timePart, closing, Fin.sum_univ_one, cells, mass_eq,
      quadratic_eq, closingTest, dot, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_sub, derivative_prim, zero_mul, zero_add, zero_sub, value,
      Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow,
      Rat.coe_castHom]
    push_cast
    apply le_of_eq
    ring

/-- The price of the `n`-term certificate. -/
theorem closing_price (n : ℕ) :
    ((closing n).onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) -
      ((closing n).onSlab 0 (1 / 2)).eval 0 (0, 0) =
      2 * (start n : ℝ) - 64 / 9 * value (prim (series n ^ 2)) 1 := by
  have h1 : ((1 / 2 : ℝ) - 0) / (1 / 2) = 1 := by norm_num
  have h0 : ((0 : ℝ) - 0) / (1 / 2) = 0 := by norm_num
  have z := value_prim_zero (series n ^ 2)
  change value (closing n).offset (((1 / 2 : ℝ) - 0) / (1 / 2)) +
      (value (closing n).first (((1 / 2 : ℝ) - 0) / (1 / 2)) * 1 +
        value (closing n).second (((1 / 2 : ℝ) - 0) / (1 / 2)) * 1) -
      (value (closing n).offset (((0 : ℝ) - 0) / (1 / 2)) +
        (value (closing n).first (((0 : ℝ) - 0) / (1 / 2)) * 0 +
          value (closing n).second (((0 : ℝ) - 0) / (1 / 2)) * 0)) = _
  rw [h1, h0]
  simp only [value] at z
  simp only [closing, value, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Rat.coe_castHom, z]
  push_cast
  ring

/-- E4: the price of the `n`-term rational polynomial certificate, which passes the landed rule
on forward rates (`closing_verified`), lies within `43·3⁻ⁿ` below the minimum `16/9`, and
strictly below it. -/
theorem closing_bracket (n : ℕ) :
    16 / 9 - 43 / 3 ^ n ≤
      ((closing n).onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) -
        ((closing n).onSlab 0 (1 / 2)).eval 0 (0, 0) ∧
    ((closing n).onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) -
        ((closing n).onSlab 0 (1 / 2)).eval 0 (0, 0) < 16 / 9 := by
  constructor
  · rw [closing_price]
    have hδ : (0 : ℝ) ≤ (1 / 3) ^ n := by positivity
    have hδ1 : ((1 : ℝ) / 3) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have anti := (antiderivative_close (fun u hu => series_close n hu) 1
      ⟨zero_le_one, le_rfl⟩).2
    have e : (43 : ℝ) / 3 ^ n = 43 * (1 / 3) ^ n := by rw [div_pow, one_pow, mul_one_div]
    have st : (start n : ℝ) = 8 / 3 * (1 - (1 / 3) ^ n * (3 + (1 / 3) ^ n)) := by
      norm_num [start, gap]
    rw [e, st]
    norm_num at anti
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ]
  · have g := polynomial_gap (c := 3 / 2) (h := 1) (by norm_num) one_pos (by norm_num)
      (closing_verified n)
      (fun t ht => route_mem (by norm_num) one_pos (by norm_num) ht.1)
      (fun t ht => by
        have : 0 < speed (3 / 2) 1 t := by simp only [speed]; have := ht.1; positivity
        exact ⟨this.le, this.le⟩)
      ((((closing n).first + (closing n).second).map (Rat.castHom ℝ)).comp
        (Polynomial.C 2 * Polynomial.X))
      (fun t _ => by
        change value (closing n).first ((t - 0) / (1 / 2)) +
          value (closing n).second ((t - 0) / (1 / 2)) = _
        simp only [value, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.map_add, Polynomial.eval_add]
        congr 2 <;> ring)
    norm_num at g
    exact g

/-- The certificate prices converge to the minimum. -/
theorem closing_tendsto :
    Tendsto (fun n : ℕ => ((closing n).onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) -
      ((closing n).onSlab 0 (1 / 2)).eval 0 (0, 0)) atTop (𝓝 (16 / 9)) := by
  have lim : Tendsto (fun n : ℕ => (16 / 9 : ℝ) - 43 * (1 / 3) ^ n) atTop (𝓝 (16 / 9)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)).const_mul 43
    simpa using this.const_sub (16 / 9 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds (fun n => ?_)
    (fun n => (closing_bracket n).2.le)
  have := (closing_bracket n).1
  have e : (43 : ℝ) / 3 ^ n = 43 * (1 / 3) ^ n := by simp [div_eq_mul_inv]
  simp only at this ⊢
  linarith [e ▸ this]

end Diagonal

private theorem value_eq_aeval (p : ℚ[X]) (x : ℝ) : value p x = Polynomial.aeval x p := by
  rw [value, Polynomial.eval_map, Polynomial.aeval_def]
  rfl

/-- E4, instance I, in plain terms: for every `n` there are rational polynomials `o` (offset),
`f` (both slope coefficients) and `w` (both test coordinates) in the slab parameter `s = 2t`
whose first-slab certificate passes the plain rate test on forward rates and the plain state
test on the unit square, with price at least `16/9 - 43/3ⁿ` and below `16/9`. -/
theorem instanceI_closing (n : ℕ) : ∃ o f w : ℚ[X],
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ v : ℝ × ℝ, 0 ≤ v.1 → 0 ≤ v.2 →
      Polynomial.aeval (2 * t) f * v.1 + Polynomial.aeval (2 * t) f * v.2 ≤
        2 * (Polynomial.aeval (2 * t) w * v.1 + Polynomial.aeval (2 * t) w * v.2)) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      deriv (fun u => Polynomial.aeval (2 * u) o) t +
        deriv (fun u => Polynomial.aeval (2 * u) f) t * x.1 +
        deriv (fun u => Polynomial.aeval (2 * u) f) t * x.2 ≤
      -((1 + 3 / 2 * (x.1 + x.2)) *
        (Polynomial.aeval (2 * t) w ^ 2 + Polynomial.aeval (2 * t) w ^ 2))) ∧
    16 / 9 - 43 / 3 ^ n ≤ Polynomial.aeval (1 : ℝ) o + Polynomial.aeval (1 : ℝ) f +
      Polynomial.aeval (1 : ℝ) f - Polynomial.aeval (0 : ℝ) o ∧
    Polynomial.aeval (1 : ℝ) o + Polynomial.aeval (1 : ℝ) f + Polynomial.aeval (1 : ℝ) f -
      Polynomial.aeval (0 : ℝ) o < 16 / 9 := by
  have hp : Polynomial.aeval (1 : ℝ) (Diagonal.closing n).offset +
      Polynomial.aeval (1 : ℝ) (Diagonal.closing n).first +
      Polynomial.aeval (1 : ℝ) (Diagonal.closing n).first -
      Polynomial.aeval (0 : ℝ) (Diagonal.closing n).offset =
      ((Diagonal.closing n).onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) -
        ((Diagonal.closing n).onSlab 0 (1 / 2)).eval 0 (0, 0) := by
    have h1 : ((1 / 2 : ℝ) - 0) / (1 / 2) = 1 := by norm_num
    have h0 : ((0 : ℝ) - 0) / (1 / 2) = 0 := by norm_num
    change _ = value (Diagonal.closing n).offset (((1 / 2 : ℝ) - 0) / (1 / 2)) +
        (value (Diagonal.closing n).first (((1 / 2 : ℝ) - 0) / (1 / 2)) * 1 +
          value (Diagonal.closing n).second (((1 / 2 : ℝ) - 0) / (1 / 2)) * 1) -
        (value (Diagonal.closing n).offset (((0 : ℝ) - 0) / (1 / 2)) +
          (value (Diagonal.closing n).first (((0 : ℝ) - 0) / (1 / 2)) * 0 +
            value (Diagonal.closing n).second (((0 : ℝ) - 0) / (1 / 2)) * 0))
    rw [h1, h0]
    simp only [← value_eq_aeval]
    have hs : (Diagonal.closing n).second = (Diagonal.closing n).first := rfl
    rw [hs]
    ring
  refine ⟨(Diagonal.closing n).offset, (Diagonal.closing n).first,
    Polynomial.C (4 / 3) * series n, fun t ht v h1 h2 => ?_, fun t ht x _ => ?_, ?_, ?_⟩
  · have hs : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := Diagonal.closing_slope_le n hs
    simp only [← value_eq_aeval]
    have hw : value (Polynomial.C (4 / 3) * series n) (2 * t) =
        4 / 3 * value (series n) (2 * t) := by
      simp [value]
    rw [hw]
    nlinarith [mul_le_mul_of_nonneg_right h h1, mul_le_mul_of_nonneg_right h h2]
  · have d (p : ℚ[X]) : deriv (fun u => Polynomial.aeval (2 * u) p) t =
        2 * value p.derivative (2 * t) := by
      have h := (ActiveControls.value_hasDerivAt p (2 * t)).comp t
        ((hasDerivAt_id' t).const_mul (2 : ℝ))
      simp only [← value_eq_aeval]
      rw [show (fun u => value p (2 * u)) = value p ∘ fun u => 2 * u from rfl, h.deriv]
      ring
    rw [d, d]
    simp only [← value_eq_aeval, Diagonal.closing, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_sub, derivative_prim, zero_mul, zero_add,
      zero_sub, value, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_pow, Rat.coe_castHom]
    push_cast
    apply le_of_eq
    ring
  · rw [hp]
    exact (Diagonal.closing_bracket n).1
  · rw [hp]
    exact (Diagonal.closing_bracket n).2

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained
