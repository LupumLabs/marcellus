import Navier.Semantics.UnitSign.RootCount.Tangent
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Counting roots in the open disc `T` on `[0, 1]` at bounded height (report 4.1, 4.2).

`p : ℂ[X]` of degree `d`, coefficients of modulus `≤ H`, `p(0) p(1) ≠ 0`. Write
`A = (9/2) log(6H/|p(0)|)` and `B = log(H(d + 1)/|p(1)|)`; roots count with multiplicity.
* J2, near count (`tangent_near_count`): Jensen on `|z - 1| = 2ρ`, where `|p| ≤ H(d + 1) e^(2dρ)`;
  a root with `|1 - z| ≤ ρ` contributes `log 2`: at most `log(H(d + 1) e^(2dρ)/|p(1)|) / log 2`.
* far count (`tangent_far_count`): at most `A / δ` roots of `T` with `1 - Re z ≥ δ`, by J1.
* J3 (`tangent_count`): in `T`, `1 - Re z ≥ |1 - z|^2`, so for every `ρ > 0`,
  `n_T ≤ A/ρ^2 + (B + 2dρ)/log 2`.
* J4 (`tangent_strip_count`, `tangent_strip_count_sqrt`): roots of `T` with `|Im z| ≤ η`, for
  every `s > 0`, at most `A/s + (B + 2d(s + η))/log 2`; at `s = √(A log 2 / (2d))`,
  `2 √(2Ad / log 2) + (B + 2dη)/log 2`.
* For real `p` the charged roots and their conjugates are distinct roots of `T`:
  `2 |S(p)| ≤ n_T` (`two_mul_charge_card_le`). For `p : ℤ[X]` with `p(0) p(1) ≠ 0` (for instance
  `p > 0` on `[0, 1]`), height `2^τ` and degree `d ≥ 1`, `ρ = 2 d^(-1/3)` and
  `log(1 + d) ≤ d^(2/3)` give `|S(p)| ≤ (τ + 5) d^(2/3)` (`charge_card_le_height`); at height one,
  `|S(p)| ≤ 5 d^(2/3)`. -/

namespace Navier.Semantics.UnitSign

open Polynomial
open RootCount

set_option autoImplicit false

noncomputable section

namespace RootCount

/-- `H > 0` once a value of `p` is nonzero. -/
theorem height_pos_of_eval_ne_zero (p : ℂ[X]) {H : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) {z : ℂ}
    (hz : p.eval z ≠ 0) : 0 < H := by
  by_contra h
  push Not at h
  have hp : p = 0 := by
    ext i
    have := hH i
    rw [coeff_zero]
    exact norm_le_zero_iff.mp (this.trans h)
  exact hz (by simp [hp])

/-- On `|z - 1| = 2ρ`: `|p(z)| ≤ H (d + 1) e^(2dρ)`. -/
theorem near_circle_bound (p : ℂ[X]) {H ρ : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hρ : 0 < ρ)
    {z : ℂ} (hz : ‖z - 1‖ = 2 * ρ) :
    ‖p.eval z‖ ≤ H * (p.natDegree + 1) * Real.exp (2 * p.natDegree * ρ) := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  have hz1 : ‖z‖ ≤ 1 + 2 * ρ := by
    calc ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 1 + 2 * ρ := by rw [hz, norm_one]; ring
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      ‖z‖ ^ i ≤ Real.exp (2 * p.natDegree * ρ) := fun i hi => by
    have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc ‖z‖ ^ i ≤ (1 + 2 * ρ) ^ i := pow_le_pow_left₀ (norm_nonneg _) hz1 i
      _ ≤ (1 + 2 * ρ) ^ p.natDegree := pow_le_pow_right₀ (by linarith) hi'
      _ ≤ Real.exp (2 * ρ) ^ p.natDegree := by
          gcongr
          linarith [Real.add_one_le_exp (2 * ρ)]
      _ = Real.exp (2 * p.natDegree * ρ) := by
          rw [← Real.exp_nat_mul]; ring_nf
  calc ‖p.eval z‖ ≤ H * ∑ i ∈ Finset.range (p.natDegree + 1), ‖z‖ ^ i :=
        norm_eval_le_geom p hH z
    _ ≤ H * ∑ _i ∈ Finset.range (p.natDegree + 1), Real.exp (2 * p.natDegree * ρ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hH0
    _ = H * (p.natDegree + 1) * Real.exp (2 * p.natDegree * ρ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end RootCount

/-- J2, the near count. `p(1) ≠ 0`, `ρ > 0`: roots with `|1 - z| ≤ ρ`, with multiplicity,
number at most `log(H (d + 1) e^(2dρ) / |p(1)|) / log 2`. -/
theorem tangent_near_count (p : ℂ[X]) {H ρ : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hρ : 0 < ρ)
    (h1 : p.eval 1 ≠ 0) :
    ((p.roots.filter fun z => ‖1 - z‖ ≤ ρ).card : ℝ) ≤
      Real.log (H * (p.natDegree + 1) * Real.exp (2 * p.natDegree * ρ) / ‖p.eval 1‖) /
        Real.log 2 := by
  have hH0 := height_pos_of_eval_ne_zero p hH h1
  have hp : p ≠ 0 := fun h => h1 (by simp [h])
  have hK : 0 < H * (p.natDegree + 1) * Real.exp (2 * p.natDegree * ρ) := by positivity
  have hJ := jensen_disc_ratio p (c := 1) (by linarith : 0 < 2 * ρ) hK h1
    (fun z hz => near_circle_bound p hH hρ hz)
  have hne : ∀ a ∈ p.roots, 0 < ‖1 - a‖ := fun a ha => by
    refine norm_pos_iff.mpr fun h => h1 ?_
    rw [sub_eq_zero.mp h]
    exact (mem_roots hp).mp ha
  have hG := exp_sum_filter_le_prod p.roots (fun z => ‖1 - z‖ ≤ ρ) (fun _ => Real.log 2)
    (fun a => max (2 * ρ) ‖1 - a‖ / ‖1 - a‖)
    (fun a ha => by rw [le_div_iff₀ (hne a ha), one_mul]; exact le_max_right _ _)
    (fun a ha hnear => by
      rw [Real.exp_log two_pos, le_div_iff₀ (hne a ha)]
      exact (by linarith : 2 * ‖1 - a‖ ≤ 2 * ρ).trans (le_max_left _ _))
  have h := Real.log_le_log (Real.exp_pos _) (hG.trans hJ)
  rw [Real.log_exp, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  exact h

namespace RootCount

/-- In the open disc on `[0, 1]`, `|1 - z|^2 ≤ 1 - Re z`, and `0 < 1 - Re z`. -/
theorem sq_norm_one_sub_le {z : ℂ} (hz : ‖z - (1 / 2 : ℂ)‖ < 1 / 2) :
    ‖1 - z‖ ^ 2 ≤ 1 - z.re ∧ 0 < 1 - z.re := by
  have h := (norm_sub_half_lt_iff z).mp hz
  have e : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  constructor
  · linarith
  · nlinarith [norm_nonneg z]

end RootCount

/-- Far count. `p(0) ≠ 0`, `δ > 0`: at most `(9/2) log(6H/|p(0)|) / δ` roots of `T`, with
multiplicity, have `1 - Re z ≥ δ`. -/
theorem tangent_far_count (p : ℂ[X]) {H δ : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hδ : 0 < δ)
    (h0 : p.eval 0 ≠ 0) :
    ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ δ ≤ 1 - z.re).card : ℝ) ≤
      9 / 2 * Real.log (6 * H / ‖p.eval 0‖) / δ := by
  set s := p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2
  set t := p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ δ ≤ 1 - z.re
  have hts : t ≤ s := Multiset.monotone_filter_right _ fun z h => h.1
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hts
  have hJ : (s.map fun z => 1 - z.re).sum ≤ 9 / 2 * Real.log (6 * H / ‖p.eval 0‖) :=
    tangent_weighted_count p hH h0
  have hu0 : 0 ≤ (u.map fun z => 1 - z.re).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    have hb' : b ∈ s := by rw [hu]; exact Multiset.mem_add.mpr (Or.inr hb)
    exact (sq_norm_one_sub_le (Multiset.mem_filter.mp hb').2).2.le
  have ht : (t.card : ℝ) * δ ≤ (t.map fun z => 1 - z.re).sum := by
    have := Multiset.card_nsmul_le_sum (s := t.map fun z => 1 - z.re) (a := δ) fun x hx => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
      exact (Multiset.mem_filter.mp hb).2.2
    rwa [Multiset.card_map, nsmul_eq_mul] at this
  rw [hu, Multiset.map_add, Multiset.sum_add] at hJ
  rw [le_div_iff₀ hδ]
  linarith

/-- J3. `p(0) ≠ 0`, `p(1) ≠ 0`: for every `ρ > 0`, the roots in `T`, with multiplicity, number
at most `A/ρ^2 + (B + 2dρ)/log 2`, `A = (9/2) log(6H/|p(0)|)`, `B = log(H(d + 1)/|p(1)|)`. -/
theorem tangent_count (p : ℂ[X]) {H ρ : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hρ : 0 < ρ)
    (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2).card : ℝ) ≤
      9 / 2 * Real.log (6 * H / ‖p.eval 0‖) / ρ ^ 2 +
        (Real.log (H * (p.natDegree + 1) / ‖p.eval 1‖) + 2 * p.natDegree * ρ) /
          Real.log 2 := by
  classical
  have hH0 := height_pos_of_eval_ne_zero p hH h1
  set s := p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2
  have hsplit := Multiset.filter_add_not (fun z => ‖1 - z‖ ≤ ρ) s
  have hnear : (s.filter fun z => ‖1 - z‖ ≤ ρ) ≤ p.roots.filter fun z => ‖1 - z‖ ≤ ρ :=
    Multiset.filter_le_filter _ (Multiset.filter_le _ _)
  have hfar : (s.filter fun z => ¬‖1 - z‖ ≤ ρ) ≤
      p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ ρ ^ 2 ≤ 1 - z.re := by
    rw [Multiset.filter_filter]
    refine Multiset.monotone_filter_right _ fun z h => ⟨h.2, ?_⟩
    have := (sq_norm_one_sub_le h.2).1
    have h2 : ρ < ‖1 - z‖ := lt_of_not_ge h.1
    nlinarith
  have hN := tangent_near_count p hH hρ h1
  have hF := tangent_far_count p hH (pow_pos hρ 2) h0
  have hc1 := Multiset.card_le_card hnear
  have hc2 := Multiset.card_le_card hfar
  have hlog : Real.log (H * (p.natDegree + 1) * Real.exp (2 * p.natDegree * ρ) / ‖p.eval 1‖) =
      Real.log (H * (p.natDegree + 1) / ‖p.eval 1‖) + 2 * p.natDegree * ρ := by
    rw [mul_div_right_comm, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [hlog] at hN
  have hcard : (s.card : ℝ) = (s.filter fun z => ‖1 - z‖ ≤ ρ).card +
      (s.filter fun z => ¬‖1 - z‖ ≤ ρ).card := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.card_add]; push_cast; ring
  rw [hcard]
  have hc1' : ((s.filter fun z => ‖1 - z‖ ≤ ρ).card : ℝ) ≤
      ((p.roots.filter fun z => ‖1 - z‖ ≤ ρ).card : ℝ) := by exact_mod_cast hc1
  have hc2' : ((s.filter fun z => ¬‖1 - z‖ ≤ ρ).card : ℝ) ≤
      ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ ρ ^ 2 ≤ 1 - z.re).card : ℝ) := by
    exact_mod_cast hc2
  linarith

/-- J4. `p(0) ≠ 0`, `p(1) ≠ 0`: for every `s > 0` and `η ≥ 0`, the roots in `T` with
`|Im z| ≤ η`, with multiplicity, number at most `A/s + (B + 2d(s + η))/log 2`. -/
theorem tangent_strip_count (p : ℂ[X]) {H η s : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hη : 0 ≤ η)
    (hs : 0 < s) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ |z.im| ≤ η).card : ℝ) ≤
      9 / 2 * Real.log (6 * H / ‖p.eval 0‖) / s +
        (Real.log (H * (p.natDegree + 1) / ‖p.eval 1‖) + 2 * p.natDegree * (s + η)) /
          Real.log 2 := by
  classical
  have hH0 := height_pos_of_eval_ne_zero p hH h1
  set t := p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ |z.im| ≤ η
  have hsplit := Multiset.filter_add_not (fun z => s ≤ 1 - z.re) t
  have hfar : (t.filter fun z => s ≤ 1 - z.re) ≤
      p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ s ≤ 1 - z.re := by
    rw [Multiset.filter_filter]
    exact Multiset.monotone_filter_right _ fun z h => ⟨h.2.1, h.1⟩
  have hnear : (t.filter fun z => ¬s ≤ 1 - z.re) ≤
      p.roots.filter fun z => ‖1 - z‖ ≤ s + η := by
    rw [Multiset.filter_filter]
    refine Multiset.monotone_filter_right _ fun z h => ?_
    have hre := (sq_norm_one_sub_le h.2.1).2
    have h2 : 1 - z.re < s := lt_of_not_ge h.1
    calc ‖1 - z‖ ≤ |(1 - z).re| + |(1 - z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = (1 - z.re) + |z.im| := by
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
            abs_neg]
          rw [abs_of_pos hre]
      _ ≤ s + η := by linarith [h.2.2]
  have hN := tangent_near_count p hH (by linarith : 0 < s + η) h1
  have hF := tangent_far_count p hH hs h0
  have hlog : Real.log (H * (p.natDegree + 1) * Real.exp (2 * p.natDegree * (s + η)) /
      ‖p.eval 1‖) = Real.log (H * (p.natDegree + 1) / ‖p.eval 1‖) +
        2 * p.natDegree * (s + η) := by
    rw [mul_div_right_comm, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [hlog] at hN
  have hcard : (t.card : ℝ) = (t.filter fun z => s ≤ 1 - z.re).card +
      (t.filter fun z => ¬s ≤ 1 - z.re).card := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.card_add]; push_cast; ring
  rw [hcard]
  have hc1 : ((t.filter fun z => s ≤ 1 - z.re).card : ℝ) ≤
      ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ s ≤ 1 - z.re).card : ℝ) := by
    exact_mod_cast Multiset.card_le_card hfar
  have hc2 : ((t.filter fun z => ¬s ≤ 1 - z.re).card : ℝ) ≤
      ((p.roots.filter fun z => ‖1 - z‖ ≤ s + η).card : ℝ) := by
    exact_mod_cast Multiset.card_le_card hnear
  linarith

/-- J4 at `s = √(A log 2 / (2d))`. `p(0) ≠ 0`, `p(1) ≠ 0`, `η ≥ 0`, `d ≥ 1`: at most
`2 √(2Ad / log 2) + (B + 2dη)/log 2` roots of `T` with `|Im z| ≤ η`, with multiplicity,
`A = (9/2) log(6H/|p(0)|)`. -/
theorem tangent_strip_count_sqrt (p : ℂ[X]) {H η : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hη : 0 ≤ η)
    (hd : 1 ≤ p.natDegree) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ∧ |z.im| ≤ η).card : ℝ) ≤
      2 * √(2 * (9 / 2 * Real.log (6 * H / ‖p.eval 0‖)) * p.natDegree / Real.log 2) +
        (Real.log (H * (p.natDegree + 1) / ‖p.eval 1‖) + 2 * p.natDegree * η) /
          Real.log 2 := by
  set A := 9 / 2 * Real.log (6 * H / ‖p.eval 0‖) with hA
  set L := Real.log 2 with hL
  set d : ℝ := (p.natDegree : ℝ) with hd_def
  have hL0 : 0 < L := Real.log_pos one_lt_two
  have hd0 : 0 < d := by simp only [hd_def]; exact_mod_cast hd
  have hp0 : 0 < ‖p.eval 0‖ := norm_pos_iff.mpr h0
  have hp0H : ‖p.eval 0‖ ≤ H := by rw [← coeff_zero_eq_eval_zero]; exact hH 0
  have hA0 : 0 < A := by
    have : 1 < 6 * H / ‖p.eval 0‖ := by rw [one_lt_div hp0]; linarith
    have := Real.log_pos this
    simp only [hA]; positivity
  set s := √(A * L / (2 * d)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = A * L / (2 * d) := Real.sq_sqrt (by positivity)
  have hS := tangent_strip_count p hH hη hs0 h0 h1
  have e1 : A / s = √(2 * A * d / L) := by
    rw [← Real.sqrt_sq (div_pos hA0 hs0).le]
    congr 1
    rw [div_pow, hs2]
    field_simp
  have e2 : 2 * d * s / L = √(2 * A * d / L) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * d * s / L)]
    congr 1
    rw [div_pow, mul_pow, hs2]
    field_simp
  have e3 : (Real.log (H * (d + 1) / ‖p.eval 1‖) + 2 * d * (s + η)) / L =
      2 * d * s / L + (Real.log (H * (d + 1) / ‖p.eval 1‖) + 2 * d * η) / L := by ring
  rw [e3, e1, e2] at hS
  linarith

namespace RootCount

/-- The charged roots of a real polynomial and their conjugates are distinct roots in `T`:
`2 |S(p)| ≤ n_T`. -/
theorem two_mul_charge_card_le (p : ℝ[X]) :
    2 * ((Charge.roots p).card : ℝ) ≤
      (((p.map (algebraMap ℝ ℂ)).roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2).card : ℝ) := by
  have h := two_mul_sum_charge_le p (fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2) (fun _ => (1 : ℝ))
    (fun z hz => by
      obtain ⟨-, -, hT⟩ := Finset.mem_filter.mp hz
      exact ⟨hT, by rw [norm_conj_sub_half]; exact hT⟩)
    (fun _ => rfl) (fun _ _ _ => zero_le_one)
  simpa using h

/-- `log(1 + y^3) ≤ y^2` for `y ≥ 0`. -/
theorem log_one_add_cube_le {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y ^ 3) ≤ y ^ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h := Real.quadratic_le_exp_of_nonneg (sq_nonneg y)
  nlinarith [mul_nonneg (sq_nonneg y) (add_nonneg (sq_nonneg (y - 1)) zero_le_one)]

end RootCount

/-- J3, explicit. `p : ℤ[X]` of degree `d ≥ 1`, every coefficient of absolute value `≤ 2^τ`,
`p(0) p(1) ≠ 0` (for instance `p > 0` on `[0, 1]`): at most `(τ + 5) d^(2/3)` charged roots. -/
theorem charge_card_le_height (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    ((Charge.roots (p.map (Int.castRingHom ℝ))).card : ℝ) ≤
      (τ + 5) * (p.natDegree : ℝ) ^ ((2 : ℝ) / 3) := by
  set pC := (p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) with hpC
  have hpC' : pC = p.map (Int.castRingHom ℂ) := by
    rw [hpC, Polynomial.map_map]
    congr 1
  have hdeg : pC.natDegree = p.natDegree := by
    rw [hpC']; exact natDegree_map_eq_of_injective (RingHom.injective_int _) p
  set H : ℝ := 2 ^ τ with hHdef
  have hH : ∀ i, ‖pC.coeff i‖ ≤ H := fun i => by
    rw [hpC', coeff_map, eq_intCast, Complex.norm_intCast, hHdef]
    exact_mod_cast hτ i
  have hev : ∀ n : ℤ, pC.eval (n : ℂ) = ((p.eval n : ℤ) : ℂ) := fun n => by
    rw [hpC', eval_intCast_map, eq_intCast, Int.cast_id]
  have h0C : pC.eval 0 ≠ 0 := by
    have := hev 0
    push_cast at this
    rw [this]; exact_mod_cast h0
  have h1C : pC.eval 1 ≠ 0 := by
    have := hev 1
    push_cast at this
    rw [this]; exact_mod_cast h1
  have hn0 : 1 ≤ ‖pC.eval 0‖ := by
    have := hev 0
    push_cast at this
    rw [this, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs h0
  have hn1 : 1 ≤ ‖pC.eval 1‖ := by
    have := hev 1
    push_cast at this
    rw [this, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs h1
  set d : ℝ := (p.natDegree : ℝ) with hd_def
  have hd1 : (1 : ℝ) ≤ d := by simp only [hd_def]; exact_mod_cast hd
  set u : ℝ := d ^ ((1 : ℝ) / 3) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hd1 (by norm_num)
  have hu3 : u ^ 3 = d := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hu2 : u ^ 2 = d ^ ((2 : ℝ) / 3) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  set L := Real.log 2 with hL
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hρ : 0 < 2 / u := by positivity
  have hT := tangent_count pC hH hρ h0C h1C
  rw [hdeg] at hT
  have hH0 : 0 < H := by positivity
  -- `A ≤ (9/2)(3 + τ) log 2`
  have hA : 9 / 2 * Real.log (6 * H / ‖pC.eval 0‖) ≤ 9 / 2 * ((3 + τ) * L) := by
    have h6 : 6 * H / ‖pC.eval 0‖ ≤ 2 ^ (3 + τ) := by
      rw [div_le_iff₀ (by linarith), hHdef, pow_add]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) τ]
    have := Real.log_le_log (by positivity) h6
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  -- `B ≤ τ log 2 + u^2`
  have hB : Real.log (H * (d + 1) / ‖pC.eval 1‖) ≤ τ * L + u ^ 2 := by
    have h' : H * (d + 1) / ‖pC.eval 1‖ ≤ H * (1 + u ^ 3) := by
      rw [div_le_iff₀ (by linarith), hu3]
      nlinarith [mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ H * (1 + d))]
    have := Real.log_le_log (by positivity) h'
    rw [Real.log_mul hH0.ne' (by positivity), hHdef, Real.log_pow] at this
    have := log_one_add_cube_le (by linarith : 0 ≤ u)
    linarith
  have hu0 : u ≠ 0 := by positivity
  have e1 : 9 / 2 * Real.log (6 * H / ‖pC.eval 0‖) / (2 / u) ^ 2 =
      9 / 2 * Real.log (6 * H / ‖pC.eval 0‖) * u ^ 2 / 4 := by
    field_simp
    ring
  have e2 : 2 * d * (2 / u) = 4 * u ^ 2 := by
    rw [← hu3]; field_simp; norm_num
  rw [e1, e2] at hT
  have hnT : (((pC.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2).card : ℝ)) ≤
      (10 + 2 * τ) * u ^ 2 := by
    refine hT.trans ?_
    have hu2' : 1 ≤ u ^ 2 := by nlinarith
    have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
    have hL0 : 0 < L := by linarith
    have hfrac : (τ * L + u ^ 2 + 4 * u ^ 2) / L = τ + 5 * u ^ 2 / L := by
      field_simp; ring
    have hL7 : L ≤ 7 / 10 := by rw [hL]; linarith
    have hL6 : 693 / 1000 ≤ L := by rw [hL]; linarith
    have h5 : 5 * u ^ 2 / L ≤ 722 / 100 * u ^ 2 := by
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL6 (by positivity : (0 : ℝ) ≤ 722 / 100 * u ^ 2)
      nlinarith
    calc 9 / 2 * Real.log (6 * H / ‖pC.eval 0‖) * u ^ 2 / 4 +
          (Real.log (H * (d + 1) / ‖pC.eval 1‖) + 4 * u ^ 2) / L
        ≤ 9 / 2 * ((3 + τ) * L) * u ^ 2 / 4 + (τ * L + u ^ 2 + 4 * u ^ 2) / L := by
          gcongr
    _ = 9 / 8 * (3 + τ) * L * u ^ 2 + τ + 5 * u ^ 2 / L := by rw [hfrac]; ring
    _ ≤ (10 + 2 * τ) * u ^ 2 := by
        have hLu : L * u ^ 2 ≤ 7 / 10 * u ^ 2 :=
          mul_le_mul_of_nonneg_right hL7 (by positivity)
        have hτLu : τ * (L * u ^ 2) ≤ τ * (7 / 10 * u ^ 2) := mul_le_mul_of_nonneg_left hLu hτ0
        have hττ : (τ : ℝ) * 1 ≤ τ * u ^ 2 := mul_le_mul_of_nonneg_left hu2' hτ0
        linarith
  have h2 := two_mul_charge_card_le (p.map (Int.castRingHom ℝ))
  rw [← hpC] at h2
  rw [← hu2]
  linarith

/-- J3 at height one: coefficients in `{-1, 0, 1}`, `p(0) p(1) ≠ 0`, degree `d ≥ 1`: at most
`5 d^(2/3)` charged roots. -/
theorem charge_card_le_height_one (p : ℤ[X]) (hd : 1 ≤ p.natDegree)
    (h1coeff : ∀ i, |p.coeff i| ≤ 1) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    ((Charge.roots (p.map (Int.castRingHom ℝ))).card : ℝ) ≤
      5 * (p.natDegree : ℝ) ^ ((2 : ℝ) / 3) := by
  have h := charge_card_le_height p (τ := 0) hd (fun i => by simpa using h1coeff i) h0 h1
  simpa using h

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.tangent_near_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_near_count

/-- info: 'Navier.Semantics.UnitSign.tangent_far_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_far_count

/-- info: 'Navier.Semantics.UnitSign.tangent_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_count

/-- info: 'Navier.Semantics.UnitSign.tangent_strip_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_strip_count

/-- info: 'Navier.Semantics.UnitSign.tangent_strip_count_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_strip_count_sqrt

/-- info: 'Navier.Semantics.UnitSign.RootCount.two_mul_charge_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.two_mul_charge_card_le

/-- info: 'Navier.Semantics.UnitSign.charge_card_le_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_card_le_height

/-- info: 'Navier.Semantics.UnitSign.charge_card_le_height_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_card_le_height_one
