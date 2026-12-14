import Navier.Semantics.UnitSign.Separation.Leaves
import Navier.Semantics.UnitSign.Separation.Product
import Navier.Semantics.UnitSign.Separation.Radical

/-! Conjugate root gaps and charge sums against the coefficient height.

`p : ℤ[X]` nonzero of degree `d`, every coefficient of absolute value `≤ 2^τ`. A set `S` of upper
roots of `p` consists of roots of the square-free part `g ∣ p` in `ℤ[X]`
(`exists_squarefree_part`), of degree `t ≤ d`, distinct roots and
`M(g) ≤ M(p) ≤ √(d + 1) 2^τ` (multiplicativity, Landau). The product bound
(`one_le_conj_gaps`) with `∑_{j < t} j^2 ≤ t^3 / 3` and `#S ≤ t` gives
`1 ≤ ∏_{z ∈ S} 2 Im z · √d^d (d / √3)^#S (√(d + 1) 2^τ)^(d - 1)` (`one_le_gaps_height_count`),
and for `2 #S ≤ d` the cruder `1 ≤ ∏_{z ∈ S} 2 Im z · d^d (√(d + 1) 2^τ)^(d - 1)`
(`one_le_gaps_height`). For the charged roots
`∑ level z ≤ #S + d log₂ d + (d - 1)(τ + log₂ (d + 1) / 2)` (`sum_level_height`), and with the
count kept `∑ level z ≤ #S + (d/2) log₂ d + #S log₂ (d/√3) + (d - 1)(τ + log₂ (d + 1) / 2)`
(`sum_level_height_count`). Neither needs positivity of `p`, nor a square-free `p`. -/

namespace Navier.Semantics.UnitSign

open Polynomial Finset ComplexConjugate Greedy Charge

set_option autoImplicit false

noncomputable section

namespace Separation

theorem norm_sub_conj {z : ℂ} (h : 0 < z.im) : ‖z - conj z‖ = 2 * z.im := by
  rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]

theorem sum_sq_le (t : ℕ) : ∑ j ∈ range t, (j : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 * t := by
  calc ∑ j ∈ range t, (j : ℝ) ^ 2 ≤ ∑ _j ∈ range t, (t : ℝ) ^ 2 :=
        sum_le_sum fun j hj => by
          have : (j : ℝ) ≤ t := by exact_mod_cast (mem_range.mp hj).le
          gcongr
    _ = (t : ℝ) ^ 2 * t := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Landau with the height: `M(p) ≤ √(deg p + 1) 2^τ`. -/
theorem mahlerMeasure_le_height (p : ℤ[X]) {τ : ℕ} (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ √(p.natDegree + 1) * 2 ^ τ := by
  have hdeg : (p.map (Int.castRingHom ℂ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) p
  refine (mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _).trans ?_
  rw [hdeg]
  gcongr
  obtain ⟨i, hi⟩ := (p.map (Int.castRingHom ℂ)).exists_eq_supNorm
  rw [hi, coeff_map, eq_intCast, Complex.norm_intCast]
  exact_mod_cast hτ i

/-- `∑_{j < t} j^2 ≤ t^3 / 3`. -/
theorem sum_sq_le_div_three (t : ℕ) : ∑ j ∈ range t, (j : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 * t / 3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]

/-- The product of the conjugate gaps of any set `S` of upper roots of `p`, against the height,
with the pair count kept: `1 ≤ ∏_{z ∈ S} 2 Im z · √d^d · (d / √3)^#S · (√(d + 1) 2^τ)^(d - 1)`,
`d = deg p`, from `∑_{j < t} j^2 ≤ t^3 / 3`. No square-free hypothesis on `p`, no bound on
`#S`. -/
theorem one_le_gaps_height_count (p : ℤ[X]) {τ : ℕ} (hp : p ≠ 0)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, (p.map (Int.castRingHom ℂ)).IsRoot z ∧ 0 < z.im) :
    1 ≤ (∏ z ∈ S, 2 * z.im) * √(p.natDegree : ℝ) ^ p.natDegree *
      ((p.natDegree : ℝ) / √3) ^ #S * (√(p.natDegree + 1) * 2 ^ τ) ^ (p.natDegree - 1) := by
  classical
  set d := p.natDegree with hd
  set F := p.map (Int.castRingHom ℂ)
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hp
  have hMF1 : 1 ≤ F.mahlerMeasure := one_le_mahlerMeasure_of_ne_zero hp
  have hMF := mahlerMeasure_le_height p hτ
  have hH1 : 1 ≤ √(d + 1) * 2 ^ τ := by
    have h1 : (1 : ℝ) ≤ √(d + 1) :=
      Real.one_le_sqrt.mpr (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    have h2 : (1 : ℝ) ≤ 2 ^ τ := one_le_pow₀ (by norm_num)
    nlinarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [prod_empty, one_mul, card_empty, pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0]
      simp
    · have hd1 : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ hH1)
  obtain ⟨g, hgp, hnd, hroot⟩ := exists_squarefree_part hp
  set G := g.map (Int.castRingHom ℂ)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hp (zero_dvd_iff.mp hgp)
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hg0
  have hSG : ∀ z ∈ S, G.IsRoot z ∧ 0 < z.im := fun z hz => ⟨hroot z (hS z hz).1, (hS z hz).2⟩
  obtain ⟨z₀, hz₀⟩ := hne
  have hGdeg : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have ht : 0 < g.natDegree := by
    rw [← hGdeg]
    exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root hG0 (hSG z₀ hz₀).1)
  set t := g.natDegree with htdef
  have htd : t ≤ d := natDegree_le_of_dvd hgp hp
  have het : #S ≤ t := by
    have hsub : S ⊆ G.roots.toFinset := fun z hz =>
      Multiset.mem_toFinset.mpr ((mem_roots hG0).mpr (hSG z hz).1)
    calc #S ≤ #G.roots.toFinset := card_le_card hsub
      _ ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
      _ ≤ G.natDegree := card_roots' G
      _ = t := hGdeg
  have hmain := one_le_conj_gaps g ht hnd S hSG
  rw [← htdef] at hmain
  have hprod : ∏ z ∈ S, ‖z - conj z‖ = ∏ z ∈ S, 2 * z.im :=
    prod_congr rfl fun z hz => norm_sub_conj (hS z hz).2
  rw [hprod] at hmain
  have hP0 : 0 ≤ ∏ z ∈ S, 2 * z.im := prod_nonneg fun z hz => by linarith [(hS z hz).2]
  -- the factor of the product bound, the pair count kept
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √(∑ j ∈ range t, (j : ℝ) ^ 2) ≤ √t * (t / √3) := by
    calc √(∑ j ∈ range t, (j : ℝ) ^ 2) ≤ √((t : ℝ) ^ 2 * t / 3) :=
          Real.sqrt_le_sqrt (sum_sq_le_div_three t)
      _ = √t * (t / √3) := by
          rw [show (t : ℝ) ^ 2 * t / 3 = t * (t ^ 2 / 3) by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (by positivity)]
  have hd1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast ht.trans_le htd)
  have htdR : (t : ℝ) ≤ d := by exact_mod_cast htd
  have hfac : √(∑ j ∈ range t, (j : ℝ) ^ 2) ^ #S * √t ^ (t - #S) ≤
      √(d : ℝ) ^ d * ((d : ℝ) / √3) ^ #S := by
    calc √(∑ j ∈ range t, (j : ℝ) ^ 2) ^ #S * √t ^ (t - #S)
        ≤ (√t * (t / √3)) ^ #S * √t ^ (t - #S) := by gcongr
      _ = √t ^ t * ((t : ℝ) / √3) ^ #S := by
          rw [mul_pow, mul_comm (√t ^ #S), mul_assoc, ← pow_add, Nat.add_sub_cancel' het]
          ring
      _ ≤ √(d : ℝ) ^ t * ((d : ℝ) / √3) ^ #S := by gcongr
      _ ≤ √(d : ℝ) ^ d * ((d : ℝ) / √3) ^ #S := by
          gcongr
  have hMG : G.mahlerMeasure ^ (t - 1) ≤ (√(d + 1) * 2 ^ τ) ^ (d - 1) := by
    have h1 : G.mahlerMeasure ≤ F.mahlerMeasure := mahlerMeasure_le_of_dvd hp hgp
    calc G.mahlerMeasure ^ (t - 1) ≤ F.mahlerMeasure ^ (t - 1) := by
          gcongr
          exact mahlerMeasure_nonneg _
      _ ≤ F.mahlerMeasure ^ (d - 1) := pow_le_pow_right₀ hMF1 (by omega)
      _ ≤ (√(d + 1) * 2 ^ τ) ^ (d - 1) := by gcongr
  calc (1 : ℝ) ≤ (∏ z ∈ S, 2 * z.im) * √(∑ j ∈ range t, (j : ℝ) ^ 2) ^ #S * √t ^ (t - #S) *
        G.mahlerMeasure ^ (t - 1) := hmain
    _ = (∏ z ∈ S, 2 * z.im) * (√(∑ j ∈ range t, (j : ℝ) ^ 2) ^ #S * √t ^ (t - #S)) *
        G.mahlerMeasure ^ (t - 1) := by ring
    _ ≤ (∏ z ∈ S, 2 * z.im) * (√(d : ℝ) ^ d * ((d : ℝ) / √3) ^ #S) *
        (√(d + 1) * 2 ^ τ) ^ (d - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac hP0) hMG
          (pow_nonneg (mahlerMeasure_nonneg _) _) (mul_nonneg hP0 (by positivity))
    _ = _ := by ring

/-- The product of the conjugate gaps of any set of at most `d / 2` upper roots of `p`, against
the height: `1 ≤ ∏_{z ∈ S} 2 Im z · d^d (√(d + 1) 2^τ)^(d - 1)`, `d = deg p`. No square-free
hypothesis on `p`. -/
theorem one_le_gaps_height (p : ℤ[X]) {τ : ℕ} (hp : p ≠ 0) (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ)
    (S : Finset ℂ) (hS : ∀ z ∈ S, (p.map (Int.castRingHom ℂ)).IsRoot z ∧ 0 < z.im)
    (hSd : 2 * #S ≤ p.natDegree) :
    1 ≤ (∏ z ∈ S, 2 * z.im) * (p.natDegree : ℝ) ^ p.natDegree *
      (√(p.natDegree + 1) * 2 ^ τ) ^ (p.natDegree - 1) := by
  set d := p.natDegree with hd
  have h := one_le_gaps_height_count p hp hτ S hS
  rw [← hd] at h
  have hP0 : 0 ≤ ∏ z ∈ S, 2 * z.im := prod_nonneg fun z hz => by linarith [(hS z hz).2]
  have hs3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
  have hfac : √(d : ℝ) ^ d * ((d : ℝ) / √3) ^ #S ≤ (d : ℝ) ^ d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · have : #S = 0 := by omega
      rw [h0, this]
      simp
    have hd1 : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
    have hdiv : (d : ℝ) / √3 ≤ d := div_le_self (by positivity) hs3
    calc √(d : ℝ) ^ d * ((d : ℝ) / √3) ^ #S ≤ √(d : ℝ) ^ d * (d : ℝ) ^ #S := by gcongr
      _ = √(d : ℝ) ^ (d + 2 * #S) := by
          rw [pow_add, pow_mul, Real.sq_sqrt (by positivity)]
      _ ≤ √(d : ℝ) ^ (2 * d) := pow_le_pow_right₀ hd1 (by omega)
      _ = (d : ℝ) ^ d := by rw [pow_mul, Real.sq_sqrt (by positivity)]
  calc (1 : ℝ) ≤ (∏ z ∈ S, 2 * z.im) * √(d : ℝ) ^ d * ((d : ℝ) / √3) ^ #S *
        (√(d + 1) * 2 ^ τ) ^ (d - 1) := h
    _ = (∏ z ∈ S, 2 * z.im) * (√(d : ℝ) ^ d * ((d : ℝ) / √3) ^ #S) *
        (√(d + 1) * 2 ^ τ) ^ (d - 1) := by ring
    _ ≤ (∏ z ∈ S, 2 * z.im) * (d : ℝ) ^ d * (√(d + 1) * 2 ^ τ) ^ (d - 1) := by gcongr

/-- The charged roots of `p : ℤ[X]` read over `ℚ` then `ℝ` are complex roots of `p`. -/
theorem charge_roots_isRoot {p : ℤ[X]} {z : ℂ}
    (hz : z ∈ Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ))) :
    (p.map (Int.castRingHom ℂ)).IsRoot z ∧ 0 < z.im := by
  obtain ⟨hr, him, -⟩ := Finset.mem_filter.mp hz
  refine ⟨?_, him⟩
  have hmap : ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) =
      p.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
  rw [← hmap]
  exact (mem_roots'.mp (Multiset.mem_toFinset.mp hr)).2

/-- The logarithm of the height factor. -/
theorem logb_height (d τ : ℕ) (hd : 1 ≤ d) :
    Real.logb 2 ((d : ℝ) ^ d * (√(d + 1) * 2 ^ τ) ^ (d - 1)) =
      d * Real.logb 2 d + ((d : ℝ) - 1) * (τ + Real.logb 2 (d + 1) / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) < √(d + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_mul hs0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    Nat.cast_sub hd]
  unfold Real.logb
  rw [Real.log_sqrt (by positivity)]
  push_cast
  ring


/-- The logarithm of the height factor with the pair count kept. -/
theorem logb_height_count (d τ s : ℕ) (hd : 1 ≤ d) :
    Real.logb 2 (√(d : ℝ) ^ d * ((d : ℝ) / √3) ^ s * (√(d + 1) * 2 ^ τ) ^ (d - 1)) =
      d / 2 * Real.logb 2 d + s * Real.logb 2 (d / √3) +
        ((d : ℝ) - 1) * (τ + Real.logb 2 (d + 1) / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) < √(d + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsd : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr hd0
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_mul hs0.ne' (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), Nat.cast_sub hd]
  unfold Real.logb
  rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)]
  push_cast
  ring

/-- Charge sum against the height with the pair count kept, for the charged roots of any
`q : ℝ[X]` whose charged roots are complex roots of `p`, `s = #roots`:
`∑ level z ≤ s + (d/2) log₂ d + s log₂ (d / √3) + (d - 1)(τ + log₂ (d + 1) / 2)`. No bound on
`s` is assumed. -/
theorem sum_level_height_count (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (q : ℝ[X])
    (hq : ∀ z ∈ Charge.roots q, (p.map (Int.castRingHom ℂ)).IsRoot z) :
    ((∑ z ∈ Charge.roots q, Charge.level z : ℕ) : ℝ) ≤ (Charge.roots q).card +
      (p.natDegree / 2 * Real.logb 2 p.natDegree +
        (Charge.roots q).card * Real.logb 2 (p.natDegree / √3) +
        ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2)) := by
  classical
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hd
  set d := p.natDegree with hd_def
  have hgap := one_le_gaps_height_count p hp hτ (Charge.roots q)
    (fun z hz => ⟨hq z hz, (Finset.mem_filter.mp hz).2.1⟩)
  set B : ℝ := √(d : ℝ) ^ d * ((d : ℝ) / √3) ^ (Charge.roots q).card *
    (√(d + 1) * 2 ^ τ) ^ (d - 1)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : 0 < B := by positivity
  have hδ : 1 / B ≤ ∏ z ∈ Charge.roots q, 2 * z.im := by
    rw [div_le_iff₀ hB]
    calc (1 : ℝ) ≤ _ := hgap
      _ = (∏ z ∈ Charge.roots q, 2 * z.im) * B := by ring
  have h := sum_level_le (one_div_pos.mpr hB) hδ
  rwa [one_div_one_div, logb_height_count d τ _ hd] at h

/-- Charge sum against the height, for the charged roots of any `q : ℝ[X]` whose charged roots
are complex roots of `p`, at most `d / 2` of them: their levels sum to at most
`#roots + d log₂ d + (d - 1)(τ + log₂ (d + 1) / 2)`. -/
theorem sum_level_height_of_roots (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (q : ℝ[X])
    (hq : ∀ z ∈ Charge.roots q, (p.map (Int.castRingHom ℂ)).IsRoot z)
    (hqd : 2 * (Charge.roots q).card ≤ p.natDegree) :
    ((∑ z ∈ Charge.roots q, Charge.level z : ℕ) : ℝ) ≤ (Charge.roots q).card +
      (p.natDegree * Real.logb 2 p.natDegree +
        ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2)) := by
  classical
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hd
  set d := p.natDegree with hd_def
  have hgap := one_le_gaps_height p hp hτ (Charge.roots q)
    (fun z hz => ⟨hq z hz, (Finset.mem_filter.mp hz).2.1⟩) hqd
  set B : ℝ := (d : ℝ) ^ d * (√(d + 1) * 2 ^ τ) ^ (d - 1)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : 0 < B := by positivity
  have hδ : 1 / B ≤ ∏ z ∈ Charge.roots q, 2 * z.im := by
    rw [div_le_iff₀ hB]
    calc (1 : ℝ) ≤ _ := hgap
      _ = (∏ z ∈ Charge.roots q, 2 * z.im) * B := by ring
  have h := sum_level_le (one_div_pos.mpr hB) hδ
  rwa [one_div_one_div, logb_height d τ hd] at h

/-- Charge sum against the height: for nonzero `p : ℤ[X]` of degree `d ≥ 1` with coefficients
of absolute value `≤ 2^τ`, the levels of the charged roots of `p` sum to at most
`#roots + d log₂ d + (d - 1)(τ + log₂ (d + 1) / 2)`. -/
theorem sum_level_height (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) :
    ((∑ z ∈ Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)),
        Charge.level z : ℕ) : ℝ) ≤
      (Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ))).card +
        (p.natDegree * Real.logb 2 p.natDegree +
          ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2)) := by
  set pR := (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)
  have hRdeg : pR.natDegree = p.natDegree := by
    simp only [pR]
    rw [Polynomial.map_map]
    exact natDegree_map_eq_of_injective (RingHom.injective_int _) p
  have h : (Charge.roots pR).card ≤ pR.natDegree / 2 := charge_roots_card pR
  rw [hRdeg] at h
  exact sum_level_height_of_roots p hd hτ pR (fun z hz => (charge_roots_isRoot hz).1)
    (by omega)

end Separation

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Separation.mahlerMeasure_le_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.mahlerMeasure_le_height

/-- info: 'Navier.Semantics.UnitSign.Separation.one_le_gaps_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.one_le_gaps_height

/-- info: 'Navier.Semantics.UnitSign.Separation.sum_level_height_of_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.sum_level_height_of_roots

/-- info: 'Navier.Semantics.UnitSign.Separation.sum_level_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.sum_level_height

/-- info: 'Navier.Semantics.UnitSign.Separation.one_le_gaps_height_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.one_le_gaps_height_count

/-- info: 'Navier.Semantics.UnitSign.Separation.sum_level_height_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.sum_level_height_count
