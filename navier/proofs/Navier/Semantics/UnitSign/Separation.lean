import Navier.Semantics.UnitSign.Separation.Height
import Navier.Semantics.UnitSign.DepthLower

/-! Dyadic leaf counts bounded by the coefficient height (report 3.3, 3.4).

For `p : ℤ[X]` of degree `d ≥ 1`, every coefficient of absolute value `≤ 2^τ`, `p > 0` on
`[0, 1]`: a valid native `Positive` certificate with at most
`1 + d/2 + d log₂ d + (d - 1)(τ + log₂ (d + 1) / 2)` leaves (`certificate_height`), hence at most
`2 d (τ + ⌈log₂ d⌉)` for `d ≥ 2`, `τ ≥ 1` (`certificate_height_simple`). The certificate is
`certificate_charges`; the count is `sum_level_height`. For `p ≥ 0` on `[0, 1]` the same bound
holds for a certificate with the cofactor of `factorization_complete`
(`certificate_height_nonneg`).

Rivals, namespace `Separation`:
* S1, refuted: `(X^2 + 1)^2` is positive on `[0, 1]`, has discriminant `0` and a one-leaf
  native certificate (`s1_refuted`); the input's discriminant carries no bound.
* S2, the `d τ` term is attained: for `m ≥ 3` and `A = 2^k + 1` the dip `X^m + (A X - 1)^2` has
  every coefficient of absolute value `≤ 2^(2k + 2)` (`s2_dip_height`), and for `k ≥ 1` every
  valid native certificate has `(k - 1) m ≤ 2 (leaves - 1)` (`s2_dip_leaves`).
* S3, refuted: one charged root of the dip has `2 A^m ≤ 2^(m + 2 level)` (`s3_dip_level`), so
  every uniform per-root level bound `s(d, τ)` has `(k - 1) m ≤ 2 s(m, 2k + 2)`
  (`s3_single_pair`): counting `d / 2` charged roots at that cap certifies no better than order
  `d^2 τ`, while the product bound sums to order `d (τ + log d)`; for `K > 0` at most the
  charge-sum bound over `K` charged roots reach level `K` (`s3_deep_roots`). -/

namespace Navier.Semantics.UnitSign

open Polynomial Finset ComplexConjugate Greedy Charge Separation

set_option autoImplicit false

noncomputable section

/-- Headline. `p : ℤ[X]` of degree `d ≥ 1`, every coefficient of absolute value at most `2^τ`,
`p > 0` on `[0, 1]`: a valid `Positive`-shape certificate at the native degree with at most
`1 + d/2 + d log₂ d + (d - 1)(τ + log₂ (d + 1) / 2)` leaves. -/
theorem certificate_height (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : Certificate, c.Valid (p.map (Int.castRingHom ℚ)) ∧ c.PositiveShape ∧
      c.degree = c.cofactor.natDegree ∧
      (c.leaves.length : ℝ) ≤ 1 + (p.natDegree : ℝ) / 2 +
        p.natDegree * Real.logb 2 p.natDegree +
          ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2) := by
  classical
  set d := p.natDegree with hd_def
  set pQ := p.map (Int.castRingHom ℚ)
  have hposQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u pQ := fun u hu => by
    have e : aeval u pQ = aeval u p := by
      simp only [pQ]
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
    rw [e]
    exact hpos u hu
  set pR := pQ.map (algebraMap ℚ ℝ)
  have hRdeg : pR.natDegree = d := by
    simp only [pR, pQ]
    rw [Polynomial.map_map]
    exact natDegree_map_eq_of_injective (RingHom.injective_int _) p
  obtain ⟨c, hc, hshape, hdeg, hlen, -⟩ := certificate_charges pQ hposQ
  refine ⟨c, hc, hshape, hdeg, ?_⟩
  have hsum := sum_level_height p hd hτ
  have hS2 : ((Charge.roots pR).card : ℝ) ≤ d / 2 := by
    have h : (Charge.roots pR).card ≤ pR.natDegree / 2 := charge_roots_card pR
    rw [hRdeg] at h
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : (Charge.roots pR).card * 2 ≤ d)
  have h : (c.leaves.length : ℝ) ≤
      1 + ((∑ z ∈ Charge.roots pR, Charge.level z : ℕ) : ℝ) := by
    exact_mod_cast hlen
  linarith

/-- Simple form: for `d ≥ 2` and `τ ≥ 1`, at most `2 d (τ + ⌈log₂ d⌉)` leaves. -/
theorem certificate_height_simple (p : ℤ[X]) {τ : ℕ} (hd : 2 ≤ p.natDegree) (hτ1 : 1 ≤ τ)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : Certificate, c.Valid (p.map (Int.castRingHom ℚ)) ∧ c.PositiveShape ∧
      c.degree = c.cofactor.natDegree ∧
      c.leaves.length ≤ 2 * p.natDegree * (τ + Nat.clog 2 p.natDegree) := by
  obtain ⟨c, hc, hshape, hdeg, hlen⟩ := certificate_height p (by omega) hτ hpos
  refine ⟨c, hc, hshape, hdeg, ?_⟩
  set d := p.natDegree
  set L := Real.logb 2 d
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ L := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd2
  have hL' : Real.logb 2 (d + 1) ≤ L + 1 := by
    have : Real.logb 2 (d + 1) ≤ Real.logb 2 (2 * d) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hLc : L ≤ Nat.clog 2 d := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by norm_num) d
  have hτr : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
  have key : (c.leaves.length : ℝ) ≤ 2 * d * (τ + Nat.clog 2 d) := by
    nlinarith [mul_le_mul_of_nonneg_left hLc (by linarith : (0 : ℝ) ≤ 2 * d),
      mul_le_mul_of_nonneg_left hL' (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) (by linarith : (0 : ℝ) ≤ τ - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) (by linarith : (0 : ℝ) ≤ L - 1)]
  exact_mod_cast key

/-- Nonnegative inputs (ledger H7): `p : ℤ[X]` of degree `d ≥ 1`, coefficients of absolute
value at most `2^τ`, `p ≥ 0` on `[0, 1]`: a valid certificate at the native degree of its
cofactor with the same leaf bound. The cofactor `h` of `factorization_complete` divides `p`, so
its charged roots are roots of `p`, at most `d / 2` of them. -/
theorem certificate_height_nonneg (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p) :
    ∃ c : Certificate, c.Valid (p.map (Int.castRingHom ℚ)) ∧
      c.degree = c.cofactor.natDegree ∧
      (c.leaves.length : ℝ) ≤ 1 + (p.natDegree : ℝ) / 2 +
        p.natDegree * Real.logb 2 p.natDegree +
          ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2) := by
  classical
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hd
  set d := p.natDegree with hd_def
  set pQ := p.map (Int.castRingHom ℚ) with hpQ
  have hpQ0 : pQ ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hp
  have hpQdeg : pQ.natDegree = d := natDegree_map_eq_of_injective (RingHom.injective_int _) p
  have hnnQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u pQ := fun u hu => by
    rw [hpQ, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hnn u hu
  obtain ⟨α, β, s, h, hfac, hhpos⟩ := factorization_complete pQ hpQ0 hnnQ
  set hR := h.map (algebraMap ℚ ℝ)
  have hposR : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < hR.eval u := fun u hu => by
    rw [← aeval_eq_eval_map]
    exact hhpos u hu
  have hN : hR.natDegree ≤ h.natDegree := natDegree_map_le
  obtain ⟨-, hle, ht, hacc, hlen, -⟩ := leafCount_charges hN hposR
  refine ⟨⟨1, α, β, s, h, h.natDegree, Greedy.tiling h.natDegree hR⟩,
    ⟨one_pos, by rw [map_one, one_mul]; exact hfac, le_rfl, ht, hacc⟩, rfl, ?_⟩
  have hdvd : h ∣ pQ := ⟨X ^ α * (1 - X) ^ β * s ^ 2, by rw [hfac]; ring⟩
  have hhd : h.natDegree ≤ d := hpQdeg ▸ natDegree_le_of_dvd hdvd hpQ0
  have hroots : ∀ z ∈ Charge.roots hR, (p.map (Int.castRingHom ℂ)).IsRoot z := by
    intro z hz
    obtain ⟨hr, -, -⟩ := Finset.mem_filter.mp hz
    have hz' := (mem_roots'.mp (Multiset.mem_toFinset.mp hr)).2
    have hmapR : hR.map (algebraMap ℝ ℂ) = h.map (algebraMap ℚ ℂ) := by
      simp only [hR]
      rw [Polynomial.map_map]
      rfl
    have hmapP : p.map (Int.castRingHom ℂ) = pQ.map (algebraMap ℚ ℂ) := by
      rw [hpQ, Polynomial.map_map]
      congr 1
    rw [hmapR] at hz'
    rw [hmapP]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Polynomial.map_mul, IsRoot, eval_mul, hz'.eq_zero, zero_mul]
  have hcard : (Charge.roots hR).card ≤ hR.natDegree / 2 := charge_roots_card hR
  have h2 : 2 * (Charge.roots hR).card ≤ d := by omega
  have hsum := sum_level_height_of_roots p hd hτ hR hroots h2
  have hS2 : ((Charge.roots hR).card : ℝ) ≤ d / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : (Charge.roots hR).card * 2 ≤ d)
  have hl : ((Greedy.tiling h.natDegree hR).length : ℝ) ≤
      1 + ((∑ z ∈ Charge.roots hR, Charge.level z : ℕ) : ℝ) := by
    exact_mod_cast hlen ▸ hle
  show ((Greedy.tiling h.natDegree hR).length : ℝ) ≤ _
  linarith

namespace Separation

/-- Rational inputs: a certificate for `a p`, `a > 0`, is one for `p` with scale times `a`; degree,
cofactor and leaves are unchanged. With it the integer theorems cover `p : ℚ[X]` through its
primitive integer form. -/
theorem valid_of_C_mul {c : Certificate} {p : ℚ[X]} {a : ℚ} (ha : 0 < a)
    (hc : c.Valid (C a * p)) : ({ c with scale := c.scale * a } : Certificate).Valid p :=
  ⟨mul_pos hc.scale_pos ha, by rw [C_mul, mul_assoc]; exact hc.factor, hc.degree_le, hc.tiling,
    hc.leaves_pass⟩

/-! S1: the discriminant bound does not apply to the input as given. -/

/-- A common complex root of `f` and `f'` makes the integer discriminant vanish. -/
theorem discr_eq_zero_of_double_root (f : ℤ[X]) (hdeg : 0 < f.natDegree) {z : ℂ}
    (hz : (f.map (Int.castRingHom ℂ)).IsRoot z)
    (hz' : (derivative (f.map (Int.castRingHom ℂ))).IsRoot z) : f.discr = 0 := by
  set F := f.map (Int.castRingHom ℂ) with hFdef
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf0
  have hFdeg : F.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hdF : (derivative F).natDegree ≤ f.natDegree - 1 := hFdeg ▸ natDegree_derivative_le F
  have hres := resultant_eq_prod_eval F (derivative F) (f.natDegree - 1) hdF
    (IsAlgClosed.splits F)
  have h0 : (F.roots.map (derivative F).eval).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z, (mem_roots hF0).mpr hz, hz'⟩)
  rw [h0, mul_zero, hFdeg, hFdef, derivative_map, resultant_map_map] at hres
  have hR : resultant f (derivative f) f.natDegree (f.natDegree - 1) = 0 :=
    (map_eq_zero_iff _ hinj).mp hres
  rw [resultant_deriv (by rw [degree_eq_natDegree hf0]; exact_mod_cast hdeg)] at hR
  rcases mul_eq_zero.mp hR with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact absurd h (leadingCoeff_ne_zero.mpr hf0)
  · exact h

/-- S1 refuted: `(X^2 + 1)^2` is positive on `[0, 1]` with discriminant `0`, and it has a valid
native `Positive` certificate with one leaf. Its roots `± i` lie outside the open disc on
`[0, 1]`. -/
theorem s1_refuted :
    ((X ^ 2 + 1) ^ 2 : ℤ[X]).discr = 0 ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u ((X ^ 2 + 1) ^ 2 : ℤ[X])) ∧
      ∃ c : Certificate, c.Valid (((X ^ 2 + 1) ^ 2 : ℤ[X]).map (Int.castRingHom ℚ)) ∧
        c.PositiveShape ∧ c.degree = c.cofactor.natDegree ∧ c.leaves.length ≤ 1 := by
  set p : ℤ[X] := (X ^ 2 + 1) ^ 2
  have hdeg : p.natDegree = 4 := by
    simp only [p]
    compute_degree!
  have hF : p.map (Int.castRingHom ℂ) = (X ^ 2 + 1) ^ 2 := by simp [p]
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := fun u _ => by
    simp only [p, map_pow, map_add, aeval_X, map_one]
    positivity
  refine ⟨discr_eq_zero_of_double_root p (by omega) (z := Complex.I) ?_ ?_, hpos, ?_⟩
  · rw [hF]
    simp [Complex.I_sq]
  · rw [hF]
    simp [derivative_pow, Complex.I_sq]
  · have hposQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (p.map (Int.castRingHom ℚ)) :=
      fun u hu => by
        rw [← algebraMap_int_eq, aeval_map_algebraMap]
        exact hpos u hu
    obtain ⟨c, hc, hshape, hdeg', hlen, -⟩ := certificate_charges _ hposQ
    refine ⟨c, hc, hshape, hdeg', ?_⟩
    have hempty : Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hroot, -⟩ := charge_roots_isRoot hz
      obtain ⟨-, -, hd⟩ := Finset.mem_filter.mp hz
      rw [hF, IsRoot, eval_pow, eval_add, eval_pow, eval_X, eval_one] at hroot
      have hz2 : z ^ 2 = -1 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hroot
        linear_combination this
      have hn : ‖z‖ = 1 := by
        have h := congrArg (‖·‖) hz2
        simp only [norm_pow, norm_neg, norm_one] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
      have := norm_sub_norm_le z (1 / 2 : ℂ)
      rw [hn] at this
      norm_num at this
      linarith
    rw [hempty, Finset.sum_empty] at hlen
    exact hlen

/-! S2: the `d τ` term is attained. -/

/-- The integer dip `X^m + (A X - 1)^2`. -/
abbrev dipZ (m A : ℕ) : ℤ[X] := X ^ m + (C (A : ℤ) * X - 1) ^ 2

theorem dipZ_map_rat (m A : ℕ) :
    (dipZ m A).map (Int.castRingHom ℚ) = X ^ m + (C (A : ℚ) * X - 1) ^ 2 := by
  simp [dipZ]

theorem dipZ_map_real (m A : ℕ) :
    (dipZ m A).map (Int.castRingHom ℝ) = X ^ m + (C (A : ℝ) * X - 1) ^ 2 := by
  simp [dipZ]

theorem dipZ_natDegree {m : ℕ} (hm : 3 ≤ m) (A : ℕ) : (dipZ m A).natDegree = m := by
  have h2 : ((C (A : ℤ) * X - 1) ^ 2).natDegree ≤ 2 := by compute_degree
  rw [dipZ, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
    natDegree_X_pow]

/-- Every coefficient of the dip has absolute value at most `A^2`, for `m ≥ 3`, `A ≥ 2`. -/
theorem dipZ_coeff_le {m A : ℕ} (hm : 3 ≤ m) (hA : 2 ≤ A) (i : ℕ) :
    |(dipZ m A).coeff i| ≤ (A : ℤ) ^ 2 := by
  have e : (C (A : ℤ) * X - 1) ^ 2 = C ((A : ℤ) ^ 2) * X ^ 2 - C (2 * (A : ℤ)) * X + 1 := by
    rw [C_mul, C_pow, show (C (2 : ℤ)) = 2 from map_ofNat C 2]
    ring
  have hA' : (2 : ℤ) ≤ A := by exact_mod_cast hA
  rw [show dipZ m A = X ^ m + (C (A : ℤ) * X - 1) ^ 2 from rfl, e, coeff_add, coeff_add,
    coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one, abs_le]
  split_ifs <;> first | omega | (constructor <;> nlinarith)

/-- S2, height: for `A = 2^k + 1`, every coefficient of the dip is at most `2^(2k + 2)`. -/
theorem s2_dip_height {m : ℕ} (hm : 3 ≤ m) (k i : ℕ) :
    |(dipZ m (2 ^ k + 1)).coeff i| ≤ 2 ^ (2 * k + 2) := by
  have h2 : 2 ≤ 2 ^ k + 1 := by have := Nat.one_le_two_pow (n := k); omega
  refine (dipZ_coeff_le hm h2 i).trans ?_
  have hle : ((2 ^ k + 1 : ℕ) : ℤ) ≤ 2 ^ (k + 1) := by
    push_cast
    rw [pow_succ]
    have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  calc ((2 ^ k + 1 : ℕ) : ℤ) ^ 2 ≤ (2 ^ (k + 1)) ^ 2 := by gcongr
    _ = 2 ^ (2 * k + 2) := by rw [← pow_mul]; ring_nf

theorem odd_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) : Odd (2 ^ k + 1) :=
  (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one

/-- `2 (2^k + 1)^m ≤ 2^(m + 2D)` forces `(k - 1) m ≤ 2 D`. -/
theorem sub_one_mul_le_of_pow {m k D : ℕ} (h : 2 * (2 ^ k + 1) ^ m ≤ 2 ^ (m + 2 * D)) :
    (k - 1) * m ≤ 2 * D := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have hm : m ≠ 0 := hm0.ne'
  have hlt : 2 ^ (k * m + 1) < 2 ^ (m + 2 * D) := by
    calc 2 ^ (k * m + 1) = 2 * (2 ^ k) ^ m := by rw [pow_succ, pow_mul]; ring
      _ < 2 * (2 ^ k + 1) ^ m := by
          have := Nat.pow_lt_pow_left (show 2 ^ k < 2 ^ k + 1 by omega) hm
          omega
      _ ≤ _ := h
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
  rw [Nat.sub_one_mul]
  omega

/-- S2, leaves: every valid native certificate of the dip with `A = 2^k + 1` has
`(k - 1) m ≤ 2 (leaves - 1)`: with height `2^τ`, `τ = 2k + 2`, at least `m (τ - 4) / 4 + 1`
leaves. -/
theorem s2_dip_leaves {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) {c : Certificate}
    (hc : c.Valid ((dipZ m (2 ^ k + 1)).map (Int.castRingHom ℚ)))
    (hn : c.degree = c.cofactor.natDegree) :
    (k - 1) * m ≤ 2 * (c.leaves.length - 1) := by
  rw [dipZ_map_rat] at hc
  have hA : 3 ≤ 2 ^ k + 1 := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk
    omega
  obtain ⟨-, l, -, hpow, -, hlen⟩ :=
    dip_certificate_native hm hA (odd_two_pow_add_one hk) (by exact_mod_cast hc) hn
  have := sub_one_mul_le_of_pow hpow
  omega

/-! S3: one pair attains the single-pair order; many cannot. -/

/-- S3, one pair: the dip has a charged root `z` with `2 A^m ≤ 2^(m + 2 level z)`, a level of
order `(m/2) log₂ A`, the single-pair separation order. -/
theorem s3_dip_level {m A : ℕ} (hm : 3 ≤ m) (hA : 3 ≤ A) (hodd : Odd A) :
    ∃ z ∈ Charge.roots (X ^ m + (C (A : ℝ) * X - 1) ^ 2 : ℝ[X]),
      2 * A ^ m ≤ 2 ^ (m + 2 * Charge.level z) := by
  classical
  set P : ℝ[X] := X ^ m + (C (A : ℝ) * X - 1) ^ 2
  have hN : P.natDegree ≤ m := DepthLower.dipR_degree (by omega) A
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval u := fun u hu =>
    DepthLower.dipR_pos m A hu.1
  obtain ⟨-, -, ht, hacc, -, hdepth⟩ := leafCount_charges hN hpos
  obtain ⟨l, hl, hpow, -, -⟩ := dip_tiling_native (by omega) hA hodd ht hacc
  have hld := hdepth l hl
  rcases (Charge.roots P).eq_empty_or_nonempty with he | hne
  · exfalso
    rw [he, Finset.sup_empty] at hld
    have h0 : l.depth = 0 := Nat.le_zero.mp hld
    rw [h0, mul_zero, add_zero] at hpow
    have : 2 ^ m < A ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  obtain ⟨z, hz, hsup⟩ := Finset.exists_mem_eq_sup _ hne Charge.level
  refine ⟨z, hz, hpow.trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  rw [← hsup]
  omega

/-- S3 refuted. Any function `s` bounding the level of every charged root of every positive
integer polynomial of degree `d` and height `2^τ` has `(k - 1) m ≤ 2 s(m, 2k + 2)`: a uniform
single-pair cap is at least of order `d τ` per root, so counting the up to `d / 2` charged roots
(`charge_roots_card`, `leafCount_degree`) at that cap certifies no better than order `d^2 τ`,
while `sum_level_height` is of order `d (τ + log d)`. -/
theorem s3_single_pair (s : ℕ → ℕ → ℕ)
    (hs : ∀ (p : ℤ[X]) (τ : ℕ), (∀ i, |p.coeff i| ≤ 2 ^ τ) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
        ∀ z ∈ Charge.roots (p.map (Int.castRingHom ℝ)), Charge.level z ≤ s p.natDegree τ)
    {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (k - 1) * m ≤ 2 * s m (2 * k + 2) := by
  have hA : 3 ≤ 2 ^ k + 1 := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk
    omega
  obtain ⟨z, hz, hpow⟩ := s3_dip_level hm hA (odd_two_pow_add_one hk)
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (dipZ m (2 ^ k + 1)) := fun u hu => by
    have h := DepthLower.dipR_pos m (2 ^ k + 1) hu.1
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, dipZ_map_real]
    exact_mod_cast h
  have hz' : z ∈ Charge.roots ((dipZ m (2 ^ k + 1)).map (Int.castRingHom ℝ)) := by
    rw [dipZ_map_real]
    exact_mod_cast hz
  have hlev := hs _ _ (s2_dip_height hm k) hpos z hz'
  rw [dipZ_natDegree hm] at hlev
  have := sub_one_mul_le_of_pow hpow
  omega

/-- S3, counting: `K` times the number of charged roots of level at least `K` is at most the
charge-sum bound of `sum_level_height`; for `K > 0`, at most that bound over `K` such roots. Few
pairs can sit near the single-pair worst case. -/
theorem s3_deep_roots (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (K : ℕ) :
    (K : ℝ) * ((Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ))).filter
        fun z => K ≤ Charge.level z).card ≤
      (Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ))).card +
        (p.natDegree * Real.logb 2 p.natDegree +
          ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2)) := by
  refine le_trans ?_ (sum_level_height p hd hτ)
  set R := Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ))
  have h : K * (R.filter fun z => K ≤ Charge.level z).card ≤ ∑ z ∈ R, Charge.level z := by
    calc K * (R.filter fun z => K ≤ Charge.level z).card
        = ∑ _z ∈ R.filter fun z => K ≤ Charge.level z, K := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ R.filter fun z => K ≤ Charge.level z, Charge.level z :=
          sum_le_sum fun z hz => (mem_filter.mp hz).2
      _ ≤ ∑ z ∈ R, Charge.level z := sum_le_sum_of_subset (filter_subset _ _)
  exact_mod_cast h

end Separation

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.certificate_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_height

/-- info: 'Navier.Semantics.UnitSign.certificate_height_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_height_simple

/-- info: 'Navier.Semantics.UnitSign.certificate_height_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_height_nonneg

/-- info: 'Navier.Semantics.UnitSign.Separation.valid_of_C_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.valid_of_C_mul

/-- info: 'Navier.Semantics.UnitSign.Separation.discr_eq_zero_of_double_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.discr_eq_zero_of_double_root

/-- info: 'Navier.Semantics.UnitSign.Separation.s1_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.s1_refuted

/-- info: 'Navier.Semantics.UnitSign.Separation.s2_dip_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.s2_dip_height

/-- info: 'Navier.Semantics.UnitSign.Separation.s2_dip_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.s2_dip_leaves

/-- info: 'Navier.Semantics.UnitSign.Separation.s3_dip_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.s3_dip_level

/-- info: 'Navier.Semantics.UnitSign.Separation.s3_single_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.s3_single_pair

/-- info: 'Navier.Semantics.UnitSign.Separation.s3_deep_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.s3_deep_roots
