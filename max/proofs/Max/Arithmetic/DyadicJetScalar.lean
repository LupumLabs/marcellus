import Max.Arithmetic.DyadicJetIntegral

/-!. Both half-binomial perturbations preserve the scalar pivot depths. -/

namespace Max.Arithmetic.DyadicJetIntegral

open Matrix DyadicJetWeighted DyadicJetBinomial
open PowerSeries (coeff)

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

private def upper (n : ℕ) (f : PowerSeries ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i ≤ j then coeff (j.val-i.val) f else 0

private theorem convolution (n : ℕ) (f g : PowerSeries ℚ) :
    hankel n (fun i => coeff i (f*g)) =
      upper n f * hankel n (fun i => coeff i g) := by
  ext i j
  simp only [Matrix.mul_apply, upper, hankel, of_apply]
  by_cases h : i.val + j.val < n
  · rw [if_pos h, PowerSeries.coeff_mul, ← Finset.sum_filter_of_ne
      (p := fun k : Fin n => i ≤ k ∧ k.val+j.val < n) (by
        intro k _ ne
        split_ifs at ne <;> first | exact ⟨by assumption, by assumption⟩ | simp_all)]
    symm
    apply Finset.sum_bij (fun k _ => (k.val-i.val, n-1-(k.val+j.val)))
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_antidiagonal]
      dsimp
      omega
    · intro a ha b hb e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [Prod.mk.injEq] at e
      omega
    · rintro ⟨a,b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      dsimp at hab
      refine ⟨⟨a+i.val, by omega⟩, ?_, ?_⟩ <;>
        simp only [Fin.le_def, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] <;>
        omega
    intro k hk
    obtain ⟨_, a, b⟩ := Finset.mem_filter.mp hk
    rw [if_pos a, if_pos b]
  rw [if_neg h]
  symm
  apply Finset.sum_eq_zero
  intro k _
  split_ifs <;> first | omega | simp

private theorem weighted_upper {r : ℚ} (hr : r = 1/2 ∨ r = -(1/2)) (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) R,
      upper n (perturb r) * inc (weights 128) = inc (weights 128 * (1 + 2 • A)) := by
  have entry (i j : Fin n) : ∃ a : R,
      upper n (perturb r) i j * 128^j.val =
        128^i.val * ((if i = j then 1 else 0) + 2 * (a : ℚ)) := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · let m := j.val - i.val
      let q := coeff m (perturb r) * 128^m
      have pos : 1 ≤ padicValRat 2 q := by
        have v : padicValRat 2 (128 : ℚ) = 7 := by
          rw [show (128 : ℚ) = 2^7 by norm_num, padicValRat.pow, two]
          norm_num
        have bound := perturb_bound hr m
        have hm : 0 < m := by unfold m; omega
        unfold q
        rw [padicValRat.mul (perturb_depth hr m).1 (by norm_num),
          padicValRat.pow, v]
        omega
      obtain ⟨x, e, a, he⟩ := lift_dvd (m := 1) pos
      have ha : q = 2 * (a : ℚ) := by rw [← e, he, pow_one]; rfl
      refine ⟨a, ?_⟩
      simp only [upper, of_apply, if_pos lt.le, if_neg lt.ne, zero_add, ← ha]
      rw [show j.val = i.val + m by unfold m; omega, pow_add, Nat.add_sub_cancel_left]
      unfold q
      ring
    · exact ⟨0, by simp [upper, perturb_zero]⟩
    exact ⟨0, by simp [upper, gt.not_ge, gt.ne']⟩
  choose a ha using entry
  refine ⟨Matrix.of a, ?_⟩
  ext i j
  rw [map_mul, weights, inc_diag, mul_diagonal, diagonal_mul, inc_apply, two_smul,
    Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, of_apply]
  have cast : ((128 : R) : ℚ) = 128 := rfl
  simpa only [cast, Subring.coe_add, Subring.coe_pow, apply_ite Subtype.val,
    Subring.coe_one, Subring.coe_zero, two_mul] using ha i j

private def scaleBound (n : ℕ) (f : ℕ → ℚ) : ℕ :=
  Finset.univ.sup fun i : Fin n => (-padicValRat 2 (f i.val)).toNat

private theorem clear {f : ℕ → ℚ} {s : ℕ} (hs : scaleBound n f ≤ s) :
    ∃ g : ℕ → R, ∀ i < n, (g i : ℚ) = 2^s * f i := by
  have mem (i : ℕ) (hi : i < n) : 2^s * f i ∈ localRing := by
    have h : (-padicValRat 2 (f i)).toNat ≤ s :=
      le_trans (Finset.le_sup (f := fun j : Fin n => (-padicValRat 2 (f j.val)).toNat)
        (Finset.mem_univ (⟨i,hi⟩ : Fin n))) hs
    by_cases z : f i = 0
    · rw [z, mul_zero]
      exact localRing.zero_mem
    change 0 ≤ padicValRat 2 (2^s * f i)
    rw [padicValRat.mul (by positivity) z, padicValRat.pow, two]
    omega
  exact ⟨fun i => if hi : i < n then ⟨_, mem i hi⟩ else 0, fun i hi => by simp [hi]⟩

private theorem clear_fin (d : Fin n → ℚ) :
    ∃ b : ℕ, ∀ s ≥ b, ∃ e : Fin n → R, ∀ i, (e i : ℚ) = 2^s * d i := by
  let f (i : ℕ) := if h : i < n then d ⟨i,h⟩ else 0
  refine ⟨scaleBound n f, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := clear hs
  exact ⟨fun i => g i.val, fun i => by simpa [f] using hg _ i.isLt⟩

private theorem inc_hankel {s : ℕ} {f : ℕ → R} {φ : PowerSeries ℚ}
    (hf : ∀ i < n, (f i : ℚ) = 2^s * coeff i φ) :
    inc (hankel n f) = (2^s : ℚ) • hankel n (fun i => coeff i φ) := by
  ext i j
  simp only [inc_apply, Matrix.smul_apply, smul_eq_mul, hankel, of_apply]
  split
  · exact hf _ (by omega)
  simp

private theorem scale_eq {r : ℚ} {s : ℕ} {f : ℕ → R}
    {L U A : Matrix (Fin n) (Fin n) R} {d : Fin n → ℚ} {e : Fin n → R}
    (hf : ∀ i < n, (f i : ℚ) = 2^s * coeff i (DyadicJetBinomial.perturb r * f₀ (n/2)))
    (low : Lower 128 L)
    (ldl : hankel n (DyadicJetCornerValuation.base (n/2)) = inc L * diagonal d * (inc L)ᵀ)
    (he : ∀ i, (e i : ℚ) = 2^s * d i)
    (change : L * weights 128 = weights 128 * U)
    (adj : upper n (DyadicJetBinomial.perturb r) * inc (weights 128) =
      inc (weights 128 * (1 + 2 • A))) :
    hankel n f * L⁻¹ᵀ * weights 128 = weights 128 * (1 + 2 • A) * U * diagonal e := by
  have sub : (inc L)ᵀ * inc L⁻¹ᵀ = 1 := by
    rw [← inc_transpose, ← map_mul, ← transpose_mul, nonsing_inv_mul _ low.det_unit,
      transpose_one, map_one]
  have sc : inc (diagonal e) = (2^s : ℚ) • diagonal d := by
    ext i j
    rw [inc_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h, he]
  have swap : diagonal d * inc (weights 128) = inc (weights 128) * diagonal d := by
    rw [weights, inc_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  apply injective
  rw [map_mul, map_mul, inc_hankel hf, convolution, map_mul, sc, map_mul inc (_ * _) U,
    ← adj, Matrix.mul_assoc _ (inc (weights _)) (inc U), ← map_mul, ← change, map_mul]
  simp only [coeff_f₀, ldl, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inc L)ᵀ, sub, Matrix.one_mul, swap]

/-- Each sign admits the same signed scalar exponents. Any sufficiently
large common power of two clears the coefficients and both diagonals. -/
theorem scalar_factor (n : ℕ) {r : ℚ} (hr : r = 1/2 ∨ r = -(1/2)) :
    ∃ b : ℕ, ∀ s ≥ b, ∃ (f : ℕ → R) (L : Matrix (Fin n) (Fin n) R) (d : Fin n → R),
      (∀ i < n, (f i : ℚ) = 2^s * coeff i (DyadicJetBinomial.perturb r * f₀ (n/2))) ∧
      Lower 128 L ∧ hankel n f = L * diagonal d * Lᵀ ∧
      ∀ i, (d i : ℚ) ≠ 0 ∧ padicValRat 2 (d i : ℚ) = (s : ℤ) - DyadicJetSpectrum.scalar n i.val := by
  obtain ⟨L, d, low, hd, ldl⟩ := basis n
  obtain ⟨U, unit, change⟩ := low.change
  obtain ⟨A, adj⟩ := weighted_upper hr n
  obtain ⟨b, bound⟩ := clear_fin d
  let φ := DyadicJetBinomial.perturb r * f₀ (n/2)
  refine ⟨max b (scaleBound n (fun i => coeff i φ)), fun s hs => ?_⟩
  obtain ⟨e, he⟩ := bound s (le_of_max_le_left hs)
  obtain ⟨f, hf⟩ := clear (le_of_max_le_right hs)
  have sym : (hankel n f).IsSymm := by
    ext i j
    simp only [transpose_apply, hankel, of_apply, add_comm j.val i.val]
  obtain ⟨P, u, hp, eq⟩ := DyadicJetWeighted.perturb units (by norm_num : (128 : R) ≠ 0)
    low unit change _ A e sym (scale_eq hf low ldl he change adj)
  refine ⟨f, P, _, hf, hp, eq, fun i => ?_⟩
  obtain ⟨nu, vu⟩ := (unit_iff _).mp (u i).isUnit
  obtain ⟨nd, vd⟩ := hd i
  rw [Subring.coe_mul, he]
  have ne := mul_ne_zero (by positivity : (2 : ℚ)^s ≠ 0) nd
  refine ⟨mul_ne_zero nu ne, ?_⟩
  rw [padicValRat.mul nu ne, vu, padicValRat.mul (by positivity) nd, padicValRat.pow,
    two, vd, mul_one, zero_add, sub_eq_add_neg]

end
end Max.Arithmetic.DyadicJetIntegral
