import Max.Arithmetic.DyadicJetTransfer

/-!. Six-column witnesses for the last two jet orders at slope nine. -/

namespace Max.Arithmetic.DyadicJet

open Matrix DyadicFrontier

set_option autoImplicit false

/-- Two consecutive jet orders, each at three nodes. -/
abbrev Top := Fin 2 × Fin 3

/- Use X^(n-2) and X^(n-1) as pivots at node zero. The remaining candidates
are X^n, X^(n+1), and successive powers of X starting at X^(n-2) times Y or Y².
At the two nonzero nodes write X = 2a and Y = y. Scaling the X^(n+1) column
by three clears the denominator in the lower jet and preserves dyadic depth. -/
private def lower (n a y : ℤ) : Fin 7 → ℤ :=
  ![2*a^2*n*(n-1), 4*a^3*n*(n-1)*(n+1), y, 2*a*(n-1)*y,
    2*a^2*n*(n-1)*y, y^2, 2*a*(n-1)*y^2]

private def upper (n a y : ℤ) : Fin 7 → ℤ :=
  ![2*a*n, 6*a^2*n*(n+1), 0, y, 2*a*n*y, 0, y^2]

private def table (n t : ℤ) : Matrix (Fin 4) (Fin 7) ℤ :=
  Matrix.of ![lower n 4 t, upper n 4 t, lower n 40 (t*(t+2)), upper n 40 (t*(t+2))]

private def minor (n t : ℤ) (f : Fin 4 → Fin 7) : ℤ := ((table n t).submatrix id f).det

/- The counts of columns with Y-degree 0, 1, 2, including the pivots, are
(4,2,0), (3,3,0), (4,1,1), and (2,2,2) respectively. -/
private lemma minors (n t : ℤ) :
    minor n t ![0,1,2,3] = 1024 * n^2 * (n-1) * (n+1) * t^2 * (t^2 - 3436*t + 3124) ∧
    minor n t ![0,2,3,4] = -(23040 * n^2 * (n-1) * t^3 * (t+1) * (t+2)) ∧
    minor n t ![0,1,2,5] = -(69120 * n^2 * (n+1) * t^3 * (t+1) * (t+2)) ∧
    minor n t ![2,3,5,6] = t^6 * (t+1)^2 * (t+2)^2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [minor, det_succ_row_zero, Fin.sum_univ_four]
    simp [det_fin_three, Fin.succAbove, table, lower, upper]
    ring

private def abscissa (n : ℕ) : Fin 7 → ℕ :=
  ![n, n+1, n-2, n-1, n, n-2, n-1]

private def ordinate : Fin 7 → ℕ := ![0,0,1,1,1,2,2]

private def scale : Fin 7 → ℤ := ![1,3,1,1,1,1,1]

private lemma row_formulas {n : ℕ} (hn : 2 ≤ n) (U : ℤ) (l : Fin 3) (a : ℤ)
    (ha : (9 : ℤ)^l.val - 1 = 2*a) :
    (∀ j, lower n a (U^l.val - 1) j =
      scale j * jet U (n-2) (abscissa n j) (ordinate j) l) ∧
    (∀ j, upper n a (U^l.val - 1) j =
      scale j * jet U (n-1) (abscissa n j) (ordinate j) l) := by
  have h₂ : 2 * (n.choose 2 : ℤ) = (n : ℤ) * (n - 1) := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℤ) (n.descFactorial_eq_factorial_mul_choose 2)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ n)] at h
    linear_combination -h
  have h₂' : 2 * ((n+1).choose 2 : ℤ) = (n : ℤ) * (n + 1) := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℤ) ((n+1).descFactorial_eq_factorial_mul_choose 2)
    norm_num [Nat.descFactorial_succ, Nat.factorial] at h
    linear_combination -h
  have h₃ : 6 * ((n+1).choose 3 : ℤ) = (n : ℤ) * (n - 1) * (n + 1) := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℤ) ((n+1).descFactorial_eq_factorial_mul_choose 3)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ n),
      show n + 1 - 2 = n - 1 by omega] at h
    linear_combination -h
  have c : (n-1).choose (n-2) = n-1 := by
    rw [Nat.choose_symm_of_eq_add (show n-1 = n-2 + 1 by omega), Nat.choose_one_right]
  have d : n.choose (n-1) = n := by rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  constructor
  · intro j
    fin_cases j <;>
      simp [-mul_eq_mul_right_iff, lower, scale, jet, abscissa, ordinate, ha, Nat.choose_symm hn,
        Nat.choose_symm_of_eq_add (show n+1 = n-2 + 3 by omega), c,
        Nat.cast_sub (by omega : 1 ≤ n), show n - (n-2) = 2 by omega,
        show n + 1 - (n-2) = 3 by omega, show n-1 - (n-2) = 1 by omega]
    · linear_combination -2*a^2 * h₂
    · linear_combination -4*a^3 * h₃
    · ring
    · linear_combination -2*a^2*(U^l.val - 1) * h₂
    · ring
  · intro j
    fin_cases j <;>
      simp [-mul_eq_mul_right_iff, upper, scale, jet, abscissa, ordinate, ha, d,
        Nat.choose_symm_of_eq_add (show n+1 = n-1 + 2 by omega),
        Nat.choose_eq_zero_of_lt (show n-2 < n-1 by omega),
        show n - (n-1) = 1 by omega, show n + 1 - (n-1) = 2 by omega]
    · ring
    · linear_combination -6*a^2 * h₂'
    · ring

private def order : (Fin 2 ⊕ Fin 4) ≃ Top :=
  finSumFinEquiv.trans ((finProdFinEquiv (m := 3) (n := 2)).symm.trans (Equiv.prodComm _ _))

private lemma at_zero (U : ℤ) (i x z : ℕ) :
    jet U i x z 0 = if i = x ∧ z = 0 then 1 else 0 := by
  rcases lt_trichotomy x i with h | rfl | h
  · simp [jet, Nat.choose_eq_zero_of_lt h, h.ne']
  · by_cases hz : z = 0 <;> simp [jet, hz]
  · simp [jet, zero_pow (show x - i ≠ 0 by omega), h.ne]

private lemma residual {n : ℕ} (hn : 2 ≤ n) (U : ℤ) (i : Fin 4) (j : Fin 7) :
    table n (U-1) i j = scale j * jet U (n-2 + (order (.inr i)).1.val)
      (abscissa n j) (ordinate j) (order (.inr i)).2 := by
  obtain ⟨h₀, h₁⟩ := row_formulas hn U 1 4 (by decide)
  obtain ⟨h₂, h₃⟩ := row_formulas hn U 2 40 (by decide)
  have e : U ^ (2 : Fin 3).val - 1 = (U-1)*(U-1+2) := by
    change U^2 - 1 = _
    ring
  rw [e] at h₂ h₃
  rw [show U ^ (1 : Fin 3).val - 1 = U - 1 by simp] at h₀ h₁
  have d : n-1 = n-2+1 := by omega
  rw [d] at h₁ h₃
  fin_cases i
  · exact h₀ j
  · exact h₁ j
  · exact h₂ j
  · exact h₃ j

private lemma realize {n : ℕ} (hn : 2 ≤ n) (U : ℤ) (f : Fin 4 → Fin 7) :
    ∃ x z : Top → ℕ, emultiplicity (2 : ℤ)
      (Matrix.of fun i j : Top => jet U (n - 2 + i.1.val) (x j) (z j) i.2).det =
      emultiplicity (2 : ℤ) (minor n (U-1) f) := by
  let x : Top → ℕ := Sum.elim (fun i : Fin 2 => n - 2 + i.val)
    (abscissa n ∘ f) ∘ order.symm
  let z : Top → ℕ := Sum.elim (fun _ : Fin 2 => 0) (ordinate ∘ f) ∘ order.symm
  let M := Matrix.of fun i j : Top => jet U (n-2 + i.1.val) (x j) (z j) i.2
  let N := M.submatrix order order
  let A := N.submatrix Sum.inr Sum.inr
  have top (i : Fin 2) : order (.inl i) = (i,0) := by fin_cases i <;> rfl
  have hN : N = fromBlocks 1 0 (N.submatrix Sum.inr Sum.inl) A := by
    ext (i | i) (j | j)
    · simp only [N, M, x, z, submatrix_apply, of_apply, Function.comp_apply, Equiv.symm_apply_apply]
      simp [top, at_zero, Matrix.one_apply, Fin.ext_iff]
    · simp [N, M, x, z, top, at_zero]
      generalize f j = k
      fin_cases k <;> simp [abscissa, ordinate] <;> omega
    · rfl
    · rfl
  have hA : (table n (U-1)).submatrix id f =
      Matrix.of fun i j => scale (f j) * A i j := by
    ext i j
    simp [A, N, M, x, z, residual hn]
  have hs (j : Fin 4) : emultiplicity (2 : ℤ) (scale (f j)) = 0 := by
    generalize f j = k
    fin_cases k <;> apply emultiplicity_eq_zero.mpr <;> decide
  refine ⟨x, z, ?_⟩
  change emultiplicity (2 : ℤ) M.det = _
  rw [← det_submatrix_equiv_self order]
  change emultiplicity (2 : ℤ) N.det = _
  rw [hN, det_fromBlocks_zero₁₂, det_one, one_mul,
    minor, hA, det_mul_row, Fin.prod_univ_four]
  simp only [emultiplicity_mul Int.prime_two, hs, zero_add]

/- For even n either the first choice attains the gain or the baseline
already suffices. For odd n one of the two neighbors has depth one. -/
private lemma selection {n V : ℕ} (hn : 2 ≤ n) (hv : 4 ≤ V) :
    12 + 2 * ν n + ν (n - 1) + ν (n + 1) + 2 * V + gain n (V-3) ≤ 2 * (3 * V + 1) ∨
    10 + 2 * ν n + ν (n - 1) + 3 * V + gain n (V-3) ≤ 2 * (3 * V + 1) ∨
    10 + 2 * ν n + ν (n + 1) + 3 * V + gain n (V-3) ≤ 2 * (3 * V + 1) ∨
    gain n (V-3) = 0 := by
  unfold gain
  rw [if_neg (by omega : V - 3 ≠ 0), if_neg (by omega : n ≠ 1)]
  rcases neighbors hn with ⟨he, _, _, _⟩ | ⟨he, _, _⟩
  · rw [if_pos he]
    omega
  · rw [if_neg he]
    omega

private lemma depths {V : ℕ} {t : ℤ} (hv : 4 ≤ V)
    (ht : emultiplicity (2 : ℤ) t = (V : ℕ∞)) :
    emultiplicity (2 : ℤ) (t + 1) = ((0 : ℕ) : ℕ∞) ∧
    emultiplicity (2 : ℤ) (t + 2) = ((1 : ℕ) : ℕ∞) ∧
    emultiplicity (2 : ℤ) (t^2 - 3436*t + 3124) = ((2 : ℕ) : ℕ∞) := by
  have h : (16 : ℤ) ∣ t := (pow_dvd_pow (2 : ℤ) hv).trans (emultiplicity_eq_coe.mp ht).1
  have h' : (16 : ℤ) ∣ t^2 := dvd_pow h (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> rw [emultiplicity_eq_coe] <;> norm_num <;> omega

/-- Four possible choices of the six columns suffice to save the full frontier gain
relative to two separate three-node blocks. -/
theorem witness {n V : ℕ} {U : ℤ} (hn : 2 ≤ n) (hv : 4 ≤ V)
    (hu : emultiplicity (2 : ℤ) (U - 1) = (V : ℕ∞)) :
    ∃ x z : Top → ℕ, emultiplicity (2 : ℤ)
      (Matrix.of fun i j : Top => jet U (n - 2 + i.1.val) (x j) (z j) i.2).det +
        (gain n (V - 3) : ℕ∞) ≤ ((2 * (3 * V + 1) : ℕ) : ℕ∞) := by
  suffices ∃ f, emultiplicity (2 : ℤ) (minor n (U-1) f) + (gain n (V-3) : ℕ∞) ≤
      ((2 * (3 * V + 1) : ℕ) : ℕ∞) by
    obtain ⟨f, hf⟩ := this
    obtain ⟨x, z, hx⟩ := realize hn U f
    exact ⟨x, z, by rw [hx]; exact hf⟩
  have ha := depth_nat (show n ≠ 0 by omega)
  have hb := depth_nat (show n - 1 ≠ 0 by omega)
  have hc := depth_nat (show n + 1 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hb
  rw [Nat.cast_add, Nat.cast_one] at hc
  have h₀ : emultiplicity (2 : ℤ) 1024 = ((10 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
  have h₁ : emultiplicity (2 : ℤ) 23040 = ((9 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
  have h₂ : emultiplicity (2 : ℤ) 69120 = ((9 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
  obtain ⟨hu₁, hu₂, hp⟩ := depths hv hu
  obtain ⟨h₄₂, h₃₃, h₄₁, h₂₂⟩ := minors n (U-1)
  rcases selection hn hv with h | h | h | h
  case' inl =>
    refine ⟨![0,1,2,3], ?_⟩
    rw [h₄₂]
  case' inr.inl =>
    refine ⟨![0,2,3,4], ?_⟩
    rw [h₃₃]
  case' inr.inr.inl =>
    refine ⟨![0,1,2,5], ?_⟩
    rw [h₄₁]
  case' inr.inr.inr =>
    refine ⟨![2,3,5,6], ?_⟩
    rw [h₂₂]
  all_goals
    simp only [emultiplicity_neg, emultiplicity_mul Int.prime_two,
      emultiplicity_pow Int.prime_two, ha, hb, hc, h₀, h₁, h₂, hu, hu₁, hu₂, hp,
      ← ENat.coe_mul, ← ENat.coe_add, ENat.coe_le_coe]
    omega

end Max.Arithmetic.DyadicJet
