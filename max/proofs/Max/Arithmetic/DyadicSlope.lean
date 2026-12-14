import Max.Arithmetic.DyadicTransport

/-! Affine changes of exponential nodes and the shallowest slope for two nodes. -/

namespace Max.Arithmetic.DyadicSlope

open InterpolationJetRank Finset

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Jets

variable {R : Type*} [CommRing R]

/-- Ordinary derivatives of monomials, with arbitrary weights independent of the degrees. -/
def jets (a : ι → R) (k : ι → ℕ) (w : ι → ι → R) (x : ι → ℕ) : Matrix ι ι R :=
  Matrix.of fun i j => (x j).descFactorial (k i) * a i ^ (x j - k i) * w i j

/-- Every surviving permutation matches each derivative to a sufficiently large degree.
This pays for all row factors even when the dilation is a nonunit or zero. -/
theorem det_dilate (a : ι → R) (k : ι → ℕ) (w : ι → ι → R) (x : ι → ℕ) (q : R) :
    (jets (fun i => q * a i) k w x).det =
      q ^ ((∑ j, x j) - ∑ i, k i) * (jets a k w x).det := by
  rw [Matrix.det_apply', Matrix.det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ j, k (σ j) ≤ x j
  · have e : ∏ j, jets (fun i => q * a i) k w x (σ j) j =
        ∏ j, (q ^ (x j - k (σ j)) * jets a k w x (σ j) j) := by
      refine prod_congr rfl fun j _ => ?_
      simp only [jets, Matrix.of_apply, mul_pow]
      ring
    rw [e, prod_mul_distrib, prod_pow_eq_pow_sum,
      sum_tsub_distrib _ (fun j _ => h j), Equiv.sum_comp σ k]
    ring
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have ez (b : ι → R) : ∏ i, jets b k w x (σ i) i = 0 := by
      apply prod_eq_zero (mem_univ j)
      simp [jets, Nat.descFactorial_eq_zero_iff_lt.mpr hj]
    rw [ez, ez]
    simp

private lemma translate (a b : R) (x k : ℕ) :
    (x.descFactorial k : R) * (a + b) ^ (x - k) =
      ∑ m ∈ range (x + 1),
        ((x.choose m : R) * b ^ (x - m)) * (m.descFactorial k * a ^ (m - k)) := by
  by_cases h : k ≤ x
  · rw [add_pow, mul_sum]
    conv_rhs =>
      rw [show x + 1 = k + (x - k + 1) by omega, sum_range_add,
        sum_eq_zero (fun m hm => by simp [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hm)]),
        zero_add]
    refine sum_congr rfl fun m _ => ?_
    have hc : (x.choose (k + m) : R) * (k + m).descFactorial k =
        x.descFactorial k * ((x - k).choose m : R) := by
      have he := Nat.choose_mul (n := x) (Nat.le_add_right k m)
      rw [Nat.add_sub_cancel_left] at he
      simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      rw [mul_left_comm, ← Nat.cast_mul, he, Nat.cast_mul]
      ring
    rw [Nat.add_sub_cancel_left, show x - (k + m) = x - k - m by omega]
    linear_combination -(b ^ (x - k - m) * a ^ m) * hc
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x < k), Nat.cast_zero, zero_mul]
    symm
    refine sum_eq_zero fun m hm => ?_
    have := mem_range.mp hm
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < k)]

/-- Integral affine changes preserve every common determinant divisor. The weights may
include additional coordinates, held fixed while the degrees vary independently. -/
theorem affine (a : ι → R) (k : ι → ℕ) (w : ι → ι → R) (q b D : R)
    (h : ∀ x, D ∣ (jets a k w x).det) (x : ι → ℕ) :
    D ∣ (jets (fun i => q * a i + b) k w x).det := by
  let c (j : ι) (m : ℕ) := ((x j).choose m : R) * b ^ (x j - m)
  have e : (jets (fun i => q * a i + b) k w x).det =
      ∑ m ∈ Fintype.piFinset (fun j => range (x j + 1)),
        (∏ j, c j (m j)) * (jets (fun i => q * a i) k w m).det := by
    simp only [Matrix.det_apply', jets, Matrix.of_apply, translate, sum_mul, prod_univ_sum,
      mul_sum]
    rw [sum_comm]
    simp only [c, prod_mul_distrib, mul_comm, mul_left_comm, mul_assoc]
  rw [e]
  refine dvd_sum fun m _ => dvd_mul_of_dvd_right ?_ _
  rw [det_dilate]
  exact dvd_mul_of_dvd_right (h m) _

end Jets

section Rows

variable {R : Type*} [CommRing R]

private lemma falling_succ (x n : ℕ) :
    (x.descFactorial (n + 1) : R) = ((x : R) - n) * x.descFactorial n := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt n x with h | h
  · rw [Nat.cast_sub h]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

private lemma dvd_of_rows {D : R} (M N : Matrix ι ι R)
    (h : D ∣ M.det) (hn : ∀ i, N i ∈ Submodule.span R (Set.range M)) : D ∣ N.det := by
  choose f hf using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (hn i)
  have he : Matrix.of f * M = N := by
    ext i j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      using congrFun (hf i) j
  rw [← he, Matrix.det_mul]
  exact dvd_mul_of_dvd_right h _

private lemma falling_iff (k : ι → ℕ) (w : ι → ι → R) (x : ι → ℕ)
    (hd : ∀ i n, n ≤ k i → ∃ j, k j = n ∧ w j = w i) (D : R) :
    D ∣ (Matrix.of fun i j => (x j : R) ^ k i * w i j).det ↔
    D ∣ (Matrix.of fun i j => ((x j).descFactorial (k i) : R) * w i j).det := by
  let F (i : ι) (m n : ℕ) : ι → R :=
    fun j => (x j : R) ^ m * (x j).descFactorial n * w i j
  have step (i : ι) (m n : ℕ) : F i m (n + 1) = F i (m + 1) n - (n : R) • F i m n := by
    funext j
    simp only [F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, falling_succ, pow_succ]
    ring
  constructor
  · intro h
    apply dvd_of_rows _ _ h
    intro i
    let S := Submodule.span R (Set.range (Matrix.of fun r j => (x j : R) ^ k r * w r j))
    have aux (m n : ℕ) (hmn : m + n ≤ k i) : F i m n ∈ S := by
      induction n generalizing m with
      | zero =>
        obtain ⟨r, hr, hw⟩ := hd i m hmn
        apply Submodule.subset_span
        exact ⟨r, by funext j; simp [F, hr, hw]⟩
      | succ n ih =>
        rw [step]
        exact S.sub_mem (ih _ (by omega)) (S.smul_mem _ (ih _ (by omega)))
    change (fun j => ((x j).descFactorial (k i) : R) * w i j) ∈ S
    simpa only [F, pow_zero, one_mul] using aux 0 (k i) (by omega)
  · intro h
    apply dvd_of_rows _ _ h
    intro i
    let S := Submodule.span R
      (Set.range (Matrix.of fun r j => ((x j).descFactorial (k r) : R) * w r j))
    have aux (m n : ℕ) (hmn : m + n ≤ k i) : F i m n ∈ S := by
      induction m generalizing n with
      | zero =>
        obtain ⟨r, hr, hw⟩ := hd i n (by omega)
        apply Submodule.subset_span
        exact ⟨r, by funext j; simp [F, hr, hw]⟩
      | succ m ih =>
        rw [← sub_add_cancel (F i (m + 1) n) ((n : R) • F i m n), ← step]
        exact S.add_mem (ih _ (by omega)) (S.smul_mem _ (ih _ (by omega)))
    change (fun j => (x j : R) ^ k i * w i j) ∈ S
    simpa only [F, Nat.descFactorial_zero, Nat.cast_one, mul_one]
      using aux (k i) 0 (by omega)

private lemma powers_iff_scaled_jets (a : ι → R) (k : ι → ℕ) (w : ι → ι → R) (D : R)
    (hd : ∀ i n, n ≤ k i → ∃ j, k j = n ∧ a j = a i ∧ w j = w i)
    (f : R → R) (u : ι → ℕ) :
    D ∣ (Matrix.of fun i j => (u j : R) ^ k i * (f (a i) ^ u j * w i j)).det ↔
    D ∣ (∏ i, f (a i) ^ k i) * (jets (fun i => f (a i)) k w u).det := by
  rw [falling_iff k (fun i j => f (a i) ^ u j * w i j) u (by
    intro i n hn
    obtain ⟨r, hr, he, hw⟩ := hd i n hn
    exact ⟨r, hr, by rw [he, hw]⟩), ← Matrix.det_mul_column]
  apply iff_of_eq
  apply congrArg (fun M : Matrix ι ι R => D ∣ M.det)
  ext i j
  simp only [Matrix.of_apply, jets]
  rcases le_or_gt (k i) (u j) with hij | hij
  · rw [show f (a i) ^ u j = f (a i) ^ k i * f (a i) ^ (u j - k i) by
      rw [← pow_add, Nat.add_sub_of_le hij]]
    ring
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hij]

/-- Transfer from ordinary powers to jets needs all lower orders at the same node,
with the same weights. Only the original nodes must be coprime to the divisor. -/
theorem affine_jets_of_powers (a : ι → R) (k : ι → ℕ) (w : ι → ι → R) (q b D : R)
    (ha : ∀ i, IsCoprime D (a i))
    (hd : ∀ i n, n ≤ k i → ∃ j, k j = n ∧ a j = a i ∧ w j = w i)
    (h : ∀ x : ι → ℕ, D ∣
      (Matrix.of fun i j => (x j : R) ^ k i * (a i ^ x j * w i j)).det)
    (x : ι → ℕ) :
    D ∣ (jets (fun i => q * a i + b) k w x).det := by
  apply affine a k w q b D _ x
  intro u
  have hc : IsCoprime D (∏ i, a i ^ k i) := IsCoprime.prod_right fun i _ => (ha i).pow_right
  exact hc.dvd_of_dvd_mul_left ((powers_iff_scaled_jets a k w D hd id u).mp (h u))

/-- After translating the jets, the row factors can be restored at arbitrary nodes. -/
theorem affine_powers (a : ι → R) (k : ι → ℕ) (w : ι → ι → R) (q b D : R)
    (ha : ∀ i, IsCoprime D (a i))
    (hd : ∀ i n, n ≤ k i → ∃ j, k j = n ∧ a j = a i ∧ w j = w i)
    (h : ∀ x : ι → ℕ, D ∣
      (Matrix.of fun i j => (x j : R) ^ k i * (a i ^ x j * w i j)).det)
    (x : ι → ℕ) :
    D ∣ (Matrix.of fun i j => (x j : R) ^ k i * ((q * a i + b) ^ x j * w i j)).det := by
  apply (powers_iff_scaled_jets a k w D hd (fun t => q * t + b) x).mpr
  exact dvd_mul_of_dvd_right (affine_jets_of_powers a k w q b D ha hd h x) _

end Rows

open DyadicEvaluation DyadicThresholdCertificates

variable {K : ℕ}

/-- At two nodes the affine map fixing 1 can reach any node whose gap is a multiple
of the original gap. The perturbation and both other coordinates can stay fixed. -/
theorem two_nodes {D g g' : ℤ} (hg : IsCoprime D g) (hgap : g - 1 ∣ g' - 1)
    (U : ℤ) (rows : ι → Row K 2) (hr : Function.Surjective rows) (y z : ι → ℕ)
    (h : ∀ x : ι → ℕ, D ∣ (Matrix.of fun i j =>
      entry g U (x j) (y j) (z j) (rows i)).det) (x : ι → ℕ) :
    D ∣ (Matrix.of fun i j => entry g' U (x j) (y j) (z j) (rows i)).det := by
  obtain ⟨q, hq⟩ := hgap
  let k := fun i => (rows i).2.1.val
  let a := fun i => g ^ (rows i).2.2.val
  let w := fun i j => (y j : ℤ) ^ (rows i).1.val * (U ^ z j) ^ (rows i).2.2.val
  have he (t : ℤ) (u : ι → ℕ) (i j : ι) :
      entry t U (u j) (y j) (z j) (rows i) =
        (u j : ℤ) ^ k i * ((t ^ (rows i).2.2.val) ^ u j * w i j) := by
    rw [entry, mul_pow, pow_right_comm t]
    unfold k w
    ring
  have hq' (i : ι) : g' ^ (rows i).2.2.val = q * a i + (1 - q) := by
    unfold a
    have hi := (rows i).2.2.isLt
    rcases show (rows i).2.2.val = 0 ∨ (rows i).2.2.val = 1 by omega with hi | hi
    · rw [hi, pow_zero, pow_zero]
      ring
    · rw [hi, pow_one, pow_one]
      linear_combination hq
  simp only [he, hq']
  apply affine_powers a k w q (1 - q) D (fun i => hg.pow_right) _ _ x
  · intro i n hn
    obtain ⟨r, hr'⟩ :=
      hr ⟨(rows i).1, ⟨n, lt_of_le_of_lt hn (rows i).2.1.isLt⟩, (rows i).2.2⟩
    exact ⟨r, by unfold k; rw [hr'], by unfold a; rw [hr'], by unfold w; rw [hr']⟩
  · intro u
    simpa only [he, a] using h u

/-- One shallow slope replaces the entire finite class list at every polynomial order
and precision. At depth three the list itself contains only the zero slope. -/
theorem shallowest {V T A B C : ℕ} (hv : 3 ≤ V)
    (hA : A ≡ 1 [MOD 8]) (hB : B ≡ 1 [MOD 8]) (hC : C ≡ 1 [MOD 2 ^ V])
    (rows : ι → Row K 2) (hr : Function.Bijective rows)
    (h : ∀ x y z : ι → ℕ, (2 : ℤ) ^ T ∣ (Matrix.of fun i j =>
      entry 9 (perturbation (V - 3)) (x j) (y j) (z j) (rows i)).det) (x y z : ι → ℕ) :
    (2 : ℤ) ^ T ∣ (Matrix.of fun i j =>
      DyadicTransport.entry A B C (x j) (y j) (z j) (rows i)).det := by
  apply DyadicTransport.transfer_at hv (le_max_left V T) (le_max_right V T) hA hB hC rows hr _ x y z
  intro d u v t
  have hc : IsCoprime (2 : ℤ) 9 := ⟨-4, 1, by decide⟩
  apply two_nodes hc.pow_left _ _ rows hr.2 v t (fun w => h w v t) u
  unfold slope
  split
  · rw [sub_self]
    exact dvd_zero _
  · rw [← geom_sum_mul (9 : ℤ)]
    exact dvd_mul_left _ _

/-- The one-slope test captures exactly the same determinant divisors as all common
natural bases. The reverse implication specializes to an admissible triple. -/
theorem shallowest_iff {V : ℕ} (hv : 3 ≤ V) (T : ℕ)
    (rows : ι → Row K 2) (hr : Function.Bijective rows) :
    (∀ A B C : ℕ, A ≡ 1 [MOD 8] → B ≡ 1 [MOD 8] → C ≡ 1 [MOD 2 ^ V] →
      ∀ x y z : ι → ℕ, (2 : ℤ) ^ T ∣ (Matrix.of fun i j =>
        DyadicTransport.entry A B C (x j) (y j) (z j) (rows i)).det) ↔
    (∀ x y z : ι → ℕ, (2 : ℤ) ^ T ∣ (Matrix.of fun i j =>
      entry 9 (perturbation (V - 3)) (x j) (y j) (z j) (rows i)).det) := by
  constructor
  · intro h x y z
    simpa [DyadicTransport.entry, entry, perturbation] using
      h 9 1 _ (by decide) (by decide) (DyadicTransport.perturbation_mod hv) x y z
  · exact fun h _ _ _ ha hb hc => shallowest hv ha hb hc rows hr h

/-- A fixed tuple can get worse. At these two columns the depths drop from five
to four, so the universal quantifier over the first coordinate is necessary. -/
theorem fixed_tuple :
    let m (g : ℤ) := Matrix.of fun i j : Fin 2 =>
      entry g 81 (if j = 0 then 0 else 6) 0 (if j = 0 then 1 else 0)
        (row (K := 1) (L := 2) 0 0 i ⟨by decide, i.isLt⟩)
    (m 9).det % 64 = 32 ∧ (m 81).det % 32 = 16 := by
  dsimp only
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  decide +kernel

/-- Already on the first three nodes, squaring is not a common affine change. -/
theorem three_nodes :
    ¬ ∃ q b : ℤ, ∀ i : Fin 3, (81 : ℤ) ^ i.val = q * 9 ^ i.val + b := by
  rintro ⟨q, b, h⟩
  have h₀ : 1 = q * 1 + b := h 0
  have h₁ : 81 = q * 9 + b := h 1
  have h₂ : 6561 = q * 81 + b := h 2
  omega

end Max.Arithmetic.DyadicSlope
