import Max.Arithmetic.DyadicFrontierNewton

/-!. From the polynomial congruence domain to the three-row frontier. -/

namespace Max.Arithmetic.DyadicFrontier

open Matrix

set_option autoImplicit false

variable {I : Type*} {n R : ℕ}

private lemma fall_succ (x i : ℕ) :
    fall x (i+1) = ((x : ℤ) - i) * fall x i := by
  rw [fall, fall, Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt i x with h | h
  · rw [Nat.cast_sub h]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

private lemma falling (S : Submodule ℤ (I → ℤ)) (n : ℕ) (x : I → ℕ) (w : I → ℤ) :
    (∀ i < n, (fun j => (x j : ℤ)^i * w j) ∈ S) ↔
    (∀ i < n, (fun j => fall (x j) i * w j) ∈ S) := by
  let f (a b : ℕ) := fun j => (x j : ℤ)^a * fall (x j) b * w j
  have e (a b) : f a (b+1) = f (a+1) b - (b : ℤ) • f a b := by
    funext j
    simp only [f, fall_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring
  constructor
  · intro h i hi
    have all (a b) (hab : a + b < n) : f a b ∈ S := by
      induction b generalizing a with
      | zero => simpa [f, fall] using h a hab
      | succ b ih =>
        rw [e]
        exact S.sub_mem (ih _ (by omega)) (S.smul_mem _ (ih _ (by omega)))
    simpa [f] using all 0 i (by omega)
  · intro h i hi
    have all (a b) (hab : a + b < n) : f a b ∈ S := by
      induction a generalizing b with
      | zero => simpa [f] using h b (by omega)
      | succ a ih =>
        rw [← sub_add_cancel (f (a+1) b) ((b : ℤ) • f a b), ← e]
        exact S.add_mem (ih _ (by omega)) (S.smul_mem _ (ih _ (by omega)))
    simpa [f, fall] using all i 0 hi

private lemma shifted (S : Submodule ℤ (I → ℤ)) (n : ℕ) (x : I → ℕ) (y : I → ℤ) :
    (∀ i : Fin n × Fin 3, (fun j => (x j : ℤ)^i.1.val * y j ^ i.2.val) ∈ S) ↔
    (∀ i < n, (fun j => fall (x j) i) ∈ S ∧
      (fun j => fall (x j) i * (y j - i)) ∈ S ∧
      (fun j => fall (x j) i * (y j - i) * (y j - i - 1)) ∈ S) := by
  have e : (∀ i : Fin n × Fin 3, (fun j => (x j : ℤ)^i.1.val * y j ^ i.2.val) ∈ S) ↔
      (∀ i < n, ∀ l : Fin 3, (fun j => fall (x j) i * y j ^ l.val) ∈ S) := by
    constructor
    · intro h i hi l
      exact (falling S n x (fun j => y j ^ l.val)).mp (fun a ha => h (⟨a, ha⟩, l)) i hi
    · intro h i
      exact (falling S n x (fun j => y j ^ i.2.val)).mpr (fun a ha => h a ha _) _ i.1.isLt
  rw [e]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  let f := fun j => fall (x j) i
  let g := fun j => f j * y j
  let q := fun j => f j * y j ^ 2
  have h₁ : (fun j => fall (x j) i * (y j - i)) = g - (i : ℤ) • f := by
    funext j; simp only [g, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h₂ : (fun j => fall (x j) i * (y j - i) * (y j - i - 1)) =
      q - (2*(i : ℤ)+1) • g + ((i : ℤ)*(i+1)) • f := by
    funext j; simp only [q, g, f, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h₁, h₂]
  constructor
  · intro h
    have hf : f ∈ S := by simpa [f] using h 0
    have hg : g ∈ S := by simpa [f, g] using h 1
    have hq : q ∈ S := h 2
    exact ⟨hf, S.sub_mem hg (S.smul_mem _ hf),
      S.add_mem (S.sub_mem hq (S.smul_mem _ hg)) (S.smul_mem _ hf)⟩
  · rintro ⟨hf, hg, hq⟩ l
    rw [S.sub_mem_iff_left (S.smul_mem _ hf)] at hg
    rw [S.add_mem_iff_left (S.smul_mem _ hf), S.sub_mem_iff_left (S.smul_mem _ hg)] at hq
    fin_cases l
    · simpa using hf
    · simpa [g, f] using hg
    · exact hq

private lemma clean_rows (S : Submodule ℤ (I → ℤ)) (hn : 2 ≤ n) (x z : I → ℕ) (t : ℤ) :
    (∀ i : Fin n × Fin 3,
      (fun j => (x j : ℤ)^i.1.val * ((x j : ℤ) + t * z j)^i.2.val) ∈ S) ↔
    (∀ i : Rows n, (fun j => clean n t (x j) (z j) i) ∈ S) := by
  rw [shifted S n x (fun j => (x j : ℤ) + t * z j)]
  let H := fun (i : ℕ) j => fall (x j) i
  let P := fun (i : ℕ) j => t * z j * H i j
  let Q := fun (i : ℕ) j => t^2 * z j * (z j - 1) * H i j
  let Y := fun i j => H i j * ((x j : ℤ) + t*z j - i)
  let Z := fun i j => Y i j * ((x j : ℤ) + t*z j - i - 1)
  have y (i) : Y i = P i + H (i+1) := by
    funext j; simp only [Y, H, P, Pi.add_apply, fall_succ]; ring
  have z' (i) : Z i = Q i + (t-1) • P i + (2 : ℤ) • P (i+1) + H (i+2) := by
    funext j
    simp only [Z, Y, P, Q, H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fall_succ,
      Nat.cast_add, Nat.cast_one]
    ring
  let A := fun j => clean n t (x j) (z j) (.inr 0)
  let B := fun j => clean n t (x j) (z j) (.inr 1)
  let C := fun j => clean n t (x j) (z j) (.inr 2)
  have a : A = Y (n-1) := by
    rw [y, Nat.sub_add_cancel (by omega)]
    funext j; simp [A, clean, P, H, add_comm]
  have b : B = Z (n-2) - (t-1) • P (n-2) - (2 : ℤ) • Y (n-1) := by
    rw [z', y, Nat.sub_add_cancel hn, Nat.sub_add_cancel (by omega),
      show n - 2 + 1 = n - 1 by omega]
    funext j
    simp [B, clean, P, H, Q]
    ring
  have c : C = Z (n-1) := by
    rw [z', Nat.sub_add_cancel (by omega), show n - 1 + 2 = n + 1 by omega]
    funext j
    simp [C, clean, P, H, Q]
    ring
  have q (i : ℕ) (hp : P i ∈ S) (hp' : P (i+1) ∈ S) (hh : H (i+2) ∈ S) :
      Z i ∈ S ↔ Q i ∈ S := by
    rw [z', S.add_mem_iff_left hh, S.add_mem_iff_left (S.smul_mem _ hp'),
      S.add_mem_iff_left (S.smul_mem _ hp)]
  change (∀ i < n, H i ∈ S ∧ Y i ∈ S ∧ Z i ∈ S) ↔ _
  constructor
  · intro h
    have p (i : ℕ) (hi : i < n-1) : P i ∈ S := by
      rw [← S.add_mem_iff_left (h (i+1) (by omega)).1, ← y]
      exact (h i (by omega)).2.1
    rintro ((i | i | i) | j)
    · exact (h _ i.isLt).1
    · exact p _ i.isLt
    · exact (q _ (p _ (by omega)) (p _ (by omega)) (h _ (by omega)).1).mp
        (h i (by omega)).2.2
    · fin_cases j
      · change A ∈ S
        rw [a]
        exact (h _ (by omega)).2.1
      · change B ∈ S
        rw [b]
        exact S.sub_mem (S.sub_mem (h _ (by omega)).2.2 (S.smul_mem _ (p _ (by omega))))
          (S.smul_mem _ (h _ (by omega)).2.1)
      · change C ∈ S
        rw [c]
        exact (h _ (by omega)).2.2
  · intro h
    have hh (i : ℕ) (hi : i < n) : H i ∈ S := h (.inl (.inl ⟨i, hi⟩))
    have hp (i : ℕ) (hi : i < n-1) : P i ∈ S := h (.inl (.inr (.inl ⟨i, hi⟩)))
    have ha : A ∈ S := h (.inr 0)
    have hb : B ∈ S := h (.inr 1)
    have hc : C ∈ S := h (.inr 2)
    rw [a] at ha
    rw [b, S.sub_mem_iff_left (S.smul_mem _ ha),
      S.sub_mem_iff_left (S.smul_mem _ (hp _ (by omega)))] at hb
    rw [c] at hc
    intro i hi
    refine ⟨hh _ hi, ?_, ?_⟩
    · by_cases he : i = n-1
      · rwa [he]
      rw [y]
      exact S.add_mem (hp _ (by omega)) (hh _ (by omega))
    · rcases show i = n-1 ∨ i = n-2 ∨ i < n-2 by omega with rfl | rfl | hl
      · exact hc
      · exact hb
      · exact (q i (hp _ (by omega)) (hp _ (by omega)) (hh _ (by omega))).mpr
          (h (.inl (.inr (.inr ⟨i, hl⟩))))

private lemma dvd_rows [Fintype I] [DecidableEq I] (d : ℤ) (M N : Matrix I I ℤ)
    (h : d ∣ M.det) (hn : ∀ i, N i ∈ Submodule.span ℤ (Set.range M)) : d ∣ N.det := by
  choose f hf using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hn i)
  have he : Matrix.of f * M = N := by
    ext i j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      using congrFun (hf i) j
  rw [← he, Matrix.det_mul]
  exact dvd_mul_of_dvd_right h _

private lemma dvd_iff_rows {J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J)
    (M : Matrix J J ℤ) (N : Matrix I I ℤ) (d : ℤ)
    (h : ∀ S : Submodule ℤ (I → ℤ), (∀ i, (fun j => M i (e j)) ∈ S) ↔ (∀ i, (fun j => N i j) ∈ S)) :
    d ∣ M.det ↔ d ∣ N.det := by
  rw [← det_submatrix_equiv_self e M]
  constructor
  · intro hd
    apply dvd_rows _ _ _ hd
    apply (h _).mp
    exact fun i => Submodule.subset_span ⟨e.symm i, by funext j; simp⟩
  · intro hd
    apply dvd_rows _ _ _ hd
    intro i
    exact (h (Submodule.span ℤ (Set.range N))).mpr (fun j => Submodule.subset_span ⟨j, rfl⟩) (e i)

/-- Every natural polynomial tuple, with no restriction on the size of the coordinates. -/
theorem polynomial_iff (hn : 2 ≤ n) (k : ℕ) :
    (∀ x z : Fin n × Fin 3 → ℕ, (2 : ℤ)^k ∣ (Matrix.of fun i j : Fin n × Fin 3 =>
      (x j : ℤ)^i.1.val * ((x j : ℤ) + (2 : ℤ)^R * z j)^i.2.val).det) ↔
    k ≤ interiorDepth n R + 3 * ν (n-2).factorial + boundaryDepth n R := by
  let e : Rows n ≃ Fin n × Fin 3 := Fintype.equivOfCardEq (by
    simp only [Rows, Interior, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  have step (x z : Fin n × Fin 3 → ℕ) :
      (2 : ℤ)^k ∣ (Matrix.of fun i j : Fin n × Fin 3 =>
        (x j : ℤ)^i.1.val * ((x j : ℤ) + (2 : ℤ)^R * z j)^i.2.val).det ↔
      (2 : ℤ)^k ∣ (Matrix.of fun i j => clean n (2^R) (x (e j)) (z (e j)) i).det :=
    dvd_iff_rows e _ _ _ (fun S => by simpa only [Function.comp_apply, Matrix.of_apply] using clean_rows S hn (x ∘ e) (z ∘ e) (2^R))
  rw [← clean_iff (R := R) hn k]
  constructor
  · intro h x z
    simpa using (step _ _).mp (h (x ∘ e.symm) (z ∘ e.symm))
  · exact fun h x z => (step x z).mpr (h _ _)

private lemma translate (S : Submodule ℤ (I → ℤ)) (n : ℕ) (x : I → ℕ) (y : I → ℤ) (r : ℤ) :
    (∀ i : Fin n × Fin 3,
      (fun j => (x j : ℤ)^i.1.val * (1 + r * y j)^i.2.val) ∈ S) ↔
    (∀ i : Fin n × Fin 3,
      (fun j => r^i.2.val * ((x j : ℤ)^i.1.val * y j ^ i.2.val)) ∈ S) := by
  rw [Prod.forall, Prod.forall]
  refine forall_congr' fun a => ?_
  let F (i : Fin 3) := fun j => r^i.val * ((x j : ℤ)^a.val * y j ^ i.val)
  let G (i : Fin 3) := fun j => (x j : ℤ)^a.val * (1 + r * y j)^i.val
  have e₀ : G 0 = F 0 := by funext j; simp [G, F]
  have e₁ : G 1 = F 1 + F 0 := by funext j; simp [G, F]; ring
  have e₂ : G 2 = F 2 + (2 : ℤ) • F 1 + F 0 := by funext j; simp [G, F]; ring
  change (∀ i, G i ∈ S) ↔ (∀ i, F i ∈ S)
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    rw [e₀] at h₀
    rw [e₁, S.add_mem_iff_left h₀] at h₁
    rw [e₂, S.add_mem_iff_left h₀, S.add_mem_iff_left (S.smul_mem _ h₁)] at h₂
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · intro h i
    fin_cases i
    · exact e₀.symm ▸ h 0
    · exact e₁.symm ▸ S.add_mem (h 1) (h 0)
    · exact e₂.symm ▸ S.add_mem (S.add_mem (h 2) (S.smul_mem _ (h 1))) (h 0)

/-- Extracting the ordinate factor is integral even when r is even. -/
theorem affine_factor (x : Fin n × Fin 3 → ℕ) (y : Fin n × Fin 3 → ℤ) (r d : ℤ) :
    d ∣ (Matrix.of fun i j : Fin n × Fin 3 =>
      (x j : ℤ)^i.1.val * (1 + r * y j)^i.2.val).det ↔
    d ∣ r^(3*n) * (Matrix.of fun i j : Fin n × Fin 3 =>
      (x j : ℤ)^i.1.val * y j ^ i.2.val).det := by
  have e : (∏ i : Fin n × Fin 3, r^i.2.val) = r^(3*n) := by
    rw [Fintype.prod_prod_type]
    simp [Fin.prod_univ_succ, pow_mul, ← pow_succ']
  rw [← e, ← det_mul_column]
  apply dvd_iff_rows (Equiv.refl _)
  intro S
  simpa only [Equiv.refl_apply, Matrix.of_apply] using translate S n x y r

/-- Exact block threshold on the affine congruence domain, including R = 0. -/
theorem affine_iff (hn : 2 ≤ n) {r : ℤ} {s : ℕ} (hs : emultiplicity (2 : ℤ) r = (s : ℕ∞))
    (k : ℕ) :
    (∀ x z : Fin n × Fin 3 → ℕ, (2 : ℤ)^k ∣ (Matrix.of fun i j : Fin n × Fin 3 =>
      (x j : ℤ)^i.1.val * (1 + r * ((x j : ℤ) + (2 : ℤ)^R * z j))^i.2.val).det) ↔
    k + gain n R ≤ constantDepth n (s + R) := by
  have h : emultiplicity (2 : ℤ) (r^(3*n)) = ((3*s*n : ℕ) : ℕ∞) := by
    rw [emultiplicity_pow Int.prime_two, hs, ← ENat.coe_mul, mul_right_comm]
  simp only [affine_factor, scale_iff h]
  rw [polynomial_iff (R := R) hn, Nat.sub_le_iff_le_add', ← accounting (R := R) hn s]
  omega

end Max.Arithmetic.DyadicFrontier
