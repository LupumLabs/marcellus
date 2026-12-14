import Max.Arithmetic.DyadicFrontierReduction

/-! Integral Newton interpolation on a finite set of bivariate orders. -/

namespace Max.Arithmetic.DyadicFrontier

open Matrix Finset

set_option autoImplicit false

variable {I J : Type*} [Fintype I] [DecidableEq I]

private lemma dvd_det_of_span (d : ℤ) (v : J → I → ℤ)
    (h : ∀ f : I → J, d ∣ (Matrix.of fun i j => v (f j) i).det)
    (M : Matrix I I ℤ) (hm : ∀ j, M.col j ∈ Submodule.span ℤ (Set.range v)) :
    d ∣ M.det := by
  suffices ∀ s : Finset I, ∀ A : Matrix I I ℤ,
      (∀ j ∈ s, A.col j ∈ Submodule.span ℤ (Set.range v)) →
      (∀ j ∉ s, A.col j ∈ Set.range v) → d ∣ A.det from
    this univ M (fun j _ => hm j) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ hv
    choose f hf using fun j => hv j (notMem_empty _)
    rw [show A = Matrix.of (fun i j => v (f j) i) from
      Matrix.ext fun i j => (congrFun (hf j) i).symm]
    exact h _
  | @insert j s hj ih =>
    intro A hs hv
    have step (x) (hx : x ∈ Set.range v) : d ∣ (A.updateCol j x).det := by
      apply ih
      · intro k hk
        have e : k ≠ j := ne_of_mem_of_not_mem hk hj
        rw [show (A.updateCol j x).col k = A.col k from funext fun _ => updateCol_ne e]
        exact hs k (mem_insert_of_mem hk)
      · intro k hk
        by_cases e : k = j
        · subst k
          rw [show (A.updateCol j x).col j = x from funext fun _ => updateCol_self]
          exact hx
        rw [show (A.updateCol j x).col k = A.col k from funext fun _ => updateCol_ne e]
        exact hv k (by simp [e, hk])
    have lift (x) (hx : x ∈ Submodule.span ℤ (Set.range v)) :
        d ∣ (A.updateCol j x).det := by
      induction hx using Submodule.span_induction with
      | mem x hx => exact step x hx
      | zero =>
        rw [det_eq_zero_of_column_eq_zero j (by simp)]
        exact dvd_zero _
      | add x y _ _ h₁ h₂ => rw [det_updateCol_add]; exact dvd_add h₁ h₂
      | smul a x _ hx => rw [det_updateCol_smul]; exact dvd_mul_of_dvd_right hx _
    have h' := lift _ (hs j (mem_insert_self _ _))
    rwa [show A.updateCol j (A.col j) = A from updateCol_eq_self A j] at h'

variable [Fintype J]

def newton (p : J → ℕ × ℕ) (M : Matrix I J ℤ) (x z : ℕ) : I → ℤ :=
  ∑ j, ((x.choose (p j).1 : ℤ) * z.choose (p j).2) • M.col j

/-- No shape hypothesis on the orders. Each coefficient is recovered from
the evaluation at its order and coefficients of lower total order. -/
theorem newton_iff (p : J → ℕ × ℕ) (hp : Function.Injective p)
    (M : Matrix I J ℤ) (d : ℤ) :
    (∀ x z : I → ℕ, d ∣ (Matrix.of fun i j => newton p M (x j) (z j) i).det) ↔
    (∀ f : I → J, d ∣ (M.submatrix id f).det) := by
  classical
  let v : ℕ × ℕ → I → ℤ := fun a => newton p M a.1 a.2
  let S := Submodule.span ℤ (Set.range v)
  have col (j : J) : M.col j ∈ S := by
    induction j using WellFounded.induction (measure (fun i => (p i).1 + (p i).2)).wf with
    | h j ih =>
      have hv : newton p M (p j).1 (p j).2 ∈ S :=
        Submodule.subset_span ⟨p j, rfl⟩
      rw [newton, ← add_sum_erase _ _ (mem_univ j)] at hv
      simp only [Nat.choose_self, Nat.cast_one, one_mul, one_smul] at hv
      refine (S.add_mem_iff_left ?_).mp hv
      apply S.sum_mem
      intro k hk
      by_cases hx : (p j).1 < (p k).1
      · simp [Nat.choose_eq_zero_of_lt hx]
      by_cases hz : (p j).2 < (p k).2
      · simp [Nat.choose_eq_zero_of_lt hz]
      have hne := hp.ne (mem_erase.mp hk).1
      simp only [Ne, Prod.ext_iff] at hne
      apply S.smul_mem
      apply ih
      change (p k).1 + (p k).2 < (p j).1 + (p j).2
      omega
  constructor
  · intro h f
    exact dvd_det_of_span d v (fun g => h (fun j => (g j).1) (fun j => (g j).2))
      _ (fun j => col (f j))
  · intro h x z
    apply dvd_det_of_span d M.col h
    intro j
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
      ⟨fun k => ((x j).choose (p k).1 : ℤ) * (z j).choose (p k).2, rfl⟩

/-- Shifted falling powers in y remove three coefficients in the last row. -/
def sparse (n t : ℤ) : Matrix (Fin 3) (Fin 6) ℤ :=
  !![n*(n-1),  0,           t*(n-1),     0,           0,     0;
     -n*(n-1), 0,           0,           0,           2*t^2, 0;
     0,        n*(n^2-1),   t*(t-1)*(n-1), 2*t*n*(n-1), 0, 2*t^2*(n-1)]

theorem sparse_det (n t : ℤ) (g : Fin 3 → Fin 6) :
    ((sparse n t).submatrix id g).det = ((boundary n t).submatrix id g).det := by
  let a := (n-1)*(n-2)/2
  have ha : 2*a = (n-1)*(n-2) := by
    apply Int.mul_ediv_cancel'
    have h := Int.two_dvd_mul_add_one (n-2)
    rw [show n - 2 + 1 = n - 1 by omega, mul_comm] at h
    exact h
  let T : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,1,0; -(n^2-n+1), -a, 1]
  have e : sparse n t = T * boundary n t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sparse, T, Matrix.mul_apply, Fin.sum_univ_succ, boundary]
    · apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      linear_combination -n*(n-1) * ha - twice_corner n
    · ring
    · linear_combination t^2 * ha
  have he : (sparse n t).submatrix id g = T * (boundary n t).submatrix id g := by rw [e]; rfl
  rw [he, det_mul, show T.det = 1 by simp [T, det_fin_three], one_mul]

variable {n R : ℕ}

abbrev Rows (n : ℕ) := Interior n ⊕ Fin 3
abbrev Orders (n : ℕ) := Interior n ⊕ Fin 6

def order (n : ℕ) : Orders n → ℕ × ℕ
  | .inl (.inl i) => (i.val, 0)
  | .inl (.inr (.inl i)) => (i.val, 1)
  | .inl (.inr (.inr i)) => (i.val, 2)
  | .inr j => ![(n,0), (n+1,0), (n-1,1), (n,1), (n-2,2), (n-1,2)] j

theorem order_injective (hn : 2 ≤ n) : Function.Injective (order n) := by
  have right (i j : Fin 6) (h : order n (.inr i) = order n (.inr j)) : i = j := by
    fin_cases i <;> fin_cases j <;> simp [order] at h ⊢ <;> omega
  have ne (i : Interior n) (j : Fin 6) : order n (.inl i) ≠ order n (.inr j) := by
    rcases i with i | i | i <;> fin_cases j <;> simp [order] <;> omega
  rintro (i | i) (j | j) h
  · rcases i with i | i | i <;> rcases j with j | j | j <;> simp [order, Fin.ext_iff] at h ⊢ <;>
      exact h
  · exact (ne _ _ h).elim
  · exact (ne _ _ h.symm).elim
  · rw [right _ _ h]

def coefficients (n R : ℕ) : Matrix (Rows n) (Orders n) ℤ :=
  fromBlocks (diagonal (pivot R)) 0 0 (((n-2).factorial : ℤ) • sparse n (2^R))

theorem coefficients_iff (hn : 2 ≤ n) (k : ℕ) :
    (∀ x z : Rows n → ℕ, (2 : ℤ)^k ∣
      (Matrix.of fun i j => newton (order n) (coefficients n R) (x j) (z j) i).det) ↔
    k ≤ interiorDepth n R + 3 * ν (n-2).factorial + boundaryDepth n R := by
  rw [newton_iff _ (order_injective hn), ← reduced_iff (R := R) hn 0 k,
    reduced, coefficients, diagonal_iff, diagonal_iff]
  simp only [submatrix_smul, Pi.smul_apply, det_smul, sparse_det]

def fall (x i : ℕ) : ℤ := x.descFactorial i

def clean (n : ℕ) (t : ℤ) (x z : ℕ) : Rows n → ℤ
  | .inl (.inl i) => fall x i
  | .inl (.inr (.inl i)) => t * z * fall x i
  | .inl (.inr (.inr i)) => t^2 * z * (z-1) * fall x i
  | .inr j => ![fall x n + t * z * fall x (n-1),
      -fall x n + t^2 * z * (z-1) * fall x (n-2),
      fall x (n+1) + 2*t*z*fall x n +
        (t^2*z*(z-1) + t*(t-1)*z)*fall x (n-1)] j

theorem newton_clean (hn : 2 ≤ n) (R x z : ℕ) :
    newton (order n) (coefficients n R) x z = clean n (2^R) x z := by
  have hz : 2 * (z.choose 2 : ℤ) = z * ((z : ℤ) - 1) := by
    cases z with
    | zero => simp
    | succ z =>
      have h := Nat.descFactorial_eq_factorial_mul_choose (z+1) 2
      have h' := congrArg (Nat.cast : ℕ → ℤ) h
      rw [show Nat.factorial 2 = 2 by decide, Nat.descFactorial_succ,
        Nat.descFactorial_one, Nat.add_sub_cancel] at h'
      push_cast at h' ⊢
      linear_combination -h'
  funext i
  simp only [newton, Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col, Matrix.transpose_apply, coefficients]
  cases i with
  | inl i =>
    simp only [fromBlocks_apply₁₂, fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, sum_const_zero,
      add_zero, diagonal_apply, mul_ite]
    rcases i with i | i | i <;>
      simp [order, pivot, clean, fall, Nat.descFactorial_eq_factorial_mul_choose,
        pow_succ, mul_comm 2 R, pow_mul (2 : ℤ) R] <;> try ring1
    linear_combination (x.choose i : ℤ) * (i.val.factorial : ℤ) * (2^R)^2 * hz
  | inr i =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 m]
    simp only [fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, sum_const_zero, add_zero]
    fin_cases i <;>
      simp [fromBlocks_apply₂₂, Fin.sum_univ_succ, order, sparse, clean,
        -Nat.descFactorial_succ, fall, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
    · ring
    · linear_combination (x.choose m : ℤ) * (m.factorial : ℤ) * (2^R)^2 * hz
    · linear_combination (x.choose (m+1) : ℤ) * (m.factorial : ℤ) * (2^R)^2 *
        ((m : ℤ)+1) * hz

theorem clean_iff (hn : 2 ≤ n) (k : ℕ) :
    (∀ x z : Rows n → ℕ, (2 : ℤ)^k ∣
      (Matrix.of fun i j => clean n (2^R) (x j) (z j) i).det) ↔
    k ≤ interiorDepth n R + 3 * ν (n-2).factorial + boundaryDepth n R := by
  simpa only [newton_clean hn] using coefficients_iff (R := R) hn k

end Max.Arithmetic.DyadicFrontier
