import Max.Arithmetic.DyadicJetPair
import Mathlib.Data.Nat.Choose.Sum

/-! Binomial translations on raw evaluation columns. -/

namespace Max.Arithmetic.DyadicJetPair

open DyadicBlock DyadicExchange Matrix Finset

set_option autoImplicit false

def t (n : ℕ) (g : ℤ) : Matrix (Index n) (Index n) ℤ :=
  Matrix.of fun i j => if j.2 = i.2 then i.1.val.choose j.1.val * g ^ i.2.val else 0

private def X (n : ℕ) (g : ℤ) : Matrix (PairIndex n) (PairIndex n) ℤ :=
  Matrix.of fun i j => if j.2 = i.2 then i.1.val.choose j.1.val * g ^ i.2.2.val else 0

private def Y (n : ℕ) (g : ℤ) : Matrix (PairIndex n) (PairIndex n) ℤ :=
  Matrix.of fun i j => if j.1 = i.1 then t n g i.2 j.2 else 0

def F (n : ℕ) (g : ℤ) : Matrix (PairIndex n) (PairIndex n) ℤ :=
  X n g + Y n g

private lemma translate {n : ℕ} (i : Fin n) (x : ℕ) :
    ∑ k : Fin n, (i.val.choose k.val : ℤ) * (x : ℤ) ^ k.val =
      ((x : ℤ) + 1) ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (i.val.choose k : ℤ) * (x : ℤ) ^ k), add_pow]
  simp only [one_pow, mul_one]
  simp only [mul_comm ((x : ℤ) ^ _)]
  symm
  apply sum_subset (range_mono i.isLt)
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), Nat.cast_zero, zero_mul]

theorem t_col (n : ℕ) (g U : ℤ) (x z : ℕ) :
    t n g *ᵥ col n g U x z = col n g U (x+1) z := by
  ext ⟨i, l⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [t, col, ite_mul, unit, pow_succ, mul_pow]
  rw [← translate i x, sum_mul]
  apply sum_congr rfl
  intros
  ring

private lemma X_pair (n : ℕ) (g U : ℤ) (x y z : ℕ) :
    X n g *ᵥ pair n g U x y z = pair n g U (x+1) y z := by
  ext ⟨i, j, l⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [X, pair, ite_mul, unit, pow_add, mul_pow]
  rw [← translate i x, sum_mul, sum_mul]
  apply sum_congr rfl
  intros
  ring

private lemma Y_pair (n : ℕ) (g U : ℤ) (x y z : ℕ) :
    Y n g *ᵥ pair n g U x y z = pair n g U x (y+1) z := by
  ext ⟨i, j, l⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Y, t, pair, ite_mul, unit, pow_add, mul_pow, Fintype.sum_prod_type]
  rw [← translate j y, mul_sum, sum_mul]
  apply sum_congr rfl
  intros
  ring

theorem F_pair (n : ℕ) (g U : ℤ) (x y z : ℕ) :
    F n g *ᵥ pair n g U x y z = pair n g U (x+1) y z + pair n g U x (y+1) z := by
  rw [F, add_mulVec, X_pair, Y_pair]

private lemma det_by_degree {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (d : I → ℕ)
    (h : ∀ i j, M i j ≠ 0 → i = j ∨ d j < d i) :
    M.det = ∏ i, M i i := by
  rw [det_apply', sum_eq_single_of_mem (1 : Equiv.Perm I) (mem_univ _)]
  · simp
  intro σ _ hs
  suffices (∏ i, M (σ i) i) = 0 by rw [this, mul_zero]
  by_contra hp
  have step (i : I) : σ i = i ∨ d i < d (σ i) :=
    h _ _ ((prod_ne_zero_iff.mp hp) i (mem_univ _))
  have lt : ∑ i, d i < ∑ i, d (σ i) := by
    apply sum_lt_sum
    · intro i _
      rcases step i with hi | hi
      · rw [hi]
      · exact hi.le
    · by_contra! hn
      exact hs (Equiv.ext fun i => (step i).resolve_right (not_lt.mpr (hn i (mem_univ _))))
  exact lt.ne (Equiv.sum_comp σ d).symm

theorem odd_t_det (n : ℕ) {g : ℤ} (hg : Odd g) : Odd (t n g).det := by
  rw [det_by_degree _ (fun i => i.1.val)]
  · apply prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    intro i _
    simpa [t] using (hg.pow (n := i.2.val))
  rintro ⟨i, l⟩ ⟨j, m⟩ h
  by_cases e : m = l
  · subst m
    rcases lt_trichotomy j.val i.val with hj | hj | hj
    · exact Or.inr hj
    · exact Or.inl (Prod.ext (Fin.ext hj.symm) rfl)
    · simp [t, Nat.choose_eq_zero_of_lt hj] at h
  · simp [t, e] at h

private lemma det_F (n : ℕ) (g : ℤ) :
    (F n g).det = ∏ i : PairIndex n, 2 * g ^ i.2.2.val := by
  rw [det_by_degree _ (fun i => i.1.val + i.2.1.val)]
  · simp [F, X, Y, t, two_mul]
  rintro ⟨i, j, l⟩ ⟨a, b, m⟩
  contrapose!
  rintro ⟨hne, hle⟩
  simp only [Ne, Prod.mk.injEq] at hne
  change a.val + b.val ≥ i.val + j.val at hle
  rw [F, Matrix.add_apply]
  have hx : X n g (i, j, l) (a, b, m) = 0 := by
    by_cases e : (b, m) = (j, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have ea : i.val < a.val := by omega
      simp [X, Nat.choose_eq_zero_of_lt ea]
    · simp only [X, of_apply, if_neg e]
  rw [hx, zero_add]
  by_cases e : a = i ∧ m = l
  · obtain ⟨rfl, rfl⟩ := e
    have eb : j.val < b.val := by omega
    simp [Y, t, Nat.choose_eq_zero_of_lt eb]
  · simp [Y, t]
    exact fun ha hm => (e ⟨ha, hm⟩).elim

theorem depth_F_det (n : ℕ) {g : ℤ} (hg : Odd g) :
    depth (F n g).det = (↑(3 * n ^ 2 : ℕ) : ℕ∞) := by
  rw [det_F, prod_mul_distrib, prod_const, card_univ, depth_iff]
  have hc : Fintype.card (PairIndex n) = 3 * n ^ 2 := by
    simp [PairIndex]
    ring
  rw [hc]
  refine ⟨_, ?_, rfl⟩
  exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun _ _ => hg.pow)

end Max.Arithmetic.DyadicJetPair
