import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Bezout

/-! # Dimension in three additive variables

Split off the monomials independent of the third variable. The remaining
monomials correspond to all monomials one degree lower. The exact cubic
count yields a linear bound on the second mixed difference of dimensions.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDegree

open MvPolynomial Module

set_option autoImplicit false
noncomputable section

abbrev Point := Fin 3 → ℚ
abbrev Poly := MvPolynomial (Fin 3) ℚ
abbrev Low (n : ℕ) := restrictTotalDegree (Fin 3) ℚ n

def indices (n : ℕ) : Set (Fin 3 →₀ ℕ) := {s | (s.sum fun _ k => k) ≤ n}

theorem degree (s : Fin 3 →₀ ℕ) : (s.sum fun _ k => k) = s 0 + s 1 + s 2 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]

def triple (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

theorem mem {s : Fin 3 →₀ ℕ} {n : ℕ} : s ∈ indices n ↔ s 0 + s 1 + s 2 ≤ n := by
  simp [indices, degree]

theorem pair {s : Fin 2 →₀ ℕ} {n : ℕ} : s ∈ Triangle.indices n ↔ s 0 + s 1 ≤ n := by
  simp [Triangle.indices, Triangle.degree_pair]

def split (n : ℕ) : indices (n + 1) ≃ indices n ⊕ Triangle.indices (n + 1) where
  toFun x := if h : x.1 2 = 0 then
      .inr ⟨Triangle.pair (x.1 0) (x.1 1), by
        rw [pair, Triangle.pair_fst, Triangle.pair_snd]
        have := mem.mp x.2
        omega⟩
    else
      .inl ⟨triple (x.1 0) (x.1 1) (x.1 2 - 1), by
        have := mem.mp x.2
        simp [mem, triple]
        omega⟩
  invFun
    | .inl x => ⟨triple (x.1 0) (x.1 1) (x.1 2 + 1), by
        have := mem.mp x.2
        simp [mem, triple]
        omega⟩
    | .inr x => ⟨triple (x.1 0) (x.1 1) 0, by simpa [mem, triple] using pair.mp x.2⟩
  left_inv x := by
    dsimp only
    by_cases e : x.1 2 = 0
    · rw [dif_pos e]
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [triple, Triangle.pair, e]
    rw [dif_neg e]
    have h : x.1 2 - 1 + 1 = x.1 2 := by omega
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [triple, h]
  right_inv x := by
    rcases x with x | x
    · simp [triple, Subtype.ext_iff, Finsupp.ext_iff]
      intro i
      fin_cases i <;> simp
    simp [triple, Triangle.pair, Subtype.ext_iff, Finsupp.ext_iff]

theorem card (n : ℕ) : finrank ℚ (Low n) = Nat.card (indices n) :=
  finrank_eq_nat_card_basis (basisRestrictSupport ℚ (indices n))

theorem initial : finrank ℚ (Low 0) = 1 := by
  rw [card, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨0, by simp [mem]⟩⟩⟩
  have hx := mem.mp x.2
  have hy := mem.mp y.2
  apply Subtype.ext
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega

theorem step (n : ℕ) :
    finrank ℚ (Low (n + 1)) = finrank ℚ (Low n) + finrank ℚ (Triangle.Low (n + 1)) := by
  letI : Finite (indices n) :=
    Module.Finite.finite_basis (R := ℚ) (M := Low n) (basisRestrictSupport ℚ (indices n))
  letI : Finite (Triangle.indices (n + 1)) :=
    Module.Finite.finite_basis (R := ℚ) (M := Triangle.Low (n + 1))
      (basisRestrictSupport ℚ (Triangle.indices (n + 1)))
  have ht : finrank ℚ (Triangle.Low (n + 1)) = Nat.card (Triangle.indices (n + 1)) :=
    finrank_eq_nat_card_basis (basisRestrictSupport ℚ (Triangle.indices (n + 1)))
  rw [card, card, ht, Nat.card_congr (split n), Nat.card_sum]

theorem dimension (n : ℕ) :
    6 * finrank ℚ (Low n) = (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => rw [initial]
  | succ n ih =>
    rw [step]
    linarith only [ih, Triangle.dimension (n + 1)]

theorem mixed (n d e : ℕ) :
    finrank ℚ (Low (n + d + e)) + finrank ℚ (Low n) ≤
      finrank ℚ (Low (n + d)) + finrank ℚ (Low (n + e)) + d * e * (n + d + e + 2) := by
  linarith only [dimension n, dimension (n + d), dimension (n + e),
    dimension (n + d + e), Nat.zero_le (d * e * (d + e))]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDegree
