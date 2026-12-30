import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Dominant
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Duo.Mixed

/-! # Every size of the second charge up to the first

Inside the gap the two strong charges compete. Below the gap the first
one dominates and the second is one more weak site. At a common bound
the two classes overlap only where the lower bound on the second charge
is attained. `range_positive` stops at half the first charge.
`wide_positive` stops at the first charge divided by 1 + 1/M.
`ratio_positive` reaches the first charge. It asks for clearance of the
zero for opposite signs only when that zero is within twice the bound of
the first strong site.
-/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Annulus

set_option autoImplicit false
noncomputable section

open Finset

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ}

/-- Without the lower bound on the second charge the configuration is
of one of the two kinds, at the same bound. -/
theorem duo_or_dominant (large : 4 ≤ M) (size : (n : ℝ) ≤ M)
    (sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) (diam : ∀ i j, dist (p i) (p j) ≤ M)
    (distinct : a ≠ b) (active : q b ≠ 0) (upper : 2 * |q b| ≤ |q a|)
    (weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M ≤ dist (p i) (Duo.zero p q a b s)) :
    Duo p q a b M ∨ Dominant p q a M := by
  by_cases lower : |q a| ≤ M^24 * |q b|
  · exact Or.inl ⟨large, size, sep, diam, distinct, active, upper, lower, weak, clear⟩
  have leading : q a ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by linarith only [abs_pos.mpr active]) upper)
  refine Or.inr ⟨large, size, sep, diam, leading, fun i ia => ?_⟩
  by_cases ib : i = b
  · exact ib ▸ (not_le.mp lower).le
  have grow : M^24 ≤ M^48 := pow_le_pow_right₀ (by linarith only [large]) (by norm_num)
  exact (mul_le_mul_of_nonneg_right grow (abs_nonneg _)).trans (weak i ia ib)

/-- Strict positivity for every active second charge of at most half the first. -/
theorem range_positive (gp : General p) (four : 4 ≤ n) (large : 4 ≤ M) (size : (n : ℝ) ≤ M)
    (sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) (diam : ∀ i j, dist (p i) (p j) ≤ M)
    (distinct : a ≠ b) (upper : 2 * |q b| ≤ |q a|)
    (weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M ≤ dist (p i) (Duo.zero p q a b s))
    (hq : ∀ i, q i ≠ 0) (full : Full p (fun i => (q i : ℂ)))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    0 < nonrealMass p q e (univ.erase k) y := by
  rcases duo_or_dominant large size sep diam distinct (hq b) upper weak clear with h | h
  · exact duo_positive gp four h hq full e k y
  · exact dominant_positive gp four h hq full e k y

/-- With the factor 1 + 1/M between the two strengths and without the lower
bound on the second charge, the configuration is in the wide class at both
relative signs or has a dominant label, at the same bound. -/
theorem peer_or_dominant (large : 4 ≤ M) (size : (n : ℝ) ≤ M)
    (sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) (diam : ∀ i j, dist (p i) (p j) ≤ M)
    (distinct : a ≠ b) (active : q b ≠ 0) (apart : (1 + 1/M) * |q b| ≤ |q a|)
    (weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M ≤ dist (p i) (Duo.zero p q a b s)) :
    (∀ s, Duo.Peer p q a b M s) ∨ Dominant p q a M := by
  have hm : 0 < M := by linarith only [large]
  have upper : |q b| ≤ |q a| := by
    have grow : 0 ≤ 1/M * |q b| := by positivity
    linarith only [apart, grow]
  by_cases lower : |q a| ≤ M^24 * |q b|
  · exact Or.inl (Duo.Wide.peer ⟨large, size, sep, diam, distinct, active, upper, lower, weak⟩
      apart clear)
  have leading : q a ≠ 0 := abs_pos.mp ((abs_pos.mpr active).trans_le upper)
  refine Or.inr ⟨large, size, sep, diam, leading, fun i ia => ?_⟩
  by_cases ib : i = b
  · exact ib ▸ (not_le.mp lower).le
  have grow : M^24 ≤ M^48 := pow_le_pow_right₀ (by linarith only [large]) (by norm_num)
  exact (mul_le_mul_of_nonneg_right grow (abs_nonneg _)).trans (weak i ia ib)

/-- Strict positivity for every active second charge of at most the first
divided by 1 + 1/M. -/
theorem wide_positive (gp : General p) (four : 4 ≤ n) (large : 4 ≤ M) (size : (n : ℝ) ≤ M)
    (sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) (diam : ∀ i j, dist (p i) (p j) ≤ M)
    (distinct : a ≠ b) (apart : (1 + 1/M) * |q b| ≤ |q a|)
    (weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M ≤ dist (p i) (Duo.zero p q a b s))
    (hq : ∀ i, q i ≠ 0) (full : Full p (fun i => (q i : ℂ)))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    0 < nonrealMass p q e (univ.erase k) y := by
  rcases peer_or_dominant large size sep diam distinct (hq b) apart weak clear with h | h
  · exact peer_positive gp four h hq full e k y
  · exact dominant_positive gp four h hq full e k y

/-- With a second charge of at most the first in absolute value and without
the lower bound on it, the configuration is in the wide class or has a
dominant label, at the same bound. -/
theorem wide_or_dominant (large : 4 ≤ M) (size : (n : ℝ) ≤ M)
    (sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) (diam : ∀ i j, dist (p i) (p j) ≤ M)
    (distinct : a ≠ b) (active : q b ≠ 0) (upper : |q b| ≤ |q a|)
    (weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|) :
    Duo.Wide p q a b M ∨ Dominant p q a M := by
  by_cases lower : |q a| ≤ M^24 * |q b|
  · exact Or.inl ⟨large, size, sep, diam, distinct, active, upper, lower, weak⟩
  have leading : q a ≠ 0 := abs_pos.mp ((abs_pos.mpr active).trans_le upper)
  refine Or.inr ⟨large, size, sep, diam, leading, fun i ia => ?_⟩
  by_cases ib : i = b
  · exact ib ▸ (not_le.mp lower).le
  have grow : M^24 ≤ M^48 := pow_le_pow_right₀ (by linarith only [large]) (by norm_num)
  exact (mul_le_mul_of_nonneg_right grow (abs_nonneg _)).trans (weak i ia ib)

/-- Strict positivity for every active second charge of at most the first in
absolute value. The weak sites keep away from the zero between the strong
sites, and from the zero for opposite signs when it is within twice the
bound of the first strong site. -/
theorem ratio_positive (gp : General p) (four : 4 ≤ n) (large : 4 ≤ M) (size : (n : ℝ) ≤ M)
    (sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) (diam : ∀ i j, dist (p i) (p j) ≤ M)
    (distinct : a ≠ b) (upper : |q b| ≤ |q a|)
    (weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|)
    (like : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b true))
    (unlike : ∀ i, i ≠ a → i ≠ b → dist (Duo.zero p q a b false) (p a) ≤ 2 * M →
      1/M ≤ dist (p i) (Duo.zero p q a b false))
    (hq : ∀ i, q i ≠ 0) (full : Full p (fun i => (q i : ℂ)))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    0 < nonrealMass p q e (univ.erase k) y := by
  rcases wide_or_dominant large size sep diam distinct (hq b) upper weak with h | h
  · exact mixed_positive gp four h like unlike hq full e k y
  · exact dominant_positive gp four h hq full e k y

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
