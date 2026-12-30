import Max.Hypotheses.PolyMax.Parabola.Level
import Max.Hypotheses.PolyMax.Projective.Level.Sign

/-! # Equilibria off the plane with one sign of the potential

Take n+1 nonzero charges at increasing parameters on the parabola, with exactly
three sign changes. Let ε times the charge be positive at every pair of
consecutive charges of the same sign, with at least one such pair. The quartic
of an equilibrium off the plane has the three rows and no cubic coefficient,
and its energy is the potential there. So `nonpos_bound` follows from
`Level.nonpos_bound`: the equilibria off the plane at which ε times the
potential is at most zero number at most 2 (1 + (n+1) n^2). No regularity is
assumed and no turn is counted. The equilibria at which ε times the potential
is positive are not counted here.

`sign_pattern` makes the hypothesis explicit. Let all charges but two have the
sign of ε and let these two have the opposite sign. If the two are not
consecutive and exactly one of them is the first or the last charge, then
there are exactly three sign changes and every pair of consecutive charges of
the same sign has the sign of ε. These are the blocks of signs of lengths
(k,1,l,1) and (1,k,1,l). `pattern_bound` is the count for five or more such
charges. With four the signs alternate and no two consecutive charges have the
same sign.
-/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective Projective.Moments

variable {n : ℕ} {t c : Fin (n+1) → ℝ} {ε : ℝ}

/-- One sign of the potential. Take n+1 nonzero charges at increasing parameters with
exactly three sign changes. Let ε times the charge be positive at every pair of
consecutive charges of the same sign, with at least one such pair. Then the equilibria
off the plane at which ε times the potential is at most zero number at most
2 (1 + (n+1) n^2). -/
theorem nonpos_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (three : Level.changes c = 3)
    (sign : ∀ k ∈ Level.like c, 0 < ε * c k.castSucc) (some : (Level.like c).Nonempty) :
    {x ∈ outside t c | ε * potential c (site ∘ t) x ≤ 0}.encard ≤
      2 * ((1 + (n+1)*n^2 : ℕ) : ℕ∞) := by
  have sub : {x ∈ outside t c | ε * potential c (site ∘ t) x ≤ 0} ⊆
      {x ∈ outside t c | quartic x ∈ {Q ∈ Phase.rows t c (3/2) (1+1) (2*1+1) |
        Q.coeff (2*1+1) = 0 ∧ ε * Level.energy t c (3/2) Q ≤ 0}} :=
    fun x h => ⟨h.1,(quartic_mem_level h.1).1,cubic_zero x,by rw [energy_quartic]; exact h.2⟩
  exact (Set.encard_le_encard sub).trans ((count t c _).le.trans (mul_le_mul_right
    ((Set.encard_le_encard Set.inter_subset_right).trans
      (Level.nonpos_bound ht nz three (by norm_num) sign some 0)) _))

private theorem opposite {x y : ℝ} (hx : 0 < ε * x) (hy : ε * y < 0) : x * y < 0 := by
  by_contra not
  nlinarith [mul_neg_of_pos_of_neg hx hy,mul_nonneg (sq_nonneg ε) (not_lt.mp not)]

private theorem alike {x y : ℝ} (hx : 0 < ε * x) (hy : 0 < ε * y) : 0 < x * y := by
  by_contra not
  nlinarith [mul_pos hx hy,mul_nonneg (sq_nonneg ε) (neg_nonneg.mpr (not_lt.mp not))]

/-- Let ε times the charge be negative at two indices p and q with p + 1 < q, and positive
at all others. Let p be the first index exactly when q is not the last. Then the charges
have exactly three sign changes, and ε times the charge is positive at every pair of
consecutive charges of the same sign. -/
theorem sign_pattern {p q : Fin (n+1)} (gap : (p : ℕ) + 1 < q)
    (ends : p = 0 ↔ q ≠ Fin.last n) (most : ∀ j, j ≠ p → j ≠ q → 0 < ε * c j)
    (hp : ε * c p < 0) (hq : ε * c q < 0) :
    Level.changes c = 3 ∧ ∀ k ∈ Level.like c, 0 < ε * c k.castSucc := by
  have ends' : (p : ℕ) = 0 ↔ (q : ℕ) ≠ n :=
    ⟨fun h eq => ends.mp (Fin.ext h) (Fin.ext eq),
      fun h => congrArg Fin.val (ends.mpr fun eq => h (congrArg Fin.val eq))⟩
  have pos (j : Fin (n+1)) (h₁ : (j : ℕ) ≠ p) (h₂ : (j : ℕ) ≠ q) : 0 < ε * c j :=
    most j (fun eq => h₁ (congrArg Fin.val eq)) fun eq => h₂ (congrArg Fin.val eq)
  have neg (j : Fin (n+1)) (h : (j : ℕ) = p ∨ (j : ℕ) = q) : ε * c j < 0 := by
    rcases h with h | h
    · rwa [Fin.ext h]
    · rwa [Fin.ext h]
  have lo (k : Fin n) : ((k.castSucc : Fin (n+1)) : ℕ) = k := rfl
  have hi (k : Fin n) : ((k.succ : Fin (n+1)) : ℕ) = k + 1 := rfl
  have iff (k : Fin n) : c k.castSucc * c k.succ < 0 ↔
      (k : ℕ) + 1 = p ∨ (k : ℕ) = p ∨ (k : ℕ) + 1 = q ∨ (k : ℕ) = q := by
    constructor
    · intro change
      by_contra none
      exact lt_asymm change (alike (pos k.castSucc (by rw [lo]; omega) (by rw [lo]; omega))
        (pos k.succ (by rw [hi]; omega) (by rw [hi]; omega)))
    · intro h
      by_cases left : (k : ℕ) = p ∨ (k : ℕ) = q
      · rw [mul_comm]
        exact opposite (pos k.succ (by rw [hi]; omega) (by rw [hi]; omega))
          (neg k.castSucc (by rw [lo]; exact left))
      · exact opposite (pos k.castSucc (by rw [lo]; omega) (by rw [lo]; omega))
          (neg k.succ (by rw [hi]; omega))
  have small := q.isLt
  refine ⟨?_,fun k hk => ?_⟩
  · rw [Level.changes,Finset.filter_congr fun k _ => iff k]
    rcases Nat.eq_zero_or_pos (p : ℕ) with zero | pp
    · refine Finset.card_eq_three.mpr ⟨⟨0,by omega⟩,⟨q-1,by omega⟩,⟨q,by omega⟩,?_,?_,?_,?_⟩
      · simp only [ne_eq,Fin.mk.injEq]
        omega
      · simp only [ne_eq,Fin.mk.injEq]
        omega
      · simp only [ne_eq,Fin.mk.injEq]
        omega
      · ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
          Finset.mem_singleton,Fin.ext_iff]
        omega
    · refine Finset.card_eq_three.mpr ⟨⟨p-1,by omega⟩,⟨p,by omega⟩,⟨n-1,by omega⟩,?_,?_,?_,?_⟩
      · simp only [ne_eq,Fin.mk.injEq]
        omega
      · simp only [ne_eq,Fin.mk.injEq]
        omega
      · simp only [ne_eq,Fin.mk.injEq]
        omega
      · ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
          Finset.mem_singleton,Fin.ext_iff]
        omega
  · by_contra not
    have like := Level.mem_like.mp hk
    have bad : (k : ℕ) = p ∨ (k : ℕ) = q := by
      by_contra good
      exact not (pos k.castSucc (by rw [lo]; omega) (by rw [lo]; omega))
    have change := (iff k).mpr (by omega)
    exact lt_asymm change like

/-- Five or more charges of the pattern of `sign_pattern`. Let n ≥ 4 and take n+1 charges
at increasing parameters. Let ε times the charge be negative at two indices p and q with
p + 1 < q, and positive at all others. Let p be the first index exactly when q is not the
last. Then the equilibria off the plane at which ε times the potential is at most zero
number at most 2 (1 + (n+1) n^2). -/
theorem pattern_bound (ht : StrictMono t) (four : 4 ≤ n) {p q : Fin (n+1)}
    (gap : (p : ℕ) + 1 < q) (ends : p = 0 ↔ q ≠ Fin.last n)
    (most : ∀ j, j ≠ p → j ≠ q → 0 < ε * c j) (hp : ε * c p < 0) (hq : ε * c q < 0) :
    {x ∈ outside t c | ε * potential c (site ∘ t) x ≤ 0}.encard ≤
      2 * ((1 + (n+1)*n^2 : ℕ) : ℕ∞) := by
  obtain ⟨three,sign⟩ := sign_pattern gap ends most hp hq
  have nz (j : Fin (n+1)) : c j ≠ 0 := by
    by_cases jp : j = p
    · exact jp ▸ right_ne_zero_of_mul hp.ne
    by_cases jq : j = q
    · exact jq ▸ right_ne_zero_of_mul hq.ne
    · exact right_ne_zero_of_mul (most j jp jq).ne'
  have card := Level.like_card (c := c) nz
  exact nonpos_bound ht nz three sign (Finset.card_pos.mp (by omega))

end
end Max.Hypotheses.PolyMax.Parabola
