import Max.Hypotheses.PolyMax.Challenge.Model

/-! # A common test family for the full-span and integer reductions

The test family preserves any upper bound site by site. Restricting
to full affine span discards n < 4, covered separately by the fixed
degree lift. No height or separation estimate is asserted.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open scoped Gradient

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → Space} {q : Fin n → ℝ}

/-- R2.H2 before specializing the bound to powers. -/
def FullSpanBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → Space),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (range a) = ⊤ → (equilibria q a).encard ≤ B n

/-- Integer inputs, no flat tetrahedra, no small additive relation,
nonzero total and dipole, and every equilibrium regular. -/
def TestBound (H B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    let r := fun i => (p i : ℝ)
    let u := latticeSite ∘ b
    RegularPosition u r → DistinctSums (H n) r → ∑ i, p i ≠ 0 →
    (equilibria r u).encard ≤ B n

theorem test (h : ℕ) (hn : 0 < n) (ha : Function.Injective a) (nz : ∀ j, q j ≠ 0) :
    ∃ C : Certificate n (isolatedLocus a q).ncard, C.Valid ∧
      RegularPosition (sites C) (charges C) ∧ DistinctSums h (charges C) ∧
      (∑ i, C.charges i) ≠ 0 ∧ (∀ i, 0 < charges C i * q i) ∧
      (isolatedLocus a q).encard ≤ (equilibria (charges C) (sites C)).encard := by
  letI := (isolated_equilibria_finite a q).1.fintype
  let e := (Fintype.equivFinOfCardEq (fintypeCard_eq_ncard (isolatedLocus a q))).symm
  obtain ⟨C,valid,gp,sums,sign⟩ := model (h+1) hn ha nz e.toEmbedding
  refine ⟨C,valid,gp,?_,?_,sign,?_⟩
  · intro i j eq
    have he : (fun k => (i k).castSucc) = fun k => (j k).castSucc := sums eq
    exact funext fun k => Fin.ext (congrArg (@Fin.val (h+1+1)) (congrFun he k))
  · have ne : ∑ i, (C.charges i : ℝ) ≠ 0 := sums.mass (Nat.succ_pos _) hn
    exact_mod_cast ne
  · rw [← coe_ncard_eq_encard]
    exact (certified valid).trans (encard_mono fun _ hx => hx.1)

theorem bound_iff_test (H B : ℕ → ℕ) : Bound B ↔ TestBound H B := by
  constructor
  · exact fun h n hn _ _ gp _ _ => h n hn _ _ gp.injective gp.active gp.regular
  · intro count
    apply (bound_iff_isolated B).mpr
    intro n hn a q ha hq S sub
    obtain ⟨C,_,gp,sums,net,_,le⟩ := test (H n) hn ha hq
    have size := (encard_mono sub).trans
      (le.trans (count n hn C.charges C.sites gp sums net))
    rw [encard_coe_eq_coe_finsetCard] at size
    exact_mod_cast size

theorem polynomial_iff_test (H : ℕ → ℕ) :
    PolynomialBound ↔ ∃ C d : ℕ, TestBound H (fun n => C * n ^ d) :=
  exists_congr fun _ => exists_congr fun _ => bound_iff_test H _

/-- The power is unchanged. The lift is needed only at one to three sites. -/
theorem power_iff_full_span (d : ℕ) :
    (∃ C : ℕ, Bound (fun n => C * n ^ d)) ↔ ∃ C : ℕ, FullSpanBound (fun n => C * n ^ d) := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun n hn q a ha hz reg _ => h n hn q a ha hz reg⟩
  · rintro ⟨C,h⟩
    refine ⟨C+8^6,(bound_iff_test (fun _ => 1) _).mpr ?_⟩
    intro n hn p b r u gp _ _
    by_cases size : 4 ≤ n
    · have le := h n hn r u gp.injective gp.active gp.regular (gp.position.span size)
      exact le.trans (by exact_mod_cast Nat.mul_le_mul_right (n^d) (Nat.le_add_right C (8^6)))
    have sub := le_isolated (equilibria r u) (q := r) (a := u)
      (fun x hx => ⟨hx,gp.regular x hx⟩)
    have bound := isolated_equilibria_finite u r
    letI := bound.1.fintype
    refine (encard_mono sub).trans ?_
    rw [← coe_ncard_eq_encard]
    have small : 8 ^ (3 + Fintype.card (Fin n)) ≤ (8:ℕ)^6 :=
      Nat.pow_le_pow_right (by decide) (by rw [Fintype.card_fin]; omega)
    exact_mod_cast bound.2.trans (small.trans (Nat.le_trans (Nat.le_add_left _ C)
      (Nat.le_mul_of_pos_right _ (pow_pos hn d))))

theorem polynomial_iff_full_span :
    PolynomialBound ↔ ∃ C d : ℕ, FullSpanBound (fun n => C * n ^ d) := by
  unfold PolynomialBound
  rw [exists_comm (α := ℕ), exists_comm (p := fun C d : ℕ => FullSpanBound (fun n => C * n ^ d))]
  exact exists_congr power_iff_full_span

end
end Max.Hypotheses.PolyMax.Challenge
