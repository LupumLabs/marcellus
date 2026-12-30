import Max.Hypotheses.PolyMax.Challenge.Neutral.Integer
import Max.Hypotheses.PolyMax.Challenge.Fixed.Ray

/-! # A neutral-only test for Polynomial Maxwell

One extra site, the same exponent, and arbitrarily strong avoidance of
bounded integer relations modulo the constant relation. The maximum
has a full-count representative even at the smallest support sizes.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Neutral

open Electrostatics Fixed Path Set

set_option autoImplicit false
noncomputable section

variable {n k h : ℕ} {q : Fin n → ℝ}

structure Exact (h : ℕ) (C : Certificate n k) : Prop where
  valid : C.Valid
  position : RegularPosition (sites C) (charges C)
  net : ∑ i, C.charges i = 0
  sums : Independent h (charges C)
  count : (equilibria (charges C) (sites C)).encard = k

theorem Exact.realizes {C : Certificate n k} (v : Exact h C) :
    Realizes (sites C) (charges C) k :=
  ⟨⟨v.position.injective,v.position.active,.inr v.position.dipole⟩,v.position.nondegenerate,v.count⟩

theorem Exact.zero {C : Certificate n k} (v : Exact h C) : ∑ i, charges C i = 0 := by
  unfold charges
  exact_mod_cast v.net

theorem certificate (hn : 2 ≤ n) (h : ℕ) :
    ∃ C : Certificate n (maximum n), Exact h C := by
  obtain ⟨u,active,net,d,eq⟩ := integer_maximum hn h
  let q (i) := (u i : ℝ)
  have hq : ∀ i, q i ≠ 0 := fun i => Int.cast_ne_zero.mpr (active i)
  obtain ⟨p,r,rat,gp⟩ := Fixed.maximum (by omega) hq
  obtain ⟨s,_,B,pos,vel,_⟩ := common_unit rat rat
  have good : RegularPosition (latticeSite ∘ B) q := by
    rw [vel]
    simpa only [one_smul] using gp.smul pos zero_lt_one
  have hit : Realizes (latticeSite ∘ B) q (maximum n) := by
    rw [vel,← eq]
    exact r.scale pos
  obtain ⟨C,valid,sitesC,chargesC⟩ := Fixed.certified (u := u) rfl hit
  have ep : sites C = latticeSite ∘ B := by rw [sites,sitesC]
  have ew : charges C = q := by funext i; simp [charges,chargesC,q]
  exact ⟨C,valid,by rwa [ep,ew],by rwa [chargesC],by rwa [ew],by rw [ep,ew]; exact hit.count⟩

def Test (level B : ℕ → ℕ) : Prop :=
  ∀ n, 2 ≤ n → ∀ (a : Fin n → Fin 3 → ℤ) (u : Fin n → ℤ),
    let p := latticeSite ∘ a
    let q := fun i => (u i : ℝ)
    (∑ i, u i) = 0 → Independent (level n) q → RegularPosition p q →
      (equilibria q p).encard ≤ B n

theorem test_iff (level B : ℕ → ℕ) :
    Test level B ↔ ∀ n, 2 ≤ n → maximum n ≤ B n := by
  constructor
  · intro bound n hn
    obtain ⟨C,v⟩ := certificate hn (level n)
    exact ENat.coe_le_coe.mp (v.count.ge.trans
      (bound n hn C.sites C.charges v.net v.sums v.position))
  intro bound n hn a u p q net _ gp
  have zero : ∑ i, q i = 0 := by unfold q; exact_mod_cast net
  exact (regular_le gp.injective gp.nondegenerate).trans
    (ENat.coe_le_coe.mpr ((le_maximum gp.active zero).trans (bound n hn)))

theorem shift {level B : ℕ → ℕ} (test : Test level B) : Bound (fun n => B (n+1)) :=
  (bound_iff_maxCount _).mpr fun n hn =>
    (lower hn).trans ((test_iff level B).mp test _ (by omega))

theorem power_iff (level : ℕ → ℕ) (d : ℕ) :
    (∃ C : ℕ, Bound (fun n => C*n^d)) ↔ ∃ C : ℕ, Test level (fun n => C*n^d) := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,(test_iff _ _).mpr fun n hn => (upper hn).le.trans
      ((bound_iff_maxCount _).mp h n (by omega))⟩
  rintro ⟨C,h⟩
  refine ⟨C*2^d,(bound_iff_maxCount _).mpr fun n hn => ?_⟩
  have le := (bound_iff_maxCount _).mp (shift h) n hn
  rw [mul_assoc,← mul_pow]
  exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))

theorem polynomial_iff_test (level : ℕ → ℕ) :
    PolynomialBound ↔ ∃ C d : ℕ, Test level (fun n => C*n^d) := by
  unfold PolynomialBound
  rw [exists_comm,exists_comm (α := ℕ) (p := fun C d => Test level (fun n => C*n^d))]
  exact exists_congr (power_iff level)

end
end Max.Hypotheses.PolyMax.Challenge.Neutral
