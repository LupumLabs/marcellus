import Max.Hypotheses.PolyMax.Challenge.Sheets.Roots
import Max.Hypotheses.PolyMax.Challenge.Sheets.Record
import Max.Hypotheses.PolyMax.Challenge.Degree

/-! # The polynomial bound as a question about the share of one sign -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

variable {n B : ℕ}

/-- The physical sign carries at most B times the mean over the real lifts.
Both counts are taken on the same integer array. -/
def RealShare (n B : ℕ) : Prop :=
  ∀ (u : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    General (latticeSite ∘ b) → (∀ i, u i ≠ 0) →
    DistinctSums 1 (fun i => (u i : ℝ)) → Full (latticeSite ∘ b) (fun i => (u i : ℂ)) →
    2^n * (positiveFiber (latticeSite ∘ b) (fun i => (u i : ℝ))).ncard ≤
      B * (realFiber (latticeSite ∘ b) (fun i => (u i : ℝ))).ncard

/-- Same test against the entire simple complex fiber. -/
def DegreeShare (n B : ℕ) : Prop :=
  ∀ (u : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    General (latticeSite ∘ b) → (∀ i, u i ≠ 0) →
    DistinctSums 1 (fun i => (u i : ℝ)) → Full (latticeSite ∘ b) (fun i => (u i : ℂ)) →
    2^n * (positiveFiber (latticeSite ∘ b) (fun i => (u i : ℝ))).ncard ≤ B * degree n

theorem RealShare.degreeShare (h : RealShare n B) : DegreeShare n B :=
  fun u b gp live sums full =>
    (h u b gp live sums full).trans (Nat.mul_le_mul_left _ (real_le (universal _) _))

theorem realShare_of_bound (hn : 0 < n) (le : 3 * maxCount n ≤ B) : RealShare n B := by
  intro u b gp live sums full
  have active (i) : (u i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (live i)
  have ok : Full (latticeSite ∘ b) (fun i => ((u i : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_intCast] using full
  have pos := positive_le gp.injective active ok
  by_cases small : n = 1
  · subst n
    have zero := (degree_window hn).2
    norm_num at zero
    rw [show (positiveFiber _ _).ncard = 0 from Nat.eq_zero_of_le_zero (pos.trans (by omega)),
      mul_zero]
    exact Nat.zero_le _
  have many := real_fraction (by omega) gp.injective active sums ok
  refine (Nat.mul_le_mul many pos).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ le

/-- The price of translating a share bound to an absolute count is at
most the exact complex degree divided by the number of signs. -/
theorem DegreeShare.max_le (h : DegreeShare n B) (hn : 0 < n) :
    8 * maxCount n ≤ B * ((n-1) * (9 * (n-1) * (n-2) + 16)) := by
  obtain ⟨C,ok,gen,full,num⟩ := record hn 1
  have bound := h C.charges C.sites gen ok.valid.2.2.1 ok.sums
    (by simpa only [charges,Complex.ofReal_intCast] using full)
  change 2^n * (positiveFiber (sites C) (charges C)).ncard ≤ _ at bound
  rw [num] at bound
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
  calc
    _ = 8 * (2^n * maxCount n) := by ring
    _ ≤ 8 * (B * degree n) := Nat.mul_le_mul_left _ bound
    _ = B * (8 * degree n) := by ring
    _ = _ := by rw [degree_eq]; ring

private theorem power_le (hn : 0 < n) (h : DegreeShare n B) :
    maxCount n ≤ 2 * B * n^3 := by
  have small : (n-1) * (9 * (n-1) * (n-2) + 16) ≤ 16 * n^3 := by
    have le := degree_saving n
    unfold Sheet.cubic at le
    have : n ≤ n^3 := Nat.le_self_pow (by decide) _
    omega
  have le := (h.max_le hn).trans (Nat.mul_le_mul_left B small)
  rw [show B * (16*n^3) = 8 * (2*B*n^3) by ring] at le
  exact Nat.le_of_mul_le_mul_left le (by decide)

theorem polynomial_iff_degreeShare : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 0 < n → DegreeShare n (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    refine ⟨3*C,d,fun n hn => (realShare_of_bound hn ?_).degreeShare⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((bound_iff_maxCount _).mp h n hn)
  rintro ⟨C,d,h⟩
  refine ⟨2*C,d+3,(bound_iff_maxCount _).mpr fun n hn => ?_⟩
  apply (power_le hn (h n hn)).trans_eq
  rw [pow_add]; ring

/-- Polynomial Maxwell is equivalent to at most polynomial concentration
above the real mean on these full integer fibers. -/
theorem polynomial_iff_realShare : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 0 < n → RealShare n (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    refine ⟨3*C,d,fun n hn => realShare_of_bound hn ?_⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((bound_iff_maxCount _).mp h n hn)
  rintro ⟨C,d,h⟩
  exact polynomial_iff_degreeShare.mpr ⟨C,d,fun n hn => (h n hn).degreeShare⟩

end
end Max.Hypotheses.PolyMax.Challenge.Sheets
