import Max.BackwardEuler.BathCovarianceReadout
import Mathlib.Tactic.Linarith

/-! # Uniform graph recovery of projected bath covariance

A comparison graph determines the projected covariance in every comparison
class exactly when its components contain both endpoints of each covariance
pair with a nonzero readout tensor. Four starting orientations isolate each
pair crossing a component cut.
-/

namespace Max.BathCovarianceComparison

open Matrix BathCovarianceComposition BathCovarianceReadout
open BathReturnCalibration (polarity)
open scoped BigOperators

set_option autoImplicit false

variable {B O : Type*}

private theorem cutSum_four_signs [Fintype B] [DecidableEq B] (T : Matrix O B ℚ)
    (C : Matrix B B ℚ) (d : B → Bool) (i j : B) (left : d i = false) (right : d j = true) :
    cutSum T (signedCov (fun _ => false) C) d -
      cutSum T (signedCov (fun k => decide (k = i)) C) d -
      cutSum T (signedCov (fun k => decide (k = j)) C) d +
      cutSum T (signedCov (fun k => decide (k = i) || decide (k = j)) C) d =
        ((4 : ℚ) * C i j) • pairTensor T i j := by
  have distinct : i ≠ j := by
    intro equal
    simp [equal, right] at left
  ext a b
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, cutSum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ k, ∑ l, if k = i ∧ l = j then 4 * C k l * pairTensor T k l a b else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      by_cases cross : d k = false ∧ d l = true
      · have kj : k ≠ j := by
          rintro rfl
          simp [right] at cross
        have li : l ≠ i := by
          rintro rfl
          simp [left] at cross
        simp only [if_pos cross]
        by_cases ki : k = i <;> by_cases lj : l = j <;>
          simp [signedCov, polarity, distinct, distinct.symm, kj, li, ki, lj]
        all_goals ring
      · have different : ¬ (k = i ∧ l = j) := by
          rintro ⟨rfl, rfl⟩
          exact cross ⟨left, right⟩
        simp [cross, different]
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ different
        simp [different]
      · simp

/-- Uniform determination over all starting sign assignments is equivalent to
connecting the endpoints of every pair with nonzero feed and readout tensor. -/
theorem comparisons_determine_iff_connected_visible [Fintype B] (R : B → B → Prop)
    (T : Matrix O B ℚ) (C : Matrix B B ℚ) (symmetric : C.IsSymm) :
    (∀ s t : B → Bool, PairAgreement R s t →
      transportCov T (signedCov s C) = transportCov T (signedCov t C)) ↔
      ∀ i j, C i j ≠ 0 → pairTensor T i j ≠ 0 → Relation.EqvGen R i j := by
  rw [comparisons_determine_iff_cut R T C symmetric]
  constructor
  · intro all i j feedVisible tensorVisible
    classical
    by_contra disconnected
    let d (k : B) : Bool := decide (Relation.EqvGen R j k)
    have noReverse : ¬ Relation.EqvGen R j i := fun path => disconnected (.symm _ _ path)
    have left : d i = false := by simp [d, noReverse]
    have right : d j = true := by simp [d, Relation.EqvGen.refl j]
    have allowed (k l : B) (path : Relation.EqvGen R k l) : d k = d l := by
      have same : Relation.EqvGen R j k ↔ Relation.EqvGen R j l :=
        ⟨fun first => .trans _ _ _ first path, fun first => .trans _ _ _ first (.symm _ _ path)⟩
      simp [d, same]
    have vanishes (s : B → Bool) : cutSum T (signedCov s C) d = 0 := all s d allowed
    have isolated : ((4 : ℚ) * C i j) • pairTensor T i j = 0 := by
      rw [← cutSum_four_signs T C d i j left right]
      simp only [vanishes, sub_zero, add_zero]
    exact (smul_ne_zero (mul_ne_zero (by norm_num) feedVisible) tensorVisible) isolated
  · intro connected s d allowed
    ext a b
    simp only [cutSum, zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases cross : d i = false ∧ d j = true
    · by_cases feedZero : C i j = 0
      · simp [cross, signedCov, feedZero]
      by_cases tensorZero : pairTensor T i j = 0
      · simp [cross, tensorZero]
      have same := allowed i j (connected i j feedZero tensorZero)
      simp [cross.1, cross.2] at same
    · simp [cross]

/-- Two calibrations share an admissible scalar report for one projected entry
exactly when its signed cut contribution fits the raw error allowance. -/
theorem entry_shared_report_iff_cut [Fintype B] (T : Matrix O B ℚ) (C : Matrix B B ℚ)
    (symmetric : C.IsSymm) (s t : B → Bool) (a b : O) (ε : ℚ) :
    (∃ y : ℚ, |y - transportCov T (signedCov s C) a b| ≤ ε ∧
      |y - transportCov T (signedCov t C) a b| ≤ ε) ↔
      |cutSum T (signedCov s C) (fun i => s i ^^ t i) a b| ≤ ε := by
  let p := transportCov T (signedCov s C) a b
  let q := transportCov T (signedCov t C) a b
  let cut := cutSum T (signedCov s C) (fun i => s i ^^ t i) a b
  change (∃ y : ℚ, |y - p| ≤ ε ∧ |y - q| ≤ ε) ↔ |cut| ≤ ε
  have gap : p - q = 2 * cut := by
    simpa only [p, q, cut, sub_apply, smul_apply, smul_eq_mul] using
      congrArg (fun A : Matrix O O ℚ => A a b) (transportCov_sub_eq_cut T C symmetric s t)
  constructor
  · rintro ⟨y, fitsP, fitsQ⟩
    obtain ⟨pLower, pUpper⟩ := abs_le.mp fitsP
    obtain ⟨qLower, qUpper⟩ := abs_le.mp fitsQ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro fits
    obtain ⟨lower, upper⟩ := abs_le.mp fits
    exact ⟨(p + q) / 2, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Max.BathCovarianceComparison
