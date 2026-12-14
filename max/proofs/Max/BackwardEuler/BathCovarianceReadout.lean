import Max.BackwardEuler.BathCovarianceComposition
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Correlated bath covariances under partial observation

The relative sign change between two calibrations defines a cut of the named input modes.
Only covariance entries crossing that cut contribute to the difference between the two
projected covariances. For a symmetric feed we count each crossing pair once and weight its
symmetric tensor of observed columns by its signed covariance.
-/

namespace Max.BathCovarianceReadout

open Matrix BathReturnCalibration BathCovarianceComposition
open scoped BigOperators

set_option autoImplicit false

variable {B O : Type*}

/-- Contribution of an unordered pair of input columns to the joint readout. -/
def pairTensor (T : Matrix O B ℚ) (i j : B) : Matrix O O ℚ :=
  fun a b => T a i * T b j + T a j * T b i

/-- Sum each crossing pair once, from the false side of the cut to the true side.
The entries of `A` include the signs of the starting calibration. -/
def cutSum [Fintype B] (T : Matrix O B ℚ) (A : Matrix B B ℚ) (d : B → Bool) :
    Matrix O O ℚ := fun a b =>
  ∑ i, ∑ j, if d i = false ∧ d j = true then A i j * pairTensor T i j a b else 0

/-- A comparison graph permits exactly the cuts constant on its connected components. -/
theorem pairAgreement_iff_components (R : B → B → Prop) (s t : B → Bool) :
    PairAgreement R s t ↔
      ∀ i j, Relation.EqvGen R i j → (s i ^^ t i) = (s j ^^ t j) := by
  have swap (a b c e : Bool) : (a ^^ b) = (c ^^ e) ↔ (a ^^ c) = (b ^^ e) := by
    cases a <;> cases b <;> cases c <;> cases e <;> decide
  constructor
  · intro h i j path
    induction path with
    | rel i j edge => exact (swap ..).mp (h i j edge)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h i j edge
    exact (swap ..).mpr (h i j (.rel _ _ edge))

theorem transportCov_apply [Fintype B] (T : Matrix O B ℚ) (A : Matrix B B ℚ) (a b : O) :
    transportCov T A a b = ∑ i, ∑ j, T a i * (A i j * T b j) := by
  unfold transportCov
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]

private theorem reverse_sum [Fintype B] (f : B → B → ℚ) :
    (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm

private theorem cut_tensor_sum [Fintype B] (T : Matrix O B ℚ) (A : Matrix B B ℚ)
    (symm : A.IsSymm) (d : B → Bool) (a b : O) :
    (∑ i, ∑ j, if d i ≠ d j then T a i * (A i j * T b j) else 0) =
      cutSum T A d a b := by
  let f (i j : B) := if d i = false ∧ d j = true then T a i * (A i j * T b j) else 0
  let g (i j : B) := if d i = false ∧ d j = true then T a j * (A i j * T b i) else 0
  calc
    _ = ∑ i, ∑ j, (f i j + g j i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      cases hi : d i <;> cases hj : d j <;> simp [f, g, hi, hj, symm.apply i j]
    _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, g i j := by
      simp only [Finset.sum_add_distrib, reverse_sum g]
    _ = cutSum T A d a b := by
      simp only [← Finset.sum_add_distrib, cutSum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : d i = false ∧ d j = true
      · simp only [f, g, if_pos h, pairTensor]
        ring
      · simp [f, g, h]

theorem signedCov_isSymm {C : Matrix B B ℚ} (symm : C.IsSymm) (s : B → Bool) :
    (signedCov s C).IsSymm := by
  ext i j
  simp only [transpose_apply, signedCov, symm.apply i j]
  ring

/-- Entrywise difference of two projected calibrations. No rank or positivity
assumption on the observation or the symmetric feed is needed. -/
theorem transportCov_sub_eq_cut [Fintype B] (T : Matrix O B ℚ) (C : Matrix B B ℚ)
    (symm : C.IsSymm) (s t : B → Bool) :
    transportCov T (signedCov s C) - transportCov T (signedCov t C) =
      (2 : ℚ) • cutSum T (signedCov s C) (fun i => s i ^^ t i) := by
  ext a b
  simp only [sub_apply, smul_apply, smul_eq_mul, transportCov_apply,
    ← cut_tensor_sum T _ (signedCov_isSymm symm s), Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases si : s i <;> cases sj : s j <;> cases ti : t i <;> cases tj : t j <;>
    simp [signedCov, si, sj, ti, tj, polarity] <;> ring

/-- Two projected covariances agree exactly when their signed crossing tensors cancel. -/
theorem observed_eq_iff_cut [Fintype B] (T : Matrix O B ℚ) (C : Matrix B B ℚ)
    (symm : C.IsSymm) (s t : B → Bool) :
    transportCov T (signedCov s C) = transportCov T (signedCov t C) ↔
      cutSum T (signedCov s C) (fun i => s i ^^ t i) = 0 := by
  rw [← sub_eq_zero, transportCov_sub_eq_cut T C symm, smul_eq_zero]
  norm_num

/-- Knowing the graph comparisons determines the readout precisely when every
allowed cut vanishes at every starting calibration. -/
theorem comparisons_determine_iff_cut [Fintype B] (R : B → B → Prop)
    (T : Matrix O B ℚ) (C : Matrix B B ℚ) (symm : C.IsSymm) :
    (∀ s t, PairAgreement R s t →
      transportCov T (signedCov s C) = transportCov T (signedCov t C)) ↔
      ∀ (s d : B → Bool), (∀ i j, Relation.EqvGen R i j → d i = d j) →
        cutSum T (signedCov s C) d = 0 := by
  constructor
  · intro all s d allowed
    let t (i : B) := s i ^^ d i
    have rel (i : B) : (s i ^^ t i) = d i := by simp [t]
    have agree := (pairAgreement_iff_components R s t).mpr (by simpa only [rel] using allowed)
    simpa only [rel] using (observed_eq_iff_cut T C symm s t).mp (all s t agree)
  · intro all s t agree
    exact (observed_eq_iff_cut T C symm s t).mpr
      (all s _ ((pairAgreement_iff_components R s t).mp agree))

namespace Control

/-- Identity noise plus one common centered source with couplings `[1,1,-1]`. -/
def feed : Matrix (Fin 3) (Fin 3) ℚ := !![2, 1, -1; 1, 2, -1; -1, -1, 2]

def observation : Matrix (Fin 2) (Fin 3) ℚ := !![1, 1, 1; 2, 1, 1]

def flip : Fin 3 → Bool := ![true, false, false]

theorem feed_posDef : feed.PosDef := by
  let v : Fin 3 → ℚ := ![1, 1, -1]
  have gram : feed = 1 + vecMulVec v (star v) := by decide +kernel
  rw [gram]
  exact PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star v)

/-- All three off-diagonal correlations and their individual projected tensors are
nonzero. Flipping the first mode changes the full feed while keeping the entire
two-output covariance fixed, including its off-diagonal entry. -/
theorem visible_pairs_cancel :
    (∀ i j : Fin 3, i ≠ j → feed i j ≠ 0 ∧ feed i j • pairTensor observation i j ≠ 0) ∧
    signedCov flip feed ≠ feed ∧
    transportCov observation feed = !![4, 6; 6, 10] ∧
    transportCov observation (signedCov flip feed) = !![4, 6; 6, 10] := by
  decide +kernel

end Control

end Max.BathCovarianceReadout
