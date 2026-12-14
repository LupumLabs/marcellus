import Mhd.Kyp.Hall.Contact.Inputs
import Mhd.Kyp.Hall.Contact.Validation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Verified finite differences

The undivided residual vanishes at the algebraic endpoint. Dividing
by the gap therefore leaves a uniformly bounded residual at the trial
center. Every pair of normalized displacements has an exact secant
matrix whose preconditioned defect is bounded entry by entry.
-/

namespace Mhd.HallContrast.Continuation
open Mhd.Certificates Term

abbrev Mat := Matrix (Fin 7) (Fin 7) ℝ

noncomputable def preconditioner : Mat :=
  Matrix.of fun i j => (coefficients i j : ℝ) / 10000000

noncomputable def secant (x y : Input) : Mat :=
  Matrix.of fun i j => slope x y (axis j) (equations i)

noncomputable def normalized (A : SplitContact) (δ : ℝ) (v : Vec) : Vec :=
  fun i => value (trial A δ v) (equations i) / δ

theorem normalized_zero (A : SplitContact) (δ : ℝ) (hd : 0 < δ) (v : Vec)
    (h : normalized A δ v = 0) :
    residual (design A δ v) (A.contrast - δ) (δ * v 6) = 0 := by
  funext i
  have he := congrFun h i
  simp only [normalized, trial, value_eq, Pi.zero_apply] at he
  exact (div_eq_zero_iff.mp he).resolve_right hd.ne'

theorem normalized_center (A : SplitContact) (δ : ℝ) (hd : 0 < δ) (i : Fin 7) :
    normalized A δ center i =
      slope (input A.design A.contrast 0) (trial A δ center) direction (equations i) := by
  have h := difference (trial_center A δ) (equations i)
  rw [at_base A, sub_zero] at h
  rw [normalized, h, mul_div_cancel_left₀ _ hd.ne']

theorem normalized_pair (A : SplitContact) (δ : ℝ) (hd : 0 < δ) (v w : Vec) :
    normalized A δ v - normalized A δ w =
      (secant (trial A δ w) (trial A δ v)).mulVec (v - w) := by
  funext i
  have h := difference (d := fun k => ∑ j, axis j k * (v-w) j)
    (trial_pair A δ v w) (equations i)
  rw [Pi.sub_apply, normalized, normalized, ← sub_div, h, mul_div_cancel_left₀ _ hd.ne',
    combination]
  rfl

private theorem row_sound {a c : Box} {x y d : Input} (hx : Contains a x)
    (hy : Contains pointBox y) (hd : Contains c d) (i : Fin 7) :
    (rowBound i a c).Holds
      (∑ j, preconditioner i j * slope x y d (equations j)) := by
  have h (j : Fin 7) := (Band.point (coefficients i j) 10000000 (by decide)).mul
    (bound_sound hx hy hd (equations j))
  rw [Fin.sum_univ_seven]
  simp only [Nat.cast_ofNat] at h
  exact ((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)).add (h 6)

theorem center_residual (A : SplitContact) (ha : A.Enclosure) (δ : ℝ) (hd : 0 < δ)
    (hu : δ ≤ 0.0001) (i : Fin 7) :
    |preconditioner.mulVec (normalized A δ center) i| ≤ 1/2000 := by
  have h := row_sound (endpoint_mem A ha) (point_mem A ha δ hd hu center center_mem)
    direction_mem i
  simp only [Matrix.mulVec, dotProduct, normalized_center A δ hd]
  simpa only [Nat.cast_ofNat] using h.abs (by decide) (center_check i)

theorem defect_entry {x y : Input} (hx : Contains pointBox x) (hy : Contains pointBox y)
    (i j : Fin 7) :
    |(1 - preconditioner * secant x y : Mat) i j| ≤ 1/20 := by
  have h := row_sound hx hy (axis_mem j) i
  have he : (Band.pt (if i = j then 1 else 0)).Holds ((1 : Mat) i j) := by
    rw [Matrix.one_apply]
    split
    · exact Band.one
    · exact Band.zero
  rw [Matrix.sub_apply, Matrix.mul_apply, sub_eq_add_neg]
  simpa only [Nat.cast_ofNat, secant, Matrix.of_apply] using
    (he.add h.neg).abs (by decide) (defect_check i j)

end Mhd.HallContrast.Continuation
