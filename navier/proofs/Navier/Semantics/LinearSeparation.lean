import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Residual-aware separation of a finite system. No LP assembly or Rust correspondence. -/

namespace Navier.Semantics.LinearSeparation

open Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def dot (a x : κ → ℝ) : ℝ := ∑ j, a j * x j

def combine (A : ι → κ → ℝ) (w : ι → ℝ) (j : κ) : ℝ := ∑ i, w i * A i j

def Feasible (A : ι → κ → ℝ) (b : ι → ℝ) (x : κ → ℝ) : Prop :=
  ∀ i, dot (A i) x ≤ b i

theorem weighted_rows {A : ι → κ → ℝ} {b w : ι → ℝ} {x : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : Feasible A b x) :
    dot (combine A w) x ≤ dot w b := by
  calc
    dot (combine A w) x = ∑ i, w i * dot (A i) x := by
      simp only [dot, combine, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ ≤ dot w b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)

theorem residual_bound {r x : κ → ℝ} {M : ℝ} (hx : ∀ j, |x j| ≤ M) :
    |dot r x| ≤ (∑ j, |r j|) * M := by
  calc
    |dot r x| ≤ ∑ j, |r j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |r j| * M := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = (∑ j, |r j|) * M := (sum_mul ..).symm

def basis [DecidableEq κ] (j : κ) (s : ℝ) (k : κ) : ℝ := if k = j then s else 0

theorem coordinate_bound [DecidableEq κ] {A : ι → κ → ℝ} {b w : ι → ℝ}
    {x : κ → ℝ} {M B δ s : ℝ} {j : κ}
    (hw : ∀ i, 0 ≤ w i) (hx : Feasible A b x) (hM : 0 ≤ M)
    (hbox : ∀ k, |x k| ≤ M) (hrhs : dot w b ≤ B)
    (hres : (∑ k, |combine A w k - basis j s k|) ≤ δ) :
    s * x j ≤ B + δ * M := by
  have hr := residual_bound (r := fun k => combine A w k - basis j s k) hbox
  have hsum : dot (fun k => combine A w k - basis j s k) x =
      dot (combine A w) x - s * x j := by
    simp [dot, basis, sub_mul, sum_sub_distrib, ite_mul]
  rw [hsum] at hr
  have hh := (abs_le.mp (hr.trans (mul_le_mul_of_nonneg_right hres hM))).1
  have hd := weighted_rows hw hx
  linarith

/-- The bounding box is a consequence of the same rows, not an added premise. -/
theorem derived_box [DecidableEq κ] [Nonempty κ]
    {A : ι → κ → ℝ} {b : ι → ℝ} {x : κ → ℝ}
    {positive negative : κ → ι → ℝ} {B δ : ℝ}
    (hx : Feasible A b x) (hδ : δ < 1)
    (hp : ∀ j i, 0 ≤ positive j i) (hn : ∀ j i, 0 ≤ negative j i)
    (hpb : ∀ j, dot (positive j) b ≤ B) (hnb : ∀ j, dot (negative j) b ≤ B)
    (hpr : ∀ j, (∑ k, |combine A (positive j) k - basis j 1 k|) ≤ δ)
    (hnr : ∀ j, (∑ k, |combine A (negative j) k - basis j (-1) k|) ≤ δ) :
    ∀ j, |x j| ≤ B / (1 - δ) := by
  obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset κ) (fun k => |x k|) univ_nonempty
  have hbox : ∀ k, |x k| ≤ |x j| := fun k => hj k (mem_univ k)
  have hplus := coordinate_bound (hp j) hx (abs_nonneg (x j)) hbox (hpb j) (hpr j)
  have hminus := coordinate_bound (hn j) hx (abs_nonneg (x j)) hbox (hnb j) (hnr j)
  have hmax : |x j| ≤ B + δ * |x j| := by
    apply abs_le.mpr
    constructor <;> linarith
  have hbound : |x j| ≤ B / (1 - δ) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - δ)).mpr
    nlinarith
  exact fun k => (hbox k).trans hbound

/-- A nonnegative row combination contradicts its residual allowance. -/
theorem excludes [DecidableEq κ] [Nonempty κ]
    {A : ι → κ → ℝ} {b separating : ι → ℝ}
    {positive negative : κ → ι → ℝ} {B δ : ℝ}
    (hδ : δ < 1)
    (hp : ∀ j i, 0 ≤ positive j i) (hn : ∀ j i, 0 ≤ negative j i)
    (hpb : ∀ j, dot (positive j) b ≤ B) (hnb : ∀ j, dot (negative j) b ≤ B)
    (hpr : ∀ j, (∑ k, |combine A (positive j) k - basis j 1 k|) ≤ δ)
    (hnr : ∀ j, (∑ k, |combine A (negative j) k - basis j (-1) k|) ≤ δ)
    (hs : ∀ i, 0 ≤ separating i)
    (hsep : dot separating b + (∑ j, |combine A separating j|) * (B / (1 - δ)) < 0) :
    ¬ ∃ x, Feasible A b x := by
  rintro ⟨x, hx⟩
  have hbox := derived_box hx hδ hp hn hpb hnb hpr hnr
  have hr := (abs_le.mp (residual_bound (r := combine A separating) hbox)).1
  have hsrows := weighted_rows hs hx
  linarith

end

end Navier.Semantics.LinearSeparation

/-- info: 'Navier.Semantics.LinearSeparation.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.LinearSeparation.excludes
