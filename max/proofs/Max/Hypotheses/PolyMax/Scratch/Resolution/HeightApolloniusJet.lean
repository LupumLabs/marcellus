import Max.Hypotheses.PolyMax.Squarefree.Laplacian
import Max.Hypotheses.PolyMax.Regions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Spatial polynomial derivatives and isolated common zeros

These tools apply to arbitrary real polynomials in three variables.
The common-zero estimate allows singular isolated intersections, and
additional positive-dimensional components are harmless. The tangent
operator will later supply polynomial numerators on a smooth curve.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusJet

open MvPolynomial Finset Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

abbrev Point := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Triple := Fin 3 → Poly

def evaluate (F : Triple) (x : Point) : Point := fun j => eval x (F j)

def tangent (V : Triple) (P : Poly) : Poly := ∑ i, V i * pderiv i P

variable {D d : ℕ} {V : Triple} {P : Poly} {x v : Point}

theorem partial_degree (P : Poly) (j : Fin 3) :
    (pderiv j P).totalDegree ≤ P.totalDegree := by
  by_cases h : pderiv j P = 0
  · simp [h]
  exact (Nat.le_succ _).trans (HarmonicForm.partial_degree h)

theorem degree (dv : ∀ i, (V i).totalDegree ≤ D) (dp : P.totalDegree ≤ d) :
    (tangent V P).totalDegree ≤ D+d :=
  totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul ..).trans (Nat.add_le_add (dv i) ((partial_degree P i).trans dp))

theorem smooth (P : Poly) (x : Point) : ContDiffAt ℝ ω (fun y => eval y P) x := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [eval_C]; exact contDiffAt_const
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ i a =>
    simp only [map_mul,eval_X]
    exact a.mul (contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (x := x)) i)

theorem vector (F : Triple) (x : Point) : ContDiffAt ℝ ω (evaluate F) x :=
  contDiffAt_pi.mpr fun i => smooth (F i) x

theorem along {g : ℝ → Point} {t : ℝ} (a : HasDerivAt g v t) (P : Poly) :
    HasDerivAt (fun s => eval (g s) P) (∑ j, v j * eval (g t) (pderiv j P)) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp; exact hasDerivAt_const _ _
  | add _ _ d e =>
    simpa only [map_add,mul_add,sum_add_distrib] using d.fun_add e
  | mul_X P i d =>
    have h := d.fun_mul (hasDerivAt_pi.mp a i)
    simp only [map_mul,eval_X]
    apply h.congr_deriv
    fin_cases i <;> simp [Fin.sum_univ_three,pderiv_X,Pi.single_apply] <;> ring

theorem derivative (F : Triple) (x v : Point) (i : Fin 3) :
    fderiv ℝ (evaluate F) x v i = ∑ j, v j * eval x (pderiv j (F i)) := by
  let f := fun t : ℝ => x + t • v
  have df : HasDerivAt f v 0 := by
    simpa [f] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h := (((vector F (f 0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 df)
  have e := (hasDerivAt_pi.mp h i).unique (along df (F i))
  simpa [f] using e

theorem cost {ι : Type*} [Fintype ι] (F : ι → Poly) (hd : 0 < d)
    (bound : ∀ i, (F i).totalDegree ≤ d) {J : Type*} [Fintype J] (f : J → Point)
    (inj : Function.Injective f) (zero : ∀ j i, eval (f j) (F i) = 0)
    (iso : ∀ j, ∀ᶠ y in 𝓝 (f j), (∀ i, eval y (F i) = 0) → y = f j) :
    Fintype.card J ≤ (2*d)^3 := by
  let Q := ∑ i, F i ^ 2
  have deg : Q.totalDegree ≤ 2*d := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (bound i))
  have pos (y : Point) : 0 ≤ eval y Q := by
    simp only [Q,map_sum,map_pow]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [← Fintype.card_fin 3]
  refine isolated_zero_bound (by omega) deg pos inj (fun j => by simp [Q,zero j]) ?_
  intro j
  filter_upwards [iso j] with y hy h
  apply hy
  simp only [Q,map_sum,map_pow] at h
  exact fun i => sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ i))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusJet
