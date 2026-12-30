import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspVariation

/-! # Three roots from a single central quartic test

Let L measure the loss from inverting the two transverse directions
of the field derivative. Let W measure the loss in the absolute
effective quartic at the root, including the transverse correction.
At precision 6L + 4W + K bits the entire connected component contains
at most three equilibria. The constant K is absolute. Its existence
uses compactness of the unit sphere in the kernel estimates.

This is a pointwise test at an actual equilibrium. No lower bound on
the cubic, the remaining eigenvalue or the determinant is assumed.
The count includes exact degeneracies.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCusp

open Electrostatics Conditioned SplitScale BranchPhysical BranchEigen BranchChartPlane
open BranchChartLine BranchCuspBounds BranchCuspQuartic BranchCuspVariation

set_option autoImplicit false
noncomputable section

variable {n L W j D : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}
variable {C : ℝ} {B : Space →L[ℝ] Space}

/-- A centre-only gain test for the actual field, in units of slope over squared gap. -/
def Test (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L W : ℕ) : Prop :=
  ∃ e B, Axis p q x e ∧ Inverse p q x e L B ∧
    slope p q x ≤ 2^W * (gap p x ^ 2 * |effective p q x e B|)

private theorem numeric {u v : ℝ} (one : 1 ≤ (2:ℝ)^W * |u|)
    (budget : 720*C^2 ≤ (2:ℝ)^D)
    (diff : 2^(2*L+W+D) * |v-u| ≤ 360*((2:ℝ)^L)^2*C^2) :
    1 ≤ (2:ℝ)^(W+1) * |v| := by
  have small : 2 * (2:ℝ)^W * |v-u| ≤ 1 := by
    have b := mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ ((2:ℝ)^L)^2)
    rw [pow_add _ _ D,pow_add _ _ W,mul_comm 2 L,pow_mul] at diff
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((2:ℝ)^L)^2 * 2^D)
    linarith only [b,diff]
  have tri := abs_sub v (v-u)
  rw [sub_sub_cancel] at tri
  rw [pow_succ]
  linarith only [one,small,mul_le_mul_of_nonneg_left tri (by positivity : (0:ℝ) ≤ 2^W)]

private theorem compare (c : Param p q x e L (2*L+W+D)) (ctrl : Control p q x (2*L+W+D) C)
    (budget : 720*C^2 ≤ (2:ℝ)^D)
    (big : slope p q x ≤ 2^W * (gap p x ^ 2 * |effective p q x e c.B|))
    {t : ℝ} (ht : t ∈ BranchChartLine.segment p x (2*L+W+D)) :
    BranchChartCount.threshold p q x (W+1) 3 ≤
      |quartic p q (path c t) (BranchCuspImplicit.vel c t) (BranchCuspImplicit.acc c t)| := by
  have gp := gap_pos c.root.1
  have sp := slope_pos c.live c.root.1
  have start : 1 ≤ (2:ℝ)^W * |normalized c 0| := by
    rw [normalized,central c,abs_mul,abs_of_pos (by positivity)]
    field_simp
    linarith only [big]
  have le := numeric start budget (variation c ctrl (axis_mem c ht))
  rw [normalized,abs_mul,abs_of_pos (by positivity)] at le
  rw [BranchChartCount.threshold,scale_eq,← gap]
  field_simp at le ⊢
  linarith only [le]

/-- Quantitative version with a specified radial constant. -/
theorem bound (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (test : Test p q x L W)
    (ctrl : Control p q x (2*L+W+D) C) (budget : 720*C^2 ≤ (2:ℝ)^D)
    (fine : 6*L+4*W+3*D+83 ≤ 2^j) : (cluster p q x j).encard ≤ 3 := by
  obtain ⟨e,B,ax,inv,big⟩ := test
  have le : L ≤ 2*L+W+D := by omega
  obtain ⟨P,coe,src,tgt⟩ := BranchChartMap.chart live root inv le
  let c : Param p q x e L (2*L+W+D) := ⟨B,P,live,root,ax,inv,le,coe,src,tgt⟩
  exact BranchCuspQuartic.count c (fun _ ht => compare c ctrl budget big ht) (by omega)

/-- A single absolute additive precision cost works for every array and every root. -/
theorem count :
    ∃ K : ℕ, 86 ≤ K ∧ ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {x : Space} {L W j : ℕ}, (∃ i, q i ≠ 0) → Equilibrium p q x → Test p q x L W →
      6*L+4*W+K ≤ 2^j → (cluster p q x j).encard ≤ 3 := by
  obtain ⟨C,ctrl⟩ := uniform
  obtain ⟨D,price⟩ := pow_unbounded_of_one_lt (720*C^2) (by norm_num : (1:ℝ) < 2)
  refine ⟨3*D+86,by omega,?_⟩
  intro n _ p q x L W j live root test fine
  exact bound live root test (ctrl live root.1 _) price.le (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCusp
