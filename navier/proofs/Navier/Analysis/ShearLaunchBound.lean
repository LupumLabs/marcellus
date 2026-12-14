import Navier.Analysis.ShearWord
import Navier.Analysis.ShearPropagation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bounds for mixed derivatives of normalized launch

Differentiate the identities for the squared trace norm and the unnormalized
free evolution. Keeping the two extreme product terms separate preserves
the linear cost of the highest derivative.
-/

namespace Navier.Shear.Nonlinear.Jet

open Filter
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem norm_from_square {x v : H} {s d r : ℝ}
    (hx : 1 ≤ ‖x‖) (hr : 0 ≤ r)
    (hi : ‖s - (⟪v, x⟫_ℝ + ⟪x, v⟫_ℝ)‖ ≤ 64 * 1 * 0.002 * 0.002 * r)
    (hn : ‖s - (d * ‖x‖ + ‖x‖ * d)‖ ≤ 64 * 1 * 0.0024 * 0.0024 * r) :
    ‖d‖ ≤ ‖v‖ + 0.00032 * r := by
  have hs := (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) hi)
  have hd := (norm_le_norm_add_norm_sub _ _).trans (add_le_add hs hn)
  rw [mul_comm d, ← two_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_of_nonneg (norm_nonneg _)] at hd
  apply le_of_mul_le_mul_left _ (by linarith only [hx] : 0 < ‖x‖)
  linarith only [hd, hr, mul_le_mul_of_nonneg_right hx hr]

private theorem launch_from_product {n d r b : ℝ} {x v s : X}
    (hn : 1 ≤ n) (hr : 0 ≤ r) (hx : ‖x‖ ≤ 200)
    (hs : ‖s‖ ≤ 18 * b) (hd : ‖d‖ ≤ b + 0.00032 * r)
    (he : ‖s - (d • x + n • v)‖ ≤ 64 * 1 * 0.0024 * 0.6 * r) :
    ‖v‖ ≤ 218 * b + 0.16 * r := by
  have h := (norm_le_norm_add_norm_sub _ _).trans (add_le_add hs he)
  have hv := norm_sub_le (d • x + n • v) (d • x)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith only [hn] : 0 ≤ n),
    norm_smul] at hv
  linarith only [hr, h, hv, mul_le_mul_of_nonneg_left hx (norm_nonneg d), hd,
    mul_le_mul_of_nonneg_right hn (norm_nonneg v)]

private theorem norm_word {g : ℝ × ℝ → H} {p : ℝ × ℝ} (hg : ContDiffAt ℝ ∞ g p)
    (ht : 1 ≤ ‖g p‖) {w : List Bool} (hw : 0 < w.length) (hw6 : w.length ≤ 6)
    (hv : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u g p‖ ≤ 0.002 * W u)
    (hn : ∀ u : List Bool, 0 < u.length → u.length < w.length →
      ‖D u (fun q => ‖g q‖) p‖ ≤ 0.0024 * W u) :
    ‖D w (fun q => ‖g q‖) p‖ ≤ ‖D w g p‖ + 0.00032 * W w := by
  let n := fun q => ‖g q‖
  have smooth : ContDiffAt ℝ ∞ n p :=
    hg.norm ℝ (norm_pos_iff.mp (by linarith only [ht]))
  have hsq : (fun q => ⟪g q, g q⟫_ℝ) = (fun q => n q * n q) := by
    funext q
    rw [real_inner_self_eq_norm_sq, sq]
  have hi : ‖D w (fun q => ⟪g q, g q⟫_ℝ) p -
      (⟪D w g p, g p⟫_ℝ + ⟪g p, D w g p⟫_ℝ)‖ ≤ 64 * 1 * 0.002 * 0.002 * W w :=
    D_bilinear (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x y => by rw [one_mul]; exact norm_inner_le_norm x y) hg hg hw hw6 hv hv
  rw [hsq] at hi
  refine norm_from_square ht (W_pos w).le hi ?_
  exact D_bilinear (ContinuousLinearMap.mul ℝ ℝ) (by norm_num) (by norm_num) (by norm_num)
    (fun x y => by rw [one_mul]; exact norm_mul_le x y) smooth smooth hw hw6 hn hn

variable (P : Propagation X H) {f : ℝ × ℝ → X} {p : ℝ × ℝ}

private theorem launch_word (hs : ContDiffAt ℝ ∞ f p) (ht : 1 ≤ ‖P.trace (f p)‖)
    (hf : ‖P.free (f p)‖ ≤ 200) (w : List Bool) (hw : 0 < w.length) (hw6 : w.length ≤ 6)
    (h : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u f p‖ ≤ 0.002 * W u) :
    ‖D w (fun q => ‖P.trace (f q)‖) p‖ ≤ ‖D w f p‖ + 0.00032 * W w ∧
    ‖D w (fun q => P.launch (f q)) p‖ ≤ 218 * ‖D w f p‖ + 0.16 * W w := by
  let tr := P.trace.mkContinuous 1 (by simpa using P.trace_le)
  let fr := P.free.mkContinuous 18 P.free_le
  let g := fun q => P.trace (f q)
  let n := fun q => ‖g q‖
  let l := fun q => P.launch (f q)
  have hg : ContDiffAt ℝ ∞ g p := tr.contDiff.contDiffAt.comp p hs
  have hn : n p ≠ 0 := by change ‖P.trace (f p)‖ ≠ 0; linarith only [ht]
  have sn : ContDiffAt ℝ ∞ n p := hg.norm ℝ (norm_ne_zero_iff.mp hn)
  have sl : ContDiffAt ℝ ∞ l p := (sn.inv hn).smul (fr.contDiff.contDiffAt.comp p hs)
  have lower (u : List Bool) (hu : 0 < u.length) (hu' : u.length < w.length) :
      ‖D u n p‖ ≤ 0.0024 * W u ∧ ‖D u l p‖ ≤ 0.6 * W u := by
    have ih := launch_word hs ht hf u hu (hu'.le.trans hw6)
      (fun v hv hv' => h v hv (hv'.trans hu'))
    constructor
    · exact ih.1.trans (by linarith only [h u hu hu', W_pos u])
    · exact ih.2.trans (by linarith only [h u hu hu', W_pos u])
  have weak (u : List Bool) : ‖D u g p‖ ≤ ‖D u f p‖ := by
    rw [show D u g p = P.trace (D u f p) from D_clm u tr hs]
    exact P.trace_le _
  have dn := (norm_word hg ht hw hw6
    (fun u hu hu' => (weak u).trans (h u hu hu'))
    (fun u hu hu' => (lower u hu hu').1)).trans (add_le_add_left (weak w) _)
  refine ⟨dn, ?_⟩
  have eql : (fun q => n q • l q) =ᶠ[𝓝 p] fun q => fr (f q) := by
    filter_upwards [sn.continuousAt.eventually_ne hn] with q hq
    exact smul_inv_smul₀ hq _
  have de : D w (fun q => n q • l q) p = P.free (D w f p) :=
    (D_congr w eql).trans (D_clm w fr hs)
  have hl : ‖l p‖ ≤ 200 := by
    change ‖‖P.trace (f p)‖⁻¹ • P.free (f p)‖ ≤ 200
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by linarith only [ht] : 0 < ‖P.trace (f p)‖)]
    linarith only [hf, ht]
  refine launch_from_product ht (W_pos w).le hl (P.free_le (D w f p)) dn ?_
  rw [← de]
  exact D_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (by norm_num) (by norm_num) (by norm_num)
    (fun x y => by rw [one_mul]; exact norm_smul_le x y) sn sl hw hw6
    (fun u hu hu' => (lower u hu hu').1) (fun u hu hu' => (lower u hu hu').2)
termination_by w.length
decreasing_by exact hu'

/-- Mixed derivatives through order six with explicit dependence on the top
adjoint derivative. Only lower nonempty words require a prior bound. -/
theorem launch_bound (hs : ContDiffAt ℝ ∞ f p) (ht : 1 ≤ ‖P.trace (f p)‖)
    (hf : ‖P.free (f p)‖ ≤ 200) (w : List Bool) (hw : 0 < w.length) (hw6 : w.length ≤ 6)
    (h : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u f p‖ ≤ 0.002 * W u) :
    ‖D w (fun q => P.launch (f q)) p‖ ≤ 218 * ‖D w f p‖ + 0.16 * W w :=
  (launch_word P hs ht hf w hw hw6 h).2

end
end Navier.Shear.Nonlinear.Jet

/-- info: 'Navier.Shear.Nonlinear.Jet.launch_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.launch_bound
