import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectBasic

/-! # The directed defect is nonnegative for every far source

First identify the three reconstructed edge coefficients of a wall source using
the library Hessian formula. Then integrate the defect and all three tests for a
source strictly below the wall. A source on the axis uses the wall identity directly.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectWall

open Electrostatics Challenge Offplane.Side Finset MeasureTheory DefectBasic
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {k l : Fin n} {v e s : Space} {b : ℝ}

/-- A symmetric kernel vanishing on the diagonal. -/
structure SymmetricZero (K : Fin 3 → Fin 3 → ℝ) : Prop where
  symm : ∀ i j, K i j = K j i
  diag : ∀ i, K i i = 0

private theorem hom_comm (a b : ℝ) : hom4 a b = hom4 b a := by unfold hom4; ring

theorem base_symm (A B : Node p k l v e) : SymmetricZero (kernel baseKernel A B) := by
  constructor
  · intro i j
    unfold kernel baseKernel
    rw [hom_comm]
    ring
  intro i
  simp [kernel, baseKernel]

theorem tip_symm (A B : Node p k l v e) : SymmetricZero (kernel tipKernel A B) := by
  constructor
  · intro i j
    unfold kernel tipKernel
    rw [hom_comm]
    ring
  intro i
  simp [kernel, tipKernel]

private def test (W : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) : ℝ :=
  1 / 2 * ∑ i, ∑ j, W i j * (d i - d j) ^ 2

/-- Recover the half-sum convention of the wall certificate. Each ordered edge
contributes half its weight, even if W has no symmetry or positivity property. -/
private theorem recover (W : Fin 3 → Fin 3 → ℝ) {K : Fin 3 → Fin 3 → ℝ}
    (hK : SymmetricZero K) :
    pair K (test W ![1, 0, 0]) (test W ![0, 1, 0]) (test W ![1, 1, 0]) =
      1 / 2 * ∑ i, ∑ j, W i j * K i j := by
  simp [test, pair, Fin.sum_univ_three, hK.diag, hK.symm 1 0, hK.symm 2 0, hK.symm 2 1]
  ring

/-- This equality compares the actual curvature tests to the signed atoms
before applying any definite-Hessian hypothesis. -/
theorem pairing_wall (f : Frame p k l v e b) (A : Node p k l v e)
    {K : Fin 3 → Fin 3 → ℝ} (hK : SymmetricZero K) (σ : ℝ × ℝ) :
    pairing A K (form A (wall p k l v σ)) =
      1 / 2 * ∑ i, ∑ j, edge p k l v A.x σ i j * K i j := by
  have atDir {ξ : Space} (hξ : ⟪v, ξ⟫ = 0) :
      form A (wall p k l v σ) ξ =
        test (edge p k l v A.x σ) (tilt p k l A.x ξ) := by
    unfold form test Node.x
    rw [wall_curve f.unit f.level f.distinct f.tangent f.perp f.nonzero A.up σ hξ]
    ring
  have vu : tilt p k l A.x A.u = ![1, 0, 0] := A.tu
  have vw : tilt p k l A.x A.w = ![0, 1, 0] := A.tw
  rw [pairing, atDir A.vu, atDir A.vw, atDir (ξ := A.u + A.w)
    (by rw [inner_add_right, A.vu, A.vw, add_zero]), vu, vw, A.tuw]
  exact recover _ hK

/-- All wall sources have nonnegative directed defect. -/
theorem on_wall (f : Frame p k l v e b) (A B : Node p k l v e) (σ : ℝ × ℝ) :
    0 ≤ psi A B (wall p k l v σ) := by
  rw [psi, first, second, pairing_wall f A (base_symm A B), pairing_wall f B (tip_symm A B)]
  rw [sub_nonneg, le_sub_iff_add_le, add_comm]
  exact wall_certificate f.unit f.level f.distinct f.tangent f.perp f.nonzero A.up B.up σ

private theorem scaled (a : ℝ) {g : Space → ℝ} (hg : Sweeps p k l e v s g) :
    Sweeps p k l e v s (fun w => g w * a) := by
  simp only [Sweeps, ← mul_assoc, integral_mul_const, hg.2, and_true]
  exact hg.1.mul_const _

private theorem plus {g h : Space → ℝ} (hg : Sweeps p k l e v s g)
    (hh : Sweeps p k l e v s h) : Sweeps p k l e v s (fun w => g w + h w) := by
  simp only [Sweeps, mul_add, integral_add hg.1 hh.1, hg.2, hh.2, and_true]
  exact hg.1.add hh.1

/-- The source pairing is reproduced by the actual Poisson density without
any condition on K. The curvature tests are linear in the source measure. -/
theorem swept_pair (f : Frame p k l v e b) (A : Node p k l v e)
    (K : Fin 3 → Fin 3 → ℝ) (below : ⟪e, s - p k⟫ < 0) :
    Sweeps p k l e v s (fun w => pairing A K (form A w)) := by
  have hf (ξ : Space) : Sweeps p k l e v s (fun w => form A w ξ) := by
    have hc := swept_unit_curve f.unit f.level f.distinct f.tangent f.perp f.nonzero
      below (A.above f) ξ
    simpa only [form, mul_neg, mul_one_div, neg_div] using scaled (-(1 / 3)) hc
  exact plus (plus (scaled _ (hf A.u)) (scaled _ (hf A.w))) (scaled _ (hf (A.u + A.w)))

/-- Integrate the wall inequality for a source strictly below the marked line. -/
theorem below_wall (f : Frame p k l v e b) (A B : Node p k l v e)
    (below : ⟪e, s - p k⟫ < 0) : 0 ≤ psi A B s := by
  obtain ⟨hd, hD⟩ := swept_unit_defect f.unit f.level f.distinct f.tangent f.perp f.nonzero
    below (A.above f) (B.above f)
  obtain ⟨ha, hA⟩ := swept_pair f A (kernel baseKernel A B) below
  obtain ⟨hb, hB⟩ := swept_pair f B (kernel tipKernel A B) below
  simp only at hd hD ha hA hb hB
  have join := integral_sub (hd.sub ha) hb
  simp only [Pi.sub_apply] at join
  rw [psi, first, second, ← hD, ← hA, ← hB, ← integral_sub hd ha, ← join]
  apply integral_nonneg
  intro σ
  simp only [← mul_sub]
  exact mul_nonneg (poisson_nonneg below.le σ) (on_wall f A B σ)

/-- All sources in the closed lower half-space obey the one-source inequality.
An axial positive charge is permitted. -/
theorem far (f : Frame p k l v e b) (A B : Node p k l v e)
    (below : ⟪e, s - p k⟫ ≤ 0) : 0 ≤ psi A B s := by
  rcases below.eq_or_lt with eq | lt
  · obtain ⟨z, t, rfl⟩ := lift_surj f.unit f.level f.distinct f.tangent f.perp f.nonzero s
    rw [lift_side f.tangent f.perp] at eq
    have := f.nonzero
    have hz := (mul_eq_zero.mp eq).resolve_right (by positivity : ‖e‖ ^ 2 ≠ 0)
    have hwall : place p k l e z + t • v = wall p k l v (z.1, t) := by
      simp only [place, wall, hz, zero_smul, add_zero]
    rw [hwall]
    exact on_wall f A B _
  exact below_wall f A B lt

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectWall
