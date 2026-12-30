import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFast

/-! # Certifying all increments in one well-conditioned plane strip

Choose any unit normal e. If the inverse derivative on the output
plane orthogonal to e costs 2^L and the full inverse costs 2^G,
each labeled increment has its own permitted width. The width can
be negative, in which case the strip accepts no such increment.
Every accepted sender retains its particular starting observation
by a regular trajectory all the way through the transfer.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlab

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteCertificate
open JointWeakDeleteSignal JointWeakDeleteStrip JointWeakDeleteFast
open JointMixedReached RayPruneProjectionAtom
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n G L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}
  {i j : Fin n}

def width (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n)
    (G L : ℕ) (i : Fin n) :=
  (gap p x * slope p q x - 2^(G+L+19) * signal p q i j x) / 2^(2*G+19)

theorem fits : |delta p q x e j i| ≤ width p q x j G L i ↔
    2^(G+19) * (2^L * signal p q i j x + 2^G * |delta p q x e j i|) ≤
      gap p x * slope p q x := by
  rw [width,le_div_iff₀ (by positivity),le_sub_iff_add_le,
    show 2*G+19 = G+19+G by omega,show G+L+19 = G+19+L by omega,
    pow_add _ (G+19) G,pow_add _ (G+19) L]
  exact iff_of_eq (by congr 1; ring)

omit [NeZero n] in
theorem plane_bound (unit : ‖e‖ = 1) (u : Space) : ‖u - ⟪u,e⟫ • e‖ ≤ ‖u‖ := by
  have eq := norm_sub_sq_real u (⟪u,e⟫ • e)
  rw [real_inner_smul_right,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs] at eq
  nlinarith only [eq,sq_nonneg ⟪u,e⟫,norm_nonneg u,norm_nonneg (u - ⟪u,e⟫ • e)]

theorem checked (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x G) (unit : ‖e‖ = 1) (fast : Plane p q x L e)
    (hit : |delta p q x e j i| ≤ width p q x j G L i) : Checked p q i j x := by
  let u := shift p q x j i
  have eq : ⟪u,e⟫ = delta p q x e j i := change ..
  have ortho : ⟪u - ⟪u,e⟫ • e,e⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    ring
  apply JointWeakDeleteFast.split active root gain (sub_add_cancel u (⟪u,e⟫ • e)).symm
    (fast _ ortho)
  apply le_trans _ (fits.mp hit)
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs,← eq,central]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (plane_bound unit u) (by positivity)) le_rfl) (by positivity)

theorem survives (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x G) (unit : ‖e‖ = 1) (fast : Plane p q x L e)
    (hit : |delta p q x e j i| ≤ width p q x j G L i) : ¬stopsAt p q i j x :=
  JointWeakDeleteCertificate.survives active (checked active root gain unit fast hit)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlab
