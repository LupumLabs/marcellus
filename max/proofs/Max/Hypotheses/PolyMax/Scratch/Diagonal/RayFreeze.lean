import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAffineJac
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows

/-! # Recentring at a nonzero critical value

Freeze the physical field and its derivative at a singular position c
whose field has nonzero component in the kernel. The resulting affine
field never vanishes. Its angular numerator on any given chart normal
is exactly the frozen response at c, independently of the evaluation
point. All ratios of field magnitudes remain explicit.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFreeze

open Electrostatics RaySurface RayAtlas RayIntegral RayVolume RayAdjugate RayNormal
open RayAffine RayRatio RayControl
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {f : Plane → Space} {y : Plane} {B : ℝ}

structure Center (p : Fin n → Space) (q : Fin n → ℝ) where
  c : Space
  e : Space
  off : ∀ i, c ≠ p i
  axis : Axis p q c e
  live : fderiv ℝ (field p q) c ≠ 0
  height : ⟪field p q c,e⟫ ≠ 0

variable (Z : Center p q)

def frozen : Model := ⟨Z.c,field p q Z.c,fderiv ℝ (field p q) Z.c,Z.live⟩

theorem height (x : Space) :
    ⟪value (frozen Z) x,Z.e⟫ = ⟪field p q Z.c,Z.e⟫ := by
  unfold value frozen
  dsimp only
  rw [inner_add_left,symmetric_fderiv_field Z.off q,Z.axis.2,inner_zero_right,add_zero]

theorem nonzero (x : Space) : value (frozen Z) x ≠ 0 := by
  intro h
  exact Z.height (by rw [← height Z x,h,inner_zero_left])

theorem numerator (x v w : Space) :
    triple (value (frozen Z) x) ((frozen Z).J v) ((frozen Z).J w) =
      response p q Z.c Z.e (normal v w) := by
  rw [show (frozen Z).J = fderiv ℝ (field p q) Z.c from rfl,
    transfer (trace_fderiv_field Z.off q),
    RayKernel.action_eq (symmetric_fderiv_field Z.off q) (trace_fderiv_field Z.off q)
      Z.axis.1 Z.axis.2,height]
  change normal v w ((-(‖fderiv ℝ (field p q) Z.c‖^2) * ⟪field p q Z.c,Z.e⟫) • Z.e) = _
  rw [map_smul,smul_eq_mul]
  rfl

def Controls (x : Space) (L : Covector) (B : ℝ) :=
  |L (action (fderiv ℝ (field p q) x) (field p q x))| * ‖value (frozen Z) x‖^3 ≤
    B * |response p q Z.c Z.e L| * ‖field p q x‖^3

theorem physical {e : Space} (off : ∀ i, x ≠ p i) (axis : Axis p q x e)
    (L : Covector) (B : ℝ) :
    Controls Z x L B ↔ |response p q x e L| * ‖value (frozen Z) x‖^3 ≤
      B * |response p q Z.c Z.e L| * ‖field p q x‖^3 := by
  rw [Controls,RayNormal.formula off axis]

theorem self (L : Covector) : Controls Z Z.c L 1 := by
  rw [physical Z Z.off Z.axis]
  simp [value,frozen]

theorem project (C : Chart (frozen Z)) {k : Fin 3}
    (h : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (inside : bearing p q (f y) ∈ RayBudget.square) (b : 0 ≤ B)
    (ok : Legal (test C k) (f y)) (paid : Controls Z (f y) (tangent f y) B) :
    |(fderiv ℝ (bearing p q ∘ f) y).det| ≤
      64*B * |(fderiv ℝ (probe (test C k) ∘ f) y).det| := by
  have g := norm_pos_iff.mpr (nonzero Z (f y))
  have a := RayAffineJac.upper hf ok
  dsimp only at a
  rw [numerator Z] at a
  have d := pow_le_pow_left₀ (norm_nonneg _) (RayRows.amplitude h inside) 3
  rw [determinant h hf,abs_div,abs_of_pos (pow_pos h.2 _),div_le_iff₀ (pow_pos h.2 _)]
  apply le_of_mul_le_mul_right _ (pow_pos g 3)
  unfold Controls at paid
  exact (paid.trans (mul_le_mul (mul_le_mul_of_nonneg_left a b) d
    (pow_nonneg (norm_nonneg _) 3) (by positivity))).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFreeze
