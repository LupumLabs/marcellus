import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldLift
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldControl

/-! # Relate the four spatial equations to the augmented fold system

Along the Cramer lift the unit equation vanishes. Each other
coordinate is a smooth factor times one of the four spatial
equations. These identities hold before differentiation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldLink

open Electrostatics Challenge Folds Prepared Polar EventModel EventPhysical FoldSection

set_option autoImplicit false
noncomputable section

open FoldLift FoldScale FoldControl Filter Topology

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x b : Space}

def testAt (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (b y : Space) :=
  system (line p q i) (FoldLift.lift p q i b y)

def up (p : Fin n → Space) (i : Fin n) (y : Space) := (r2 y (p i))⁻¹

def tilt (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (b : Space)
    (a : Axis) (y : Space) := ‖col p q i b y‖⁻¹ * (r2 y (p i)^2)⁻¹ * b a

theorem first_eq (ne : col p q i b x ≠ 0) : (testAt p q i b x).1 = 0 := by
  change ‖FoldLift.axis p q i b x‖^2 - 1 = 0
  rw [FoldLift.unit ne,one_pow,sub_self]

theorem second_eq (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (b : Space) (a : Axis) :
    (testAt p q i b x).2.1 a =
      up p i x * EventModel.residual p q i x (exactInput p x) a := by
  change field (height p q i x).1 (height p q i x).2 x a = _
  rw [FoldSection.shifted,EventPhysical.force off,up,r2,inv_mul_cancel_left₀
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))]

theorem third_eq (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (b : Space) (a : Axis) :
    (testAt p q i b x).2.2 a = tilt p q i b a x * (mat p q i x).det := by
  change jacobian (height p q i x).1 (height p q i x).2 x (FoldLift.axis p q i b x) a = _
  have nz : r2 x (p i)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (dist_ne_zero.mpr (off i)))
  have eq := congrArg ((r2 x (p i)^2)⁻¹ • ·) (solves off q i b)
  rw [inv_smul_smul₀ nz] at eq
  rw [FoldSection.shifted,FoldLift.axis,map_smul,eq]
  simp only [tilt,PiLp.smul_apply,smul_eq_mul]
  ring

theorem smooth_up (off : ∀ j, x ≠ p j) (i : Fin n) : DifferentiableAt ℝ (up p i) x :=
  ((differentiableAt_id.dist ℝ (differentiableAt_const _) (off i)).pow 2).inv
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))

theorem smooth_tilt (off : ∀ j, x ≠ p j) (ne : col p q i b x ≠ 0) (a : Axis) :
    DifferentiableAt ℝ (tilt p q i b a) x := by
  have f := (((FoldLift.smooth off q i b).norm ℝ ne).inv (norm_ne_zero_iff.mpr ne))
  have d := (differentiableAt_id.dist ℝ (differentiableAt_const _) (off i)).pow 2
  exact (f.mul ((d.pow 2).inv (pow_ne_zero _ (pow_ne_zero _ (dist_ne_zero.mpr
    (off i)))))).mul_const _

theorem critical (z : EventZeros.Vanishing p q i x) (ne : col p q i b x ≠ 0) :
    Critical (height p q i x) x (FoldLift.axis p q i b x) := by
  apply critical_of_zero
  · simpa only [FoldSection.shifted] using z.1
  have eq : testAt p q i b x = 0 := by
    refine Prod.ext (first_eq ne) (Prod.ext ?_ ?_)
    · ext a
      rw [second_eq z.1,z.2.1 a,mul_zero]
      rfl
    ext a
    rw [third_eq z.1,mat,z.2.2,mul_zero]
    rfl
  exact eq

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldLink
