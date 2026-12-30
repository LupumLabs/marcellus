import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCramer
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventZeros

/-! # Cramer's numerator selects a kernel at a simple event

Use the physical ray at the event as a fixed right-hand side.
Surjectivity in strength and space ensures a nonzero numerator.
Off the event the residual of its Jacobian equation is exactly
the determinant times that same fixed vector, up to the radial factor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSection

open Electrostatics Challenge Folds Prepared Polar EventModel EventPhysical FoldCramer

set_option autoImplicit false
noncomputable section

open scoped Matrix

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x v : Space}

def mat (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (y : Space) :=
  matrix p q i y (exactInput p y)

def col (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (b y : Space) : Space :=
  WithLp.toLp 2 ((mat p q i y).cramer (coord b))

def height (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  line p q i (increment p q i x)

theorem shifted (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (y : Space) :
    height p q i y = (p,adjusted p q i y) := by
  exact Prod.ext (Generic.sites ..) rfl

theorem solves (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (b : Space) :
    r2 x (p i)^2 • jacobian p (adjusted p q i x) x (col p q i b x) =
      (mat p q i x).det • b := by
  have h := (action off q i (col p q i b x)).symm.trans
    (Matrix.mulVec_cramer (mat p q i x) (coord b))
  ext a
  exact congrFun h a

theorem onto (crit : Critical (height p q i x) x v)
    (fold : Fold (line p q i) (increment p q i x) x v) (y : Space) :
    ∃ (w : Space) (d : ℝ), jacobian p (adjusted p q i x) x w + d • ray p i x = y := by
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have off : ∀ j, x ≠ p j := by simpa only [shifted] using crit.root.1
  obtain ⟨⟨d,w⟩,h⟩ := fold.onto_force sm crit.root.1 y
  have eq : (d,w) = ((0:ℝ),w) + d • ((1:ℝ),(0:Space)) := by simp
  rw [eq,map_add,map_smul,PolarRegular.axial off,force_fixed sm crit.root.1] at h
  refine ⟨w,d,?_⟩
  simpa only [adjusted,line,Generic.sites] using h

theorem nonzero (crit : Critical (height p q i x) x v)
    (fold : Fold (line p q i) (increment p q i x) x v) :
    col p q i (ray p i x) x ≠ 0 := by
  have off : ∀ j, x ≠ p j := by simpa only [shifted] using crit.root.1
  have ker : jacobian p (adjusted p q i x) x v = 0 := by simpa only [shifted] using crit.ker
  have zero : mat p q i x *ᵥ coord v = 0 := by
    rw [mat,action off,ker]
    rw [show coord 0 = 0 from rfl,smul_zero]
  have ne : coord v ≠ 0 := fun e => crit.ne (by ext a; exact congrFun e a)
  have full (y : Coords) : ∃ (w : Coords) (d : ℝ),
      mat p q i x *ᵥ w + d • coord (ray p i x) = y := by
    let s := r2 x (p i)^2
    have nz : s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (dist_ne_zero.mpr (off i)))
    obtain ⟨w,d,h⟩ := onto crit fold (s⁻¹ • (WithLp.toLp 2 y : Space))
    have eq := congrArg (s • ·) h
    rw [smul_inv_smul₀ nz,smul_add,smul_smul] at eq
    refine ⟨coord w,s*d,?_⟩
    rw [mat,action off]
    exact congrArg coord eq
  intro bad
  exact (FoldCramer.nonzero zero ne full) (congrArg coord bad)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSection
