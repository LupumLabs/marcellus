import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackTerms

/-! # Four spatial tests for a fold at the demanded strength

Three force equations and one determinant equation use one common
cubed denominator. The three force equations are dependent, and the
subsequent rank argument will keep all four tests simultaneously.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackDet

open HeightApolloniusTrack HeightApolloniusSpace HeightApolloniusTrackRadius
open SignSpread.EventModel

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {J : Type*} {p : Fin n → Space} {x : J → Space} {y : Space}
  {M : J → ℝ} {a : ℕ}

def cube (M : J → ℝ) (z : J) := M z * M z * M z

def cost (n : ℕ) := (n*6+6) + (n*6+6) + (n*6+6)

def tests (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    Option (Fin 3) → Space → ℝ
  | none => fun t => (matrix p q i t (exactInput p t)).det
  | some u => fun t => residual p q i t (exactInput p t) u

theorem det {A : Space → Mat}
    (h : ∀ i j, Track p x y M a (fun t => A t i j)) :
    Track p x y (cube M) (a+a+a) (fun t => (A t).det) := by
  have term (i j k l r s : Fin 3) := ((h i j).mul (h k l)).mul (h r s)
  simp only [Matrix.det_fin_three]
  exact ((((term 0 0 1 1 2 2).sub (term 0 0 1 2 2 1)).sub
    (term 0 1 1 0 2 2)).add (term 0 1 1 2 2 0) |>.add (term 0 2 1 0 2 1)).sub
    (term 0 2 1 1 2 0)

theorem boost {f : Space → ℝ} (h : Track p x y M a f) :
    Track p x y (cube M) (a+a+a) f := by
  have one := Track.const (y := y) h.weight 1
  simpa only [mul_one] using! (h.mul one).mul one

theorem four (off : ∀ i, y ≠ p i) (clear : ∀ z i, x z ≠ p i)
    (q : Fin n → ℝ) (i : Fin n) (j : Option (Fin 3)) :
    Track p x y (cube (full p x y)) (cost n) (tests p q i j) := by
  cases j with
  | none =>
    exact det (A := fun t => matrix p q i t (exactInput p t))
      (HeightApolloniusTrackTerms.entry off clear q i)
  | some u => exact boost (HeightApolloniusTrackTerms.field off clear q i u)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackDet
