import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLinear

/-! # Transfer-time and spatial Taylor error of the determinant

Use the adjugate differential, which is defined at singular matrices.
All estimates are at the unsigned slope of the central configuration.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedVolume

open Electrostatics Conditioned SignSpread EventModel JointMixedLinear

set_option autoImplicit false
noncomputable section

private theorem product {L H E a b c d e f r s t : ℝ}
    (hb : |b| ≤ L) (hc : |c| ≤ L) (hd : |d| ≤ L) (he : |e| ≤ L) (hf : |f| ≤ L)
    (u : |a-d| ≤ H) (v : |b-e| ≤ H) (w : |c-f| ≤ H)
    (u' : |a-d-r| ≤ E) (v' : |b-e-s| ≤ E) (w' : |c-f-t| ≤ E) :
    |a*b*c - d*e*f - (r*e*f + d*s*f + d*e*t)| ≤ 3*(H^2*L + E*L^2) := by
  have lp := (abs_nonneg _).trans hb
  have hp := (abs_nonneg _).trans u
  have ep := (abs_nonneg _).trans u'
  rw [show a*b*c - d*e*f - (r*e*f + d*s*f + d*e*t) =
    (a-d)*(b-e)*c + (a-d)*e*(c-f) + d*(b-e)*(c-f) +
    (a-d-r)*e*f + d*(b-e-s)*f + d*e*(c-f-t) by ring]
  have add (x y z a b c : ℝ) :
      |x+y+z+a+b+c| ≤ |x|+|y|+|z|+|a|+|b|+|c| := by
    exact (abs_add_le ..).trans (add_le_add_left ((abs_add_le ..).trans
      (add_le_add_left ((abs_add_le ..).trans (add_le_add_left ((abs_add_le ..).trans
        (add_le_add_left (abs_add_le ..) _)) _)) _)) _)
  refine (add ..).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ H*H*L + H*L*H + L*H*H + E*L*L + L*E*L + L*L*E := by gcongr
    _ = _ := by ring

def volume (A B : Mat) := Matrix.trace (A.adjugate * B)

private theorem formula (A B : Mat) :
    volume A B =
      let m (i j k : Axis) := B 0 i * A 1 j * A 2 k + A 0 i * B 1 j * A 2 k + A 0 i * A 1 j * B 2 k
      m 0 1 2 - m 0 2 1 - m 1 0 2 + m 1 2 0 + m 2 0 1 - m 2 1 0 := by
  simp only [volume,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Axis]
  simp [Matrix.adjugate_fin_three,Fin.sum_univ_succ]
  ring

theorem determinant {L H E : ℝ} (A B D : Mat) (a : ∀ i j, |A i j| ≤ L)
    (b : ∀ i j, |B i j| ≤ L) (step : ∀ i j, |B i j - A i j| ≤ H)
    (err : ∀ i j, |B i j - A i j - D i j| ≤ E) :
    |B.det - A.det - volume A D| ≤ 18*(H^2*L + E*L^2) := by
  have h (i j k : Axis) := abs_le.mp (product (b 1 j) (b 2 k) (a 0 i) (a 1 j) (a 2 k)
    (step 0 i) (step 1 j) (step 2 k) (err 0 i) (err 1 j) (err 2 k))
  rw [Matrix.det_fin_three,Matrix.det_fin_three,formula,abs_le]
  dsimp only
  constructor <;> linarith only [h 0 1 2,h 0 2 1,h 1 0 2,h 1 2 0,h 2 0 1,h 2 1 0]

variable {n : ℕ} {p : Fin n → Space} {q b : Fin n → ℝ} {x y : Space} {g ρ u : ℝ}

def linear (p : Fin n → Space) (q b : Fin n → ℝ) (x : Space) (u : ℝ) (v : Space) :=
  volume (J p q x) (DJ p q x v + u • J p b x)

theorem quadratic (h : Step p q b x y g ρ u) :
    |(J p (q + u • b) y).det - (J p q x).det - linear p q b x u (y-x)| ≤
      2^39 * slope p q x ^ 3 * ρ^2 := by
  let s := slope p q x
  have nn : 0 ≤ s := slope_nonneg ..
  have a (i j) : |J p q x i j| ≤ 64*s := (size h.off q i j).trans (by change 4*s ≤ _; linarith)
  have f (i j) : |J p (q + u • b) y i j| ≤ 64*s := by
    apply (size h.clear _ i j).trans
    have k : slope p (q + u • b) y ≤ 12*s := h.moving
    linarith only [nn,k]
  refine (determinant _ _ _ a f h.change h.quadratic).trans ?_
  change 18*((16384*s*ρ)^2*(64*s) + (131072*s*ρ^2)*(64*s)^2) ≤ 2^39*s^3*ρ^2
  linarith only [show 0 ≤ s^3*ρ^2 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedVolume
