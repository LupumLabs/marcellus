import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaFormula

/-! # A uniform finite cost for the correction

An explicit separated expansion uses at most 122 terms. This
constant is independent of the strengths and of the sample size.
Only the even and odd Cauchy terms remain outside the expansion.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaRemainder

open InertiaCircle InertiaFormula Separation
set_option autoImplicit false
noncomputable section

variable {K : Branch → Branch → ℝ} {k : ℕ}

private theorem square (h : Fits k K) : Fits (k*k) (fun a c => K a c ^ 2) := by
  simpa only [sq] using mul h h

theorem m_fit (q : Fin 2 → ℝ) (v : ℝ) :
    Fits 2 (fun a c => m q a c + v) := by
  refine Separation.change (add (left (fun a => q 0 * (1/rad a ^ 3)/2 + q 1 + v))
    (right (fun c => q 0 * (1/rad c ^ 3)/2))) fun a c => ?_
  unfold m Secant.mean
  ring

theorem len_fit (v : ℝ) : Fits 8 (fun a c => len (x a c-v) (y a c)) := by
  have h : Fits 2 (fun a c => x a c-v) :=
    Separation.change (add (left (fun a => rad a ^ 2/2-v))
      (right (fun c => rad c ^ 2/2))) fun a c => by unfold x; ring
  have g : Fits 2 y := add (left ordinate) (right ordinate)
  exact add (square h) (square g)

theorem product_fit :
    Fits 3 (fun a c => product (rad a) (rad c)) := by
  have h (i j : ℕ) := simple (fun a => rad a ^ i * (1/(4*rad a ^ 6)))
    (fun c => rad c ^ j * (1/rad c ^ 6))
  refine Separation.change (add (add (h 4 0) (h 2 2)) (h 0 4)) fun a c => ?_
  unfold InertiaFormula.product
  ring

theorem theta_fit : Fits 3 (fun a c => theta (rad a) (rad c)) := by
  have h := add (left (fun a => 2-3/4 * rad a ^ 2))
    (right (fun c => -(3/4) * rad c ^ 2))
  refine Separation.change (add h (simple (fun a => 3/2*rad a) rad)) fun a c => ?_
  unfold theta
  ring

theorem radial_fit :
    Fits 22 (fun a c => radial (rad a) (rad c) (angle a c)) := by
  have h (j : ℕ) := mul (mul (add (left rad) (right rad))
    (left (fun a => 1/(2*rad a ^ j)))) (right (fun c => 1/rad c ^ j))
  have g : Fits 8 angle := sub (Separation.scale 2 (square (add (left ordinate) (right ordinate))))
    (square (add (left (fun a => rad a ^ 2/2)) (right (fun c => rad c ^ 2/2))))
  exact sub (mul (h 3) g) (mul (h 2) theta_fit)

theorem cost (q : Fin 2 → ℝ) : Fits 122 (correction q) := by
  have hm : Fits 2 (m q) := by simpa only [add_zero] using m_fit q 0
  have h₀ : Fits 8 (fun a c => len (x a c) (y a c)) := by
    simpa only [sub_zero] using len_fit 0
  have h₁ := sub (mul (square hm) hm)
    (mul (mul (square hm) (left (fun _ => 3*q 1/4))) (len_fit 2))
  have h₂ := mul (Separation.scale (q 0 ^ 2) product_fit) (sub
    (Separation.scale (3*q 1) (square (add (left ordinate) (right ordinate))))
    (mul (m_fit q (q 1)) h₀))
  have h₃ := Separation.scale (q 0 * q 1 ^ 2) radial_fit
  refine Separation.change (add (add h₁ h₂) h₃) fun a c => ?_
  simp only [correction,pow_succ (m q a c) 2,y]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaRemainder
