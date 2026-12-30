import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusObservation

/-! # Spatial polynomials testing the true polar constraint

The vector test is the physical force after adjusting one charge to
its uniquely demanded value. Multiplication by that site's squared
radius turns each coordinate into an inverse-fifth power sum with
degree-five polynomial coefficients on every real sheet.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProjection

open HeightApolloniusJet HeightApolloniusVelocity HeightApolloniusObservation
open HeightApolloniusCount SignSpread Challenge Prepared EventModel EventPhysical
open MvPolynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {t : ℝ} {f : ℝ → Point}

def dot (p : Fin n → Space) (i j : Fin n) : Poly :=
  ∑ k, delta (p i) k * delta (p j) k

def plane (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : Fin 3) (j : Fin n) :=
  C (q j) * radii p j * (radii p i * delta (p j) u - dot p i j * delta (p i) u)

def test (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (f : ℝ → Point) (t : ℝ) :=
  Folds.force (line p q i) (Polar.increment p q i (point (f t)),point (f t))

theorem dot_degree (p : Fin n → Space) (i j : Fin n) :
    (dot p i j).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul ..).trans
    (Nat.add_le_add (delta_degree (p i) k) (delta_degree (p j) k))

theorem plane_degree (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : Fin 3) (j : Fin n) :
    (plane p q i u j).totalDegree ≤ 5 := by
  have a := (totalDegree_mul ..).trans
    (Nat.add_le_add (radii_degree p i) (delta_degree (p j) u))
  have b := (totalDegree_mul ..).trans
    (Nat.add_le_add (dot_degree p i j) (delta_degree (p i) u))
  have c := (totalDegree_sub ..).trans (max_le a b)
  apply (totalDegree_mul ..).trans
  refine (Nat.add_le_add (b := 2) ?_ c)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact radii_degree p j

theorem dot_eval (p : Fin n → Space) (i j : Fin n) (f : ℝ → Point) (t : ℝ) :
    observe f (dot p i j) t = ⟪point (f t)-p i,point (f t)-p j⟫ := by
  simp [observe,dot,delta,PiLp.inner_apply,point,mul_comm]

theorem plane_eval (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : Fin 3)
    (j : Fin n) (f : ℝ → Point) (t : ℝ) :
    observe f (plane p q i u j) t = q j * forceTerm (point (f t)) (p i) (p j) u := by
  have de (l : Fin n) : observe f (delta (p l) u) t = (point (f t) - p l) u := by
    rw [observe,delta,map_sub,eval_C,eval_X]
    rfl
  simp only [observe] at de
  have sq := radius p f t
  have inn := dot_eval p i j f t
  simp only [observe] at sq inn
  simp only [observe,plane,map_mul,map_sub,eval_C,sq,inn,de,forceTerm,r2]
  ring

theorem law (off : ∀ j, point (f t) ≠ p j) (q : Fin n → ℝ) (i : Fin n) :
    test p q i f t = 0 ↔
      ∀ u, value f (plane p q i u) (radii p) (fun _ => -(5:ℝ)/2) t = 0 := by
  have eq (u) :
      value f (plane p q i u) (radii p) (fun _ => -(5:ℝ)/2) t =
        dist (point (f t)) (p i)^2 * test p q i f t u := by
    refine Eq.trans ?_ (show EventModel.residual p q i (point (f t))
      (exactInput p (point (f t))) u = _ from by
        simpa only [test,Folds.force,r2,adjusted,line,SignSpread.Generic.sites] using
          EventPhysical.force off q i u)
    unfold EventModel.residual value
    apply Finset.sum_congr rfl
    intro j _
    rw [plane_eval,radius,Curve.inverse_power (k := 5) (e := -5/2) dist_nonneg (by norm_num)]
    unfold exactInput
    ring
  have nz := pow_ne_zero 2 (dist_ne_zero.mpr (off i))
  simp only [eq,mul_eq_zero,or_iff_right nz]
  exact ⟨fun h u => by rw [h]; rfl,fun h => by ext u; exact h u⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProjection
