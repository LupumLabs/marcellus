import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProjection

/-! # The derivative of the actual demanded increment

The common denominator includes the signed projection minor. The
remaining spatial coefficients have degree at most 2d+6. This
derivative remains useful if the entire graph is polar.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDemand

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet
open HeightApolloniusVelocity HeightApolloniusObservation HeightApolloniusProjection
open HeightApolloniusCount SignSpread Electrostatics MvPolynomial Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {n d : ℕ} {p : Fin n → Space}

def row (V : Triple) (A N B : Poly) :=
  (tangent V A * N + C 2 * A * tangent V N) * B - C 3 * A * N * tangent V B

def coeff (V : Triple) (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :=
  C (q j) * row V (radii p i) (dot p i j) (radii p j)

def terms (f : ℝ → Point) (A N B : Poly) (t : ℝ) :=
  -Real.sqrt (observe f A t) * (observe f N t * observe f B t ^ (-(3:ℝ)/2))

def demand (f : ℝ → Point) (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (t : ℝ) := ∑ j, q j * terms f (radii p i) (dot p i j) (radii p j) t

def mult (f : ℝ → Point) (U A : Poly) (t : ℝ) :=
  -1/(2 * Real.sqrt (observe f A t) * observe f U t)

theorem degree (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) (p : Fin n → Space)
    (q : Fin n → ℝ) (i j : Fin n) :
    (coeff (normal P Q) p q i j).totalDegree ≤ 2*d+6 := by
  have a := radii_degree p i
  have b := radii_degree p j
  have c := dot_degree p i j
  have da := HeightApolloniusJet.degree (vector_degree hp hq) a
  have db := HeightApolloniusJet.degree (vector_degree hp hq) b
  have dc := HeightApolloniusJet.degree (vector_degree hp hq) c
  have left := (totalDegree_mul ..).trans (Nat.add_le_add da c)
  have aux (r : ℝ) := (totalDegree_mul ..).trans (Nat.add_le_add
    (show (C r : Poly).totalDegree ≤ 0 by simp) a)
  have right := (totalDegree_mul ..).trans (Nat.add_le_add (aux 2) dc)
  have fg := (totalDegree_add ..).trans (max_le left (right.trans (by omega)))
  have first := (totalDegree_mul ..).trans (Nat.add_le_add fg b)
  have endTerm := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add (aux 3) c)) db)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_sub ..).trans (max_le (first.trans (by omega)) (endTerm.trans (by omega)))

theorem actual (f : ℝ → Point) (t : ℝ) (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    demand f p q i t = Polar.increment p q i (point (f t)) := by
  rw [demand,Polar.increment,field,inner_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [terms,radius,radius,dot_eval,real_inner_smul_right,weight,
    Curve.inverse_power (e := -3/2) (k := 3) dist_nonneg (by norm_num),
    Real.sqrt_sq dist_nonneg,div_eq_mul_inv]
  ring

theorem one (G : Chart P Q k I f) (ht : t ∈ I) {A B : Poly}
    (a : 0 < observe f A t) (b : 0 < observe f B t) (N : Poly) :
    HasDerivAt (terms f A N B)
      (mult f (normal P Q k) A t *
        (observe f (row (normal P Q) A N B) t * observe f B t ^ (-(5:ℝ)/2))) t := by
  have db := (slope G ht B).rpow_const (p := -(3:ℝ)/2) (Or.inl b.ne')
  have der := ((slope G ht A).sqrt a.ne').neg.mul ((slope G ht N).mul db)
  have eq : observe f B t ^ (-(3:ℝ)/2) = observe f B t ^ (-(5:ℝ)/2) * observe f B t := by
    rw [← Real.rpow_add_one b.ne']
    norm_num
  have sq : -Real.sqrt (observe f A t) = -1/(2*Real.sqrt (observe f A t)) *
      (2*observe f A t) := by
    have pos := Real.sqrt_pos.mpr a
    field_simp
    nlinarith [Real.sq_sqrt a.le]
  have live : observe f (normal P Q k) t ≠ 0 := G.live _ ht
  have pos := Real.sqrt_pos.mpr a
  convert der using 1 <;> try rfl
  simp only [mult,Pi.neg_apply,Pi.mul_apply,show -(3:ℝ)/2-1 = -5/2 by norm_num,eq,sq]
  simp only [observe,row,map_sub,map_add,map_mul,eval_C] at live pos ⊢
  field_simp
  ring

theorem derivative (G : Chart P Q k I f) (ht : t ∈ I) (h : ∀ i, 0 < observe f (radii p i) t)
    (q : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (demand f p q i)
      (mult f (normal P Q k) (radii p i) t *
        value f (coeff (normal P Q) p q i) (radii p) (fun _ => -(5:ℝ)/2) t) t := by
  have step (j) (_ : j ∈ (univ : Finset (Fin n))) :=
    (one G ht (h i) (h j) (dot p i j)).const_mul (q j)
  convert HasDerivAt.fun_sum step using 1 <;> try rfl
  rw [value,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [coeff,observe,map_mul,eval_C]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDemand
