import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayGradient

/-! # A single differentiated field coordinate on the spatial graph

The numerator after differentiation has degree at most 2d+3.
Each original source still contributes exactly one term. Both
the parallelism test and the derivative use the actual signed
weights, with no assumption of a nonzero total charge.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayCoordinate

open Electrostatics HeightApolloniusRayChart HeightApolloniusJet HeightApolloniusCross
open HeightApolloniusSheet HeightApolloniusObservation HeightApolloniusEquilibrium
open HeightApolloniusVelocity HeightApolloniusCount MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k j : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

def transverse (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (j u : Fin 3) (i : Fin n) :=
  coeff p q u i - C (c u / c j) * coeff p q j i

def response (V : Triple) (A B : Poly) :=
  tangent V A * B + C (-(3:ℝ)/2) * A * tangent V B

def rate (V : Triple) (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) (i : Fin n) :=
  response V (coeff p q j i) (radii p i)

theorem small (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (j u : Fin 3) (i : Fin n) :
    (transverse p q c j u i).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (max_le (low ..)
    ((totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact low ..)))

theorem project (nz : c j ≠ 0) (p : Fin n → Space) (q : Fin n → ℝ) (f : ℝ → Point)
    (t : ℝ) : Parallel c (field p q (point (f t))) ↔
      ∀ u, value f (transverse p q c j u) (radii p) (fun _ => -(3:ℝ)/2) t = 0 := by
  have eq (u) : value f (transverse p q c j u) (radii p) (fun _ => -(3:ℝ)/2) t =
      field p q (point (f t)) u - (code c j (field p q (point (f t))) • c) u := by
    rw [code,PiLp.smul_apply,smul_eq_mul,← component,← component]
    simp only [value,observe,transverse,map_sub,map_mul,eval_C,sub_mul,sum_sub_distrib]
    congr 1
    rw [Finset.sum_div,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp only [eq,sub_eq_zero]
  exact ⟨fun h u => by rw [restore nz h],fun h => ⟨_,by ext u; exact h u⟩⟩

theorem degree (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) (i : Fin n) :
    (rate (normal P Q) p q j i).totalDegree ≤ 2*d+3 := by
  have a := low p q j i
  have b := radii_degree p i
  have da := HeightApolloniusJet.degree (vector_degree hp hq) a
  have db := HeightApolloniusJet.degree (vector_degree hp hq) b
  have ca := (totalDegree_mul ..).trans
    (Nat.add_le_add (show (C (-(3:ℝ)/2) : Poly).totalDegree ≤ 0 by simp) a)
  exact (totalDegree_add ..).trans (max_le
    (((totalDegree_mul ..).trans (Nat.add_le_add da b)).trans (by omega))
    (((totalDegree_mul ..).trans (Nat.add_le_add ca db)).trans (by omega)))

theorem derivative (G : Chart P Q k I f) (ht : t ∈ I)
    (h : ∀ i, 0 < observe f (radii p i) t) (q : Fin n → ℝ) (j : Fin 3) :
    HasDerivAt (fun s => field p q (point (f s)) j)
      (value f (rate (normal P Q) p q j) (radii p) (fun _ => -(5:ℝ)/2) t /
        observe f (normal P Q k) t) t := by
  simp only [← component,value,Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  have b := h i
  have nz : observe f (normal P Q k) t ≠ 0 := G.live _ ht
  have eq : observe f (radii p i) t ^ (-(3:ℝ)/2) =
      observe f (radii p i) t ^ (-(5:ℝ)/2) * observe f (radii p i) t := by
    rw [← Real.rpow_add_one b.ne']
    norm_num
  have db := (slope G ht (radii p i)).rpow_const (p := -(3:ℝ)/2) (Or.inl b.ne')
  convert! (slope G ht (coeff p q j i)).fun_mul db using 1
  simp only [show -(3:ℝ)/2-1 = -5/2 by norm_num,eq]
  simp only [observe,rate,response,map_add,map_mul,eval_C] at nz ⊢
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayCoordinate
