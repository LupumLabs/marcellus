import Max.Hypotheses.PolyMax.Curve.Power

/-! # Expanding a determinant of polynomial-power sums

Choose one summand independently in each row. A single real exponent
shared by all entries gives one product base per choice, with no
independence hypothesis on these bases.
-/

namespace Max.Hypotheses.PolyMax.Discriminant

open Polynomial Matrix Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {d m : ℕ} {M : ι → Matrix (Fin m) (Fin m) ℝ[X]} {B : ι → ℝ[X]}

def mixed (M : ι → Matrix (Fin m) (Fin m) ℝ[X]) (v : Fin m → ι) :=
  (Matrix.of fun i j => M (v i) i j).det

def product (B : ι → ℝ[X]) (v : Fin m → ι) := ∏ i, B (v i)

theorem mixed_degree (hm : ∀ k i j, (M k i j).natDegree ≤ d) (v : Fin m → ι) :
    (mixed M v).natDegree ≤ m * d := by
  rw [mixed, det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => hm (v (σ i)) (σ i) i).trans ?_)
  simp

theorem product_degree (hb : ∀ i, (B i).natDegree ≤ d) (v : Fin m → ι) :
    (product B v).natDegree ≤ m * d := by
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => hb (v i)).trans ?_)
  simp

theorem eval_product (B : ι → ℝ[X]) (v : Fin m → ι) (t : ℝ) :
    (product B v).eval t = ∏ i, (B (v i)).eval t :=
  map_prod (evalRingHom t) (fun i => B (v i)) univ

theorem product_positive {t : ℝ} (pos : t ∈ Curve.Positive B) :
    t ∈ Curve.Positive (product (m := m) B) := by
  intro v
  rw [eval_product]
  exact prod_pos fun i _ => pos _

theorem expand [Fintype ι] {A : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} (e : ℝ)
    (pos : t ∈ Curve.Positive B)
    (entry : ∀ i j, A i j = ∑ k, (M k i j).eval t * (B k).eval t ^ e) :
    A.det = ∑ v : Fin m → ι, (mixed M v).eval t * (product B v).eval t ^ e := by
  let f : MultilinearMap ℝ (fun _ : Fin m => Fin m → ℝ) ℝ :=
    Matrix.detRowAlternating.toMultilinearMap
  let row (i : Fin m) (k : ι) (j : Fin m) := (M k i j).eval t
  let scale (k : ι) := (B k).eval t ^ e
  have mat : A = Matrix.of (fun i => ∑ k, scale k • row i k) := by
    ext i j
    rw [entry, Matrix.of_apply, Finset.sum_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [mat]
  change f (fun i => ∑ k, scale k • row i k) = _
  rw [f.map_sum (α := fun _ => ι) (fun i k => scale k • row i k)]
  refine sum_congr rfl fun v _ => ?_
  rw [f.map_smul_univ (fun i => scale (v i)) (fun i => row i (v i)), smul_eq_mul,
    mul_comm, eval_product, ← Real.finsetProd_rpow univ _ (fun i _ => (pos (v i)).le)]
  congr 1
  let S := Matrix.of fun i j => M (v i) i j
  change ((evalRingHom t).mapMatrix S).det = (evalRingHom t) S.det
  rw [RingHom.map_det]

end
end Max.Hypotheses.PolyMax.Discriminant
