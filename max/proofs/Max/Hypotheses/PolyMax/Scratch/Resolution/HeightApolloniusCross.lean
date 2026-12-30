import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusJet

/-! # The spatial tangent to a pair of polynomial constraints

The three minors form the cross product of the gradients. When the
k-th minor is live, appending the k-th coordinate gives a regular
polynomial system. Its inverse carries the vertical unit vector to
the spatial tangent divided by that minor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCross

open HeightApolloniusJet MvPolynomial Finset Filter Topology
open scoped ContDiff Matrix

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {x : Point} {k : Fin 3} {d : ℕ}

def minor (P Q : Poly) (i j : Fin 3) :=
  pderiv i P * pderiv j Q - pderiv j P * pderiv i Q

def normal (P Q : Poly) : Triple := ![minor P Q 1 2,minor P Q 2 0,minor P Q 0 1]

/-- A pair of independent ambient gradients at a spatial point. -/
def Transverse (P Q : Poly) (x : Point) := ∃ k, eval x (normal P Q k) ≠ 0

def system (P Q : Poly) (k : Fin 3) : Triple := ![P,Q,X k]

def jac (F : Triple) (x : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => eval x (pderiv j (F i))

def vertical (r : ℝ) : Point := ![0,0,r]

theorem vector_degree (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) (k : Fin 3) :
    (normal P Q k).totalDegree ≤ 2*d := by
  have bd (i j) : (minor P Q i j).totalDegree ≤ 2*d := by
    rw [two_mul]
    apply (totalDegree_sub ..).trans
    apply max_le
    · exact (totalDegree_mul ..).trans (Nat.add_le_add
        ((partial_degree P i).trans hp) ((partial_degree Q j).trans hq))
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((partial_degree P j).trans hp) ((partial_degree Q i).trans hq))
  fin_cases k
  · exact bd 1 2
  · exact bd 2 0
  exact bd 0 1

theorem det (P Q : Poly) (k : Fin 3) (x : Point) :
    (jac (system P Q k) x).det = eval x (normal P Q k) := by
  fin_cases k <;>
    simp [jac,system,Matrix.det_fin_three,Matrix.cons_val_two,pderiv_X,
      normal,minor]
  ring

theorem regular {F : Triple} (step : (jac F x).det ≠ 0) :
    Function.Injective (fderiv ℝ (evaluate F) x) := by
  have eq (v : Point) : jac F x *ᵥ v = fderiv ℝ (evaluate F) x v := by
    ext i
    rw [derivative,Matrix.mulVec,dotProduct]
    exact sum_congr rfl fun _ _ => mul_comm ..
  intro u v e
  have zero : jac F x *ᵥ (u-v) = 0 := by
    rw [Matrix.mulVec_sub,eq,eq,e,sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero step zero)

theorem inverse {F : Triple} (step : (jac F x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph Point Point, (e : Point → Point) = evaluate F ∧
      x ∈ e.source ∧ ContDiffAt ℝ ω e.symm (evaluate F x) := by
  have ker : (fderiv ℝ (evaluate F) x).toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (regular step)
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ (evaluate F) x) ker
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp ker)))
  have h := vector F x
  have hd : HasFDerivAt (evaluate F) (A : Point →L[ℝ] Point) x :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have nz : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨h.toOpenPartialHomeomorph _ hd nz,rfl,h.mem_toOpenPartialHomeomorph_source hd nz,
    h.to_localInverse hd nz⟩

theorem motion (P Q : Poly) (k : Fin 3) (x : Point) :
    fderiv ℝ (evaluate (system P Q k)) x (evaluate (normal P Q) x) =
      vertical (eval x (normal P Q k)) := by
  ext i
  rw [derivative]
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_three,system,Matrix.cons_val_two,pderiv_X,Pi.single_apply,
      vertical,evaluate,normal,minor] <;> ring

theorem scale (h : eval x (normal P Q k) ≠ 0) :
    fderiv ℝ (evaluate (system P Q k)) x
      ((eval x (normal P Q k))⁻¹ • evaluate (normal P Q) x) = vertical 1 := by
  rw [map_smul,motion]
  ext i
  fin_cases i <;> simp [vertical,Matrix.cons_val_two,h]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCross
