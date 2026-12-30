import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRank
import Max.Hypotheses.PolyMax.Resolution.HeightApolloniusDescent

/-! # Polynomial tests on actual spatial positions

One sequence of spaces lets the degree, coefficients and the rows
used for interpolation vary after all the directions are chosen.
On any set the observable rank is exactly the rank of polynomial
evaluation at that set, with the ambient spatial metric forgotten.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomial

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

def vec : Point ≃L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

def tests (d : ℕ) : Tests := LinearMap.range (values (fun x : Space => vec.symm x) d)

theorem fd (d : ℕ) : FiniteDimensional ℝ (tests d) := by
  unfold tests
  infer_instance

def locus (P Q : Poly) := {x : Space | eval (vec.symm x) P = 0 ∧ eval (vec.symm x) Q = 0}

theorem cost (d : ℕ) : 6 * finrank ℝ (tests d) ≤ (d+1)*(d+2)*(d+3) :=
  (Nat.mul_le_mul_left _ (LinearMap.finrank_range_le _)).trans_eq (dimension d)

theorem cut (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    Cut (tests d) (locus P Q) := by
  intro x h
  have mem (A : Poly) (ha : A.totalDegree ≤ d) :
      (fun y : Space => eval (vec.symm y) A) ∈ tests d :=
    ⟨⟨A,(mem_restrictTotalDegree ..).mpr ha⟩,rfl⟩
  exact ⟨h _ (mem P hp) (fun _ hy => hy.1),h _ (mem Q hq) (fun _ hy => hy.2)⟩

theorem rank_eq (Z : Set Space) (d : ℕ) :
    JointRank.rank (tests d) Z =
      HeightApolloniusHilbert.rank (fun x : Z => vec.symm x.val) d := by
  have eq : LinearMap.range (JointRank.sample (tests d) Z) =
      LinearMap.range (values (fun x : Z => vec.symm x.val) d) := by
    ext f
    constructor
    · rintro ⟨⟨_,A,rfl⟩,rfl⟩
      exact ⟨A,rfl⟩
    rintro ⟨A,rfl⟩
    exact ⟨⟨_,A,rfl⟩,rfl⟩
  unfold JointRank.rank
  rw [eq]
  rfl

theorem restricted (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (large : P.totalDegree + Q.totalDegree ≤ N) :
    JointRank.rank (tests N) (locus P Q) ≤ P.totalDegree * Q.totalDegree * (N+2) := by
  rw [rank_eq]
  exact growth hp hq cop (fun x => x.property.1) (fun x => x.property.2) large

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomial
