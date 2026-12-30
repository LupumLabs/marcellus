import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRegular
import Max.Hypotheses.PolyMax.Resolution.HeightApolloniusCover

/-! # Generic directions miss every fixed algebraic curve

The initial equations can have multiple factors and every observation
may be singular. An auxiliary finite list supplies transverse equations
at each observation. We use only an inclusion into regular traces,
and count directions with the degree of the original equations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoprime

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology
open JointRegular

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

theorem traces (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q) :
    JointTraces.Covered (locus P Q) := by
  let v : locus P Q → Point := fun x => vec.symm x.val
  obtain ⟨T,_,_,h⟩ := HeightApolloniusCover.coprime (v := v) hp hq cop
    (le_max_left _ Q.totalDegree) (le_max_right _ _)
    (fun x => x.property.1) (fun x => x.property.2)
  let A (r : T) := ⋃ k : Fin 3, regular r.val.1 r.val.2 k
  have all : JointTraces.Covered (⋃ i, A i) :=
    JointTraces.combine fun _ => JointTraces.combine fun _ => JointRegular.traces ..
  apply all.sub
  intro x hx
  obtain ⟨r,hr,a,b,k,nonzero⟩ := h ⟨x,hx⟩
  exact mem_iUnion.mpr ⟨⟨r,hr⟩,mem_iUnion.mpr ⟨k,⟨a,b⟩,nonzero⟩⟩

theorem absent (p : Fin n → Space) (q : Fin n → ℝ)
    (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q) : Absent p q (locus P Q) :=
  (traces hp hq cop).miss p q

theorem rank (h : Charged p q tests B I U g)
    (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree ≤ N) (dq : Q.totalDegree ≤ N)
    (old : S ⊆ B) (inside : (S : Set Space) ⊆ locus P Q) :
    (hits U g I (locus P Q)).card + JointRank.rank (tests N) S ≤
      HeightApolloniusHilbert.rank (fun x : locus P Q => vec.symm x.val) N := by
  rw [← rank_eq]
  exact JointRank.bound h (cut dp dq) (absent p q hp hq cop) old inside (fd _)

theorem cubic (h : Charged p q tests B I U g)
    (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d) :
    6 * (hits U g I (locus P Q)).card ≤ (d+1)*(d+2)*(d+3) :=
  (Nat.mul_le_mul_left _ (JointHits.cost h (cut dp dq) (absent p q hp hq cop) (fd _))).trans
    (JointPolynomial.cost _)

theorem mixed (h : Charged p q tests B I U g)
    (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (large : P.totalDegree + Q.totalDegree ≤ N)
    (old : S ⊆ B) (inside : (S : Set Space) ⊆ locus P Q) :
    (hits U g I (locus P Q)).card + JointRank.rank (tests N) S ≤
      P.totalDegree * Q.totalDegree * (N+2) :=
  (JointRank.bound h (cut (by omega) (by omega))
    (absent p q hp hq cop) old inside (fd N)).trans (restricted hp hq cop large)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoprime
