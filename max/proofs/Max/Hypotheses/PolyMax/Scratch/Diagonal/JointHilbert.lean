import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoprime

/-! # Pay only for the polynomial restrictions left on the observed set

Below the product degree the two spaces of multiples have zero
intersection. At the smallest usable degree this often saves most
of the naive cubic budget. In particular a line can meet two chosen
directions at most, and a plane conic can meet five at most.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHilbert

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

variable {α : Type*} {y : α → Point} {u v : ℕ}

theorem short (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (a : ∀ x, eval (y x) P = 0) (b : ∀ x, eval (y x) Q = 0)
    (dp : P.totalDegree + u ≤ N) (dq : Q.totalDegree + v ≤ N)
    (small : N < P.totalDegree + Q.totalDegree) :
    rank y N + finrank ℝ (Low u) + finrank ℝ (Low v) ≤ finrank ℝ (Low N) := by
  have trivial : LinearMap.range (times P dp) ⊓ LinearMap.range (times Q dq) = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨⟨A,ha⟩,⟨B,hb⟩⟩ := Submodule.mem_inf.mp hz
    have eq : P * A.val = Q * B.val := congrArg Subtype.val (ha.trans hb.symm)
    obtain ⟨W,hw⟩ := cop.dvd_of_dvd_mul_left (show P ∣ Q * B.val from ⟨_,eq.symm⟩)
    by_cases zero : W = 0
    · rw [← hb]
      change times Q dq B = 0
      apply Subtype.ext
      change Q * B.val = 0
      rw [hw,zero,mul_zero,mul_zero]
    have deg := (mem_restrictTotalDegree ..).mp B.property
    rw [hw,totalDegree_mul_of_isDomain hp zero] at deg
    omega
  have cap := Submodule.finrank_mono (sup_le (vanishes a dp) (vanishes b dq))
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (times P dp))
    (LinearMap.range (times Q dq))
  rw [trivial,finrank_bot,size hp,size hq] at sum
  have dim := (values y N).finrank_range_add_finrank_ker
  unfold rank
  omega

theorem price (h : Charged p q tests B I U g)
    (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree + u ≤ N) (dq : Q.totalDegree + v ≤ N)
    (small : N < P.totalDegree + Q.totalDegree) (old : S ⊆ B)
    (inside : (S : Set Space) ⊆ locus P Q) :
    6 * ((hits U g I (locus P Q)).card + JointRank.rank (tests N) S)
      + (u+1)*(u+2)*(u+3) + (v+1)*(v+2)*(v+3) ≤ (N+1)*(N+2)*(N+3) := by
  have le := JointCoprime.rank h hp hq cop (N := N) (by omega) (by omega) old inside
  have hi := short (y := fun x : locus P Q => vec.symm x.val) hp hq cop
    (fun x => x.property.1) (fun x => x.property.2) dp dq small
  rw [← dimension,← dimension,← dimension]
  omega

theorem line (h : Charged p q tests B I U g)
    (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree = 1) (dq : Q.totalDegree = 1) :
    (hits U g I (locus P Q)).card ≤ 2 := by
  have le := price (N := 1) (u := 0) (v := 0) h hp hq cop (by omega) (by omega)
    (by omega) (Finset.empty_subset B) (by simp)
  omega

theorem conic (h : Charged p q tests B I U g)
    (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree = 1) (dq : Q.totalDegree = 2) :
    (hits U g I (locus P Q)).card ≤ 5 := by
  have le := price (N := 2) (u := 1) (v := 0) h hp hq cop (by omega) (by omega)
    (by omega) (Finset.empty_subset B) (by simp)
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHilbert
