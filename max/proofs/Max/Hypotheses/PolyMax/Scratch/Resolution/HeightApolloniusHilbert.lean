import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDimension
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Linear growth of the polynomial rank on a spatial sample

Only the values at the given sample enter the rank. Two nonzero
relatively prime polynomials vanishing at the sample give a linear
upper bound by the dimension of their degree-bounded multiples.
The intersection term counts common multiples exactly in the range
where the total degree can accommodate the product.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusHilbert

open HeightApolloniusJet HeightApolloniusDimension MvPolynomial Module

set_option autoImplicit false
noncomputable section

variable {α : Type*} {y : α → Point} {P Q : Poly} {m n N d : ℕ}

def values (y : α → Point) (N : ℕ) : Low N →ₗ[ℝ] (α → ℝ) where
  toFun A x := eval (y x) A.val
  map_add' A B := by ext x; simp
  map_smul' r A := by ext x; simp [smul_eq_C_mul]

def rank (y : α → Point) (N : ℕ) := finrank ℝ (LinearMap.range (values y N))

def times (P : Poly) (h : P.totalDegree + m ≤ N) : Low m →ₗ[ℝ] Low N where
  toFun A := ⟨P * A.val,(mem_restrictTotalDegree ..).mpr ((totalDegree_mul _ _).trans
    ((Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp A.property) _).trans h))⟩
  map_add' A B := Subtype.ext (mul_add P A.val B.val)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

theorem size (hp : P ≠ 0) (h : P.totalDegree + m ≤ N) :
    finrank ℝ (LinearMap.range (times P h)) = finrank ℝ (Low m) := by
  apply LinearMap.finrank_range_of_inj
  intro A B e
  exact Subtype.ext (mul_left_cancel₀ hp (congrArg Subtype.val e))

theorem vanishes (a : ∀ x, eval (y x) P = 0) (h : P.totalDegree + m ≤ N) :
    LinearMap.range (times P h) ≤ LinearMap.ker (values y N) := by
  rintro _ ⟨B,rfl⟩
  rw [LinearMap.mem_ker]
  ext x
  change eval (y x) (P * B.val) = 0
  rw [map_mul,a,zero_mul]

theorem common (hp : P ≠ 0) (cop : IsRelPrime P Q)
    (df : P.totalDegree + (n + Q.totalDegree) ≤ N)
    (dg : Q.totalDegree + (n + P.totalDegree) ≤ N)
    (dh : (P * Q).totalDegree + n ≤ N) :
    LinearMap.range (times P df) ⊓ LinearMap.range (times Q dg) ≤
      LinearMap.range (times (P * Q) dh) := by
  intro z hz
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := Submodule.mem_inf.mp hz
  have eq : P * u.val = Q * v.val := congrArg Subtype.val (hu.trans hv.symm)
  obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left (show P ∣ Q * v.val from ⟨_,eq.symm⟩)
  have h : w.totalDegree ≤ n := by
    by_cases zero : w = 0
    · simp [zero]
    have deg := (mem_restrictTotalDegree ..).mp v.property
    rw [hw,totalDegree_mul_of_isDomain hp zero] at deg
    omega
  refine ⟨⟨w,(mem_restrictTotalDegree ..).mpr h⟩,?_⟩
  rw [← hv]
  apply Subtype.ext
  change P * Q * w = Q * v.val
  rw [hw]
  ring

theorem growth (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (a : ∀ x, eval (y x) P = 0) (b : ∀ x, eval (y x) Q = 0)
    (large : P.totalDegree + Q.totalDegree ≤ N) :
    rank y N ≤ P.totalDegree * Q.totalDegree * (N+2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le large
  let N := P.totalDegree + Q.totalDegree + n
  have df : P.totalDegree + (n + Q.totalDegree) ≤ N := by dsimp [N]; omega
  have dg : Q.totalDegree + (n + P.totalDegree) ≤ N := by dsimp [N]; omega
  have dh : (P * Q).totalDegree + n ≤ N := by
    rw [totalDegree_mul_of_isDomain hp hq]
  have k := Submodule.finrank_mono (sup_le (vanishes a df) (vanishes b dg))
  have l := Submodule.finrank_mono (common hp cop df dg dh)
  have u := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (times P df))
    (LinearMap.range (times Q dg))
  rw [size (mul_ne_zero hp hq)] at l
  rw [size hp,size hq] at u
  have r := (values y N).finrank_range_add_finrank_ker
  have e := mixed n P.totalDegree Q.totalDegree
  rw [show n+P.totalDegree+Q.totalDegree = N by dsimp [N]; omega] at e
  change finrank ℝ (LinearMap.range (values y N)) ≤ P.totalDegree * Q.totalDegree * (N+2)
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusHilbert
