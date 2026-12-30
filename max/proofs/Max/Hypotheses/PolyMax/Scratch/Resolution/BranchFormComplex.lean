import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSquarefree
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Complex squarefreeness by conjugate pairing

A repeated complex factor R gives a real polynomial U = R·conj(R).
Its square divides the square of the real form. It also divides every
squared first derivative. Real squarefreeness forces U to divide the
form and all its derivatives, hence U is constant. The argument does
not assume that R and its conjugate are relatively prime.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormComplex

open MvPolynomial BranchFormGaussian BranchFormShift

set_option autoImplicit false
noncomputable section

variable {σ : Type}

abbrev widen : Poly σ →+* MvPolynomial σ ℂ := MvPolynomial.map Complex.ofRealHom

abbrev bar : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

def paired (R : MvPolynomial σ ℂ) : Poly σ :=
  Finsupp.mapRange Complex.re Complex.zero_re (R * bar R)

theorem conj (R : MvPolynomial σ ℂ) : bar (bar R) = R := by
  ext m
  simp [bar,coeff_map]

theorem real (P : Poly σ) : bar (widen P) = widen P := by
  ext m
  simp [bar,widen,coeff_map]

theorem paired_eq (R : MvPolynomial σ ℂ) : widen (paired R) = R * bar R := by
  apply (map_mapRange_eq_iff Complex.ofRealHom Complex.re Complex.zero_re _).mpr
  intro m
  apply Complex.conj_eq_iff_re.mp
  rw [← coeff_map]
  change coeff m (bar (R * bar R)) = _
  rw [map_mul,conj,mul_comm]

theorem paired_mul (R S : MvPolynomial σ ℂ) : paired (R*S) = paired R * paired S := by
  apply map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_mul,paired_eq,paired_eq,paired_eq,map_mul]
  ring

theorem paired_dvd {P : Poly σ} {R : MvPolynomial σ ℂ} (h : R ∣ widen P) :
    paired R ∣ P*P := by
  obtain ⟨S,e⟩ := h
  refine ⟨paired S,?_⟩
  apply map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [← paired_mul,← e,paired_eq,real,map_mul]

private theorem zero_derivative {P R : MvPolynomial σ ℂ} (h : R * R ∣ P) (i : σ) :
    R ∣ pderiv i P := by
  obtain ⟨S,rfl⟩ := h
  rw [pderiv_mul,pderiv_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left ..) (dvd_mul_right ..)) _)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

variable [Fintype σ] {P U : Poly σ}

private theorem constant_unit (nz : U ≠ 0) (flat : ∀ i, pderiv i U = 0) : IsUnit U := by
  by_cases h : U.totalDegree = 0
  · have c := totalDegree_eq_zero_iff_eq_C.mp h
    have ne : coeff 0 U ≠ 0 := fun e => nz (c.trans (by rw [e,map_zero]))
    exact c.symm ▸ (isUnit_iff_ne_zero.mpr ne).map C
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero h
  have le := lower eq.le
  have nz' : (k+1:ℝ) ≠ 0 := by positivity
  have id : (k+1:ℝ)⁻¹ • shift (k+1) U = U := by
    simp only [shift,number,lap,flat,map_zero,mul_zero,Finset.sum_const_zero,sub_zero,
      Nat.cast_succ,inv_smul_smul₀ nz']
  have drop := (totalDegree_smul_le (k+1:ℝ)⁻¹ _).trans le
  rw [id,eq] at drop
  exact (Nat.not_succ_le_self k drop).elim

theorem common (sf : Squarefree P) (div : U ∣ P) (all : ∀ i, U ∣ pderiv i P) : IsUnit U := by
  obtain ⟨Q,rfl⟩ := div
  have free := IsRelPrime.of_squarefree_mul sf
  apply constant_unit sf.of_mul_left.ne_zero
  intro i
  have hd := all i
  rw [pderiv_mul] at hd
  have h : U ∣ pderiv i U := free.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_right _ _)).mp hd)
  by_contra nz
  have lo := totalDegree_le_of_dvd_of_isDomain h nz
  have pos : 0 < U.totalDegree := by
    by_contra! zero
    exact nz (by rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero zero),pderiv_C])
  have hi := derivative i (show U.totalDegree ≤ U.totalDegree-1+1 by omega)
  omega

theorem extension (sf : Squarefree P) : Squarefree (widen P) := by
  intro R h
  have sqh := paired_dvd h
  rw [paired_mul] at sqh
  have div := sf.dvd_of_squarefree_of_mul_dvd_mul_right sqh
  have prime := sf.squarefree_of_dvd div
  have all (i) : paired R ∣ pderiv i P := by
    have dx := zero_derivative h i
    rw [widen,pderiv_map] at dx
    apply (prime.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp
    rw [sq]
    exact paired_dvd dx
  have unit := (common sf div all).map widen
  rw [paired_eq] at unit
  exact isUnit_of_mul_isUnit_left unit

theorem squarefree {d : ℕ} (hom : P.IsHomogeneous d) (harm : Harmonic P) (nz : P ≠ 0) :
    Squarefree (MvPolynomial.map Complex.ofRealHom P) :=
  extension (BranchFormSquarefree.squarefree hom harm nz)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormComplex
