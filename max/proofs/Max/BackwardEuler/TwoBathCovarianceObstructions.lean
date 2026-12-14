import Max.BackwardEuler.TwoBathCovariance
import Mathlib.NumberTheory.SumTwoSquares

/-! # An arithmetic obstruction for Hermitian two-bath receipts

A real rational rank-one projector has a Gaussian-rational unitary lift. A rational
Hermitian projector can require a complex amplitude whose squared norm is not a sum
of two rational squares. This extension allows measurable quadrature cross covariance
while retaining exactly two scalar bath modes. -/

namespace Max.TwoBathCovariance

open Matrix
set_option autoImplicit false

/-- With equal bath variances every Gram has the same exterior reading. -/
theorem equal_temperature_forgets {K : Type*} [CommRing K] (L P P' : Block K) (θ : K) :
    emitted L θ θ P = emitted L θ θ P' := by
  simp only [emitted, weightedGram, ← smul_add, sub_add_cancel]

/-- A single transmitted mode can read the same complete covariance from two
distinct valid real Grams whose cross-correlations have opposite signs. -/
theorem one_mode_cannot_resolve_sign (θ₀ θ₁ : ℚ) :
    let L := gram (1 : ℚ) 0 0
    let P := gram (1/2 : ℚ) (1/2) (1/2)
    let P' := gram (1/2 : ℚ) (-1/2) (1/2)
    L.det = 0 ∧ ValidGram (1/2 : ℚ) (1/2) (1/2) ∧ ValidGram (1/2 : ℚ) (-1/2) (1/2) ∧
      P ≠ P' ∧ emitted L θ₀ θ₁ P = emitted L θ₀ θ₁ P' := by
  refine ⟨by norm_num [gram, det_fin_two], by norm_num [ValidGram], by norm_num [ValidGram], ?_, ?_⟩
  · intro h
    have he := congrFun (congrFun h 0) 1
    norm_num [gram] at he
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [emitted, weightedGram, gram, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, one_apply]

def hermitianGram (p a b r : ℚ) : Block ℂ :=
  !![gaussian p 0, gaussian a b; gaussian a (-b), gaussian r 0]

def GaussianRealizes (P : Block ℂ) : Prop :=
  ∃ Q : Block ℂ, Q.conjTranspose*Q=1 ∧ complexHot Q=P ∧ ∀ i j, GaussianRational (Q i j)

def RationalNorm (p : ℚ) : Prop := ∃ x y : ℚ, x^2+y^2=p

private def complexMix (x y z w : ℚ) : Block ℂ :=
  !![gaussian (-z) w, gaussian x y; gaussian x (-y), gaussian z w]

private def Factor (p a b r : ℚ) : Prop :=
  ∃ x y z w : ℚ, x^2+y^2=p ∧ z^2+w^2=r ∧ x*z+y*w=a ∧ y*z-x*w=b

private theorem hermitian_factor (p a b r : ℚ) :
    GaussianRealizes (hermitianGram p a b r) ↔ p+r=1 ∧ Factor p a b r := by
  constructor
  · rintro ⟨Q,hu,hp,hg⟩
    obtain ⟨x,y,hx⟩ := hg 0 1
    obtain ⟨z,w,hz⟩ := hg 1 1
    have ca := congrArg Complex.re (congrFun (congrFun hp 0) 0)
    have cb := congrArg Complex.re (congrFun (congrFun hp 1) 1)
    have cc := congrArg Complex.re (congrFun (congrFun hp 0) 1)
    have cd := congrArg Complex.im (congrFun (congrFun hp 0) 1)
    have cu := congrArg Complex.re (congrFun (congrFun hu 1) 1)
    simp [complexHot, hermitianGram, gaussian, hx, hz, Complex.mul_re, Complex.mul_im,
      mul_apply, Fin.sum_univ_two] at ca cb cc cd cu
    have h₁ : x*x+y*y=p := by exact_mod_cast ca
    have h₂ : z*z+w*w=r := by exact_mod_cast cb
    have h₃ : x*z+y*w=a := by exact_mod_cast cc
    have h₄ : y*z-x*w=b := by
      have he : -(x*w)+y*z=b := by exact_mod_cast cd
      linarith
    have hn : x*x+y*y+(z*z+w*w)=1 := by exact_mod_cast cu
    exact ⟨by linarith, x,y,z,w,by nlinarith,by nlinarith,h₃,h₄⟩
  · rintro ⟨ht,x,y,z,w,hp,hr,ha,hb⟩
    have ht' : (p : ℝ)+r=1 := by exact_mod_cast ht
    have hp' : (x : ℝ)^2+(y : ℝ)^2=p := by exact_mod_cast hp
    have hr' : (z : ℝ)^2+(w : ℝ)^2=r := by exact_mod_cast hr
    have ha' : (x : ℝ)*z+(y : ℝ)*w=a := by exact_mod_cast ha
    have hb' : (y : ℝ)*z-(x : ℝ)*w=b := by exact_mod_cast hb
    refine ⟨complexMix x y z w, ?_, ?_, ?_⟩
    · apply Matrix.ext
      intro i j
      apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
        simp [complexMix, gaussian, mul_apply, Fin.sum_univ_two, one_apply,
          Complex.mul_re, Complex.mul_im] <;> nlinarith
    · apply Matrix.ext
      intro i j
      apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
        simp [complexHot, hermitianGram, complexMix, gaussian, Complex.mul_re,
          Complex.mul_im] <;> nlinarith
    · intro i j
      fin_cases i <;> fin_cases j <;> exact ⟨_,_,rfl⟩

/-- Exact Gaussian-rational feasibility for all rational Hermitian entries, including
the zero diagonal pivot. Over the rational complex amplitudes the scalar condition
is a sum of two rational squares. -/
theorem hermitian_rational_iff (p a b r : ℚ) :
    GaussianRealizes (hermitianGram p a b r) ↔ p+r=1 ∧ p*r=a^2+b^2 ∧ RationalNorm p := by
  rw [hermitian_factor]
  constructor
  · rintro ⟨ht,x,y,z,w,rfl,rfl,rfl,rfl⟩
    exact ⟨ht, by ring, x,y,rfl⟩
  · rintro ⟨ht,hr,x,y,hxy⟩
    refine ⟨ht,?_⟩
    by_cases hp : p=0
    · subst p
      have ha : a=0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b=0 := by nlinarith [sq_nonneg b, sq_nonneg a]
      have hh : r=1 := by linarith
      subst a b r
      exact ⟨0,0,1,0,by nlinarith,by norm_num,by norm_num,by norm_num⟩
    · refine ⟨x,y,(x*a+y*b)/p,(y*a-x*b)/p,hxy,?_,?_,?_⟩
      · field_simp
        linear_combination (a^2+b^2)*hxy-p*hr
      · field_simp
        linear_combination a*hxy
      · field_simp
        linear_combination b*hxy

private theorem prime_three_obstruction (d : ℕ) (hd : d ≠ 0) :
    ¬∃ a b : ℕ, 3*d^2=a^2+b^2 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmem : 3 ∈ (3*d^2).primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, dvd_mul_right _ _, mul_ne_zero (by decide) (pow_ne_zero _ hd)⟩
  have he := Nat.eq_sq_add_sq_iff.mp h 3 hmem (by decide)
  rw [padicValNat.mul (by decide) (pow_ne_zero _ hd), padicValNat_self, padicValNat.pow] at he
  obtain ⟨k,hk⟩ := he
  omega

theorem one_third_not_norm : ¬RationalNorm (1/3) := by
  rintro ⟨x,y,h⟩
  let u := 3*x
  let v := 3*y
  have hv : u^2+v^2=3 := by dsimp [u,v]; linarith
  have hu₀ : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have hv₀ : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  have hn : (u.num : ℚ)^2*v.den^2+(v.num : ℚ)^2*u.den^2 =
      3 * ((u.den : ℚ)*v.den)^2 := by
    have e := hv
    rw [← u.num_div_den, ← v.num_div_den] at e
    field_simp at e
    nlinarith only [e]
  have hz : (u.num*(v.den : ℤ))^2+(v.num*(u.den : ℤ))^2 =
      3 * ((u.den*v.den : ℕ) : ℤ)^2 := by
    push_cast
    have hi : u.num^2*(v.den : ℤ)^2+v.num^2*(u.den : ℤ)^2 =
        3 * ((u.den : ℤ)*v.den)^2 := by exact_mod_cast hn
    linarith only [hi]
  apply prime_three_obstruction (u.den*v.den) (mul_ne_zero u.den_nz v.den_nz)
  refine ⟨(u.num*(v.den : ℤ)).natAbs, (v.num*(u.den : ℤ)).natAbs, ?_⟩
  exact_mod_cast (show 3*((u.den*v.den : ℕ) : ℤ)^2 =
      ((u.num*(v.den : ℤ)).natAbs : ℤ)^2 + ((v.num*(u.den : ℤ)).natAbs : ℤ)^2 by
    simpa [Int.natCast_natAbs, mul_pow, sq_abs] using hz.symm)

/-- A trace-one Hermitian rank-one projector with rational Cartesian components
cannot be produced by any Gaussian-rational unitary completion. -/
theorem hermitian_thirds_obstruction :
    ¬ GaussianRealizes (hermitianGram (1/3) (1/3) (1/3) (2/3)) := by
  exact fun h => one_third_not_norm ((hermitian_rational_iff _ _ _ _).mp h).2.2

/-- The same Hermitian submission is attained by an ordinary complex unitary. -/
theorem thirds_complex_attainable :
    ∃ Q : Block ℂ, Q.conjTranspose * Q = 1 ∧
      complexHot Q = hermitianGram (1/3) (1/3) (1/3) (2/3) := by
  let t := Real.sqrt (1/3)
  have ht : t^2 = 1/3 := Real.sq_sqrt (by norm_num)
  let Q : Block ℂ := !![(⟨-t,-t⟩ : ℂ), ⟨t,0⟩; ⟨t,0⟩, ⟨t,-t⟩]
  refine ⟨Q,?_,?_⟩
  · apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      norm_num [Q, mul_apply, Fin.sum_univ_two, one_apply, Complex.mul_re,
        Complex.mul_im] <;> nlinarith [ht]
  · apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      norm_num [complexHot, hermitianGram, Q, gaussian, Complex.mul_re,
        Complex.mul_im] <;> nlinarith [ht]

/-- Even a real rational projector can lose the Gaussian-rational lift when a
third scalar mode is admitted. The last column of this real orthogonal matrix
has Gram matrix identically one third. -/
theorem three_mode_real_attainable :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose*Q=1 ∧
      ∀ i j, Q i 2 * Q j 2 = 1/3 := by
  let a := Real.sqrt (1/2)
  let b := Real.sqrt (1/6)
  let c := Real.sqrt (1/3)
  have ha : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hb : b^2 = 1/6 := Real.sq_sqrt (by norm_num)
  have hc : c^2 = 1/3 := Real.sq_sqrt (by norm_num)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    if j = 2 then c else if j = 0 then (if i = 0 then a else if i = 1 then -a else 0)
    else if i = 2 then -2*b else b
  have cases3 : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨Q,?_,?_⟩
  · apply Matrix.ext
    intro i j
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      norm_num [Q, mul_apply, Fin.sum_univ_three, one_apply, h01, h02, h12,
        h01.symm, h02.symm, h12.symm] <;> nlinarith [ha,hb,hc]
  · intro i j
    simp [Q]
    nlinarith [hc]

theorem three_mode_no_gaussian_column :
    ¬ ∃ v : Fin 3 → ℂ, (∀ i, GaussianRational (v i)) ∧
      ∀ i j, v i * star (v j) = 1/3 := by
  rintro ⟨v,hv,hg⟩
  obtain ⟨x,y,he⟩ := hv 0
  have h := congrArg Complex.re (hg 0 0)
  norm_num [he,Complex.mul_re] at h
  apply one_third_not_norm
  refine ⟨x,y,?_⟩
  have hr : (x*x+y*y)*3 = 1 := by
    exact_mod_cast (show ((x : ℝ)*x+(y : ℝ)*y)*3=1 by linarith)
  nlinarith

end Max.TwoBathCovariance
