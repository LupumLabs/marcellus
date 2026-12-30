import Max.Hypotheses.PolyMax.Parabola.Field

/-! # Physical quartics and the two choices of height -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments

variable {n : ℕ} {x : Space} {Q : ℝ[X]}

def heightSq (Q : ℝ[X]) : ℝ :=
  Q.coeff 0 - (-Q.coeff 1/2)^2 - ((1-Q.coeff 2)/2)^2

theorem heightSq_quartic (x : Space) : heightSq (quartic x) = x 2^2 := by
  simp only [heightSq,quartic,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]
  norm_num
  ring

theorem realize (monic : Q.Monic) (degree : Q.natDegree = 4) (cubic : Q.coeff 3 = 0)
    {z : ℝ} (hz : z^2 = heightSq Q) :
    quartic !₂[-Q.coeff 1/2,(1-Q.coeff 2)/2,z] = Q := by
  have top := monic.coeff_natDegree
  rw [degree] at top
  have c₂ : 1 - 2 * ((1-Q.coeff 2)/2) = Q.coeff 2 := by ring
  have c₁ : -2 * (-Q.coeff 1/2) = Q.coeff 1 := by ring
  have c₀ : (-Q.coeff 1/2)^2 + ((1-Q.coeff 2)/2)^2 + z^2 = Q.coeff 0 := by
    rw [hz,heightSq]
    ring
  change X^4 + (C (1 - 2 * ((1-Q.coeff 2)/2)) * X^2 + C (-2 * (-Q.coeff 1/2)) * X +
    C ((-Q.coeff 1/2)^2 + ((1-Q.coeff 2)/2)^2 + z^2)) = Q
  rw [c₂,c₁,c₀]
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow,degree]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,top,cubic,map_zero,map_one]
  ring

/-- No sign, spacing or regularity assumptions on the data. -/
def physical (t c : Fin n → ℝ) : Set ℝ[X] :=
  {Q ∈ Phase.rows t c (3/2) 2 3 | Q.coeff 3 = 0 ∧ 0 < heightSq Q}

def outside (t c : Fin n → ℝ) : Set Space :=
  {x ∈ equilibria c (site ∘ t) | x 2 ≠ 0}

theorem mem_outside_iff {t c : Fin n → ℝ} :
    x ∈ outside t c ↔ x 2 ≠ 0 ∧ quartic x ∈ physical t c := by
  constructor
  · rintro ⟨h,off⟩
    refine ⟨off,(equilibrium_iff off).mp h,cubic_zero x,?_⟩
    rw [heightSq_quartic]
    exact sq_pos_of_ne_zero off
  exact fun ⟨off,h⟩ => ⟨(equilibrium_iff off).mpr h.1,off⟩

private def encode (x : Space) := (decide (0 < x 2),quartic x)

private theorem faithful : Function.Injective encode := by
  intro x y eq
  obtain ⟨f,g,h⟩ := quartic_eq_iff.mp (congrArg Prod.snd eq)
  have same : 0 < x 2 ↔ 0 < y 2 := by
    simpa [encode] using congrArg Prod.fst eq
  have k : x 2 = y 2 := by
    rcases h with e | e
    · exact e
    rcases lt_trichotomy 0 (y 2) with a | a | a
    · linarith [same.mpr a]
    · linarith
    · linarith [same.mp (by linarith)]
  ext i
  fin_cases i <;> assumption

/-- The exact physical filter also works on infinite fibers. -/
theorem count (t c : Fin n → ℝ) (S : Set ℝ[X]) :
    {x ∈ outside t c | quartic x ∈ S}.encard = 2 * (physical t c ∩ S).encard := by
  have img : encode '' {x ∈ outside t c | quartic x ∈ S} =
      (Set.univ : Set Bool) ×ˢ (physical t c ∩ S) := by
    ext ⟨b,Q⟩
    constructor
    · rintro ⟨x,⟨h,hS⟩,eq⟩
      rw [← eq]
      exact ⟨Set.mem_univ _,(mem_outside_iff.mp h).2,hS⟩
    rintro ⟨-,h,hS⟩
    have ⟨⟨monic,degree,_⟩,cubic,pos⟩ := h
    let z := if b then Real.sqrt (heightSq Q) else -Real.sqrt (heightSq Q)
    have nz := Real.sqrt_pos.mpr pos
    have sq : z^2 = heightSq Q := by
      cases b <;> simp [z,Real.sq_sqrt pos.le]
    let x : Space := !₂[-Q.coeff 1/2,(1-Q.coeff 2)/2,z]
    have eq : quartic x = Q := realize monic degree cubic sq
    have off : x 2 ≠ 0 := by
      change z ≠ 0
      exact fun e => pos.ne (by rw [← sq,e]; norm_num)
    refine ⟨x,⟨mem_outside_iff.mpr ⟨off,by rwa [eq]⟩,by rwa [eq]⟩,Prod.ext ?_ eq⟩
    change decide (0 < z) = b
    cases b <;> simp [z,nz,nz.le]
  rw [← faithful.encard_image,img,Set.encard_prod,Set.encard_univ]
  simp

end
end Max.Hypotheses.PolyMax.Parabola
