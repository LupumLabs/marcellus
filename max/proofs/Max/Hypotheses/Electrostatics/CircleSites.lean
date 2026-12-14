import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # A whole exceptional circle at two different potentials

In each of the two four-site groups the outer sites are three
times the inner sites. On the horizontal unit circle their distances differ
by a factor of `√3`. The vertical moments cancel across the two radii.
Three additional axial sources preserve the exceptional equations while
raising the potential from zero to two.
-/

namespace Max.Hypotheses.Electrostatics.CircleSites

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev Point := EuclideanSpace ℝ (Fin 3)

def unitCircle : Set Point := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}

def group (u : ℝ) : Fin 4 → Point :=
  ![!₂[1, u, 1], !₂[1, u, -1], !₂[1 / 3, u / 3, 1 / 3], !₂[1 / 3, u / 3, -1 / 3]]

def coeff : Fin 4 → ℝ := ![√3, -√3, -1, 1]

def eight : Fin 4 ⊕ Fin 4 → Point := Sum.elim (group 1) (group (-1))

def charges : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim coeff coeff

def axis : Fin 3 → Point := ![!₂[0, 0, -1], !₂[0, 0, 0], !₂[0, 0, 1]]

def axialCharges : Fin 3 → ℝ := ![2 * √2, -2, 2 * √2]

def eleven : (Fin 4 ⊕ Fin 4) ⊕ Fin 3 → Point := Sum.elim eight axis

def augmented : (Fin 4 ⊕ Fin 4) ⊕ Fin 3 → ℝ := Sum.elim charges axialCharges

private theorem combine {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → Point} {q : ι → ℝ} {r : κ → Point} {s : κ → ℝ} {x : Point} {a b : ℝ}
    (hp : Exceptional p q x ∧ Kelvin.potential p q x = a)
    (hr : Exceptional r s x ∧ Kelvin.potential r s x = b) :
    Exceptional (Sum.elim p r) (Sum.elim q s) x ∧
    Kelvin.potential (Sum.elim p r) (Sum.elim q s) x = a + b := by
  rw [exceptional_iff] at hp hr ⊢
  obtain ⟨⟨ap, wp, mp⟩, up⟩ := hp
  obtain ⟨⟨ar, wr, mr⟩, ur⟩ := hr
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i | i)
    · exact ap i
    · exact ar i
  · rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) wp wr).trans (zero_add _)
  · rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) mp mr).trans (zero_add _)
  · rw [Kelvin.potential, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) up ur

private theorem group_cancellation {x : Point} (hx : x ∈ unitCircle)
    {u : ℝ} (hu : u ^ 2 = 1) :
    Exceptional (group u) coeff x ∧ Kelvin.potential (group u) coeff x = 0 := by
  have away (i : Fin 4) : x ≠ group u i := by
    intro he
    have hz := hx.1
    rw [he] at hz
    fin_cases i <;> norm_num [group] at hz
  let d := dist x (group u 2)
  have hd : 0 < d := dist_pos.mpr (away _)
  have outer (i : Fin 4) (hi : i = 0 ∨ i = 1) : dist x (group u i) = √3 * d := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    unfold d
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.dist_sq_eq,
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    rcases hi with rfl | rfl <;>
      norm_num [group, Real.dist_eq, sq_abs, hx.1] <;>
      linear_combination -2 * hx.2 + 2 / 3 * hu
  have inner : dist x (group u 3) = d := by
    apply (sq_eq_sq₀ dist_nonneg hd.le).mp
    unfold d
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [group, Real.dist_eq, sq_abs, hx.1]
  have scale : √3 / (√3 * d) ^ 3 = 1 / d ^ 3 / 3 := by
    rw [mul_pow, pow_succ (√3) 2, Real.sq_sqrt (by norm_num)]
    field_simp
  have h₀ := outer 0 (Or.inl rfl)
  have h₁ := outer 1 (Or.inr rfl)
  rw [exceptional_iff, Kelvin.potential]
  refine ⟨⟨away, ?_, ?_⟩, ?_⟩
  · simp [Fin.sum_univ_four, weight, coeff, h₀, h₁, inner, neg_div]
    exact neg_add_cancel _
  · simp [Fin.sum_univ_four, weight, coeff, h₀, h₁, inner, neg_div, scale]
    ext j
    fin_cases j <;> norm_num [group, d]
    ring
  · simp [Fin.sum_univ_four, coeff, h₀, h₁, inner, neg_div]
    exact neg_add_cancel _

private theorem axial_cancellation {x : Point} (hx : x ∈ unitCircle) :
    Exceptional axis axialCharges x ∧ Kelvin.potential axis axialCharges x = 2 := by
  have hd (i : Fin 3) : dist x (axis i) = ![√2, 1, √2] i := by
    rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := axis i)),
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> norm_num [axis, Real.dist_eq, sq_abs, hx.1, hx.2]
  have hw (i : Fin 3) : weight axis axialCharges x i = ![1, -2, 1] i := by
    have h : √2 ^ 3 = 2 * √2 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [weight, hd]
    fin_cases i <;> norm_num [axialCharges, h]
  rw [exceptional_iff, Kelvin.potential]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [← dist_pos, hd]
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three, hw]
  · rw [Fin.sum_univ_three, hw, hw, hw]
    ext i
    fin_cases i <;> norm_num [axis]
  · rw [Fin.sum_univ_three, hd, hd, hd]
    norm_num [axialCharges]

theorem eight_circle {x : Point} (hx : x ∈ unitCircle) :
    Exceptional eight charges x ∧ Kelvin.potential eight charges x = 0 := by
  simpa [eight, charges] using combine (group_cancellation hx (u := 1) (by norm_num))
    (group_cancellation hx (u := -1) (by norm_num))

theorem eleven_circle {x : Point} (hx : x ∈ unitCircle) :
    Exceptional eleven augmented x ∧ Kelvin.potential eleven augmented x = 2 := by
  simpa [eleven, augmented] using combine (eight_circle hx) (axial_cancellation hx)

private theorem group_injective (u : ℝ) : Function.Injective (group u) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [group, PiLp.ext_iff, Fin.forall_fin_succ]

theorem eight_injective : Function.Injective eight := by
  apply (group_injective 1).sumElim (group_injective (-1))
  intro i j he
  have h := congrArg (fun p : Point => p 1) he
  fin_cases i <;> fin_cases j <;> norm_num [group] at h

theorem eleven_injective : Function.Injective eleven := by
  have ha : Function.Injective axis := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [axis, PiLp.ext_iff, Fin.forall_fin_succ]
  apply eight_injective.sumElim ha
  intro i j he
  have h : eight i 0 = 0 := by
    rw [he]
    fin_cases j <;> norm_num [axis]
  rcases i with i | i <;> fin_cases i <;> norm_num [eight, group] at h

private def frame : Fin 4 → Fin 4 ⊕ Fin 4 := ![.inl 0, .inl 1, .inr 0, .inl 2]

private theorem independent : AffineIndependent ℝ (eight ∘ frame) := by
  apply (affineIndependent_iff_of_fintype ..).mpr
  intro w hs hw i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0 : Point),
    Finset.weightedVSubOfPoint_apply] at hw
  simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_four] at hs hw
  have h (j : Fin 3) := congrArg (fun v : Point => v j) hw
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [frame, eight, group] at h0 h1 h2
  fin_cases i <;> simp <;> linarith

theorem eight_spanning : affineSpan ℝ (Set.range eight) = ⊤ := by
  have h := independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  apply top_unique
  rw [← h]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨frame i, rfl⟩

theorem eleven_spanning : affineSpan ℝ (Set.range eleven) = ⊤ := by
  apply top_unique
  rw [← eight_spanning]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨Sum.inl i, rfl⟩

theorem charges_nonzero (i : Fin 4 ⊕ Fin 4) : charges i ≠ 0 := by
  rcases i with i | i <;> fin_cases i <;> norm_num [charges, coeff]

theorem augmented_nonzero (i : (Fin 4 ⊕ Fin 4) ⊕ Fin 3) : augmented i ≠ 0 := by
  rcases i with i | i
  · exact charges_nonzero i
  · fin_cases i <;> norm_num [augmented, axialCharges]

theorem unitCircle_infinite : unitCircle.Infinite := by
  apply Set.Infinite.of_image (fun x => x 0)
  apply (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono
  intro t ht
  have h : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨!₂[t, √(1 - t ^ 2), 0], ⟨rfl, ?_⟩, rfl⟩
  change t ^ 2 + √(1 - t ^ 2) ^ 2 = 1
  rw [Real.sq_sqrt h]
  ring

/-- The eight-site support realizes the entire horizontal unit circle at zero potential. -/
theorem eight_whole_circle :
    (Set.range eight).ncard = 8 ∧ Function.Injective eight ∧ (∀ i, charges i ≠ 0) ∧
    affineSpan ℝ (Set.range eight) = ⊤ ∧
    ∀ x ∈ unitCircle, Exceptional eight charges x ∧ Kelvin.potential eight charges x = 0 := by
  refine ⟨?_, eight_injective, charges_nonzero, eight_spanning, fun _ => eight_circle⟩
  simp [Set.ncard_range_of_injective eight_injective, Nat.card_eq_fintype_card]

/-- Adding the axial triple gives eleven sites and potential two on the same circle. -/
theorem eleven_whole_circle :
    (Set.range eleven).ncard = 11 ∧ Function.Injective eleven ∧ (∀ i, augmented i ≠ 0) ∧
    affineSpan ℝ (Set.range eleven) = ⊤ ∧
    ∀ x ∈ unitCircle, Exceptional eleven augmented x ∧ Kelvin.potential eleven augmented x = 2 := by
  refine ⟨?_, eleven_injective, augmented_nonzero, eleven_spanning, fun _ => eleven_circle⟩
  simp [Set.ncard_range_of_injective eleven_injective, Nat.card_eq_fintype_card]

end
end Max.Hypotheses.Electrostatics.CircleSites
