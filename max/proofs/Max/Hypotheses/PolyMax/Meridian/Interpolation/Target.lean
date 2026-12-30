import Max.Hypotheses.PolyMax.Meridian.Annihilation
import Max.Hypotheses.PolyMax.Meridian.Orders

/-! # A prescribed axial point or equilibrium circle

An upper half-plane point encodes one axial point or a reflected pair.
A field order k costs k rows on the axis and 2k rows elsewhere.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation

open Electrostatics Annihilation Orders Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

structure Target where
  z : ℂ
  upper : 0 ≤ z.im
  order : ℕ
  pos : 0 < order

namespace Target

def copies (T : Target) : ℕ := if T.z.im = 0 then 1 else 2
def width (T : Target) : ℕ := T.copies * T.order
def location (T : Target) (j : Fin T.copies) := if j.val = 0 then T.z else conj T.z

/-- The signed axial kernel agrees with the radial formula at even widths. -/
def kernel (T : Target) (t : ℝ) : ℝ :=
  if T.z.im = 0 then axialKernel (T.z.re-t) T.order else
    (dist (embed T.z) (axis t) ^ (T.width+1))⁻¹

def row (T : Target) (l : Fin T.width) (t : ℝ) := t^l.val * T.kernel t

theorem copies_pos (T : Target) : 0 < T.copies := by unfold copies; split <;> decide

@[simp] theorem location_zero (T : Target) : T.location ⟨0,T.copies_pos⟩ = T.z := rfl

@[simp] theorem location_re (T : Target) (j : Fin T.copies) : (T.location j).re = T.z.re := by
  unfold location
  split <;> simp

@[simp] theorem location_height (T : Target) (j : Fin T.copies) : |(T.location j).im| = T.z.im := by
  unfold location
  split <;> simp [abs_of_nonneg T.upper]

theorem location_injective (T : Target) : Function.Injective T.location := by
  intro i j eq
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : T.z.im = 0
  · have one : T.copies = 1 := if_pos h
    omega
  have two : T.copies = 2 := if_neg h
  have im := congrArg Complex.im eq
  unfold location at im
  split_ifs at im <;> simp only [Complex.conj_im] at im <;> first | omega | exfalso; apply h; linarith

theorem away {T : Target} {t : ℝ} (h : T.z ≠ (t:ℂ)) (j : Fin T.copies) :
    T.location j ≠ (t:ℂ) := by
  intro e
  apply h
  exact Complex.ext ((T.location_re j).symm.trans (congrArg Complex.re e))
    (by rw [← T.location_height j, e]; simp)

theorem row_continuous {T : Target} {t : ℝ} (h : T.z ≠ (t:ℂ)) (l : Fin T.width) :
    ContinuousAt (T.row l) t := by
  refine (continuousAt_id.pow _).mul ?_
  unfold kernel
  by_cases ax : T.z.im = 0
  · simp only [if_pos ax, axialKernel]
    have ne := sub_ne_zero.mpr (show T.z.re ≠ t from fun e => h (Complex.ext e ax))
    fun_prop (disch := positivity)
  · simp only [if_neg ax]
    have ne : embed T.z ≠ axis t := by rw [← embed_real]; exact embed.injective.ne h
    have c : Continuous axis := embed.continuous.comp Complex.continuous_ofReal
    exact ((continuousAt_const.dist c.continuousAt).pow _).inv₀
      (pow_ne_zero _ (dist_ne_zero.mpr ne))

theorem annihilates {n : ℕ} {a q : Fin n → ℝ} (T : Target)
    (off : ∀ i, T.z ≠ (a i : ℂ)) (null : ∀ l, ∑ i, q i * T.row l (a i) = 0)
    (j : Fin T.copies) (k : ℕ) (lt : k < T.order) :
    iteratedFDeriv ℝ k (field (axis ∘ a) q) (embed (T.location j)) = 0 := by
  by_cases ax : T.z.im = 0
  · have eq : T.location j = (T.z.re : ℂ) :=
      Complex.ext (T.location_re j) (abs_eq_zero.mp ((T.location_height j).trans ax))
    rw [eq,embed_real]
    apply axial (a := a) (K := T.order) (fun i e => off i (Complex.ext e ax)) _ k lt
    intro l hl
    simpa only [row,kernel,if_pos ax] using null ⟨l,by simpa [width,copies,ax] using hl⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero T.pos.ne'
  have size : T.width = 2*r+2 := by simp [width,copies,ax,hr,Nat.mul_add]
  have rows : Rows a q T.z.re T.z.im r := by
    intro l hl
    have h := null ⟨l,by omega⟩
    simp only [row,kernel,if_neg ax,size,show 2*r+2+1 = 2*r+3 by omega,
      ← div_eq_mul_inv, ← mul_div_assoc] at h
    exact h
  unfold location
  split
  · exact off_axis ax rows k (by omega)
  · exact off_axis (neg_ne_zero.mpr ax) rows.reflect k (by omega)

end Target

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation
