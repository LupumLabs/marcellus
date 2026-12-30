import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBoxNorm
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart

/-! # Angular multiplicity on affine approximation balls

With value error at most h and derivative error at most h/R on a
ball of radius R, count all critical points with field norm ≥ h
in the direction window. Each ball costs at most 154893312 times
the line count in absolute angular multiplicity. The hypotheses
need hold only at the points being covered, and the balls may overlap.

An anisotropic variant permits a larger tolerance relative to the
field. No bound on the necessary number of balls is asserted here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBall

open Electrostatics RayAtlas RayBudget RayIntegral RayAdjugate RayBox RayBoxNorm Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {κ : Type} [Fintype κ] {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {B : ℝ} {x : Space}

theorem boxes (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (b : 0 ≤ B) (A : Atlas S)
    (M : κ → RayBox.Box) (cover : ∀ x ∈ S, bearing p q x ∈ square →
      ∃ k, Good (M k) p q x ∧ (M k).h ≤ B * ‖field p q x‖) :
    RayApart.charge p q S ≤ Fintype.card κ * ENNReal.ofReal (4 * (1 + 2*B)) ^ 2 *
      RayJetArea.price n 7 := by
  let C (k) := Classical.choice (exists_chart (M k))
  rw [RayApart.charge,angular A sub RayBudget.measurable,
    show 7 = Fintype.card Slot by simp [Slot]]
  apply RayJetArea.estimate hp hq mass sub (by positivity) A (fun k => rows (C k))
  intro x hx inside
  obtain ⟨k,h,large⟩ := cover x hx inside
  exact ⟨k,cost (C k) h large⟩

structure Ball where
  c : Space
  b : Space
  J : End
  r : ℝ
  h : ℝ
  radius : 0 < r
  pos : 0 < h

def affine (M : Ball) (x : Space) := M.b + M.J (x-M.c)

def Covers (M : Ball) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ‖x-M.c‖ ≤ M.r ∧ ‖field p q x - affine M x‖ ≤ M.h ∧
    M.r * ‖fderiv ℝ (field p q) x - M.J‖ ≤ M.h ∧ M.h ≤ ‖field p q x‖

def box (M : Ball) : RayBox.Box where
  c := M.c
  b := M.b
  J := M.J
  D := (M.h/M.r) • ContinuousLinearMap.id ℝ Space
  h := M.h
  pos := M.pos
  rows i := by
    refine ⟨basis i,?_⟩
    simp [basis,M.pos.ne',M.radius.ne']

theorem good {M : Ball} (h : Covers M p q x) : Good (box M) p q x := by
  have hr := M.radius
  have hh := M.pos
  let a := M.h/M.r
  have ha : 0 < a := by unfold a; positivity
  refine ⟨?_,h.2.1,a⁻¹ • (fderiv ℝ (field p q) x - M.J),?_,?_⟩
  · change ‖a • (x-M.c)‖ ≤ M.h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left h.1 ha.le).trans_eq (div_mul_cancel₀ _ hr.ne')
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one,
      show a = M.h/M.r from rfl,le_div_iff₀ hr,mul_comm]
    exact h.2.2.1
  intro v
  change _ = M.J v + a⁻¹ • (fderiv ℝ (field p q) x - M.J) (a • v)
  rw [map_smul,inv_smul_smul₀ ha.ne',_root_.sub_apply,add_sub_cancel]

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (M : κ → Ball) (cover : ∀ x ∈ S, bearing p q x ∈ square → ∃ k, Covers (M k) p q x) :
    RayApart.charge p q S ≤ Fintype.card κ * (154893312 * RayLines.cost n) := by
  have h := boxes hp hq mass sub (B := 1) zero_le_one A (fun k => box (M k))
    (fun x hx inside => by
      obtain ⟨k,hi⟩ := cover x hx inside
      exact ⟨k,good hi,by rw [one_mul]; exact hi.2.2.2⟩)
  apply h.trans_eq
  rw [show (4:ℝ) * (1+2*1) = 12 by norm_num,ENNReal.ofReal_ofNat]
  simp only [RayJetArea.price]
  push_cast
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBall
