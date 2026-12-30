import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePhysical
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularTest

/-! # A uniform precision for excluding a three-label cusp

The signed sum of inverse cubes and the distance ratio are
tested at m bits. Use only a fixed linear increase of m in
the field error and the two high derivative tests.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeExclude

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

def need (D m : ℕ) := (m+9)*(D+4)+9

def Resolved (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (q Q : Fin n → ℝ)
    (x : Space) (m : ℕ) :=
  tol m ≤ |total ι p q Q x| ∧ ∃ i, dist x (p (ι i)) ≤ 2^m*gap p x

def Fits (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m W : ℕ) :=
  ∃ ι Q, Model ι p q Q x (tol W) ∧ Resolved ι p q Q x m

theorem scale (D m : ℕ) :
    tol (need D m) * ((2:ℝ)^(m+9))^4 * 512 = (((2:ℝ)^(m+9))^D)⁻¹ := by
  rw [tol,need,pow_add,pow_mul,pow_add]
  norm_num
  field_simp

theorem upper (D m : ℕ) : m+4 ≤ need D m := by
  rw [need,mul_add]
  omega

theorem cut :
    ∃ D : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {x : Space} {m : ℕ}, (∃ i, q i ≠ 0) → Fits p q x m (need D m) →
      ¬ BranchCuspPopulation.Exceptional p q x (m+4) (need D m) := by
  obtain ⟨D,power⟩ := JointThreeGap.power
  refine ⟨D,?_⟩
  rintro n _ p q x m live ⟨ι,Q,h,hi,i,close⟩ ex
  have s : 1 ≤ (2:ℝ)^m * |total ι p q Q x| := by
    rw [tol,inv_le_iff_one_le_mul₀ (by positivity)] at hi
    rwa [mul_comm]
  let R := (2:ℝ)^(m+9)
  have one : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have mult : R = (2:ℝ)^m*512 := by unfold R; rw [pow_add]; norm_num
  have up : (2:ℝ)^m ≤ R := by linarith only [one,mult]
  have ht : 1 ≤ R * |total ι p q Q x| :=
    s.trans (mul_le_mul_of_nonneg_right up (abs_nonneg _))
  have room : 24*(2:ℝ)^(m+4) ≤ R := by rw [pow_add]; norm_num; linarith only [one,mult]
  have large : 16 ≤ (2:ℝ)^(m+4)*|total ι p q Q x| := by
    rw [pow_add]
    norm_num
    linarith only [s]
  have fine : (2:ℝ)^(m+4)*tol (need D m) ≤ 1 := by
    rw [tol,← div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (upper D m)
  rcases ex with flat|⟨e,ax,weak,tr,m3,m4⟩
  · exact resolved h large fine flat
  obtain ⟨B,inv⟩ := BranchChartPlane.exists_inverse live h.root.1 ax tr
  have low {t : ℝ} (lt : (2:ℝ)^(need D m)*t < slope p q x) :
      t ≤ tol (need D m)*slope p q x := by
    rw [tol,le_inv_mul_iff₀ (by positivity)]
    exact lt.le
  have le : ‖J p q x e‖ ≤ tol (need D m)*slope p q x := by
    apply low
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) weak.2
    have a : (2:ℝ)^(need D m) ≤ 2^(m+4+2*need D m+31) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [a,show 0 < (2:ℝ)^(need D m) by positivity]
  have big : 2 ≤ R := by linarith only [one,mult]
  obtain ⟨r,V,X,Y,b,Z,ρ,c,box,ok⟩ := JointThreePhysical.fit h inv le (low m3)
    (low (m4 B inv)) big room ht ⟨i,close.trans
      (mul_le_mul_of_nonneg_right up (gap_pos h.root.1).le)⟩
  unfold R at ok
  rw [scale] at ok
  exact power big box ok

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeExclude
