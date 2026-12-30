import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTube
import Max.Hypotheses.PolyMax.Resolution.BarrierGain
import Max.Hypotheses.PolyMax.Resolution.SplitTrap

/-! # Detect a well-conditioned regular point anywhere on a transfer

The inner test is on exact roots. The outer test guarantees a moving
ball with a zero-free sphere in every time slice. No lower bound on
the duration of a well-conditioned part of a trajectory is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularTest

open Electrostatics Conditioned Resolution Resolution.SplitScale Packing.Charts Set
open JointWeakDeleteSpine JointMixedJacobian JointMixedTolerance JointMixedTube

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x : Space}
  {c : Chart Space} {P : Polynomial ℝ}

def scaleBits (m : ℕ) := m+15

def depth (m : ℕ) := 2*scaleBits m+24

def tol (l : ℕ) := ((2:ℝ)^l)⁻¹

theorem pos (l : ℕ) : 0 < tol l := by unfold tol; positivity

theorem fine (m : ℕ) : tol (depth m) ≤ tol m :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold depth scaleBits; omega))

def Clear (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m : ℕ) :=
  tol m * slope p q x ^ 3 ≤ |(fderiv ℝ (field p q) x).det|

def visible (p : Fin n → Space) (q Q : Fin n → ℝ) (m : ℕ) :=
  {w : ℝ × Space | w.1 ∈ Ioo (0:ℝ) 1 ∧ Equilibrium p (load q Q w.1) w.2 ∧
    Clear p (load q Q w.1) w.2 m}

def channel [NeZero n] (p : Fin n → Space) (q Q : Fin n → ℝ) (m : ℕ) :=
  {w : ℝ × Space | w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2 ∈ smallField p (load q Q w.1) (tol (depth m)) ∧
    Gain p (load q Q w.1) w.2 (scaleBits m)}

theorem gain (off : ∀ i, x ≠ p i) (live : ∃ i, q i ≠ 0)
    (h : tol m / 256 * slope p q x ^ 3 ≤ |(fderiv ℝ (field p q) x).det|) :
    Gain p q x (scaleBits m) := by
  have s := slope_pos live off
  apply BarrierGain.gain (L := m+8) off live
  rw [abs_mul,abs_pow,abs_of_pos (inv_pos.mpr s),inv_pow,inv_mul_eq_div,← mul_div_assoc,
    le_div_iff₀ (pow_pos s 3),one_mul,pow_add]
  unfold tol at h
  field_simp at h
  linarith only [h]

theorem inside [NeZero n] (live : ActiveLine q Q) :
    visible p q Q m ⊆ channel p q Q m := by
  rintro w ⟨ht,r,h⟩
  have a := live _ ht
  have hp := slope_pos a r.1
  refine ⟨ht,⟨r.1,?_⟩,gain r.1 a (le_trans ?_ h)⟩
  · rw [r.2,norm_zero]
    exact mul_pos (pos _) (Component.scale_positive a r.1)
  exact mul_le_mul_of_nonneg_right (by linarith [pos m]) (by positivity)

def forceScore (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (m : ℕ) (x : Space) :=
  (tol (depth m) / 8 * dist x c.center * unsigned c P p q x)^2 - ‖vector c P p q x‖^2

def detScore (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (m : ℕ) (x : Space) :=
  (matrixAt c P p q x).det^2 - (tol m / 16 * unsigned c P p q x ^ 3)^2

theorem comparison [NeZero n] (fit : Fit (tol (depth m)) P) (g : Domain p c x)
    (close : ∀ i, dist x c.center ≤ 2 * dist x (p i)) (active : ∃ i, q i ≠ 0) :
    (Equilibrium p q x ∧ Clear p q x m → 0 < forceScore c P p q m x ∧ 0 < detScore c P p q m x) ∧
    (0 < forceScore c P p q m x ∧ 0 < detScore c P p q m x →
      x ∈ smallField p q (tol (depth m)) ∧ Gain p q x (scaleBits m)) := by
  obtain ⟨ht,ε,acc,small,prec⟩ := fit
  let r := dist x c.center
  let s := Conditioned.slope p q x
  let w := unsigned c P p q x
  let v := vector c P p q x
  let a := (matrixAt c P p q x).det
  let b := (fderiv ℝ (field p q) x).det
  have hr : 0 < r := g.radial
  have hs : 0 < s := slope_pos active g.away
  have bound : s ≤ 2*w ∧ w ≤ 2*s := JointMixedJacobian.size acc g q
  have hw : 0 < w := by linarith [bound.1]
  have h := pos m
  have high : r*s ≤ 2 * scale p q x := by
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
    rw [scale_eq,e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (close i) hs.le
  have ev : ‖v - field p q x‖ ≤ tol (depth m)/1024 * (r*s) :=
    (acc.vector g q).trans (mul_le_mul_of_nonneg_right (by linarith [acc.nonneg]) (by positivity))
  have eb : |a-b| ≤ tol m/1024 * s^3 :=
    (determinant acc small g q).trans (mul_le_mul_of_nonneg_right
      (by linarith [acc.nonneg,fine m]) (by positivity))
  have f : 0 < forceScore c P p q m x ↔ ‖v‖ < tol (depth m) / 8 * r * w :=
    sub_pos.trans (sq_lt_sq₀ (norm_nonneg _) (by positivity))
  have t : 0 < detScore c P p q m x ↔ tol m / 16 * w^3 < |a| := by
    change 0 < a^2 - (tol m / 16 * w^3)^2 ↔ _
    rw [sub_pos,← sq_abs a]
    exact sq_lt_sq₀ (by positivity) (abs_nonneg a)
  rw [f,t]
  constructor
  · rintro ⟨root,clear⟩
    rw [root.2,sub_zero] at ev
    change tol m * s^3 ≤ |b| at clear
    exact ⟨by linarith only [ev,mul_le_mul_of_nonneg_left bound.1 (mul_pos ht hr).le,
      show 0 < tol (depth m)*r*w by positivity],
      by linarith only [clear,(abs_sub_abs_le_abs_sub b a).trans ((abs_sub_comm b a).le.trans eb),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le bound.2 3) h.le,
        show 0 < tol m * s^3 by positivity]⟩
  rintro ⟨low,det⟩
  refine ⟨⟨g.away,?_⟩,gain g.away active ?_⟩
  · linarith only [low,ev,norm_sub_norm_le (field p q x) v,norm_sub_rev (field p q x) v,
      mul_le_mul_of_nonneg_left bound.2 (mul_pos ht hr).le,
      mul_le_mul_of_nonneg_left high ht.le,show 0 < tol (depth m)*r*s by positivity]
  change tol m / 256 * s^3 ≤ |b|
  linarith only [det,(abs_sub_abs_le_abs_sub a b).trans eb,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le bound.1 3) h.le,
    show 0 < tol m * s^3 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularTest
