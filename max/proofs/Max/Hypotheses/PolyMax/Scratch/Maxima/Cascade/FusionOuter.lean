import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionData

/-! # The signed correction away from the limiting pair

Rationalize the difference of inverse cubes before taking limits.
The resulting expression is smooth in the reciprocal strength and
transported moment separately, even at simultaneous zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionOuter

open Electrostatics Challenge Challenge.Record FusionData Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {i : Fin n}

def change (y m : Space) (e : ℝ) : Space :=
  let r := ‖y‖
  let s := ‖y - e • m‖
  let d := (2*⟪y,m⟫ - e*⟪m,m⟫)/(r+s)
  (d * (r^2 + r*s + s^2)/(r^3*s^3)) • y - (1/s^3) • m

def correction (i : Fin n) (a : Data n) (x : Space) :=
  change (x-a.1 i) a.2.2.2 a.2.2.1

def total (i : Fin n) (a : Data n) (x : Space) := field a.1 a.2.1 x + correction i a x

@[simp] theorem initial (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    total i (base p q) = field p q := by
  funext x
  simp [total,correction,base,change]

theorem diff {e : ℝ} {y m : Space} (he : e ≠ 0) (hy : y ≠ 0) (hm : y-e • m ≠ 0) :
    e⁻¹ • (radial m e y - radial m 0 y) = change y m e := by
  have r := norm_pos_iff.mpr hy
  have s := norm_pos_iff.mpr hm
  have id : e*((2*⟪y,m⟫ - e*⟪m,m⟫)/(‖y‖+‖y-e • m‖)) = ‖y‖ - ‖y-e • m‖ := by
    rw [← mul_div_assoc,div_eq_iff (add_pos r s).ne',
      mul_comm (‖y‖ - _),← sq_sub_sq,
      norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      real_inner_self_eq_norm_sq]
    ring
  let d := (2*⟪y,m⟫ - e*⟪m,m⟫)/(‖y‖+‖y-e • m‖)
  have id' : e*d = ‖y‖ - ‖y-e • m‖ := id
  have conv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (eq : e*d = a-b) :
      e⁻¹*(1/b^3 - 1/a^3) = d*(a^2+a*b+b^2)/(a^3*b^3) := by
    field_simp
    linear_combination -(a^2+a*b+b^2) * eq
  have eq := conv _ _ r s id'
  simp only [radial,zero_smul,sub_zero,change]
  rw [← eq]
  have mul : e * e⁻¹ = 1 := mul_inv_cancel₀ he
  linear_combination (norm := module) -(1/‖y-e • m‖^3 * mul) • m

theorem zero {a : Data n} (hit : Hit a i x) : total i a x = 0 := by
  unfold total correction
  rw [← diff hit.1 (sub_ne_zero.mpr (away hit i)) (fresh hit)]
  exact equation hit

theorem smooth_change {y : Space} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (fun z : Space × Space × ℝ => change z.1 z.2.1 z.2.2) (y,0,0) := by
  let b : Space × Space × ℝ := (y,0,0)
  have u : ContDiffAt ℝ 1 (fun z : Space × Space × ℝ => z.1) b := by fun_prop
  have v : ContDiffAt ℝ 1 (fun z : Space × Space × ℝ => z.2.1) b := by fun_prop
  have t : ContDiffAt ℝ 1 (fun z : Space × Space × ℝ => z.2.2) b := by fun_prop
  have r := u.norm ℝ hy
  have s := (u.sub (t.smul v)).norm ℝ (by simpa [b] using hy)
  have d := ((contDiffAt_const (c := (2:ℝ)) |>.mul (u.inner ℝ v)).sub
    (t.mul (v.inner ℝ v))).div (r.add s) (by
      have h := norm_pos_iff.mpr hy
      exact (add_pos h (by simpa [b] using h)).ne')
  exact ((d.mul (((r.pow 2).add (r.mul s)).add (s.pow 2))).div
    ((r.pow 3).mul (s.pow 3)) (by simp [b,hy])).smul u |>.sub
      ((contDiffAt_const.div (s.pow 3) (by simp [b,hy])).smul v)

theorem smooth_correction (off : x ≠ p i) (q : Fin n → ℝ) :
    ContDiffAt ℝ 1 (fun z : Data n × Space => correction i z.1 z.2) (base p q,x) := by
  let f := fun z : Data n × Space => (z.2-z.1.1 i,z.1.2.2.2,z.1.2.2.1)
  have hf : ContDiffAt ℝ 1 f (base p q,x) := by unfold f; fun_prop
  have h := (smooth_change (sub_ne_zero.mpr off)).comp (f := f) (base p q,x) hf
  exact h

theorem smooth (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) :
    ContDiffAt ℝ 1 (fun z : Data n × Space => total i z.1 z.2) (base p q,x) := by
  let f := fun z : Data n × Space => ((z.1.1,z.1.2.1),z.2)
  have hf : ContDiffAt ℝ 1 f (base p q,x) := by unfold f; fun_prop
  exact ((joint_smooth q off).comp (base p q,x) hf).add (smooth_correction (off i) q)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionOuter
