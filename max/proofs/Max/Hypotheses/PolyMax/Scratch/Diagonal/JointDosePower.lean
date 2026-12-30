import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCount

/-! # Detect a strong physical time column without dividing by the charge

Use the larger of gap times unsigned slope and the actual field
norm. A far dipole can pass through the second quantity even
when the slope alone misses it.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePower

open Electrostatics Conditioned Resolution.SplitScale Packing.Charts SignSpread EventModel Set
open JointWeakDeleteSpine JointMixedJacobian JointMixedForm JointMixedDetector
open JointMixedRegularTest JointMixedSliceMap JointMixedSliceGain JointMixedTolerance
open JointOrderScale JointOrderDetector
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L d : ℕ} [NeZero n] {p : Fin n → Space} {q b : Fin n → ℝ}
  {x : Space} {c : Chart Space} {P : Polynomial ℝ}

def magnitude (p : Fin n → Space) (b : Fin n → ℝ) (x : Space) :=
  max (gap p x * slope p b x) ‖field p b x‖

def test (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (q b : Fin n → ℝ)
    (m : ℕ) (x : Space) :=
  (dist x c.center * unsigned c P p b x)^2 + ‖vector c P p b x‖^2 -
    (tol m / 16 * (dist x c.center * unsigned c P p q x))^2

omit [NeZero n] in
theorem polynomial (c : Chart Space) (p : Fin n → Space) (q b : Fin n → ℝ)
    (deg : P.natDegree ≤ d) (hd : 2^0 ≤ d) (m : ℕ) :
    Form (200*(d+2)) (fun a => multiplier c d (position c a)^2 *
      test c P p q b m (position c a)) := by
  let M (a : Params) := multiplier c d (position c a)
  let u (a : Params) := vector c P p b (position c a)
  have fixed (q : Fin n → ℝ) : Form (9*d+8) (fun a => M a * unsigned c P p q (position c a)) := by
    simpa only [load,sub_self,smul_zero,add_zero] using mass c p (aligned q) deg hd
  have r : Form 2 (fun a => dist (position c a) c.center) := Form.spatial (Degree.radial _)
  have v (i) : Form (9*d+10) (fun a => M a * (u a) i) := by
    simpa only [load,sub_self,smul_zero,add_zero] using JointMixedDetector.force c p b b deg hd i
  have sq := Form.sum (u := fun j a => (M a * (u a) j)^2)
    Finset.univ fun j _ => (v j).pow 2
  have size := (((r.mul (fixed b)).pow 2).mono (show _ ≤ 2*(9*d+10) by omega)).add sq
  have cut := (((r.mul (fixed q)).scale (tol m/16)).pow 2).mono (show _ ≤ 2*(9*d+10) by omega)
  refine ((size.sub cut).mono (by omega)).congr fun a _ => ?_
  rw [test,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum,M,u]
  ring

theorem correct (fit : Fit (tol L) P) (g : Domain p c x)
    (base : gap p x ≤ dist x c.center) (hi : dist x c.center ≤ 2*gap p x)
    (live : ∃ i, q i ≠ 0) (act : ∃ i, b i ≠ 0) (m : ℕ) :
    (tol m * (gap p x * slope p q x) ≤ magnitude p b x → 0 < test c P p q b m x) ∧
    (0 < test c P p q b m x → tol m / 256 * (gap p x * slope p q x) < magnitude p b x) := by
  obtain ⟨_,ε,acc,_,prec⟩ := fit
  let r := dist x c.center
  let w := unsigned c P p q x
  let a := unsigned c P p b x
  let V := field p b x
  let H := magnitude p b x
  let u := vector c P p b x
  let K := Real.sqrt ((r*a)^2 + ‖u‖^2)
  have ep := acc.nonneg
  have gp := gap_pos g.away
  have sp := slope_pos live g.away
  have ap := slope_pos act g.away
  have sw : slope p q x ≤ 2*w ∧ w ≤ 2*slope p q x := JointMixedJacobian.size acc g q
  have sa : slope p b x ≤ 2*a ∧ a ≤ 2*slope p b x := JointMixedJacobian.size acc g b
  have wp : 0 < w := by linarith [sw.1]
  have ev : ‖u-V‖ ≤ H/2 := by
    have bound := (acc.vector g b).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi ap.le) (by positivity))
    linarith only [bound,mul_le_mul_of_nonneg_right (JointMixedSliceAccuracy.width prec).2
      (mul_pos gp ap).le,show gap p x * slope p b x ≤ H from le_max_left ..]
  have shape := JointMixedSliceScore.sizes gp ap base hi sa.1 sa.2
    (show H = max (gap p x * slope p b x) ‖V‖ from rfl) ev
  have tp := pos m
  have rp : 0 < r := gp.trans_le base
  have ok : 0 < test c P p q b m x ↔ tol m / 16 * (r*w) < K := by
    have ke : K^2 = (r*a)^2+‖u‖^2 := Real.sq_sqrt (by positivity)
    rw [test,sub_pos,← ke]
    exact sq_lt_sq₀ (show 0 ≤ tol m / 16 * (r*w) by positivity) (Real.sqrt_nonneg _)
  rw [ok]
  constructor
  · intro big
    have up : r*w ≤ 4*(gap p x * slope p q x) :=
      (mul_le_mul hi sw.2 wp.le (by positivity)).trans_eq (by ring)
    linarith only [big,mul_le_mul_of_nonneg_left up tp.le,shape.1,
      mul_pos tp (mul_pos gp sp)]
  intro pass
  have low : gap p x * slope p q x ≤ 2*(r*w) :=
    (mul_le_mul base sw.1 sp.le rp.le).trans_eq (by ring)
  linarith only [pass,shape.2,mul_le_mul_of_nonneg_left low tp.le,mul_pos tp (mul_pos gp sp)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePower
