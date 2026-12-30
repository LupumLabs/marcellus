import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceDetector

/-! # Test the original field and a separately normalized transfer column

Keep two slope estimates. One measures errors in the initial
Jacobian, the other in the signed time column. Thus a tiny donor
does not require a higher degree.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTest

open Electrostatics Conditioned Resolution.SplitScale Packing.Charts SignSpread EventModel
open JointMixedSliceMap JointMixedSliceSpeed JointMixedSliceGain JointMixedSliceScore
open JointMixedJacobian JointMixedRegularTest JointMixedTolerance JointOrderScale

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q b Q : Fin n → ℝ} {x : Space}
  {c : Chart Space} {P : Polynomial ℝ}

def score (k : Axis) (m : ℕ) (r w a : ℝ) (u : Space) (A : Mat) :=
  (replace k A u).det^2 - (tol m/64*w^2)^2 * ((r*a)^2 + ‖u‖^2)

def value (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (q b : Fin n → ℝ)
    (k : Axis) (m : ℕ) (x : Space) :=
  score k m (dist x c.center) (unsigned c P p q x) (unsigned c P p b x)
    (vector c P p b x) (matrixAt c P p q x)

theorem rate (off : ∀ l, x ≠ p l) (live : ∃ i, q i ≠ 0) (act : ∃ i, b i ≠ 0) :
    speed p q b x (slope p q x / slope p b x) = scaleTime p q b x := by
  have sp := slope_pos live off
  have ap := slope_pos act off
  have hp := div_pos sp ap
  have eq : span p q b x (slope p q x / slope p b x) =
      slope p q x / slope p b x * max (gap p x * slope p b x) ‖field p b x‖ := by
    rw [span,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_max_of_nonneg _ _ hp.le,
      mul_left_comm _ (gap p x),div_mul_cancel₀ _ ap.ne']
  rw [speed,eq,scaleTime,div_mul_eq_mul_div,mul_comm (slope p q x) (_ / _),
    mul_div_mul_left _ _ hp.ne']

theorem force (fit : Fit (tol (precision (m+1))) P) (g : Domain p c x)
    (hi : dist x c.center ≤ 2*gap p x) (live : ∃ i, q i ≠ 0) :
    (Equilibrium p q x → 0 < forceScore c P p q (m+1+13) x) ∧
    (0 < forceScore c P p q (m+1+13) x → x ∈ smallField p q (tol (precision (m+1)))) := by
  obtain ⟨ht,ε,acc,_,prec⟩ := fit
  let r := dist x c.center
  let σ := slope p q x
  let w := unsigned c P p q x
  let v := vector c P p q x
  have hr : 0 < r := g.radial
  have sp : 0 < σ := slope_pos live g.away
  have sw : σ ≤ 2*w ∧ w ≤ 2*σ := JointMixedJacobian.size acc g q
  have wp : 0 < w := by linarith [sw.1]
  have vf : ‖v - field p q x‖ ≤ tol (precision (m+1))/1024 * (r*σ) :=
    (acc.vector g q).trans (mul_le_mul_of_nonneg_right (by linarith [acc.nonneg]) (by positivity))
  have f : 0 < forceScore c P p q (m+1+13) x ↔ ‖v‖ < tol (precision (m+1)) / 8 * r * w := by
    rw [forceScore,show depth (m+1+13) = precision (m+1) by unfold depth precision scaleBits; omega,
      sub_pos]
    exact sq_lt_sq₀ (norm_nonneg _) (by change 0 ≤ tol (precision (m+1))/8*r*w; positivity)
  rw [f]
  constructor
  · intro root
    rw [root.2,sub_zero] at vf
    linarith only [vf,mul_le_mul_of_nonneg_left sw.1 (mul_pos ht hr).le,
      show 0 < tol (precision (m+1))*r*w by positivity]
  intro low
  refine ⟨g.away,?_⟩
  have high : r*σ ≤ 2 * scale p q x := by
    rw [scale_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi sp.le
  linarith only [low,vf,norm_sub_norm_le (field p q x) v,norm_sub_rev (field p q x) v,
    mul_le_mul_of_nonneg_left sw.2 (mul_pos ht hr).le,
    mul_le_mul_of_nonneg_left high ht.le,show 0 < tol (precision (m+1))*r*σ by positivity]

theorem column (fit : Fit (tol (precision (m+1))) P) (g : Domain p c x)
    (base : gap p x ≤ dist x c.center) (hi : dist x c.center ≤ 2*gap p x)
    (live : ∃ i, q i ≠ 0) (act : ∃ i, b i ≠ 0) (k : Axis) :
    let d := (sectionAt p q b x k (scaleTime p q b x)).det
    (tol m * slope p q x ^ 3 ≤ |d| → 0 < value c P p q b k m x) ∧
    (0 < value c P p q b k m x → tol (m+1) / 1024 * slope p q x ^ 3 < |d|) := by
  obtain ⟨_,ε,acc,_,prec⟩ := fit
  let r := dist x c.center
  let σ := slope p q x
  let w := unsigned c P p q x
  let a := unsigned c P p b x
  let V := field p b x
  let H := max (gap p x * slope p b x) ‖V‖
  let u := vector c P p b x
  let A := matrixAt c P p q x
  let h := σ / slope p b x
  have ep := acc.nonneg
  have gp := gap_pos g.away
  have sp : 0 < σ := slope_pos live g.away
  have ap := slope_pos act g.away
  have hp : 0 < h := div_pos sp ap
  have ph : 0 < H := (mul_pos gp ap).trans_le (le_max_left ..)
  have ep' : 2^32*ε ≤ tol m := prec.trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold precision; omega)))
  have sw : σ ≤ 2*w ∧ w ≤ 2*σ := JointMixedJacobian.size acc g q
  have sa : slope p b x ≤ 2*a ∧ a ≤ 2*slope p b x := JointMixedJacobian.size acc g b
  have wp : 0 < w := by linarith [sw.1]
  have ev : ‖u-V‖ ≤ H/2 := by
    have bound := (acc.vector g b).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi ap.le) (by positivity))
    linarith only [bound,mul_le_mul_of_nonneg_right (JointMixedSliceAccuracy.width ep').2
      (mul_pos gp ap).le,show gap p x * slope p b x ≤ H from le_max_left ..]
  have shape := sizes gp ap base hi sa.1 sa.2 (show H = max (gap p x * slope p b x) ‖V‖ from rfl) ev
  have cost : h * slope p b x ≤ σ := (div_mul_cancel₀ _ ap.ne').le
  have err := JointMixedSliceAccuracy.det acc g live ep' hp cost hi k
  dsimp only at err ⊢
  rw [← mul_smul,show slope p q x / span p q b x h * h = scaleTime p q b x from
    rate g.away live act,rate g.away live act] at err
  have form := JointMixedSliceScore.compare (r := r*a/w) (w := w) (u := u) (A := A) (H := H)
    sp ph sw.1 sw.2 (by rw [div_mul_cancel₀ _ wp.ne']; exact shape.1)
    (by rw [div_mul_cancel₀ _ wp.ne']; exact shape.2) err
  rw [JointMixedSliceScore.score,div_mul_cancel₀ _ wp.ne'] at form
  refine ⟨form.1,fun pass => lt_of_lt_of_le ?_ (form.2 pass)⟩
  apply mul_lt_mul_of_pos_right _ (pow_pos sp _)
  have eq : tol (m+1) = tol m / 2 := by rw [tol,tol,pow_succ,mul_inv,div_eq_mul_inv]
  linarith [pos m]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTest
