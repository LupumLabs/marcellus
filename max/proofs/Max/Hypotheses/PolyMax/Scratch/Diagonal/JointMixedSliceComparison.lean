import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceAccuracy

/-! # Compare the two polynomial signs with the exact spatial section -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceComparison

open Electrostatics Conditioned Resolution.SplitScale Packing.Charts SignSpread EventModel
open JointMixedSliceMap JointMixedSliceSpeed JointMixedSliceGain JointMixedSliceScore
open JointMixedJacobian JointMixedRegularTest JointMixedTolerance

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {a b : Fin n → ℝ} {x : Space}
  {c : Chart Space} {P : Polynomial ℝ} {h : ℝ}

def value (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (a b : Fin n → ℝ)
    (k : Axis) (m : ℕ) (x : Space) (h : ℝ) :=
  score k m (dist x c.center) (unsigned c P p a x) (h • vector c P p b x) (matrixAt c P p a x)

theorem comparison (fit : Fit (tol (precision m)) P) (g : Domain p c x)
    (center : ∃ i, p i = c.center) (close : ∀ i, dist x c.center ≤ 2 * dist x (p i))
    (live : ∃ i, a i ≠ 0) (hp : 0 < h) (cost : h * slope p b x ≤ slope p a x) (k : Axis) :
    let good := 0 < forceScore c P p a (m+13) x ∧ 0 < value c P p a b k m x h
    let s := speed p a b x h
    (Equilibrium p a x ∧ tol m * slope p a x ^ 3 ≤ |(sectionAt p a b x k s).det| → good) ∧
    (good → x ∈ smallField p a (tol (precision m)) ∧ Strong p a b x k s m) := by
  obtain ⟨ht,ε,acc,small,prec⟩ := fit
  let r := dist x c.center
  let σ := slope p a x
  let w := unsigned c P p a x
  let H := span p a b x h
  let V := h • field p b x
  let u := h • vector c P p b x
  let v := vector c P p a x
  have hr : 0 < r := g.radial
  have gp := gap_pos g.away
  have sp : 0 < σ := slope_pos live g.away
  have ph : 0 < H := positive g.away live b h
  have base : gap p x ≤ r := by
    obtain ⟨i,eq⟩ := center
    exact (nearest p x i).trans_eq (congrArg (dist x) eq)
  have hi : r ≤ 2 * gap p x := by
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
    rw [gap,e]
    exact close i
  have sw : σ ≤ 2*w ∧ w ≤ 2*σ := JointMixedJacobian.size acc g a
  have wp : 0 < w := by linarith [sw.1]
  have ep : 2^32*ε ≤ tol m :=
    prec.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold precision; omega)))
  have ev : ‖u-V‖ ≤ H/2 := by
    exact (JointMixedSliceAccuracy.column acc g hi hp cost).trans
      ((mul_le_mul_of_nonneg_right (JointMixedSliceAccuracy.width ep).2 ph.le).trans_eq (by ring))
  have shape := sizes gp sp base hi sw.1 sw.2 (show H = max (gap p x * σ) ‖V‖ from rfl) ev
  have test := compare sp ph sw.1 sw.2 shape.1 shape.2
    (JointMixedSliceAccuracy.det acc g live ep hp cost hi k)
  have vf : ‖v - field p a x‖ ≤ tol (precision m)/1024 * (r*σ) :=
    (acc.vector g a).trans (mul_le_mul_of_nonneg_right (by linarith [acc.nonneg]) (by positivity))
  have f : 0 < forceScore c P p a (m+13) x ↔ ‖v‖ < tol (precision m) / 8 * r * w := by
    rw [forceScore,show depth (m+13) = precision m by unfold depth precision scaleBits; omega,sub_pos]
    exact sq_lt_sq₀ (norm_nonneg _) (by change 0 ≤ tol (precision m)/8*r*w; positivity)
  dsimp only
  rw [f]
  constructor
  · rintro ⟨root,clear⟩
    rw [root.2,sub_zero] at vf
    exact ⟨by linarith only [vf,mul_le_mul_of_nonneg_left sw.1 (mul_pos ht hr).le,
      show 0 < tol (precision m)*r*w by positivity],test.1 clear⟩
  rintro ⟨low,det⟩
  refine ⟨⟨g.away,?_⟩,test.2 det⟩
  have high : r*σ ≤ 2 * scale p a x := by
    rw [scale_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi sp.le
  linarith only [low,vf,norm_sub_norm_le (field p a x) v,norm_sub_rev (field p a x) v,
    mul_le_mul_of_nonneg_left sw.2 (mul_pos ht hr).le,
    mul_le_mul_of_nonneg_left high ht.le,show 0 < tol (precision m)*r*σ by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceComparison
