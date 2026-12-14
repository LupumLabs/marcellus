import Mhd.Frontiers.HallSplitSupport
import Mhd.Frontiers.HallContactVariation

/-!
# Opening the exceptional Hall contact

Along a segment from the contact towards a trial pair, three rank-one
blocks need positive null tests. The zero block instead needs a positive
definite first variation. Prescribe a scalar identity there and solve
the two slow tests, leaving the fast left test to the support equation.
-/

namespace Mhd.HallContrast.SplitContact
noncomputable section
open Filter Topology

/-- Endpoint of the affine segment after extracting the step size.
The penalty and rate displacement are evaluated at the moving design p. -/
private def moveLeft (p q : Design) (r s e : ℝ) : Block :=
  Block.penalize ⟨4*(r*q.Z-q.X-s*p.Z)-1,(7/5+4*q.Y)/3,q.L+r*q.Y-s*p.Y⟩
    e (4*p.Z/3) (2*p.Y/3)

private def moveRight (p q : Design) (r s e : ℝ) : Block :=
  Block.penalize ⟨4*q.X-1,(7/5-4*(r*q.Z+q.Y-s*p.Z))/3,q.L-r*q.X+s*p.X⟩
    e (4*p.Z/3-p.L) (2*p.Y/3)

private theorem left_segment (p q : Design) (r s e t : ℝ) :
    left (blend p q t) (r-s*t) (e*t) =
      (left p r 0).blend (moveLeft (blend p q t) q r s e) t := by
  unfold left moveLeft blend Block.blend Block.penalize
  congr 1 <;> ring

private theorem right_segment (p q : Design) (r s e t : ℝ) :
    right (blend p q t) (r-s*t) (e*t) =
      (right p r 0).blend (moveRight (blend p q t) q r s e) t := by
  unfold right moveRight blend Block.blend Block.penalize
  congr 1 <;> ring

variable {p q : Design} {r s e w : ℝ}

private theorem support_of_null {B G : Block} (hb : B.RankOne) (hz : B.eval 1 w = 0)
    (hg : 0 < G.eval 1 w) : 0 < B.support G := by
  have hd := null_row hb.1 hz
  unfold Block.eval at hz hg
  have ha : B.a = B.b*w^2 := by linarith only [hz,congrArg (fun x => 2*w*x) hd]
  have hpos : 0 < B.b := by
    rcases hb.2.2 with h|h
    · rw [ha] at h
      exact pos_of_mul_pos_left h (sq_nonneg w)
    · exact h
  unfold Block.support
  rw [ha]
  linarith only [mul_pos hpos hg,congrArg (fun x => 2*G.d*x) hd]

private theorem open_left (hb : (left p r 0).RankOne) (hz : (left p r 0).eval 1 w = 0)
    (hg : 0 < (moveLeft p q r s e).eval 1 w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (left (blend p q t) (r-s*t) (e*t)).Strict := by
  simp_rw [left_segment]
  refine segment_strict hb ?_ ?_ ?_ ?_
  · unfold moveLeft Block.penalize blend; fun_prop
  · unfold moveLeft Block.penalize blend; fun_prop
  · unfold moveLeft Block.penalize blend; fun_prop
  · rw [show blend p q 0 = p by simp [blend]]
    exact support_of_null hb hz hg

private theorem open_right (hb : (right p r 0).RankOne) (hz : (right p r 0).eval 1 w = 0)
    (hg : 0 < (moveRight p q r s e).eval 1 w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (right (blend p q t) (r-s*t) (e*t)).Strict := by
  simp_rw [right_segment]
  refine segment_strict hb ?_ ?_ ?_ ?_
  · unfold moveRight Block.penalize blend; fun_prop
  · unfold moveRight Block.penalize blend; fun_prop
  · unfold moveRight Block.penalize blend; fun_prop
  · rw [show blend p q 0 = p by simp [blend]]
    exact support_of_null hb hz hg

private theorem open_zero (hb : right p r 0 = ⟨0,0,0⟩)
    (hg : (moveRight p q r s e).Strict) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (right (blend p q t) (r-s*t) (e*t)).Strict := by
  let f := fun t => moveRight (blend p q t) q r s e
  have h₀ : (f 0).Strict := by simpa [f,blend] using hg
  have hf := Block.eventually_strict (f := f) h₀
    (by unfold f moveRight Block.penalize blend; fun_prop)
    (by unfold f Block.det moveRight Block.penalize blend; fun_prop)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hf.filter_mono nhdsWithin_le_nhds] with t ht hf
  rw [right_segment,hb]
  change (Block.blend ⟨0,0,0⟩ (f t) t).Strict
  simp only [Block.Strict,Block.blend,mul_zero,zero_add]
  exact ⟨mul_pos ht hf.1,by linarith only [mul_pos (sq_pos_of_pos ht) hf.2]⟩

variable (A : SplitContact)

set_option maxHeartbeats 800000 in
private theorem variation_eq (Q : SplitDesign) (e : ℝ) :
    A.weight (moveLeft A.p Q.slow 1 0 e) (moveRight A.p Q.slow 1 0 e)
      (moveLeft A.q Q.fast A.r (2/3) e) (moveRight A.q Q.fast A.r (2/3) e) =
    A.contrastGain A.design - e*A.cost A.design := by
  conv_rhs => rw [← zero_add (A.contrastGain A.design - _),← A.weight_zero Q]
  rw [contrastGain,cost,A.fast_eq]
  unfold design
  unfold weight gain penaltyBlock moveLeft moveRight left right Block.eval Block.penalize
  ring

private def origin : Design := ⟨0,0,0,0⟩

/-- Prescribe both slow tests and all three entries of the fast right
block. The unused slow Y can be fixed arbitrarily. -/
private theorem solve (e δ : ℝ) :
    ∃ Q : SplitDesign,
      (moveLeft A.p Q.slow 1 0 e).eval 1 A.u = δ ∧
      (moveRight A.p Q.slow 1 0 e).eval 1 (-A.v) = δ ∧
      moveRight A.q Q.fast A.r (2/3) e = ⟨δ,δ,0⟩ := by
  let M := moveRight A.q origin A.r (2/3) e
  let X := (δ-M.a)/4
  let L := A.r*X-M.d
  let a := (moveLeft A.p origin 1 0 e).eval 1 A.u
  let b := (moveRight A.p origin 1 0 e).eval 1 (-A.v)
  let k := (a+2*L*A.u-δ)/4
  let d := 4+2*A.v-4*A.v^2/3
  have hd : 0 < d := by
    have hv : 0 ≤ A.v := by linarith only [A.hv.1]
    unfold d
    linarith only [hv,mul_le_mul A.hv.2 A.hv.2 hv (by norm_num)]
  let z := (δ-b-(4+2*A.v)*k+2*A.v*L)/d
  have hz : z*d = δ-b-(4+2*A.v)*k+2*A.v*L := div_mul_cancel₀ _ hd.ne'
  let Q : SplitDesign := ⟨⟨z+k,0,z,L⟩,X,3*(M.b-δ)/4-A.r*z⟩
  refine ⟨Q,?_,?_,?_⟩
  · have h : (moveLeft A.p Q.slow 1 0 e).eval 1 A.u = a-4*k+2*L*A.u := by
      unfold Q a moveLeft origin Block.penalize Block.eval
      ring
    rw [h]
    unfold k
    ring
  · have h : (moveRight A.p Q.slow 1 0 e).eval 1 (-A.v) =
        b+z*d+(4+2*A.v)*k-2*A.v*L := by
      unfold Q b d moveRight origin Block.penalize Block.eval
      ring
    rw [h,hz]
    ring
  · have h : moveRight A.q Q.fast A.r (2/3) e =
        ⟨M.a+4*X,M.b-(M.b-δ),M.d+L-A.r*X⟩ := by
      unfold Q M SplitDesign.fast moveRight origin Block.penalize
      congr 1 <;> ring
    rw [h]
    unfold L X
    congr 1 <;> ring

private theorem improve (h : e*A.cost A.design < A.contrastGain A.design) :
    ∃ Q : SplitDesign,
      0 < (moveLeft A.p Q.slow 1 0 e).eval 1 A.u ∧
      0 < (moveRight A.p Q.slow 1 0 e).eval 1 (-A.v) ∧
      0 < (moveLeft A.q Q.fast A.r (2/3) e).eval 1 A.t ∧
      (moveRight A.q Q.fast A.r (2/3) e).Strict := by
  let W := 2+A.v/2+A.D+A.E
  have hd : 0 < A.D := by linarith only [A.D_bound,A.F_bounds.1]
  have hw : 0 < W := by unfold W; linarith only [hd,A.hv.1,A.E_bound]
  let δ := (A.contrastGain A.design-e*A.cost A.design)/(2*W)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  have hm : δ*(2*W) = A.contrastGain A.design-e*A.cost A.design :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨Q,a,b,d⟩ := A.solve e δ
  refine ⟨Q,a.symm ▸ hδ,b.symm ▸ hδ,?_,?_⟩
  · have hs := A.variation_eq Q e
    rw [weight,a,b,d,← hm] at hs
    simp only [Block.eval] at hs
    apply pos_of_mul_pos_right _ (show 0 ≤ A.C by linarith only [A.C_bounds.1])
    have hδw := mul_pos hδ hw
    unfold W at hs hδw
    unfold Block.eval
    linarith only [hs,hδw]
  · rw [d]
    simp [Block.Strict,hδ]

/-- Any strict surplus in the support budget gives a feasible first
variation, including a positive definite derivative of the zero block. -/
theorem corrector (h : e*A.cost A.design < A.contrastGain A.design) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P : SplitDesign, P.Strict (A.contrast-t) (e*t) := by
  obtain ⟨Q,a,b,c,d⟩ := A.improve h
  have ha := open_left A.slowLeft A.slowLeft_zero a
  have hb := open_right A.slowRight A.slowRight_zero b
  have hc := open_left A.fastLeft A.fastLeft_zero c
  have hd := open_zero A.fastRight d
  filter_upwards [ha,hb,hc,hd] with t ha hb hc hd
  have hf : (A.design.mix Q t).fast = blend A.q Q.fast t := by
    simp [SplitDesign.mix,SplitDesign.fast,design,blend,A.hz,A.hl]
  have hr : ratio (A.contrast-t) = A.r-2/3*t := by
    unfold ratio contrast
    ring
  refine ⟨A.design.mix Q t,?_⟩
  rw [SplitDesign.Strict,hf,hr]
  simp only [zero_mul,sub_zero] at ha hb
  exact ⟨ha,hb,hc,hd⟩

end
end Mhd.HallContrast.SplitContact
