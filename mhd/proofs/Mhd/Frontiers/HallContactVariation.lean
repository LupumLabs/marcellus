import Mhd.Frontiers.HallContrastContact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# First variation at the common Hall contact

The adjugate of each rank-one block tests its null direction without a
choice of normalization. A positive first variation of all four tests
gives strict feasibility for sufficiently small positive steps.
-/

namespace Mhd.HallContrast
noncomputable section

open Filter Topology

/-- Pair the adjugate of the contact block with a trial block. -/
def Block.support (B C : Block) : ℝ := B.b*C.a + B.a*C.b - 2*B.d*C.d

/-- The two polarizations at the slow and fast rates, in that order. -/
def blocks (p : Design) (c ε : ℝ) : Fin 4 → Block :=
  ![left p 1 ε, right p 1 ε, left p (ratio c) ε, right p (ratio c) ε]

/-- Test the four trial blocks against the fixed contact at design `p`. -/
def tests (p q : Design) (c ε : ℝ) (i : Fin 4) : ℝ :=
  (blocks p critical 0 i).support (blocks q c ε i)

variable {p q : Design} {B C : Block} {c ε d e : ℝ}

theorem blocks_rank_one (hp : Weak p critical 0) (i : Fin 4) :
    (blocks p critical 0 i).RankOne := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := critical_rank_one hp
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem tests_self (hp : Weak p critical 0) (i : Fin 4) : tests p p critical 0 i = 0 := by
  have h := (blocks_rank_one hp i).2.1
  unfold tests Block.support
  unfold Block.det at h
  linarith only [h]

/-- Either nonzero row yields a kernel vector after a quarter turn. -/
private theorem support_repr (hb : B.RankOne) (C : Block) :
    ∃ u v s : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ 0 < s ∧ s * B.support C = C.eval u v := by
  obtain ⟨_,hdet,ha|hb⟩ := hb
  · refine ⟨-B.d,B.a,B.a,.inr ha.ne',ha,?_⟩
    unfold Block.support Block.eval
    unfold Block.det at hdet
    linarith only [congrArg (fun x => x*C.a) hdet]
  · refine ⟨B.b,-B.d,B.b,.inl hb.ne',hb,?_⟩
    unfold Block.support Block.eval
    unfold Block.det at hdet
    linarith only [congrArg (fun x => x*C.b) hdet]

theorem support_pos (hb : B.RankOne) (hc : C.Strict) : 0 < B.support C := by
  obtain ⟨u,v,s,huv,hs,h⟩ := support_repr hb C
  exact pos_of_mul_pos_right (h.symm ▸ hc.positive u v huv) hs.le

theorem tests_nonneg (hp : Weak p critical 0) (hq : Weak q c ε) (i : Fin 4) :
    0 ≤ tests p q c ε i := by
  have hw : (blocks q c ε i).Weak := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hq
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  obtain ⟨u,v,s,_,hs,h⟩ := support_repr (blocks_rank_one hp i) (blocks q c ε i)
  exact nonneg_of_mul_nonneg_right (h.symm ▸ hw u v) hs

/-- For a rank-one starting block the determinant along a segment
has a factor of the step size. The other factor tends to the support. -/
theorem segment_strict {f : ℝ → Block} (hb : B.RankOne)
    (ha : Continuous fun t => (f t).a) (hc : Continuous fun t => (f t).b)
    (hd : Continuous fun t => (f t).d) (h : 0 < B.support (f 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (B.blend (f t) t).Strict := by
  let g := fun t => (1-t)*B.support (f t) + t*(f t).det
  have hg : Continuous g := by unfold g Block.support Block.det; fun_prop
  have hg₀ : 0 < g 0 := by simpa [g] using h
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (B.blend (f t) t).det := by
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hpos := continuousAt_const.eventually_lt hg.continuousAt hg₀
    filter_upwards [ht,hpos.filter_mono nhdsWithin_le_nhds] with t ht hgt
    have heq : (B.blend (f t) t).det = (1-t)^2*B.det + t*g t := by
      unfold g Block.blend Block.support Block.det
      ring
    rw [heq,hb.2.1,mul_zero,zero_add]
    exact mul_pos ht hgt
  rcases hb.2.2 with h₁|h₂
  · have hcont : Continuous fun t => (B.blend (f t) t).a := by unfold Block.blend; fun_prop
    have h₀ : 0 < (B.blend (f 0) 0).a := by simpa [Block.blend] using h₁
    exact ((continuousAt_const.eventually_lt hcont.continuousAt h₀).filter_mono
      nhdsWithin_le_nhds).and hp
  · have hcont : Continuous fun t => (B.blend (f t) t).b := by unfold Block.blend; fun_prop
    have h₀ : 0 < (B.blend (f 0) 0).b := by simpa [Block.blend] using h₂
    have hpos := continuousAt_const.eventually_lt hcont.continuousAt h₀
    filter_upwards [hp,hpos.filter_mono nhdsWithin_le_nhds] with t hd' hb'
    refine ⟨pos_of_mul_pos_left ?_ hb'.le,hd'⟩
    exact lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp hd')

/-- Add contrast and penalty increments at the current design. -/
private def adjust (A B C D : Block) (d e : ℝ) : Block :=
  ⟨A.a + d*(C.a-B.a) + e*(D.a-B.a),
   A.b + d*(C.b-B.b) + e*(D.b-B.b),
   A.d + d*(C.d-B.d) + e*(D.d-B.d)⟩

private theorem adjust_blend (A B C D E : Block) (d e t : ℝ) :
    adjust (A.blend B t) C D E (d*t) (e*t) = A.blend (adjust B C D E d e) t := by
  unfold adjust Block.blend
  congr 1 <;> ring

private theorem adjust_support (A B C D E : Block) (d e : ℝ) :
    A.support (adjust B C D E d e) =
      A.support B + d*(A.support D - A.support C) + e*(A.support E - A.support C) := by
  unfold adjust Block.support
  ring

private theorem blocks_adjust (p : Design) (d e : ℝ) (i : Fin 4) :
    blocks p (critical-d) e i =
      adjust (blocks p critical 0 i) (blocks p critical 0 i)
        (blocks p (critical-1) 0 i) (blocks p critical 1 i) d e := by
  fin_cases i <;> simp [blocks, adjust, left, right, Block.penalize, ratio] <;>
    refine ⟨?_,?_,?_⟩ <;> ring

private theorem blocks_blend (p q : Design) (t : ℝ) (i : Fin 4) :
    blocks (blend p q t) critical 0 i =
      (blocks p critical 0 i).blend (blocks q critical 0 i) t := by
  fin_cases i <;> simp [blocks, left_blend, right_blend]

private theorem blocks_continuous (p q : Design) (c ε : ℝ) (i : Fin 4) :
    (Continuous fun t => (blocks (blend p q t) c ε i).a) ∧
    (Continuous fun t => (blocks (blend p q t) c ε i).b) ∧
    (Continuous fun t => (blocks (blend p q t) c ε i).d) := by
  fin_cases i <;> simp [blocks, left, right, Block.penalize, blend] <;>
    refine ⟨?_,?_,?_⟩ <;> fun_prop

private theorem block_variation_strict (hp : Weak p critical 0) (i : Fin 4)
    (h : 0 < tests p q critical 0 i + d * tests p p (critical-1) 0 i +
      e * tests p p critical 1 i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (blocks (blend p q t) (critical-d*t) (e*t) i).Strict := by
  let f := fun t => adjust (blocks q critical 0 i) (blocks (blend p q t) critical 0 i)
    (blocks (blend p q t) (critical-1) 0 i) (blocks (blend p q t) critical 1 i) d e
  have h₀ : 0 < (blocks p critical 0 i).support (f 0) := by
    have hz : blend p q 0 = p := by simp [blend]
    unfold f
    rw [hz, adjust_support]
    have hself := tests_self hp i
    unfold tests at hself
    rw [hself, sub_zero, sub_zero]
    exact h
  obtain ⟨ha,hb,hd⟩ := blocks_continuous p q critical 0 i
  obtain ⟨ha',hb',hd'⟩ := blocks_continuous p q (critical-1) 0 i
  obtain ⟨ha'',hb'',hd''⟩ := blocks_continuous p q critical 1 i
  have hs := segment_strict (f := f) (blocks_rank_one hp i)
    (by unfold f adjust; fun_prop) (by unfold f adjust; fun_prop)
    (by unfold f adjust; fun_prop) h₀
  filter_upwards [hs] with t ht
  rw [blocks_adjust]
  conv => arg 1; arg 1; rw [blocks_blend]
  rw [adjust_blend]
  exact ht

/-- Strict first-order slack in the four contact tests suffices for an
actual strict design along a simultaneous change of contrast and penalty. -/
theorem variation_strict (hp : Weak p critical 0)
    (h : ∀ i, 0 < tests p q critical 0 i + d * tests p p (critical-1) 0 i +
      e * tests p p critical 1 i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Strict (blend p q t) (critical-d*t) (e*t) := by
  have hs := fun i => block_variation_strict hp i (h i)
  filter_upwards [hs 0,hs 1,hs 2,hs 3] with t h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

end
end Mhd.HallContrast
