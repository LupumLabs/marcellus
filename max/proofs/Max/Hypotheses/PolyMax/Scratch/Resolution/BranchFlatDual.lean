import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualMatrix

/-! # A necessary fixed-dimensional obstruction to fourth-power control

A failed moment estimate has a witness at some degree d. Keep d as a
common shift and normalize the fifteen moments at d plus degree four.
The pure fourth power which failed guarantees a nonzero denominator.
Every quadratic multiple of each tested coordinate now has small
pairing. The same real vector tests all eighteen columns simultaneously.

The conclusion is a quantitative near-kernel, without asserting either
a real or a complex projective zero of the three quadratics.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDual

open Finset BranchFlatMoment BranchFlatCost BranchFlatIdeal BranchFlatDualMatrix

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {Q : Space → Space} {T : Tensor}
variable {A M : ℝ} {W : ℕ} {t : Row → ℝ}

/-- One shift applies to every entry of the homogeneous moment vector. -/
def lifted (v : ι → Space) (u : ι → ℝ) (d : Index) (r : Row) :=
  moment v u (d + r.val)

theorem power (v : ι → Space) (u : ι → ℝ) (d : Index) (j : Axis) :
    lifted v u d (purePower j) = moment v (fun i => u i * v i j ^ 4) d := by
  refine sum_congr rfl fun i _ => ?_
  simp only [purePower,mon_add,mon_single]
  ring

theorem action (rep : Represents Q T) (v : ι → Space) (u : ι → ℝ) (d : Index) (c : Column) :
    (table T).transpose.mulVec (lifted v u d) c =
      moment v (fun i => u i * Q (v i) c.1) (d+c.2.val) := by
  rw [pair]
  unfold Represents at rep
  simp only [lifted,moment,rep,mon_add,BranchFlatDualMatrix.monomial,mul_sum,sum_mul]
  rw [sum_comm (f := fun i k => ∑ l, u i * (T c.1 k l * v i k * v i l) *
    (mon d (v i) * mon c.2.val (v i)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

theorem normalize (pos : 0 ≤ A) (bound : ∀ c, |(table T).transpose.mulVec t c| ≤ A)
    (large : ∃ r, (2:ℝ)^W * A < |t r|) : ∃ f, Nearly T W f := by
  obtain ⟨r,hr⟩ := large
  obtain ⟨k,_,max⟩ := exists_max_image univ (fun r => |t r|) ⟨r,mem_univ _⟩
  have high := hr.trans_le (max r (mem_univ _))
  have den : 0 < |t k| := lt_of_le_of_lt (by positivity) high
  let f (r : Row) := t r / |t k|
  refine ⟨f,?_,⟨k,?_⟩,?_⟩
  · intro i
    rw [show f i = _ from rfl,abs_div,abs_abs,div_le_one den]
    exact max i (mem_univ _)
  · rw [show f k = _ from rfl,abs_div,abs_abs,div_self den.ne']
  intro c
  have same : (table T).transpose.mulVec f c = (table T).transpose.mulVec t c / |t k| := by
    simp only [Matrix.mulVec,dotProduct,f,mul_div_assoc',sum_div]
  rw [same,abs_div,abs_abs,← mul_div_assoc,div_lt_one den]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound c) (by positivity)) high

/-- The witness is derived from failure of the norm estimate itself. -/
theorem obstruction (rep : Represents Q T) (bad : ¬ Control Q 4 W) :
    ∃ f, Nearly T W f := by
  by_contra no
  apply bad
  intro ι _ v A _ cost j
  have ap := (cost 0).pos
  refine ⟨by positivity,?_⟩
  intro u M hm profile d
  by_contra! failure
  have all (c : Column) : |(table T).transpose.mulVec (lifted v u d) c| ≤ A*M := by
    rw [action rep]
    exact (cost c.1).control hm profile _
  apply no
  apply normalize (mul_nonneg ap hm) all
  exact ⟨purePower j,by rwa [power,← mul_assoc]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDual
