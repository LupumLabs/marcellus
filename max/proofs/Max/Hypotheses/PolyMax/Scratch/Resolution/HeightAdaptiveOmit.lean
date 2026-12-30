import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMap

/-! # The projected Taylor remainder on a common chart

At every degree cutoff d the residual multiplier costs at most
2^(1−d) · √(8n) · M · w^max(d+1−2n,0), w = 4n·192r/gap ≤ 1/2.
This is a signed-moment operator estimate for all real observations
in the same chart. Equilibria and nondegeneracy are unnecessary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOmit

open MvPolynomial Electrostatics BranchFormShear Finset
open HeightAdaptiveProjected HeightAdaptiveMap BranchFlatMoment BranchFlatCost
open BranchFormMass (size)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c b : Space} {r M : ℝ} {ι : Type} [Fintype ι] {v : ι → Space}

def price (p : Fin n → Space) (c : Space) (r M : ℝ) (d : ℕ) :=
  (1/2:ℝ)^d * (Real.sqrt (8*n)*M*speed p c r^(d+1-2*n))

def truncation (p : Fin n → Space) (q : Fin n → ℝ) (c b : Space)
    (r : ℝ) (F : Chart) (d : ℕ) :=
  bind₁ F.map (∑ k ∈ range d, row p q c b r k)

theorem term (h : Bound p q c b r M) (l : ℕ) :
    size (row p q c b r (l+d)) * 3^(l+d) ≤ (1/2:ℝ)^l * price p c r M d := by
  have lo := (slow h).1
  have hi : speed p c r ≤ 1 := (slow h).2.trans (by norm_num)
  have mp := h.nonneg
  apply (mul_le_mul_of_nonneg_right (cost h (l+d)) (by positivity :
    0 ≤ (3:ℝ)^(l+d))).trans
  apply le_trans (b := (1/6:ℝ)^(l+d) *
    (Real.sqrt (8*n)*M*speed p c r^(d+1-2*n)) * 3^(l+d))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lo hi (by omega))
        (by positivity)) (by positivity)) (by positivity)
  unfold price
  rw [mul_right_comm,← mul_pow,show (1/6:ℝ)*3 = 1/2 by norm_num,pow_add,mul_assoc]

theorem omitted (h : Bound p q c b r M) (F : Chart)
    (box : UnitBox v) :
    Cost v (fun i => ⟪b,field p q (F.point c r (v i))⟫ -
      eval (v i) (truncation p q c b r F d)) (2*price p c r M d) := by
  let f (l : ℕ) (i : ι) := eval (F.atPoint (v i)) (row p q c b r (l+d))
  have each (l) : Cost v (f l) ((1/2:ℝ)^l * price p c r M d) :=
    (BranchJetPolynomial.evaluate (v := fun i j => F.atPoint (v i) j)
      (hom _ _ _ _ _ _) (map_cost F v)).mono (term h l)
  have sum (i : ι) : HasSum (fun l => f l i)
      (⟪b,field p q (F.point c r (v i))⟫ - eval (v i) (truncation p q c b r F d)) := by
    apply (hasSum_nat_add_iff (f := fun k => eval (F.atPoint (v i)) (row p q c b r k)) d).mpr
    rw [truncation,compose,map_sum,sub_add_cancel]
    exact converges h (norm F box i)
  apply BranchFlatSeries.series each sum
  simpa only [show (1-(1/2:ℝ))⁻¹ = 2 by norm_num] using
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (price p c r M d)

theorem zero (h : Bound p q c b r M) (F : Chart)
    (box : UnitBox v) (eq : ∀ i, field p q (F.point c r (v i)) = 0) :
    Cost v (fun i => eval (v i) (truncation p q c b r F d)) (2*price p c r M d) :=
  (omitted h F box).neg.congr fun i => by simp [eq i]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOmit
