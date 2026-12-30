import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeLaw

/-! # Exclude an exact higher cusp without dividing by a site separation

The normalized weak equation and the physical transverse
correction are used at the same root. No assumption on
the signs of the three weights is made.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeCusp

open JointThreeBasis JointThreeProducts JointThreeQuartic JointThreeLaw
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r W X Y b Z : Fin 3 → K} {ρ c : K}

theorem impossible
    (nz : ∑ i, r i ≠ 0) (nw : ∃ i, W i ≠ 0) (near : ∃ i, b i ≠ 0)
    (unit : ∀ i, X i^2 + Y i^2 = 1) (scale : ∀ i, b i * W i = ρ)
    (fx : ∑ i, r i * (X i * W i) = 0) (fy : ∑ i, r i * (Y i * W i) = 0)
    (weak : ∑ i, r i * (1-3*X i^2) = 0) (side : ∑ i, r i * (X i * Y i) = 0)
    (third : ∑ i, r i * (b i * (15*X i^3-9*X i)) = 0)
    (along : ∀ i, Z i = c*Y i)
    (bend : ∑ i, r i * (c-3*Z i*Y i) = ∑ i, r i * (b i * (15*X i^2-3)*Y i))
    (last : ∑ i, r i * (b i^2*(-105*X i^4+90*X i^2-9)) =
      3 * ∑ i, r i * (b i * (15*X i^2-3)*Z i)) : False := by
  let d := 3/(∑ i, r i)
  let t (i) := d*r i
  have sum : d*(∑ i, r i) = 3 := div_mul_cancel₀ _ nz
  have h : Axes t W X Y := axes nz nw unit fx fy weak side
  obtain ⟨u,v,w⟩ := JointThreeLaw.expand t b X Y unit
  have zero : cubic t b X Y = 0 := by
    rw [u]
    unfold t
    rw [rescale,third,mul_zero]
  have pos := strict h scale unit near zero
  have g : (∑ i, r i * (c-3*Z i*Y i)) = -(c*(∑ i, r i)) := by
    rw [← mul_neg,← cross unit weak,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [along]; ring
  have second : mixed t b X Y = -(3*c) := by
    rw [v]
    unfold t
    rw [rescale,← bend,g]
    linear_combination -c*sum
  have rhs : (∑ i, r i * (b i * (15*X i^2-3)*Z i)) =
      c * ∑ i, r i * (b i * (15*X i^2-3)*Y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [along]; ring
  have fourth : fourthLine t b X Y = 3*c*mixed t b X Y := by
    rw [w,v]
    unfold t
    rw [rescale,last,rhs,rescale]
    ring
  rw [corrected,fourth,second] at pos
  linarith only [pos]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeCusp
