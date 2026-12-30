import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPicking

/-! # Use the same starts in every direction outside a small open set

One retained column suffices to control all future directions.
After selecting any subset V of its rows, discard their joint open
escape set at cost at most |V| divided by 2^L. At one bit less
precision every lift in any remaining direction stays strictly below
the threshold. This conclusion requires no endpoint assignment for
the new directions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowCommon

open Electrostatics RayAngle RayAtlas RayIntegral RaySurface RayTrace RayFoldDirections
open Set MeasureTheory FlowWindow JointRoute JointWindowRows Resolution.SplitScale
open JointPicking Resolution.Component SignSpread RaySignedPlan
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type} {n d L l b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c : Space} {a w : Plane} {U V : Finset Space}
  {D : ℝ} {π : ι → Plan n l} {g : Space → Space}

def omitted (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (V : Finset Space) :=
  ⋃ x ∈ V, exposed p q d x

theorem opened (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (V : Finset Space) :
    IsOpen (omitted p q d V) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => FlowWindow.opened ..

theorem cost (h : Column p q π L b D w U g) (sub : V ⊆ U) :
    2^L * volume (omitted p q (JointBitBudget.cut L) V) ≤ (V.card : ℝ≥0∞) := by
  apply (mul_le_mul_right (measure_biUnion_finset_le V
    (exposed p q (JointBitBudget.cut L))) _).trans
  rw [Finset.mul_sum]
  have e (x) (hx : x ∈ V) := h.stable x (sub hx)
  unfold safe at e
  simpa using Finset.sum_le_sum e

theorem stays (active : ∃ i, q i ≠ 0) (ha : a ∈ RayBudget.square)
    (out : a ∉ omitted p q (d+1) V) (hx : x ∈ V) :
    JointRoute.stays p q d a x := by
  intro c cp ea u y hy
  have skip : a ∉ exposed p q (d+1) x :=
    fun h => out (mem_iUnion₂.mpr ⟨x,hx,h⟩)
  have off := (FlowCrossing.regular hy).off
  apply (FlowWindow.quiet ha skip cp ea hy).trans_lt
  apply mul_lt_mul_of_pos_right _ (Conditioned.slope_pos active off)
  apply mul_lt_mul_of_pos_right _ (gap_pos off)
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem simultaneous (active : ∃ i, q i ≠ 0)
    (h : Column p q π L b D w U g) (sub : V ⊆ U) (eq : JointBitBudget.cut L = d+1) :
    ∃ B : Set Plane, IsOpen B ∧ 2^L * volume B ≤ (V.card : ℝ≥0∞) ∧
      ∀ a ∈ RayBudget.square, a ∉ B → ∀ x ∈ V, JointRoute.stays p q d a x := by
  refine ⟨_,opened ..,cost h sub,?_⟩
  rw [eq]
  exact fun _ ha out _ hx => stays active ha out hx

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowCommon
