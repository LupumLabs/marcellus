import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowCommon
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRate

/-! # One component containing all chosen lifts and their terminals

The component occupied by the original reversal starts remains one
component at the weaker depth used here. No new thinning by the
number of components is required. Each lift uses its own height.
Later choices of rows can also use every direction outside one open
set, without requiring an endpoint assignment on those directions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPathCell

open Electrostatics RayAngle RayIntegral RayTrace RaySurface Resolution.Component
open Conditioned SignSpread SignSpread.DeleteWitness JointColumns JointPicking JointWindowCommon
open JointExponent RaySignedPlan Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d b L l : ℕ} [NeZero n] {A : Table n} {x y z c : Space} {u : unitInterval}
  {ι κ : Type} {π : ι → Plan n l} {a w : RaySurface.Plane} {g : Space → Space}
  {D : ℝ} {U V : Finset Space}

def basin (A : Table n) (L : ℕ) (z : Space) :=
  connectedComponentIn (smallField A.p A.q (tau (L/2-1))) z

def confined (A : Table n) (L : ℕ) (z x : Space) (a : Plane) :=
  ∀ c : Space, 0 < c 0 → angle c = a → ∀ u y, (u,y) ∈ closure (route A.p A.q x c) →
    (∀ i, y ≠ A.p i) → y ∈ basin A L z

theorem depth (hl : 4 ≤ L) : 2^(L/2-1) < JointBitBudget.cut L - 1 := by
  have hp : 2 ≤ 2^(L/2-1) :=
    le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have eq : JointBitBudget.cut L = 2^(L/2-1)*2 := by
    rw [JointBitBudget.cut,← pow_succ,show L/2-1+1=L/2 by omega]
  omega

theorem carry (hard : Hard A d) (hl : 4 ≤ bits n d) (hz : z ∈ A.T)
    (hx : x ∈ A.T) (ha : a ∈ RayBudget.square)
    {k : ℕ} (fine : JointBitBudget.cut (bits n d) - 1 ≤ k)
    (stay : JointRoute.stays A.p A.q k a x) :
    confined A (bits n d) z x a := by
  intro c cp ea u y lim off
  have low : bits n d/2-1 ≤ Rates.depth n d := by unfold bits; omega
  exact JointRouteCell.same ⟨0,hard.1.active 0⟩ ((depth hl).trans_le fine)
    low hard.2.2.2.2.1 hz hx ha stay cp ea lim off

theorem chosen (hard : Hard A d) (hl : 4 ≤ bits n d) (hz : z ∈ A.T)
    (sub : U ⊆ A.T) (col : Column A.p A.q π (bits n d) b D a U g) (hx : x ∈ U) :
    confined A (bits n d) z x a ∧ g x ∈ basin A (bits n d) z := by
  have h := carry hard hl hz (sub hx) col.inside (Nat.sub_le _ 1) (col.confined x hx)
  have e := col.actual.legal x hx
  exact ⟨h,h _ e.2 (col.actual.angle x hx) _ _ (col.actual.reached x hx) e.1.1⟩

theorem later (hard : Hard A d) (hl : 4 ≤ bits n d)
    (sub : U ⊆ A.T) (col : Column A.p A.q π (bits n d) b D w U g) (take : V ⊆ U) :
    ∃ B : Set Plane, IsOpen B ∧ 2^(bits n d) * volume B ≤ (V.card : ℝ≥0∞) ∧
      ∀ a ∈ RayBudget.square, a ∉ B → ∀ z ∈ A.T, ∀ x ∈ V, confined A (bits n d) z x a := by
  have pos : 0 < JointBitBudget.cut (bits n d) := by unfold JointBitBudget.cut; positivity
  obtain ⟨B,op,fee,all⟩ := simultaneous ⟨0,hard.1.active 0⟩ col take
    (show JointBitBudget.cut (bits n d) = JointBitBudget.cut (bits n d) - 1 + 1 by omega)
  exact ⟨B,op,fee,fun a ha skip _ hz x hx =>
    carry hard hl hz (sub (take hx)) ha le_rfl (all a ha skip x hx)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPathCell
