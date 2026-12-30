import Max.Hypotheses.PolyMax.Challenge.Record.Entire
import Max.Hypotheses.PolyMax.Challenge.Record.Threshold

/-! # Testing the cone and precision reductions on one record

Any prescribed conditioning precision can fail everywhere, while the
mixed-sign class contains all roots and the transverse class is empty.
This obstruction concerns the given data. It does not rule out retaining
many roots after replacing the data, as allowed by R2.H2.R1.H2.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i j : Fin n} {δ τ : ℝ} {y : Fin m → Space}
open Conditioned

theorem Exhaustive.obstructions [NeZero n] (h : Exhaustive δ τ p q i j y)
    (tiny : δ ≤ 1/1024) {L : ℕ} (small : (2:ℝ)^L * δ ≤ 1) :
    ∀ x ∈ equilibria q p, Narrow p q x ∧ ¬ Transverse p q x ∧
      ¬ SlopeResolved p q L x ∧ ¬ Resolved p q L x := by
  rw [h.equilibria_eq]
  rintro _ ⟨k,rfl⟩
  have pair := h.pairs k
  have off := (h.roots k).1.1
  exact ⟨pair.narrow off tiny,pair.not_transverse off tiny,pair.unresolved small,
    fun good => pair.unresolved small good.slopeResolved⟩

/-- At every selected precision the full record survives on integer
inputs. The integer heights are unrestricted. -/
theorem stress (hn : 0 < n) (h L : ℕ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ),
      Integral h a r ∧ Minimal (n+1) (maxCount n + 1) ∧
      (equilibria r a).encard = ↑(maxCount n + 1) ∧
      (∃ U, IsPreconnected U ∧ equilibria r a ⊆ U ∧ U ⊆ smallField a r τ) ∧
      ∀ x ∈ equilibria r a, Narrow a r x ∧ ¬ Transverse a r x ∧
        ¬ SlopeResolved a r L x ∧ ¬ Resolved a r L x := by
  let δ := min (1/1024 : ℝ) ((2:ℝ)^L)⁻¹
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨a,r,v,int,all,minimal'⟩ := entire hn h pos low
  have small : (2:ℝ)^L * δ ≤ 1 := by
    rw [← le_div_iff₀' (by positivity : 0 < (2:ℝ)^L),one_div]
    exact min_le_right _ _
  refine ⟨a,r,int,minimal',all.count,?_,all.obstructions (min_le_left _ _) small⟩
  rw [all.equilibria_eq]
  exact all.together

end
end Max.Hypotheses.PolyMax.Challenge.Record
