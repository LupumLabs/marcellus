import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShell

/-! # Removing paid bias shells from the reached integral

Fix any finite list of positive thresholds. Each pays all reached
critical positions above it whose unsigned scale is at most 4^L
times that threshold. No accessibility choice or derivative floor
is needed in the estimate. Even overlapping shells are removed just
once from the reached count. The remaining positions avoid every
such threshold.

No assertion is made that a short list pays for all positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDebit

open Electrostatics Level RayAtlas RayApart RayShell RayIntegral Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι : Type} {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {z : Fin m → Space}

def region (p : Fin n → Space) (q : Fin n → ℝ) (t : ι → ℝ) (L : ι → ℕ) :=
  ⋃ i, paid p q (t i) (L i)

theorem measurable [Countable ι] (p : Fin n → Space) (q : Fin n → ℝ)
    (t : ι → ℝ) (L : ι → ℕ) : MeasurableSet (region p q t L) :=
  MeasurableSet.iUnion fun _ => RayShell.measurable ..

theorem estimate [Fintype ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (t : ι → ℝ) (L : ι → ℕ) (tp : ∀ i, 0 < t i) :
    charge p q (S ∩ region p q t L) ≤ (∑ i, price n (L i) : ℕ) := by
  let U := S ∩ region p q t L
  let T (i : ι) := S ∩ paid p q (t i) (L i)
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have inc (i) : T i ⊆ U := inter_subset_inter_right S
    (subset_iUnion (fun k => paid p q (t k) (L k)) i)
  have mt (i) : MeasurableSet (T i) := ms.inter (RayShell.measurable ..)
  have mu : MeasurableSet U := ms.inter (measurable ..)
  have cover (x) (h : x ∈ U) : ∃ i, x ∈ T i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.2
    exact ⟨i,h.1,hi⟩
  apply (RaySpread.charge_le (trim A inter_subset_left mu)
    (inter_subset_left.trans sub) inc mt cover).trans
  rw [tsum_fintype,Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => RayShell.count hp hq mass (inter_subset_left.trans sub)
    (trim A inter_subset_left (mt i)) (tp i) (fun _ hx => hx.2)

theorem subtract [Fintype ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (t : ι → ℝ) (L : ι → ℕ) (tp : ∀ i, 0 < t i) :
    charge p q S ≤ charge p q (S \ region p q t L) + (∑ i, price n (L i) : ℕ) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have mt := ms.inter (measurable p q t L)
  rw [RayApart.charge,angular A sub RayBudget.measurable,split A sub inter_subset_left mt,
    show S \ (S ∩ region p q t L) = S \ region p q t L by ext; simp]
  exact add_le_add le_rfl (estimate hp hq mass sub A t L tp)

theorem actual [Fintype ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (s : Sample p q 0 z)
    (t : ι → ℝ) (L : ι → ℕ) (tp : ∀ i, 0 < t i) :
    let U := RayReached.ends s
    let P := region p q t L
    charge p q (U ∩ P) ≤ (∑ i, price n (L i) : ℕ) ∧
      charge p q (U \ P) ≤ m ∧
      (m : ℝ≥0∞) ≤ n + 2 * (charge p q (U \ P) + (∑ i, price n (L i) : ℕ)) := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  obtain ⟨upper,lower⟩ := RayFinite.actual hp hq 0 s A
  rw [← angular A (RayReached.sub s) RayBudget.measurable] at upper lower
  exact ⟨estimate hp hq mass (RayReached.sub s) A t L tp,
    (mono p q sdiff_subset).trans upper,lower.trans (add_le_add le_rfl
      (mul_le_mul_right (subtract hp hq mass (RayReached.sub s) A t L tp) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDebit
