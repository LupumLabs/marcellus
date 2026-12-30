import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialResidual

/-! # Intersect the original angular debits with a second observation

All tests, charts and excluded directions are those of the original
sample. The second observation is used only to restrict the counted
positions. A position with several labels is included once if any
one of the observed labels arrives there.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRestrict

open Electrostatics Level Challenge RayIntegral RayAtlas JointTailSlice
open JointTailPrice JointTailGrid JointTailDebit JointTailSparse JointTailRoster
open JointWeakFloor JointTailNamed JointPolynomialPrice JointPolynomialCrowd
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d t r u : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {S T A E : Set Space}

theorem step (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (dom : S ⊆ Domain p q) (ms : MeasurableSet S) (me : MeasurableSet E)
    (mt : MeasurableSet T) (sub : T ⊆ S) (pay : S \ T ⊆ A) :
    RayApart.charge p q (S ∩ E) ≤ RayApart.charge p q A + RayApart.charge p q (T ∩ E) := by
  obtain ⟨B⟩ := exists_atlas hp hq 0
  have inc : T ∩ E ⊆ S ∩ E := fun _ hx => ⟨sub hx.1,hx.2⟩
  have bound : S ∩ E ⊆ Domain p q := inter_subset_left.trans dom
  let X := trim B bound (ms.inter me)
  rw [RayApart.charge,angular X bound RayBudget.measurable,
    RayApart.split X bound inc (mt.inter me)]
  apply add_le_add _ le_rfl
  exact RayApart.mono _ _ fun x hx => pay ⟨hx.1.1,fun hit => hx.2 ⟨hit,hx.1.2⟩⟩

theorem debit (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (me : MeasurableSet E) (d t r u : ℕ) :
    RayApart.charge p q (tail s d ∩ E) ≤ JointWeakArea.budget n d +
      (amount s τ d t t + (↑(4*n^2 : ℕ) + (((light s r u).card : ℝ≥0∞) +
        RayApart.charge p q (JointTailCrowd.left s τ d t r u ∩ E)))) := by
  have dom : tail s d ⊆ Domain p q := fun _ hy => RayReached.sub s hy.1
  have ms := RaySlopeResidual.measurable p q (2^d) (RayReached.measurable hp hq s)
  obtain ⟨X⟩ := JointTailSlice.charts hp hq s τ d
  have mc : MeasurableSet (core s τ d) := X.cover ▸ MeasurableSet.iUnion X.measurable
  have mr := RayPruneSectionDebit.before hp hq s τ d t t
  have ma := RayPruneSectionDebit.measured hp hq s τ d t t
  have dc : core s τ d ⊆ Domain p q := sdiff_subset.trans dom
  have dr : residue s τ d t t ⊆ Domain p q := fun _ hy => dc hy.1.1
  let F := RayPruneSectionDebit.rest s τ d t t
  have df : F ⊆ Domain p q := sdiff_subset.trans dr
  have keep : tail s d \ core s τ d ⊆ JointTailSlice.paid s τ d :=
    fun _ hy => ⟨hy.1,Classical.byContradiction fun no => hy.2 ⟨hy.1,no⟩⟩
  apply (step hp hq dom ms me mc sdiff_subset keep).trans
  apply add_le_add (JointTailSlice.split hn hp hq h s d).2
  have low : residue s τ d t t ⊆ core s τ d := fun _ hy => hy.1.1
  apply (step hp hq dc mc me mr low Subset.rfl).trans
  apply add_le_add le_rfl
  have sphere : residue s τ d t t \ F ⊆ RayPruneSectionDebit.paid s τ d t t :=
    fun _ hy => Classical.byContradiction fun no => hy.2 ⟨hy.1,no⟩
  apply (step hp hq dr mr me ma sdiff_subset sphere).trans
  apply add_le_add (RayPruneSectionDebit.debit hp hq s τ d t t).2
  have lightCharge := JointTailSparse.debit hp hq s (JointTailCrowd.subset s) ma r u
  have drop : F \ crowded s F r u ⊆ sparse s F r u :=
    fun _ hy => Classical.byContradiction fun no => hy.2 ⟨hy.1,no⟩
  exact (step hp hq df ma me (ma.diff (JointTailSparse.measured s ma r u))
    sdiff_subset drop).trans (add_le_add lightCharge.2 le_rfl)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRestrict
