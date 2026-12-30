import Mathlib.Data.Set.Card.Arithmetic
import Max.Hypotheses.PolyMax.Diagonal.JointTailSection
import Max.Hypotheses.PolyMax.Diagonal.JointTailSlice

/-! # Regular sections debit the actual unpaid angular integral

The menu and the individual sections may depend on the bearing.
A position needs just one arriving start with a regular hit. The
remainder is the literal difference inside the original unpaid set.
No selection of representatives or sections has to be measurable.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointTailTally

open Electrostatics Level RaySurface RayAtlas RayAngle RayTrace RayDirection RayIntegral
open RayPartition JointTailNamed JointTailSection JointTailSlice
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m b d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {S : Set Space} {ι : Type} [Fintype ι]

def Capped (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (a : Plane) (b : ℕ) :=
  (fiber p q S a).encard ≤ b

def Covered (s : Sample p q 0 z) (S : Set Space) (P : Plane → ι → Set Space) :=
  ∀ y ∈ S, ∃ i, y ∈ collects s (P (bearing p q y) i)

omit [NeZero n] in
theorem one (s : Sample p q 0 z) (sub : S ⊆ Domain p q)
    {P : Plane → ι → Set Space} (hits : Covered s S P)
    {a : Plane} (good : Good p q (dir a)) (cap : ∀ i, Capped p q (P a i) a b) :
    number S (bearing p q) a ≤ ↑(Fintype.card ι * b) := by
  have h (y) (hy : y ∈ S) (eq : bearing p q y = a) : y ∈ collects s (⋃ i, P a i) := by
    obtain ⟨i,j,arr,u,x,visit,mem⟩ := hits y hy
    exact ⟨j,arr,u,x,visit,mem_iUnion.mpr ⟨i,eq ▸ mem⟩⟩
  have inc : fiber p q (⋃ i, P a i) a ⊆ ⋃ i, fiber p q (P a i) a := by
    rintro x ⟨hx,ray⟩
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hx,ray⟩
  have le : (S ∩ bearing p q ⁻¹' {a}).encard ≤ (Fintype.card ι * b : ℕ) := by
    apply (inject s sub good h).trans
    apply (encard_mono inc).trans
    apply (encard_iUnion_le_of_fintype _).trans
    apply (Finset.sum_le_sum (fun i _ => cap i)).trans_eq
    simp
  simpa [number] using ENat.toENNReal_mono le

theorem charge (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (sub : S ⊆ Domain p q)
    {P : Plane → ι → Set Space} (hits : Covered s S P)
    (cap : ∀ a ∈ RayBudget.square, ∀ i, Capped p q (P a i) a b) :
    RayApart.charge p q S ≤ ↑(Fintype.card ι * b) := by
  obtain ⟨A⟩ := exists_atlas hp hq 0
  calc
    _ ≤ ∫⁻ a, (↑(Fintype.card ι * b) : ℝ≥0∞) * RayBudget.window a := by
      apply lintegral_mono_ae
      filter_upwards [RayPanels.generic A] with a good
      by_cases sq : a ∈ RayBudget.square
      · exact mul_le_mul_left (one s sub hits good (cap a sq)) _
      simp [RayBudget.window,sq]
    _ = _ := by rw [lintegral_const_mul _ RayBudget.measurable,RayBudget.unit,mul_one]

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (sub : S ⊆ core s τ d) (ms : MeasurableSet S)
    {P : Plane → ι → Set Space} (hits : Covered s S P)
    (cap : ∀ a ∈ RayBudget.square, ∀ i, Capped p q (P a i) a b) :
    unpaid s τ d = RayApart.charge p q (core s τ d \ S) + RayApart.charge p q S ∧
      RayApart.charge p q S ≤ ↑(Fintype.card ι * b) := by
  obtain ⟨A⟩ := charts hp hq s τ d
  have legal : core s τ d ⊆ Domain p q := fun _ h => RayReached.sub s h.1.1
  refine ⟨?_,charge hp hq s (sub.trans legal) hits cap⟩
  rw [unpaid,RayApart.charge,angular A legal RayBudget.measurable,RayApart.split A legal sub ms]

end
end Max.Hypotheses.PolyMax.Diagonal.JointTailTally
