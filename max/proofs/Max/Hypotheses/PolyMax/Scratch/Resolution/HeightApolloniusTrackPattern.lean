import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackPull
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPattern

/-! # Summing overdetermined row counts on the actual positive sheet

The spatial selector polynomials partition each finite sample into
at most (4nd+6)³ sign cells. Every reference radius used in a given
cell is positive there. Unused references need no avoidance condition.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackPattern

open HeightApolloniusOrientation HeightApolloniusSubstitute
open HeightApolloniusTrackDet HeightApolloniusPattern Finset
open SignSpread.ArcWitness

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {F : Frame n b d} {S : Set Space} {U : Finset Space} {i : Fin n}

def size (n b d : ℕ) := 2^b * (3*cost n+n*(d+b)+1)^3

def livePrice (n b d : ℕ) := chambers n d * size n b d

def Price (F : Frame n b d) (p : Fin n → Space) (S : Set Space) :=
  ∀ T : Finset Space, (T : Set Space) ⊆ S →
    ∀ C : Fin n → T → ℝ, Paid p F.ref Subtype.val C (d+b) →
      (∀ i z, C i z ≠ 0) → T.card ≤ size n b d

theorem cells (live : ∀ y ∈ U, Live F y) (law : ∀ y ∈ U, Law F p y)
    (off : ∀ y ∈ U, ∀ i, y ≠ p i) (localPrice : Price F p S) (sub : (U : Set Space) ⊆ S) :
    U.card ≤ livePrice n b d := by
  have cap := signs (F := F) (S := U)
    (fun y hy i => (positive (law y hy) (live y hy) (off y hy) i).1)
  let A := U.image (label F)
  have cell (σ) : (U.filter fun y => label F y = σ).card ≤ size n b d := by
    let T := U.filter fun y => label F y = σ
    have old (y : T) : y.val ∈ U := (mem_filter.mp y.property).1
    have pay := paid (x := fun y : T => y.val) (σ := σ)
      (fun y => (mem_filter.mp y.property).2) (fun y => live y.val (old y))
      (fun y => law y.val (old y)) (fun y => off y.val (old y))
    exact localPrice T (fun _ ht => sub (mem_filter.mp ht).1) _ pay
      (fun k y => live y.val (old y) k)
  calc
    _ = ∑ σ ∈ A, (U.filter fun y => label F y = σ).card := card_eq_sum_card_image _ _
    _ ≤ ∑ _σ ∈ A, size n b d := sum_le_sum (fun σ _ => cell σ)
    _ ≤ _ := by simpa [livePrice,A] using Nat.mul_le_mul_right (size n b d) cap

theorem count (live : ∀ y ∈ S, Live F y) (law : ∀ y ∈ S, Law F p y)
    (off : ∀ y ∈ S, ∀ i, y ≠ p i) (localPrice : Price F p S) :
    S.encard ≤ livePrice n b d := by
  by_contra! large
  have low := (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr large
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at low
  obtain ⟨T,sub,len⟩ := Set.exists_subset_encard_eq low
  have fin := Set.finite_of_encard_eq_coe len
  have hit : (fin.toFinset : Set Space) ⊆ S := by simpa using sub
  have cap := cells (fun y hy => live y (hit hy)) (fun y hy => law y (hit hy))
    (fun y hy => off y (hit hy)) localPrice hit
  have paid : T.encard ≤ livePrice n b d := by
    rw [← fin.coe_toFinset,Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast cap
  rw [len] at paid
  exact (Nat.not_succ_le_self _) (Nat.cast_le.mp paid)

theorem column (h : ∀ y ∈ S, Ordinary p q i y) (F : Frame n b d) : Price F p S := by
  intro T sub C pay nz
  have cap := HeightApolloniusTrackPull.sample pay nz Subtype.val_injective
    (fun y => h _ (sub y.property))
  simpa [size] using cap

theorem live (den : ∀ y ∈ S, Live F y) (law : ∀ y ∈ S, Law F p y)
    (h : ∀ y ∈ S, Ordinary p q i y) : S.encard ≤ livePrice n b d :=
  count den law (fun y hy => (HeightApolloniusTrackOrdinary.facts (h y hy)).1.1) (column h F)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackPattern
