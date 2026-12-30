import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCharge

/-! # Endpoint observations at a fixed time

A spatial cell with few distinct trajectories pays once for them,
irrespective of how many points each trajectory has in that slice.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceStatic

open Set JointSliceNetwork JointSliceCharge
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {X α : Type*} [TopologicalSpace X] {C : α → Region X} {T : Finset α}
  {Y : ℝ → Set X} {A : Set X} {k m : ℕ} {t : ℝ}

theorem count (sub : A ⊆ Y t)
    (inventory : ∀ R : Finset X,
      ((R.filter (· ∈ A)).image (connectedComponentIn (Y t))).card ≤ m)
    (few : ∀ a ∈ T, ∃ x ∈ A, (t,x) ∈ C a ∧ population T C Y (t,x) ≤ k) :
    T.card ≤ m*k := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨z,_⟩ := few ne.choose ne.choose_spec
  letI : Nonempty X := ⟨z⟩
  choose! x mem hit low using few
  let cell := connectedComponentIn (Y t)
  let L := ((T.image x).filter (· ∈ A)).image cell
  have maps : (T : Set α).MapsTo (fun a => cell (x a)) L := fun a ha =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha,mem a ha⟩)
  rw [Finset.card_eq_sum_card_fiberwise maps]
  refine (Finset.sum_le_sum (g := fun _ => k) ?_).trans ?_
  · intro U hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    apply le_trans _ (low a ha)
    apply Finset.card_le_card
    intro b hb
    obtain ⟨ib,eq⟩ := Finset.mem_filter.mp hb
    have same : cell (x b) = cell (x a) := eq
    have inside : x b ∈ cell (x a) := same ▸ mem_connectedComponentIn (sub (mem b ib))
    exact Finset.mem_filter.mpr ⟨ib,x b,inside,hit b ib⟩
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (inventory (T.image x))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceStatic
