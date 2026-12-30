import Max.Hypotheses.PolyMax.Packing.Charts.Geometry

/-! # From a single radius chart to a global count

The split into fixed distances and one moving radius is as in the
conditioned Coulomb proof by lukmon15 (open-math-agents, PR 64583).
Here a nested net replaces the nearest-site prefixes. There are at most
31 charts per distinct site on average. No separation ratio, spread,
or bound on the number of observed scales enters this estimate.
-/

namespace Max.Hypotheses.PolyMax.Packing.Charts

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] {P T : Finset X} {M : ℕ}

/-- Transfer any uniform bound on test sets covered by a common chart. -/
theorem count (ne : P.Nonempty) (away : ∀ x ∈ T, x ∉ P)
    (local_bound : ∀ C : Chart X, ∀ U ⊆ T, (∀ x ∈ U, ∃ r, Fits P C x r) → U.card ≤ M) :
    T.card ≤ (P.card + 30 * (P.card-1)) * M := by
  classical
  obtain ⟨A,small,all⟩ := cover P ne
  let block (C : Chart X) := T.filter fun x => ∃ r, Fits P C x r
  have sub : T ⊆ A.biUnion block := by
    intro x hx
    obtain ⟨p,hp,low⟩ := P.exists_min_image (dist x) ne
    have pos : 0 < dist x p := dist_pos.mpr fun e => away x hx (e.symm ▸ hp)
    obtain ⟨C,hC,h⟩ := all x _ pos ⟨p,hp,rfl⟩ low
    exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hx,_,h⟩⟩
  calc
    T.card ≤ ∑ C ∈ A, (block C).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _C ∈ A, M := sum_le_sum fun C _ =>
      local_bound C (block C) (filter_subset _ _) fun _ hx => (mem_filter.mp hx).2
    _ = A.card * M := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right M small

variable {n : ℕ}

/-- The indices using the moving radius. The set does not depend on the root. -/
def Chart.near (C : Chart X) (a : Fin n → X) : Finset (Fin n) :=
  univ.filter fun j => dist C.center (a j) ≤ C.radius

theorem Chart.scaleAt_eq (C : Chart X) (a : Fin n → X) (j : Fin n) (y : X) :
    C.scaleAt (a j) y =
      if j ∈ C.near a then dist y C.center else dist C.center (a j) := by
  simp [Chart.near, Chart.scaleAt]

/-- Indexed form. Repeated sites are allowed. Any per-chart bound
independent of n gives a linear global estimate in n. -/
theorem count_sites [DecidableEq X] (hn : 0 < n) (a : Fin n → X) (away : ∀ x ∈ T, ∀ j, x ≠ a j)
    (local_bound : ∀ C : Chart X, ∀ U ⊆ T,
      (∀ x ∈ U, ∃ r, Fits (univ.image a) C x r) → U.card ≤ M) :
    T.card ≤ 31 * n * M := by
  classical
  have ne : (univ.image a).Nonempty := ⟨_,mem_image_of_mem a (mem_univ ⟨0,hn⟩)⟩
  have off (x) (hx : x ∈ T) : x ∉ univ.image a := by
    intro mem
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    exact away _ hx j rfl
  have le : (univ.image a).card ≤ n := card_image_le.trans (by simp)
  exact (count ne off local_bound).trans (Nat.mul_le_mul_right _ (by omega))

end
end Max.Hypotheses.PolyMax.Packing.Charts
