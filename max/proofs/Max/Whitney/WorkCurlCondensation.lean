import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Exact elimination at reachable ports

A linear map records the boundary trace and signed-work coordinates to retain.
For a positive semidefinite form, a stationary section picks a minimum-energy
field in each fiber. A map with dependent output rows can use its range as the
space of reachable coordinates.
-/

namespace Max.WorkCurlCondensation

set_option autoImplicit false

open LinearMap (BilinForm)

variable {R V S : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup S] [Module R S]

/-- A linear lift of port data whose image pairs to zero with invisible variations. -/
structure StationarySection (B : BilinForm R V) (P : V →ₗ[R] S) where
  lift : S →ₗ[R] V
  project : ∀ s, P (lift s) = s
  stationary : ∀ (s : S) (k : V), P k = 0 → B (lift s) k = 0

variable {B : BilinForm R V} {P : V →ₗ[R] S}

namespace StationarySection

/-- The reduced form pairs the stationary lifts of two reachable port values. -/
def reducedForm (h : StationarySection B P) : BilinForm R S :=
  B.compl₁₂ h.lift h.lift

@[simp] theorem reducedForm_apply (h : StationarySection B P) (s t : S) :
    h.reducedForm s t = B (h.lift s) (h.lift t) := rfl

/-- The energy above the stationary value is exactly the energy of the invisible residual. -/
theorem energy_split (h : StationarySection B P) (hB : B.IsSymm) (x : V) :
    B x x = h.reducedForm (P x) (P x) + B (x - h.lift (P x)) (x - h.lift (P x)) := by
  let u := h.lift (P x)
  let k := x - u
  have zero : P k = 0 := by simp [k, u, h.project]
  have cross : B u k = 0 := h.stationary (P x) k zero
  have rev : B k u = 0 := (hB.eq k u).trans cross
  have split : u + k = x := add_sub_cancel _ _
  calc
    B x x = B (u + k) (u + k) := by rw [split]
    _ = B u u + B k k := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, cross, rev,
        add_zero, zero_add]

theorem reducedForm_isPosSemidef [LE R] (h : StationarySection B P) (hB : B.IsPosSemidef) :
    h.reducedForm.IsPosSemidef where
  eq s t := hB.isSymm.eq (h.lift s) (h.lift t)
  nonneg s := hB.isNonneg.nonneg (h.lift s)

/-- For any field the stationary lift of its port data attains a weakly smaller energy. -/
theorem minimal [LE R] [AddLeftMono R] (h : StationarySection B P)
    (hB : B.IsPosSemidef) (x : V) : h.reducedForm (P x) (P x) ≤ B x x :=
  (le_add_of_nonneg_right (hB.isNonneg.nonneg _)).trans_eq (h.energy_split hB.isSymm x).symm

end StationarySection

variable [FiniteDimensional R V] [LinearOrder R] [IsStrictOrderedRing R]

/-- A subspace meets its orthogonal complement precisely in the ambient radical
vectors it contains. Counting this overlap gives spanning even when the restricted
form is singular. -/
private theorem sup_orthogonal_eq_top (hB : B.IsPosSemidef) (W : Submodule R V) :
    W ⊔ B.orthogonal W = ⊤ := by
  have overlap : W ⊓ B.orthogonal W = W ⊓ LinearMap.ker B := by
    refine le_antisymm ?_ ?_
    · rintro x ⟨hx, hz⟩
      exact ⟨hx, (B.apply_apply_same_eq_zero_iff hB.isNonneg.nonneg
        (LinearMap.BilinForm.isSymm_iff.mp hB.isSymm)).mp (hz x hx)⟩
    · rw [← B.orthogonal_top_eq_ker hB.isSymm.isRefl]
      exact inf_le_inf_left _ (B.orthogonal_le le_top)
  apply Submodule.eq_top_of_finrank_eq
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq W (B.orthogonal W)
  rw [overlap, B.finrank_add_finrank_orthogonal' W] at ranks
  exact Nat.add_right_cancel ranks

/-- A surjective port map admits a stationary linear lift under a positive semidefinite
form. Only the input space is required to be finite dimensional. -/
theorem exists_stationarySection (hB : B.IsPosSemidef) (surj : Function.Surjective P) :
    Nonempty (StationarySection B P) := by
  let U := B.orthogonal (LinearMap.ker P)
  have onto : Function.Surjective (P.domRestrict U) := by
    intro s
    obtain ⟨x, rfl⟩ := surj s
    have hx : x ∈ LinearMap.ker P ⊔ U := by
      rw [sup_orthogonal_eq_top hB (LinearMap.ker P)]
      exact Submodule.mem_top
    obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨⟨u, hu⟩, by simp [map_add, LinearMap.mem_ker.mp hk]⟩
  obtain ⟨lift, right⟩ := (P.domRestrict U).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  refine ⟨⟨U.subtype.comp lift, fun s => LinearMap.congr_fun right s, ?_⟩⟩
  intro s k hk
  exact hB.isSymm.isRefl k _ ((lift s).property k (LinearMap.mem_ker.mpr hk))

/-- With redundant boundary or work rows, the range of the raw port map is the
space on which the stationary section is defined. -/
theorem exists_stationarySection_rangeRestrict (P : V →ₗ[R] S) (hB : B.IsPosSemidef) :
    Nonempty (StationarySection B P.rangeRestrict) :=
  exists_stationarySection hB P.surjective_rangeRestrict

end Max.WorkCurlCondensation

/-- info: 'Max.WorkCurlCondensation.exists_stationarySection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WorkCurlCondensation.exists_stationarySection

/-- info: 'Max.WorkCurlCondensation.exists_stationarySection_rangeRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WorkCurlCondensation.exists_stationarySection_rangeRestrict

/-- info: 'Max.WorkCurlCondensation.StationarySection.energy_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WorkCurlCondensation.StationarySection.energy_split

/-- info: 'Max.WorkCurlCondensation.StationarySection.minimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WorkCurlCondensation.StationarySection.minimal

/-- info: 'Max.WorkCurlCondensation.StationarySection.reducedForm_isPosSemidef' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WorkCurlCondensation.StationarySection.reducedForm_isPosSemidef
