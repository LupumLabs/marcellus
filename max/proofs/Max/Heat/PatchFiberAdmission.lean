import Max.Frontiers.SixthMomentSeparator
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! Gluing the actual one-sided restriction images of a fixed-trace row kernel.
The private coefficient spaces describe the unconstrained chart at that trace.
Local admissibility means extendibility to a state satisfying all assembled rows. -/

namespace Max.PatchFiberAdmission

set_option autoImplicit false

variable {U V : Type*}

/-- Complete states at a fixed trace and their individually extendible coordinates. -/
abbrev Fiber (admit : U → V → Prop) := {p : U × V // admit p.1 p.2}

abbrev LeftImage (admit : U → V → Prop) := {u : U // ∃ v, admit u v}

abbrev RightImage (admit : U → V → Prop) := {v : V // ∃ u, admit u v}

/-- Restrict a complete state to both true local images. -/
def jointRestriction (admit : U → V → Prop) (p : Fiber admit) :
    LeftImage admit × RightImage admit :=
  (⟨p.1.1, p.1.2, p.2⟩, ⟨p.1.2, p.1.1, p.2⟩)

theorem jointRestriction_surjective_iff_cross (admit : U → V → Prop) :
    Function.Surjective (jointRestriction admit) ↔
      ∀ u v u' v', admit u v → admit u' v' → admit u v' := by
  constructor
  · intro onto u v u' v' h h'
    obtain ⟨p, hp⟩ := onto (⟨u, v, h⟩, ⟨v', u', h'⟩)
    have hl : p.1.1 = u := congrArg (fun q => q.1.val) hp
    have hr : p.1.2 = v' := congrArg (fun q => q.2.val) hp
    simpa only [← hl, ← hr] using p.2
  · rintro cross ⟨⟨u, v, h⟩, ⟨v', u', h'⟩⟩
    exact ⟨⟨(u, v'), cross u v u' v' h h'⟩, rfl⟩

section Rows

variable {K W : Type*} [Ring K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (L : U →ₗ[K] W) (R : V →ₗ[K] W)

/-- The fixed trace contributes the negative of `rhs` to the assembled row residual. -/
def RowFiber (rhs : W) (u : U) (v : V) : Prop := L u + R v = rhs

/-- Even on a coupled fiber, two restrictions glue exactly when their row
contributions agree after subtracting the contribution of an admitted anchor. -/
theorem rowFiber_iff_residual_eq (rhs : W) (anchor : Fiber (RowFiber L R rhs)) (u : U) (v : V) :
    RowFiber L R rhs u v ↔ L u - L anchor.val.1 = R anchor.val.2 - R v := by
  change L u + R v = rhs ↔ _
  rw [sub_eq_sub_iff_add_eq_add, add_comm (R anchor.val.2), anchor.property]

/-- The common residual ranges over exactly the intersection of the private
row images. Thus recording it as an additional shared coordinate recovers
the missing compatibility check without carrying the entire private state. -/
theorem range_fiber_residual (rhs : W) (anchor : Fiber (RowFiber L R rhs)) :
    Set.range (fun p : Fiber (RowFiber L R rhs) => L p.val.1 - L anchor.val.1) =
      ((LinearMap.range L ⊓ LinearMap.range R : Submodule K W) : Set W) := by
  ext t
  constructor
  · rintro ⟨p, rfl⟩
    have h := (rowFiber_iff_residual_eq L R rhs anchor _ _).mp p.property
    exact ⟨⟨_, map_sub L _ _⟩, ⟨_, (map_sub R _ _).trans h.symm⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have h : RowFiber L R rhs (anchor.val.1 + u) (anchor.val.2 - v) := by
      rw [rowFiber_iff_residual_eq L R rhs anchor, map_add, map_sub, hu, hv]
      abel
    refine ⟨⟨(anchor.val.1 + u, anchor.val.2 - v), h⟩, ?_⟩
    change L (anchor.val.1 + u) - L anchor.val.1 = t
    rw [map_add, hu, add_sub_cancel_left]

/-- On every inhabited affine fiber, gluing is equivalent to disjoint private
row images. A common image direction can be cancelled across patches, then
exposed by crossing that state with the anchor. -/
theorem rowFiber_surjective_iff (rhs : W) (anchor : Fiber (RowFiber L R rhs)) :
    Function.Surjective (jointRestriction (RowFiber L R rhs)) ↔
      Disjoint (LinearMap.range L) (LinearMap.range R) := by
  rw [jointRestriction_surjective_iff_cross, Submodule.disjoint_def]
  have rangeEq := range_fiber_residual L R rhs anchor
  constructor
  · intro cross t hL hR
    obtain ⟨p, rfl⟩ : t ∈ Set.range (fun p : Fiber (RowFiber L R rhs) => L p.val.1 - L anchor.val.1) :=
      rangeEq.symm ▸ ⟨hL, hR⟩
    have mixed := cross _ _ _ _ p.property anchor.property
    simpa only [sub_self] using (rowFiber_iff_residual_eq L R rhs anchor _ _).mp mixed
  · intro disjoint u v u' v' h h'
    have zero (p : Fiber (RowFiber L R rhs)) : L p.val.1 - L anchor.val.1 = 0 := by
      have mem := Set.mem_range_self (f := fun q : Fiber (RowFiber L R rhs) => L q.val.1 - L anchor.val.1) p
      rw [rangeEq] at mem
      exact disjoint _ mem.1 mem.2
    rw [rowFiber_iff_residual_eq L R rhs anchor, ← (rowFiber_iff_residual_eq L R rhs anchor _ _).mp h']
    exact (zero ⟨(u, v), h⟩).trans (zero ⟨(u', v'), h'⟩).symm

/-- The same condition tests the zero-trace kernel using only single-patch
kernel vectors, even when an individual private map has a nontrivial kernel. -/
theorem disjoint_ranges_iff_split_kernel :
    Disjoint (LinearMap.range L) (LinearMap.range R) ↔
      LinearMap.ker (L.coprod R) = (LinearMap.ker L).prod (LinearMap.ker R) := by
  refine ⟨LinearMap.ker_coprod_of_disjoint_range _ _, fun split => ?_⟩
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have h : (u, -v) ∈ LinearMap.ker (L.coprod R) := by
    simp [LinearMap.mem_ker, hv]
  rw [split] at h
  exact h.1

/-- A row selector which fixes the left contribution and kills the right
certifies gluing. It may be a change of row coordinates followed by a block
selection, so support separation in the original basis is unnecessary. -/
theorem disjoint_ranges_of_row_selector (select : W →ₗ[K] W)
    (left : select.comp L = L) (right : select.comp R = 0) :
    Disjoint (LinearMap.range L) (LinearMap.range R) := by
  apply Submodule.disjoint_def.mpr
  rintro t ⟨u, hu⟩ ⟨v, hv⟩
  calc
    t = L u := hu.symm
    _ = select (L u) := (LinearMap.congr_fun left u).symm
    _ = select (R v) := congrArg select (hu.trans hv.symm)
    _ = 0 := LinearMap.congr_fun right v

/-- A fiberwise test suffices for arbitrary trace-only transfers on the true
one-sided restriction spaces. Only traces with an admitted anchor are indexed. -/
theorem rowFiber_transfer_iff {S : Type*} (rhs : S → W)
    (anchor : ∀ s, Fiber (RowFiber L R (rhs s)))
    (disjoint : Disjoint (LinearMap.range L) (LinearMap.range R))
    (f : ∀ s, LeftImage (RowFiber L R (rhs s)) → ℝ)
    (g : ∀ s, RightImage (RowFiber L R (rhs s)) → ℝ) :
    (∀ s p, 0 ≤ f s (jointRestriction _ p).1 + g s (jointRestriction _ p).2) ↔
      ∃ h : S → ℝ, (∀ s x, 0 ≤ f s x + h s) ∧ (∀ s y, 0 ≤ g s y - h s) := by
  letI (s : S) : Nonempty (LeftImage (RowFiber L R (rhs s))) :=
    ⟨(jointRestriction _ (anchor s)).1⟩
  letI (s : S) : Nonempty (RightImage (RowFiber L R (rhs s))) :=
    ⟨(jointRestriction _ (anchor s)).2⟩
  exact Max.SixthMomentSeparator.admitted_fiber_transfer_iff
    (fun s => jointRestriction (RowFiber L R (rhs s)))
    (fun s => (rowFiber_surjective_iff L R _ (anchor s)).mpr disjoint) f g

/-- The row test is also necessary for a transfer guarantee uniform over all
local objectives on this fixed fiber. -/
theorem rowFiber_universal_transfer_iff (rhs : W) (anchor : Fiber (RowFiber L R rhs)) :
    (∀ (f : LeftImage (RowFiber L R rhs) → ℝ) (g : RightImage (RowFiber L R rhs) → ℝ),
      (∀ p, 0 ≤ f (jointRestriction _ p).1 + g (jointRestriction _ p).2) →
        ∃ c : ℝ, (∀ x, 0 ≤ f x + c) ∧ (∀ y, 0 ≤ g y - c)) ↔
      Disjoint (LinearMap.range L) (LinearMap.range R) := by
  letI : Nonempty (LeftImage (RowFiber L R rhs)) := ⟨(jointRestriction _ anchor).1⟩
  letI : Nonempty (RightImage (RowFiber L R rhs)) := ⟨(jointRestriction _ anchor).2⟩
  exact (Max.SixthMomentSeparator.universal_transfer_iff_surjective _).trans
    (rowFiber_surjective_iff L R rhs anchor)

end Rows

/-- A rank test on the horizontal concatenation of the private row maps.
Redundant assembled rows and rank-deficient private maps are allowed. -/
theorem rowFiber_surjective_iff_rank_add {K W : Type*} [DivisionRing K]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W] [FiniteDimensional K W]
    (L : U →ₗ[K] W) (R : V →ₗ[K] W) (rhs : W) (anchor : Fiber (RowFiber L R rhs)) :
    Function.Surjective (jointRestriction (RowFiber L R rhs)) ↔
      Module.finrank K (LinearMap.range (L.coprod R)) =
        Module.finrank K (LinearMap.range L) + Module.finrank K (LinearMap.range R) := by
  rw [rowFiber_surjective_iff L R rhs anchor, LinearMap.range_coprod,
    ← Submodule.finrank_sup_add_finrank_inf_eq, Nat.left_eq_add,
    Submodule.finrank_eq_zero, disjoint_iff]

/-- Apply the test directly to the mass-gradient row of the complete ambient
chart `e = traceLift + left u + right v` at a fixed trace. -/
theorem mass_row_surjective_iff {K E N : Type*} [Field K] [Fintype E]
    [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (G : Matrix E N K) (M : Matrix E E K) (traceLift : E → K)
    (left : U →ₗ[K] (E → K)) (right : V →ₗ[K] (E → K))
    (anchor : Fiber (fun u v => (G.transpose * M).mulVec (traceLift + left u + right v) = 0)) :
    Function.Surjective (jointRestriction
      (fun u v => (G.transpose * M).mulVec (traceLift + left u + right v) = 0)) ↔
      Disjoint (LinearMap.range ((G.transpose * M).mulVecLin.comp left))
        (LinearMap.range ((G.transpose * M).mulVecLin.comp right)) := by
  let A := (G.transpose * M).mulVecLin
  have algebra : (fun u v => (G.transpose * M).mulVec (traceLift + left u + right v) = 0) =
      RowFiber (A.comp left) (A.comp right) (-A traceLift) := by
    funext u v
    apply propext
    change A (traceLift + left u + right v) = 0 ↔ A (left u) + A (right v) = -A traceLift
    rw [map_add, map_add, add_assoc, add_eq_zero_iff_eq_neg']
  rw [algebra] at anchor ⊢
  exact rowFiber_surjective_iff _ _ _ anchor

section Family

variable {I K W : Type*} [Fintype I] [Ring K] [AddCommGroup W] [Module K W]
    {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    (A : ∀ i, X i →ₗ[K] W) (rhs : W)

/-- A finite family of patches on one fixed trace with all global rows imposed. -/
abbrev FamilyFiber := {x : ∀ i, X i // ∑ i, A i (x i) = rhs}

/-- The true one-patch image can have additional local restrictions. -/
abbrev CoordinateImage (i : I) := {x : X i // ∃ p : FamilyFiber A rhs, p.val i = x}

def familyRestriction (p : FamilyFiber A rhs) (i : I) : CoordinateImage A rhs i :=
  ⟨p.val i, p, rfl⟩

/-- For any finite family, all individually extendible coordinates glue iff
the row images admit no collective cancellation. The criterion allows an
arbitrary private kernel at each patch. -/
theorem familyRestriction_surjective_iff (anchor : FamilyFiber A rhs) :
    Function.Surjective (familyRestriction A rhs) ↔
      ∀ d : ∀ i, X i, (∑ i, A i (d i)) = 0 → ∀ i, A i (d i) = 0 := by
  classical
  constructor
  · intro onto d hd i
    let shifted : FamilyFiber A rhs := ⟨fun j => anchor.val j + d j, by
      simp only [map_add, Finset.sum_add_distrib, anchor.property, hd, add_zero]⟩
    let selected (j : I) := if j = i then familyRestriction A rhs shifted j
      else familyRestriction A rhs anchor j
    obtain ⟨p, hp⟩ := onto selected
    have values (j : I) : A j (p.val j) = A j (anchor.val j) + if j = i then A j (d j) else 0 := by
      have hj := congrArg (fun q : CoordinateImage A rhs j => A j q.val) (congrFun hp j)
      by_cases h : j = i <;> simpa [selected, h, familyRestriction, shifted] using hj
    have row := p.property
    simp only [values, Finset.sum_add_distrib, anchor.property, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, add_eq_left] at row
    exact row
  · intro separate x
    have values (j : I) : A j (x j).val = A j (anchor.val j) := by
      obtain ⟨p, hp⟩ := (x j).property
      have hz : ∑ i, A i (p.val i - anchor.val i) = 0 := by
        simp only [map_sub, Finset.sum_sub_distrib, p.property, anchor.property, sub_self]
      have hj := separate (fun i => p.val i - anchor.val i) hz j
      simpa only [map_sub, sub_eq_zero, hp] using hj
    have row : ∑ i, A i (x i).val = rhs := by simpa only [values] using anchor.property
    refine ⟨⟨fun i => (x i).val, row⟩, ?_⟩
    funext i
    exact Subtype.ext rfl

/-- Equivalently the family of private row images must be independent as
submodules of the complete assembled row space. -/
theorem familyRestriction_surjective_iff_independent (anchor : FamilyFiber A rhs) :
    Function.Surjective (familyRestriction A rhs) ↔ iSupIndep (fun i => LinearMap.range (A i)) := by
  classical
  rw [familyRestriction_surjective_iff A rhs anchor, iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  constructor
  · intro separate s v hv hsum i hi
    have inRange (j : I) : (if j ∈ s then v j else 0) ∈ LinearMap.range (A j) := by
      split_ifs with hj
      · exact hv j hj
      · exact Submodule.zero_mem _
    choose d hd using inRange
    have hsum' : ∑ j, A j (d j) = 0 := by
      simpa only [hd, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hsum
    simpa only [hd, if_pos hi] using separate d hsum' i
  · intro separate d hd i
    exact separate Finset.univ (fun j => A j (d j)) (fun j _ => ⟨d j, rfl⟩)
      hd i (Finset.mem_univ i)

end Family

end Max.PatchFiberAdmission

/-- info: 'Max.PatchFiberAdmission.mass_row_surjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchFiberAdmission.mass_row_surjective_iff

/-- info: 'Max.PatchFiberAdmission.rowFiber_universal_transfer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchFiberAdmission.rowFiber_universal_transfer_iff

/-- info: 'Max.PatchFiberAdmission.familyRestriction_surjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchFiberAdmission.familyRestriction_surjective_iff
