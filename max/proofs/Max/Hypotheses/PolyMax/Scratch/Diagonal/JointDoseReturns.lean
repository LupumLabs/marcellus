import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePopulation

/-! # Joint injection into the actual shortened array

A credited edge offers two final positions, each separate from
every through end. This uses the full physical matching and the
exclusion of the pole from the chosen closed packing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseReturns

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointOrderStar JointBridgeEnd JointDoseInventory
open JointCycleEnds JointCyclePairing JointCycleComponent JointCycleCover JointCycleInventory Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {a m L : ℕ} [NeZero a] {p : Fin (a+1) → Space} {q : Fin (a+1) → ℝ}
  {i j : Fin (a+1)} {r : Ready p q} {d : Directed q i j}
  {T : Finset Space} {F : Finset (Edge (a+1))}
  {M : Matching r d} {G : Finset (Plus p q i j)}

omit [NeZero a] in
theorem separate {x z : Space} {b : Plus p q i j} (path : Through p q i j x z)
    (mem : b ∈ credit M G) : ((1:ℝ),z) ∉ edge r d b := by
  intro hz
  have eq : edge r d b = JointMixedLocus.component p q i j x :=
    (connectedComponentIn_eq hz).trans (connectedComponentIn_eq path.path).symm
  let root : old p q := ⟨x,((before r).zeros _).mpr path.first⟩
  have hx : (point r d (.inl root)).val ∈ edge r d b := by
    rw [eq]
    exact JointMixedLocus.seated path.first _ _
  obtain ⟨_,u,v⟩ := mem_filter.mp mem
  rcases only M b hx with h|h
  · exact u (h ▸ (show initial (.inl root : Ends p q i j) from trivial))
  exact v (h ▸ (show initial (.inl root : Ends p q i j) from trivial))

private theorem append {X Y Z : Type*} {f : X → Z} {g h : Y → Z}
    (fi : Function.Injective f) (gi : Function.Injective g) (hi : Function.Injective h)
    (fg : ∀ x y, f x ≠ g y) (fh : ∀ x y, f x ≠ h y) (gh : ∀ x y, g x ≠ h y) :
    Function.Injective (Sum.elim f (Sum.elim g h)) := by
  rintro (x|y|y) (u|v|v) eq <;> simp only [Sum.elim_inl,Sum.elim_inr] at eq
  · rw [fi eq]
  · exact (fg _ _ eq).elim
  · exact (fh _ _ eq).elim
  · exact (fg _ _ eq.symm).elim
  · rw [gi eq]
  · exact (gh _ _ eq).elim
  · exact (fh _ _ eq.symm).elim
  · exact (gh _ _ eq.symm).elim
  rw [hi eq]

theorem joint (big : Hub q j) (sub : F ⊆ pool p q j T) (good : Good p q j T m F)
    (closed : Closed M L G) :
    ∃ f : ↥(saved p q j T F m i) → finalRoots p q i j,
    ∃ g h : ↥(credit M G) → finalRoots p q i j,
      Function.Injective (Sum.elim f (Sum.elim g h)) ∧
      (∀ x z, Through p q i j x.val z ↔ z = (f x).val) ∧
      ∀ b, b.val.val = .inr (.inl (g b)) ∧ (M.partner b.val).val = .inr (.inl (h b)) := by
  obtain ⟨f,fi,path⟩ := injection r big sub good d
  choose g h _ firstEq lastEq using fun b : ↥(credit M G) => final_pair closed b.property
  refine ⟨f,g,h,append fi ?_ ?_ ?_ ?_ ?_,path,fun b => ⟨firstEq b,lastEq b⟩⟩
  · intro u v eq
    exact Subtype.ext (Subtype.ext ((firstEq u).trans (by rw [eq,firstEq v])))
  · intro u v eq
    apply Subtype.ext
    exact M.partner.injective (Subtype.ext ((lastEq u).trans (by rw [eq,lastEq v])))
  · intro x b eq
    apply separate ((path x _).mpr rfl) b.property
    have mem := first r d b.val
    rw [firstEq b,← eq] at mem
    exact mem
  · intro x b eq
    apply separate ((path x _).mpr rfl) b.property
    have mem := last M b.val
    rw [lastEq b,← eq] at mem
    exact mem
  intro u v eq
  have e := (firstEq u).trans (by rw [eq,← lastEq v] : _ = (M.partner v.val).val)
  exact (M.partner v.val).property.not_ge (e ▸ u.val.property.le)

theorem supply (big : Hub q j) (sub : F ⊆ pool p q j T) (good : Good p q j T m F)
    (closed : Closed M L G) :
    (saved p q j T F m i).card + 2*(credit M G).card ≤ maxCount a := by
  obtain ⟨_,_,_,inj,_⟩ := joint big sub good closed
  have cap := JointWeakDeleteCount.regular_bound (NeZero.pos a)
    (y := fun x : finalRoots p q i j => x.val) Subtype.val_injective
    (fun x => (after r d).regular _ x.property)
  have le := (Fintype.card_le_of_injective _ inj).trans cap
  rwa [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,← two_mul] at le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseReturns
