import Max.Heat.TreeCondensationTree
import Max.Whitney.WhitneyPatchGraphSoundness

/-! # Condensation on admitted Whitney patch trees

A rooted parent array becomes a `PatchTree`: patch `a` carries its coordinates, its form and
its work map, and the subtree below seam `c` hangs from the trace of patch `c.succ` on that
seam. Both trace maps of a seam read the same shared global coordinates (`traces_restrict`).
On an admitted array the condensed root value is the global budget verdict
(`condensed_admits_iff`), so the qualification of `TreeCondensationTree`, which certifies
feasibility only for the supplied trace maps, is discharged for this instance. The verdict
composes with the chart theorem `WhitneyPatchTreeSoundness.global_primal_iff`
(`condensed_admits_iff_reduced`) and with physical weak-curl feasibility
(`Physical.feasible_iff_condensed`).

Ledger:
* B1 proved: `realizes_sub` identifies every subtree summary with seam-matched fields on the
  descendants of its top patch; `realizes_root` and `condensed_admits_iff` give the global
  statement for every work and budget.
-/

namespace Max.TreeCondensation.Bridge

open LinearMap (BilinForm)
open PartialQuad
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainForm_apply chainWork
  chainWork_apply)
open WhitneyPatchTreeSoundness (seam parentSeam childSeam Matched)
open WhitneyPatchTreeTopology (Rooted Admitted)

set_option autoImplicit false

section Descendants

variable {n : ℕ} (parent : Fin n → Fin (n + 1))

/-- One step toward the root. The root is fixed. -/
def up : Fin (n + 1) → Fin (n + 1) := Fin.cases 0 parent

@[simp] theorem up_succ (j : Fin n) : up parent j.succ = parent j := rfl

/-- `i` lies in the subtree of `a`. -/
def Below (a i : Fin (n + 1)) : Prop := ∃ k, (up parent)^[k] i = a

/-- The seams hanging from patch `a`. -/
def kids (a : Fin (n + 1)) : Finset (Fin n) := Finset.univ.filter fun c => parent c = a

variable {parent}

theorem below_refl (a : Fin (n + 1)) : Below parent a a := ⟨0, rfl⟩

theorem Below.of_parent {a : Fin (n + 1)} {j : Fin n} (h : Below parent a (parent j)) :
    Below parent a j.succ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, up_succ, hk]⟩

theorem Below.up_of_ne {a i : Fin (n + 1)} (h : Below parent a i) (ne : i ≠ a) :
    Below parent a (up parent i) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk ne
  | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩

theorem Below.to_parent {i : Fin (n + 1)} {c : Fin n} (h : Below parent c.succ i) :
    Below parent (parent c) i := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, up_succ]⟩

variable (rooted : Rooted parent)
include rooted

theorem up_le (i : Fin (n + 1)) : up parent i ≤ i := by
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ j => exact (rooted j).le

theorem iterate_up_le (k : ℕ) (i : Fin (n + 1)) : (up parent)^[k] i ≤ i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (up_le rooted i)

theorem Below.le {a i : Fin (n + 1)} (h : Below parent a i) : a ≤ i := by
  obtain ⟨k, rfl⟩ := h
  exact iterate_up_le rooted k i

theorem not_below_parent (c : Fin n) : ¬ Below parent c.succ (parent c) :=
  fun h => absurd (rooted c) (not_lt.mpr (h.le rooted))

theorem below_iff (a i : Fin (n + 1)) :
    Below parent a i ↔ i = a ∨ ∃ c, parent c = a ∧ Below parent c.succ i := by
  constructor
  · intro h
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      by_cases hia : i = a
      · exact Or.inl hia
      right
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨d, rfl⟩
      · exact absurd (le_antisymm (h.le rooted) (Fin.zero_le _)).symm hia
      · have hp : Below parent a (parent d) := h.up_of_ne hia
        by_cases hpa : parent d = a
        · exact ⟨d, hpa, below_refl _⟩
        · rcases ih (parent d) (rooted d) hp with h' | ⟨c, hc, hb⟩
          · exact absurd h' hpa
          · exact ⟨c, hc, hb.of_parent⟩
  · rintro (rfl | ⟨c, rfl, hb⟩)
    · exact below_refl _
    · exact hb.to_parent

/-- A patch lies below at most one seam of each hub. -/
theorem child_unique {c₁ c₂ : Fin n} (hp : parent c₁ = parent c₂) {i : Fin (n + 1)}
    (h₁ : Below parent c₁.succ i) (h₂ : Below parent c₂.succ i) : c₁ = c₂ := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    by_contra hne
    have hs : c₁.succ ≠ c₂.succ := fun h => hne (Fin.succ_injective _ h)
    by_cases e₁ : i = c₁.succ
    · subst e₁
      have := (h₂.up_of_ne hs).le rooted
      rw [up_succ, hp] at this
      exact absurd (rooted c₂) (not_lt.mpr this)
    by_cases e₂ : i = c₂.succ
    · subst e₂
      have := (h₁.up_of_ne hs.symm).le rooted
      rw [up_succ, ← hp] at this
      exact absurd (rooted c₁) (not_lt.mpr this)
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨d, rfl⟩
    · exact absurd (h₁.le rooted) (not_le.mpr (Fin.succ_pos _))
    · exact hne (ih (parent d) (rooted d) (h₁.up_of_ne e₁) (h₂.up_of_ne e₂))

theorem below_zero (i : Fin (n + 1)) : Below parent 0 i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨d, rfl⟩
    · exact below_refl _
    · exact (ih _ (rooted d)).of_parent

omit rooted

variable (parent)

open scoped Classical in
/-- The patches of the subtree of `a`. -/
noncomputable def desc (a : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (Below parent a)

theorem mem_desc {a i : Fin (n + 1)} : i ∈ desc parent a ↔ Below parent a i := by
  simp [desc]

/-- An enumeration of the seams hanging from `a`. -/
noncomputable def kidEquiv (a : Fin (n + 1)) : Fin (kids parent a).card ≃ {c // c ∈ kids parent a} :=
  (kids parent a).equivFin.symm

noncomputable def child (a : Fin (n + 1)) (i : Fin (kids parent a).card) : Fin n :=
  (kidEquiv parent a i).1

theorem parent_child (a : Fin (n + 1)) (i : Fin (kids parent a).card) :
    parent (child parent a i) = a :=
  (Finset.mem_filter.mp (kidEquiv parent a i).2).2

theorem child_injective (a : Fin (n + 1)) : Function.Injective (child parent a) :=
  fun _ _ h => (kidEquiv parent a).injective (Subtype.ext h)

theorem exists_child {a : Fin (n + 1)} {c : Fin n} (h : parent c = a) :
    ∃ i, child parent a i = c :=
  ⟨(kidEquiv parent a).symm ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, by
    simp [child]⟩

theorem sum_kids {M : Type*} [AddCommMonoid M] (a : Fin (n + 1)) (f : Fin n → M) :
    ∑ c ∈ kids parent a, f c = ∑ i, f (child parent a i) := by
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (kidEquiv parent a) fun c => f c.1).symm

variable {parent}

theorem sum_desc (rooted : Rooted parent) {M : Type*} [AddCommMonoid M]
    (f : Fin (n + 1) → M) (a : Fin (n + 1)) :
    ∑ i ∈ desc parent a, f i = f a + ∑ c ∈ kids parent a, ∑ i ∈ desc parent c.succ, f i := by
  classical
  have eq : desc parent a = insert a ((kids parent a).biUnion fun c => desc parent c.succ) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_biUnion, mem_desc, kids, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact below_iff rooted a i
  have notin : a ∉ (kids parent a).biUnion fun c => desc parent c.succ := by
    simp only [Finset.mem_biUnion, mem_desc, kids, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨c, rfl, hb⟩
    exact not_below_parent rooted c hb
  rw [eq, Finset.sum_insert notin, Finset.sum_biUnion]
  intro c₁ h₁ c₂ h₂ hne
  simp only [Finset.coe_filter, kids, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h₁ h₂
  exact Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
    hne (child_unique rooted (h₁.trans h₂.symm) (mem_desc parent |>.mp hi₁)
      (mem_desc parent |>.mp hi₂))

open scoped Classical in
/-- Data on all patches glued at hub `a` from its own value and the children's subtrees. -/
noncomputable def glue {β : Fin (n + 1) → Type*} [∀ j, Zero (β j)] (a : Fin (n + 1)) (own : β a)
    (kid : Fin (kids parent a).card → (j : Fin (n + 1)) → β j) : (j : Fin (n + 1)) → β j :=
  Function.update (fun j => if h : ∃ i, Below parent (child parent a i).succ j then
    kid h.choose j else 0) a own

theorem glue_self {β : Fin (n + 1) → Type*} [∀ j, Zero (β j)] (a : Fin (n + 1)) (own : β a)
    (kid : Fin (kids parent a).card → (j : Fin (n + 1)) → β j) : glue a own kid a = own :=
  Function.update_self _ _ _

theorem glue_below (rooted : Rooted parent) {β : Fin (n + 1) → Type*} [∀ j, Zero (β j)]
    {a : Fin (n + 1)} (own : β a) (kid : Fin (kids parent a).card → (j : Fin (n + 1)) → β j)
    {i : Fin (kids parent a).card} {j : Fin (n + 1)}
    (hj : Below parent (child parent a i).succ j) : glue a own kid j = kid i j := by
  classical
  have ne : j ≠ a := by
    rintro rfl
    have := not_below_parent rooted (child parent j i)
    rw [parent_child parent] at this
    exact this hj
  have ex : ∃ i, Below parent (child parent a i).succ j := ⟨i, hj⟩
  have hc : ex.choose = i := child_injective parent a (child_unique rooted
    (by rw [parent_child parent, parent_child parent]) ex.choose_spec hj)
  simp only [glue, Function.update_of_ne ne, dif_pos ex, hc]

end Descendants

section Whitney

variable {n : ℕ} {E : Type*} [Finite E] {F : Type} [Field F] [LinearOrder F]
  [IsStrictOrderedRing F] (active : Fin (n + 1) → Set E) (parent : Fin n → Fin (n + 1))
  {W : Type} [AddCommGroup W] [Module F W]
  (A : (i : Fin (n + 1)) → BilinForm F (Local active F i)) (psd : ∀ i, (A i).IsPosSemidef)
  (work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W)

/-- Coordinates of patch `i`. -/
noncomputable def coord (i : Fin (n + 1)) :
    Local active F i ≃ₗ[F] (Fin (Nat.card (active i)) → F) :=
  (LinearEquiv.funCongrLeft F F (Finite.equivFin (active i))).symm

/-- Coordinates of seam `c`. -/
noncomputable def seamCoord (c : Fin n) :
    (seam active parent c → F) ≃ₗ[F] (Fin (Nat.card (seam active parent c)) → F) :=
  (LinearEquiv.funCongrLeft F F (Finite.equivFin (seam active parent c))).symm

/-- Seam `c` read from a patch known to be its parent. -/
def downLocal (c : Fin n) {a : Fin (n + 1)} (h : parent c = a) :
    Local active F a →ₗ[F] (seam active parent c → F) :=
  LinearMap.funLeft F F fun e => ⟨e.1, h ▸ e.2.1⟩

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem downLocal_eq (c : Fin n) {a : Fin (n + 1)} (h : parent c = a) (x : Fields active F) :
    downLocal active parent c h (x a) = parentSeam active parent c (x (parent c)) := by
  subst h
  rfl

/-- Patch energy in coordinates. -/
noncomputable def energyAt (i : Fin (n + 1)) : PartialQuad F (Fin (Nat.card (active i)) → F) :=
  ofForm ((A i).compl₁₂ (coord active i).symm.toLinearMap (coord active i).symm.toLinearMap)
    ⟨⟨fun _ _ => (psd i).isSymm.eq _ _⟩, ⟨fun _ => (psd i).isNonneg.nonneg _⟩⟩

/-- Patch work in coordinates. -/
noncomputable def workAt (i : Fin (n + 1)) : (Fin (Nat.card (active i)) → F) →ₗ[F] W :=
  (work i).comp (coord active i).symm.toLinearMap

/-- Patch `c.succ` read on its parent seam. -/
noncomputable def upAt (c : Fin n) :
    (Fin (Nat.card (active c.succ)) → F) →ₗ[F] (Fin (Nat.card (seam active parent c)) → F) :=
  (seamCoord active parent c).toLinearMap ∘ₗ childSeam active parent c ∘ₗ
    (coord active c.succ).symm.toLinearMap

/-- Patch `a` read on the seam of its child `i`. -/
noncomputable def downAt (a : Fin (n + 1)) (i : Fin (kids parent a).card) :
    (Fin (Nat.card (active a)) → F) →ₗ[F]
      (Fin (Nat.card (seam active parent (child parent a i))) → F) :=
  (seamCoord active parent _).toLinearMap ∘ₗ
    downLocal active parent (child parent a i) (parent_child parent a i) ∘ₗ
    (coord active a).symm.toLinearMap

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Both trace maps of a seam read the same shared global coordinates. -/
theorem traces_restrict (a : Fin (n + 1)) (i : Fin (kids parent a).card) (g : E → F) :
    downAt active parent a i (coord active a (restrict active g a)) =
        seamCoord active parent (child parent a i) (fun e => g e.1) ∧
      upAt active parent (child parent a i)
          (coord active _ (restrict active g (child parent a i).succ)) =
        seamCoord active parent (child parent a i) (fun e => g e.1) := by
  constructor <;> simp only [downAt, upAt, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_apply_apply] <;> rfl

/-- The subtree hanging from seam `c`. -/
noncomputable def sub (rooted : Rooted parent) (c : Fin n) :
    PatchTree F W (Nat.card (seam active parent c)) :=
  .node _ (energyAt active A psd c.succ) (upAt active parent c) (workAt active work c.succ)
    (kids parent c.succ).card (fun i => Nat.card (seam active parent (child parent c.succ i)))
    (downAt active parent c.succ) fun i => sub rooted (child parent c.succ i)
termination_by n - c.val
decreasing_by
  have h := rooted (child parent c.succ i)
  rw [parent_child parent] at h
  have := (child parent c.succ i).isLt
  simp only [Fin.lt_def, Fin.val_succ] at h
  omega

/-- The whole tree, rooted at patch `0`. -/
noncomputable def rootTree (rooted : Rooted parent) : PatchTree F W 0 :=
  .node _ (energyAt active A psd 0) 0 (workAt active work 0) (kids parent 0).card
    (fun i => Nat.card (seam active parent (child parent 0 i))) (downAt active parent 0)
    fun i => sub active parent A psd work rooted (child parent 0 i)

/-- Matched on every seam whose upper patch lies in the subtree of `a`. -/
def SubMatched (a : Fin (n + 1)) (x : Fields active F) : Prop :=
  ∀ c, Below parent a (parent c) →
    parentSeam active parent c (x (parent c)) = childSeam active parent c (x c.succ)

/-- Energies of fields matched below `a`, with the trace `upA` of patch `a`. -/
def Flat (a : Fin (n + 1)) {m : ℕ} (upA : (Fin (Nat.card (active a)) → F) →ₗ[F] (Fin m → F))
    (t : Fin m → F) (w : W) (e : F) : Prop :=
  ∃ x : Fields active F, SubMatched active parent a x ∧ upA (coord active a (x a)) = t ∧
    ∑ i ∈ desc parent a, work i (x i) = w ∧ ∑ i ∈ desc parent a, A i (x i) (x i) = e

variable {active parent}

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem subMatched_iff (rooted : Rooted parent) (a : Fin (n + 1)) (x : Fields active F) :
    SubMatched active parent a x ↔
      (∀ i, parentSeam active parent (child parent a i) (x (parent (child parent a i))) =
        childSeam active parent (child parent a i) (x (child parent a i).succ)) ∧
      ∀ i, SubMatched active parent (child parent a i).succ x := by
  constructor
  · intro h
    refine ⟨fun i => h _ (by rw [parent_child parent]; exact below_refl _), fun i c hc => h c ?_⟩
    have := hc.to_parent
    rwa [parent_child parent] at this
  · rintro ⟨h₁, h₂⟩ c hc
    rcases (below_iff rooted a (parent c)).mp hc with hca | ⟨c', hc', hb⟩
    · obtain ⟨i, rfl⟩ := exists_child parent hca
      exact h₁ i
    · obtain ⟨i, rfl⟩ := exists_child parent hc'
      exact h₂ i c hb

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem subMatched_congr {a : Fin (n + 1)} {x x' : Fields active F}
    (h : ∀ j, Below parent a j → x j = x' j) :
    SubMatched active parent a x ↔ SubMatched active parent a x' := by
  refine forall_congr' fun c => imp_congr_right fun hc => ?_
  rw [h _ hc, h _ hc.of_parent]

omit [IsStrictOrderedRing F] in
theorem realizes_node (rooted : Rooted parent) (a : Fin (n + 1)) {m : ℕ}
    (upA : (Fin (Nat.card (active a)) → F) →ₗ[F] (Fin m → F))
    (ih : ∀ i t w e, Realizes (sub active parent A psd work rooted (child parent a i)) t w e ↔
      Flat active parent A work (child parent a i).succ (upAt active parent (child parent a i))
        t w e)
    (t : Fin m → F) (w : W) (e : F) :
    Realizes (.node _ (energyAt active A psd a) upA (workAt active work a) (kids parent a).card
        (fun i => Nat.card (seam active parent (child parent a i))) (downAt active parent a)
        fun i => sub active parent A psd work rooted (child parent a i)) t w e ↔
      Flat active parent A work a upA t w e := by
  simp only [Realizes, HubOffers, ih]
  constructor
  · rintro ⟨xc, cs, es, -, hup, hch, hw, he⟩
    choose X hX using fun i => (hch i).2
    let x : Fields active F := glue a ((coord active a).symm xc) X
    have hxa : x a = (coord active a).symm xc := glue_self _ _ _
    have hxb {i : Fin (kids parent a).card} {j : Fin (n + 1)}
        (hj : Below parent (child parent a i).succ j) : x j = X i j := glue_below rooted _ _ hj
    refine ⟨x, (subMatched_iff rooted a x).mpr ⟨fun i => ?_, fun i => ?_⟩, ?_, ?_, ?_⟩
    · rw [← downLocal_eq active parent _ (parent_child parent a i) x, hxa,
        hxb (below_refl _)]
      apply (seamCoord active parent (child parent a i)).injective
      have := (hch i).1.trans (hX i).2.1.symm
      simpa only [downAt, upAt, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply] using this
    · exact (subMatched_congr fun j hj => hxb hj).mpr (hX i).1
    · rw [hxa, LinearEquiv.apply_symm_apply]
      exact hup
    · rw [sum_desc rooted, sum_kids, hxa, ← hw]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (hX i).2.2.1]
      exact Finset.sum_congr rfl fun j hj => by rw [hxb ((mem_desc parent).mp hj)]
    · rw [sum_desc rooted, sum_kids, hxa, ← he]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (hX i).2.2.2]
      exact Finset.sum_congr rfl fun j hj => by rw [hxb ((mem_desc parent).mp hj)]
  · rintro ⟨x, hm, hup, hw, he⟩
    obtain ⟨hseam, hsub⟩ := (subMatched_iff rooted a x).mp hm
    refine ⟨coord active a (x a), fun i => (upAt active parent (child parent a i)
        (coord active _ (x (child parent a i).succ)),
        ∑ j ∈ desc parent (child parent a i).succ, work j (x j)),
      fun i => ∑ j ∈ desc parent (child parent a i).succ, A j (x j) (x j), Submodule.mem_top,
      hup, fun i => ⟨?_, x, hsub i, rfl, rfl, rfl⟩, ?_, ?_⟩
    · have := hseam i
      rw [← downLocal_eq active parent _ (parent_child parent a i) x] at this
      simp only [downAt, upAt, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply, this]
    · rw [sum_desc rooted, sum_kids] at hw
      simpa only [workAt, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply] using hw
    · rw [sum_desc rooted, sum_kids] at he
      simpa only [energyAt, ofForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] using he

omit [IsStrictOrderedRing F] in
/-- B1 proved below every seam. The subtree summary below seam `c` offers exactly the
energies of fields matched below `c.succ`, at their trace on seam `c` and their subtree work. -/
theorem realizes_sub (rooted : Rooted parent) (c : Fin n) (t : Fin (Nat.card (seam active parent c)) → F)
    (w : W) (e : F) : Realizes (sub active parent A psd work rooted c) t w e ↔
      Flat active parent A work c.succ (upAt active parent c) t w e := by
  rw [sub.eq_1]
  exact realizes_node A psd work rooted c.succ (upAt active parent c)
    (fun i => realizes_sub rooted (child parent c.succ i)) t w e
termination_by n - c.val
decreasing_by
  have h := rooted (child parent c.succ i)
  rw [parent_child parent] at h
  have := (child parent c.succ i).isLt
  simp only [Fin.lt_def, Fin.val_succ] at h
  omega

omit [IsStrictOrderedRing F] in
/-- B1 proved at the root. The whole tree offers exactly the energies of matched product
fields with total work `b`. -/
theorem realizes_root (rooted : Rooted parent) (b : W) (e : F) :
    Realizes (rootTree active parent A psd work rooted) 0 b e ↔
      ∃ x : Fields active F, Matched active parent x ∧ ∑ i, work i (x i) = b ∧
        ∑ i, A i (x i) (x i) = e := by
  rw [rootTree, realizes_node A psd work rooted 0 0 fun i => realizes_sub A psd work rooted _]
  have hd : desc parent 0 = Finset.univ := by
    ext i
    simp only [mem_desc, Finset.mem_univ, iff_true]
    exact below_zero rooted i
  have hs (x : Fields active F) : SubMatched active parent 0 x ↔ Matched active parent x :=
    ⟨fun h c => h c (below_zero rooted _), fun h c _ => h c⟩
  simp only [Flat, hd, hs, LinearMap.zero_apply, true_and]

variable [FiniteDimensional F W]

/-- B1 proved. On an admitted parent array the condensed root value admits budget `β` at work
`b` exactly when one global field has work `b` and assembled energy at most `β`. -/
theorem condensed_admits_iff (admitted : Admitted active parent) (b : W) (β : F) :
    (summary (rootTree active parent A psd work admitted.rooted)).val (0, b) ≤ β ↔
      ∃ g : E → F, let x := restrict active g
        chainWork active work x = b ∧ chainForm active A x x ≤ β := by
  rw [root_admits_iff]
  constructor
  · rintro ⟨e, he, le⟩
    obtain ⟨x, hm, hw, hE⟩ := (realizes_root A psd work admitted.rooted b e).mp he
    obtain ⟨g, rfl⟩ :=
      (WhitneyPatchTreeSoundness.matched_iff_restrict active parent admitted.running x).mp hm
    exact ⟨g, by rw [chainWork_apply]; exact hw, by rw [chainForm_apply, hE]; exact le⟩
  · rintro ⟨g, hw, hE⟩
    rw [chainWork_apply] at hw
    rw [chainForm_apply] at hE
    exact ⟨_, (realizes_root A psd work admitted.rooted b _).mpr
      ⟨restrict active g, WhitneyPatchTreeSoundness.restrict_matched active parent g, hw, rfl⟩,
      hE⟩

/-- The condensed verdict agrees with the reduced chart verdict of the tree checker. -/
theorem condensed_admits_iff_reduced (admitted : Admitted active parent)
    {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
    {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
    (c : ∀ i, PatchCurlChartSoundness.Chart (A i) (WhitneyPatchTreeSoundness.trace active parent i)
      (work i) (P i)) (b : W) (β : F) :
    (summary (rootTree active parent A psd work admitted.rooted)).val (0, b) ≤ β ↔
      ∃ s, Matched active parent (WhitneyPatchTreeSoundness.lifted active parent c s) ∧
        chainWork active work (WhitneyPatchTreeSoundness.lifted active parent c s) = b ∧
        WhitneyPatchTreeSoundness.reducedEnergy active parent c s ≤ β :=
  (condensed_admits_iff A psd work admitted b β).trans
    (WhitneyPatchTreeSoundness.global_primal_iff active parent c admitted psd b β)

end Whitney

namespace Physical

open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl
open WhitneyPatchMeshAssembly WhitneyPatchPhysicalSoundness
open WhitneyPatchChainSoundness.Physical (active curl work)

variable {n : ℕ} {C E W : Type} [Fintype C] [Fintype E] [Fintype W] {cells : C → Tet}
  (frame : Frame cells E) (tests : W → E → ℝ) (owner : C → Fin (n + 1))
  (parent : Fin n → Fin (n + 1)) (h : ℝ)

/-- B1 proved at the physical layer. On an admitted tree, physical weak-curl feasibility in the
registered target span is the condensed root verdict, at every signed work and budget. -/
theorem feasible_iff_condensed (mesh : CertifiedMesh frame h)
    (admitted : Admitted (active frame owner) parent) (b : W → ℝ) (β : ℝ) :
    Feasible frame tests h b β ↔
      (summary (rootTree (active frame owner) parent (curl frame owner h)
        (fun _ => localCurl_isPosSemidef frame _ h mesh.facets.positive)
        (work frame tests owner h) admitted.rooted)).val (0, b) ≤ β := by
  rw [feasible_iff_assembled frame tests h mesh, condensed_admits_iff _ _ _ admitted]
  simp only [WhitneyPatchChainSoundness.Physical.partition_work,
    WhitneyPatchChainSoundness.Physical.partition_curl]

end Physical

end Max.TreeCondensation.Bridge

/-- info: 'Max.TreeCondensation.Bridge.traces_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.traces_restrict

/-- info: 'Max.TreeCondensation.Bridge.realizes_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.realizes_sub

/-- info: 'Max.TreeCondensation.Bridge.realizes_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.realizes_root

/-- info: 'Max.TreeCondensation.Bridge.condensed_admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.condensed_admits_iff

/-- info: 'Max.TreeCondensation.Bridge.condensed_admits_iff_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.condensed_admits_iff_reduced

/-- info: 'Max.TreeCondensation.Bridge.Physical.feasible_iff_condensed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.Physical.feasible_iff_condensed
