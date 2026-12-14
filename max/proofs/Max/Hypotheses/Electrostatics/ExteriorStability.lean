import Max.Hypotheses.Electrostatics.JetPersistence
import Mathlib.Data.Set.Card

/-! # Exact stability on a compact region

Local uniqueness accounts for nearby zeros at each base zero. Continuity
excludes zeros near every other point. Compactness makes this simultaneous.
-/

namespace Max.Hypotheses.Electrostatics.ExteriorStability

set_option autoImplicit false

open Filter Topology

section Compact

variable {P X Y : Type*} [Zero Y]

def zeros (K : Set X) (f : X → Y) : Set X := {x ∈ K | f x = 0}

variable [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
  {F : P → X → Y} {p : P} {K : Set X}

/-- The zero set near `(p, x)` is the graph of a branch continuous at `p`. -/
def IsBranch (F : P → X → Y) (p : P) (x : X) (g : P → X) : Prop :=
  g p = x ∧ ContinuousAt g p ∧
    ∀ᶠ z : P × X in 𝓝 (p, x), F z.1 z.2 = 0 ↔ g z.1 = z.2

variable [T2Space X] [T1Space Y]

/-- Distinct points of a finite family stay distinct under continuous motion. -/
theorem separate {ι : Type*} [Finite ι] {g : ι → P → X}
    (cont : ∀ i, ContinuousAt (g i) p) (inj : Function.Injective fun i => g i p) :
    ∀ᶠ q in 𝓝 p, Function.Injective fun i => g i q := by
  suffices ∀ᶠ q in 𝓝 p, ∀ i j, g i q = g j q → i = j from
    this.mono fun _ h _ _ => h _ _
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ => he
  exact (((cont i).ne_iff_eventually_ne (cont j)).mp (inj.ne he)).mono fun _ hn eq => (hn eq).elim

/-- All nearby zeros are interior points and are indexed without repetition
by the finite base fiber. -/
theorem exact_branches (hK : IsCompact K)
    (hc : ∀ x ∈ K, ContinuousAt (Function.uncurry F) (p, x))
    (hi : ∀ x ∈ zeros K (F p), x ∈ interior K)
    {g : zeros K (F p) → P → X} (hg : ∀ i, IsBranch F p i.val (g i)) :
    (zeros K (F p)).Finite ∧ ∀ᶠ q in 𝓝 p,
      Function.Injective (fun i => g i q) ∧
      zeros K (F q) = Set.range (fun i => g i q) ∧
      ∀ i, g i q ∈ interior K := by
  have hloc : ∀ x ∈ K, ∀ᶠ z : P × X in 𝓝 (p, x),
      F z.1 z.2 = 0 → ∃ i, i.val = x ∧ g i z.1 = z.2 := by
    intro x hx
    by_cases hz : F p x = 0
    · let i : zeros K (F p) := ⟨x, hx, hz⟩
      exact (hg i).2.2.mono fun _ h he => ⟨i, rfl, h.mp he⟩
    · exact ((hc x hx).eventually_ne hz).mono fun _ h he => (h he).elim
  have hfin : (zeros K (F p)).Finite := by
    have hlocal : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, F p y = 0 → x = y := by
      intro x hx
      have ht : ContinuousAt (fun y => (p, y)) x := continuousAt_const.prodMk continuousAt_id
      filter_upwards [ht.eventually (hloc x hx)] with y hy hz
      obtain ⟨i, hix, hiy⟩ := hy hz
      exact hix.symm.trans ((hg i).1.symm.trans hiy)
    obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover (fun x => {y | F p y = 0 → x = y}) hlocal
    refine s.finite_toSet.subset fun x hx => ?_
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (hs hx.1)
    exact (h hx.2) ▸ hy
  letI : Finite (zeros K (F p)) := Set.finite_coe_iff.mpr hfin
  have hcover : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, F q x = 0 → ∃ i, g i q = x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    filter_upwards [hloc x hx] with z hz he
    obtain ⟨i, _, hi'⟩ := hz he
    exact ⟨i, hi'⟩
  have hsep := separate (fun i => (hg i).2.1) (by
    intro i j he
    simp only [(hg i).1, (hg j).1] at he
    exact Subtype.ext he)
  have hm : ∀ᶠ q in 𝓝 p, ∀ i, g i q ∈ interior K ∧ F q (g i q) = 0 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨h0, hcont, he⟩ := hg i
    rw [← h0] at he
    have hmem : g i p ∈ interior K := h0.symm ▸ hi i i.property
    filter_upwards [hcont.eventually (isOpen_interior.eventually_mem hmem),
      (continuousAt_id.prodMk hcont).eventually he] with q hq hq'
    exact ⟨hq, hq'.mpr rfl⟩
  refine ⟨hfin, ?_⟩
  filter_upwards [hcover, hsep, hm] with q hq hneq hmem
  refine ⟨hneq, Set.Subset.antisymm (fun x hx => hq x hx.1 hx.2) ?_,
    fun i => (hmem i).1⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨interior_subset (hmem i).1, (hmem i).2⟩

end Compact

section Regular

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F : P → V → V} {p : P} {K : Set V}

/-- Interior regular zeros in a compact region have locally constant count.
Joint differentiability is only required at the base zeros. -/
theorem exact_count (hK : IsCompact K)
    (hc : ∀ x ∈ K, ContinuousAt (Function.uncurry F) (p, x))
    (hi : ∀ x ∈ zeros K (F p), x ∈ interior K)
    (hd : ∀ x ∈ zeros K (F p), ContDiffAt ℝ 1 (Function.uncurry F) (p, x))
    (hb : ∀ x ∈ zeros K (F p), Function.Bijective (fderiv ℝ (F p) x)) :
    (zeros K (F p)).Finite ∧ ∀ᶠ q in 𝓝 p,
      (zeros K (F q)).Finite ∧ (zeros K (F q)).ncard = (zeros K (F p)).ncard ∧
      ∀ x ∈ zeros K (F q), x ∈ interior K ∧ Function.Bijective (fderiv ℝ (F q) x) := by
  choose g h0 hcont hreg huniq using fun i : zeros K (F p) =>
    JetPersistence.persistence_unique_at (hd i i.property) i.property.2 (hb i i.property)
  obtain ⟨hfin, hex⟩ := exact_branches hK hc hi (g := g)
    (fun i => ⟨h0 i, hcont i, huniq i⟩)
  letI : Finite (zeros K (F p)) := Set.finite_coe_iff.mpr hfin
  refine ⟨hfin, ?_⟩
  filter_upwards [hex, eventually_all.mpr hreg] with q hq hr
  obtain ⟨hinj, heq, hint⟩ := hq
  rw [heq, Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq]
  refine ⟨Set.finite_range _, rfl, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨hint i, (hr i).2⟩

end Regular

end Max.Hypotheses.Electrostatics.ExteriorStability
