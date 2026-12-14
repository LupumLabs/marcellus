import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card

/-! # Gap accounting on the line

A continuous slope `w` on `(a, b)` with values in `[0, 1]`. The stop set is `{w = 0} ∪ {w = 1}`,
the free set `{0 < w < 1}`. A stop component is inner when its closure contains neither end
(complete components and singletons). At most one stop component reaches each end
(`stop_reach_le_one`); every stop component lies in one of `{w = 0}`, `{w = 1}`
(`stopComponent_clamp`). With at most `m` inner components the free set has at most `m + 1`
components: the free component left of a stop component is recovered from that component
through its supremum, and a free component reaching the right end excludes a stop component there
(`free_count`). Pieces are the free components and the stop components of positive length; there
are at most `3 + 2m` (`gap_pieces`). Singletons count: `(t³ - t/4)²` on `(-1, 1)` has no stop
component of positive length but four free components (`singleton_seams`).
-/

open Set Topology Filter

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

/-- The connected components of `S`. -/
def components (S : Set ℝ) : Set (Set ℝ) := {K | ∃ t ∈ S, connectedComponentIn S t = K}

section Components

variable {S : Set ℝ} {x y z c : ℝ}

theorem cc_ordConnected (S : Set ℝ) (x : ℝ) : (connectedComponentIn S x).OrdConnected :=
  isPreconnected_iff_ordConnected.1 isPreconnected_connectedComponentIn

theorem cc_eq_of_mem (h₁ : z ∈ connectedComponentIn S x) (h₂ : z ∈ connectedComponentIn S y) :
    connectedComponentIn S x = connectedComponentIn S y :=
  (connectedComponentIn_eq h₁).trans (connectedComponentIn_eq h₂).symm

/-- A component whose closure contains `c > x` contains `[x, c)`. -/
theorem cc_reach_right (hx : x ∈ S) (hc : c ∈ closure (connectedComponentIn S x)) :
    Ico x c ⊆ connectedComponentIn S x := by
  rintro y ⟨hxy, hyc⟩
  obtain ⟨z, hzy, hz⟩ := mem_closure_iff_nhds.1 hc (Ioi y) (Ioi_mem_nhds hyc)
  exact (cc_ordConnected S x).out (mem_connectedComponentIn hx) hz ⟨hxy, (mem_Ioi.1 hzy).le⟩

/-- A component whose closure contains `c < x` contains `(c, x]`. -/
theorem cc_reach_left (hx : x ∈ S) (hc : c ∈ closure (connectedComponentIn S x)) :
    Ioc c x ⊆ connectedComponentIn S x := by
  rintro y ⟨hcy, hyx⟩
  obtain ⟨z, hzy, hz⟩ := mem_closure_iff_nhds.1 hc (Iio y) (Iio_mem_nhds hcy)
  exact (cc_ordConnected S x).out hz (mem_connectedComponentIn hx) ⟨(mem_Iio.1 hzy).le, hyx⟩

/-- At most one component reaches a right end. -/
theorem reach_right_le_one (hS : S ⊆ Iio c) :
    {K | K ∈ components S ∧ c ∈ closure K}.encard ≤ 1 := by
  refine encard_le_one_iff.2 fun K₁ K₂ h₁ h₂ => ?_
  obtain ⟨⟨x₁, hx₁, rfl⟩, hc₁⟩ := h₁
  obtain ⟨⟨x₂, hx₂, rfl⟩, hc₂⟩ := h₂
  have hm : max x₁ x₂ < c := max_lt (hS hx₁) (hS hx₂)
  exact cc_eq_of_mem (cc_reach_right hx₁ hc₁ ⟨le_max_left _ _, hm⟩)
    (cc_reach_right hx₂ hc₂ ⟨le_max_right _ _, hm⟩)

/-- At most one component reaches a left end. -/
theorem reach_left_le_one (hS : S ⊆ Ioi c) :
    {K | K ∈ components S ∧ c ∈ closure K}.encard ≤ 1 := by
  refine encard_le_one_iff.2 fun K₁ K₂ h₁ h₂ => ?_
  obtain ⟨⟨x₁, hx₁, rfl⟩, hc₁⟩ := h₁
  obtain ⟨⟨x₂, hx₂, rfl⟩, hc₂⟩ := h₂
  have hm : c < min x₁ x₂ := lt_min (hS hx₁) (hS hx₂)
  exact cc_eq_of_mem (cc_reach_left hx₁ hc₁ ⟨hm, min_le_left _ _⟩)
    (cc_reach_left hx₂ hc₂ ⟨hm, min_le_right _ _⟩)

end Components

section Gap

variable (a b : ℝ) (w : ℝ → ℝ)

/-- Points of `(a, b)` where the slope is clamped at `0` or `1`. -/
def stopSet : Set ℝ := {t | t ∈ Ioo a b ∧ (w t = 0 ∨ w t = 1)}

/-- Points of `(a, b)` with a free slope. -/
def freeSet : Set ℝ := {t | t ∈ Ioo a b ∧ 0 < w t ∧ w t < 1}

/-- Stop components whose closure contains neither end: complete components and singletons. -/
def innerStops : Set (Set ℝ) :=
  {K | K ∈ components (stopSet a b w) ∧ a ∉ closure K ∧ b ∉ closure K}

/-- Maximal free intervals and stop components of positive length. -/
def pieces : Set (Set ℝ) :=
  components (freeSet a b w) ∪ {K | K ∈ components (stopSet a b w) ∧ K.Nontrivial}

variable {a b w}

theorem stopSet_sub : stopSet a b w ⊆ Ioo a b := fun _ h => h.1

theorem freeSet_sub : freeSet a b w ⊆ Ioo a b := fun _ h => h.1

theorem not_mem_stop_of_free {t : ℝ} (h : t ∈ freeSet a b w) : t ∉ stopSet a b w := by
  rintro ⟨-, h0 | h1⟩
  · exact h.2.1.ne' h0
  · exact h.2.2.ne h1

theorem free_or_stop (h01 : ∀ t ∈ Ioo a b, w t ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Ioo a b) :
    t ∈ freeSet a b w ∨ t ∈ stopSet a b w := by
  obtain ⟨h0, h1⟩ := h01 t ht
  rcases h0.eq_or_lt with h0 | h0
  · exact Or.inr ⟨ht, Or.inl h0.symm⟩
  rcases h1.eq_or_lt with h1 | h1
  · exact Or.inr ⟨ht, Or.inr h1⟩
  · exact Or.inl ⟨ht, h0, h1⟩

theorem freeSet_open (hw : ContinuousOn w (Ioo a b)) : IsOpen (freeSet a b w) := by
  have e : freeSet a b w = Ioo a b ∩ w ⁻¹' Ioo 0 1 := rfl
  rw [e]
  exact hw.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo

/-- **N6.** Every stop component lies in `{w = 0}` or in `{w = 1}`. -/
theorem stopComponent_clamp (hw : ContinuousOn w (Ioo a b)) {K : Set ℝ}
    (hK : K ∈ components (stopSet a b w)) : (∀ t ∈ K, w t = 0) ∨ (∀ t ∈ K, w t = 1) := by
  obtain ⟨x, hx, rfl⟩ := hK
  have hsub := connectedComponentIn_subset (stopSet a b w) x
  by_contra h
  push Not at h
  obtain ⟨⟨t₀, ht₀, h0⟩, ⟨t₁, ht₁, h1⟩⟩ := h
  have hconn := (isPreconnected_connectedComponentIn (F := stopSet a b w) (x := x)).image w
    (hw.mono (hsub.trans stopSet_sub))
  have v₀ : w t₀ = 1 := (hsub ht₀).2.resolve_left h0
  have v₁ : w t₁ = 0 := (hsub ht₁).2.resolve_right h1
  have hmid : (1 / 2 : ℝ) ∈ w '' connectedComponentIn (stopSet a b w) x :=
    (isPreconnected_iff_ordConnected.1 hconn).out ⟨t₁, ht₁, v₁⟩ ⟨t₀, ht₀, v₀⟩
      ⟨by norm_num, by norm_num⟩
  obtain ⟨t, ht, hwt⟩ := hmid
  rcases (hsub ht).2 with h | h <;> rw [h] at hwt <;> norm_num at hwt

/-- **N6.** At most one stop component reaches each end. -/
theorem stop_reach_le_one :
    {K | K ∈ components (stopSet a b w) ∧ b ∈ closure K}.encard ≤ 1 ∧
      {K | K ∈ components (stopSet a b w) ∧ a ∈ closure K}.encard ≤ 1 :=
  ⟨reach_right_le_one fun _ h => (stopSet_sub h).2,
    reach_left_le_one fun _ h => (stopSet_sub h).1⟩

section Free

variable (hw : ContinuousOn w (Ioo a b)) (h01 : ∀ t ∈ Ioo a b, w t ∈ Icc 0 1)
include hw h01

omit hw h01 in
theorem bddFree (x : ℝ) : BddAbove (connectedComponentIn (freeSet a b w) x) :=
  ⟨b, fun _ hy => (freeSet_sub (connectedComponentIn_subset _ _ hy)).2.le⟩

/-- The supremum of a free component that does not reach `b` is a stop point. -/
theorem free_sSup_mem_stop {x : ℝ} (hx : x ∈ freeSet a b w)
    (hb : b ∉ closure (connectedComponentIn (freeSet a b w) x)) :
    sSup (connectedComponentIn (freeSet a b w) x) ∈ stopSet a b w := by
  set V := connectedComponentIn (freeSet a b w) x
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hne : V.Nonempty := ⟨x, hxV⟩
  have hbdd : BddAbove V := bddFree x
  have hcl : sSup V ∈ closure V := csSup_mem_closure hne hbdd
  have hle : sSup V ≤ b := csSup_le hne fun y hy =>
    (freeSet_sub (connectedComponentIn_subset _ _ hy)).2.le
  have hlt : sSup V < b := lt_of_le_of_ne hle fun h => hb (h ▸ hcl)
  have hax : a < sSup V := (freeSet_sub hx).1.trans_le (le_csSup hbdd hxV)
  have hmem : sSup V ∈ Ioo a b := ⟨hax, hlt⟩
  refine (free_or_stop h01 hmem).resolve_left fun hs => ?_
  have hW : IsOpen (connectedComponentIn (freeSet a b w) (sSup V)) :=
    (freeSet_open hw).connectedComponentIn
  obtain ⟨z, hzW, hzV⟩ := mem_closure_iff_nhds.1 hcl _
    (hW.mem_nhds (mem_connectedComponentIn hs))
  have hWV : connectedComponentIn (freeSet a b w) (sSup V) = V := cc_eq_of_mem hzW hzV
  have hsV : sSup V ∈ V := hWV.subset (mem_connectedComponentIn hs)
  have hVopen : IsOpen V := (freeSet_open hw).connectedComponentIn
  obtain ⟨l, hl, hIco⟩ := exists_Ico_subset_of_mem_nhds (hVopen.mem_nhds hsV) ⟨b, hlt⟩
  have hmid : (sSup V + l) / 2 ∈ V := hIco ⟨by linarith, by linarith⟩
  linarith [le_csSup hbdd hmid]

omit hw h01 in
/-- The stop component at the supremum lies right of the free component. -/
theorem stop_after_free {x : ℝ} (hx : x ∈ freeSet a b w)
    (hs : sSup (connectedComponentIn (freeSet a b w) x) ∈ stopSet a b w) :
    connectedComponentIn (stopSet a b w) (sSup (connectedComponentIn (freeSet a b w) x)) ⊆
      Ioi x := by
  intro y hy
  by_contra hyx
  have hxs : x ≤ sSup (connectedComponentIn (freeSet a b w) x) :=
    le_csSup (bddFree x) (mem_connectedComponentIn hx)
  have hIcc := (cc_ordConnected _ _).out hy (mem_connectedComponentIn hs)
  exact not_mem_stop_of_free hx
    (connectedComponentIn_subset _ _ (hIcc ⟨not_lt.1 hyx, hxs⟩))

/-- The stop component after a free component not reaching `b`. -/
noncomputable def after (V : Set ℝ) : Set ℝ := connectedComponentIn (stopSet a b w) (sSup V)

omit hw h01 in
theorem after_def (V : Set ℝ) :
    (after (a := a) (b := b) (w := w) V) = connectedComponentIn (stopSet a b w) (sSup V) := rfl

theorem after_mem {V : Set ℝ} (hV : V ∈ components (freeSet a b w)) (hb : b ∉ closure V) :
    after (a := a) (b := b) (w := w) V ∈ components (stopSet a b w) ∧
      a ∉ closure (after (a := a) (b := b) (w := w) V) := by
  obtain ⟨x, hx, rfl⟩ := hV
  have hs := free_sSup_mem_stop hw h01 hx hb
  refine ⟨⟨_, hs, rfl⟩, fun ha => ?_⟩
  have hsub := closure_mono (stop_after_free hx hs)
  rw [closure_Ioi] at hsub
  exact (not_le.2 (freeSet_sub hx).1) (hsub ha)

theorem after_injOn :
    InjOn (after (a := a) (b := b) (w := w))
      {V | V ∈ components (freeSet a b w) ∧ b ∉ closure V} := by
  rintro V₁ ⟨⟨x₁, hx₁, rfl⟩, hb₁⟩ V₂ ⟨⟨x₂, hx₂, rfl⟩, hb₂⟩ heq
  simp only [after_def] at heq
  set s₁ := sSup (connectedComponentIn (freeSet a b w) x₁)
  set s₂ := sSup (connectedComponentIn (freeSet a b w) x₂)
  have hs₁ := free_sSup_mem_stop hw h01 hx₁ hb₁
  have hs₂ := free_sSup_mem_stop hw h01 hx₂ hb₂
  have m₁ : s₁ ∈ connectedComponentIn (stopSet a b w) s₁ := mem_connectedComponentIn hs₁
  have m₂ : s₂ ∈ connectedComponentIn (stopSet a b w) s₁ :=
    heq ▸ mem_connectedComponentIn hs₂
  -- Equal supremum: otherwise a free point lies between them in one stop component.
  have key : ∀ {x x' : ℝ}, x' ∈ freeSet a b w →
      sSup (connectedComponentIn (freeSet a b w) x) <
        sSup (connectedComponentIn (freeSet a b w) x') →
      sSup (connectedComponentIn (freeSet a b w) x) ∈ connectedComponentIn (stopSet a b w) s₁ →
      sSup (connectedComponentIn (freeSet a b w) x') ∈ connectedComponentIn (stopSet a b w) s₁ →
      False := by
    intro x x' hx' hlt hm hm'
    obtain ⟨y, hy, hyl⟩ := exists_lt_of_lt_csSup ⟨x', mem_connectedComponentIn hx'⟩ hlt
    have hyu : y ≤ sSup (connectedComponentIn (freeSet a b w) x') :=
      le_csSup (bddFree x') hy
    exact not_mem_stop_of_free (connectedComponentIn_subset _ _ hy)
      (connectedComponentIn_subset _ _ ((cc_ordConnected _ _).out hm hm' ⟨hyl.le, hyu⟩))
  have hs : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with h | h | h
    · exact (key hx₂ h m₁ m₂).elim
    · exact h
    · exact (key hx₁ h m₂ m₁).elim
  -- Both components contain `[xᵢ, s)`, so they meet below `s`.
  have hc₁ : s₁ ∈ closure (connectedComponentIn (freeSet a b w) x₁) :=
    csSup_mem_closure ⟨x₁, mem_connectedComponentIn hx₁⟩ (bddFree x₁)
  have hc₂ : s₁ ∈ closure (connectedComponentIn (freeSet a b w) x₂) := by
    rw [hs]
    exact csSup_mem_closure ⟨x₂, mem_connectedComponentIn hx₂⟩ (bddFree x₂)
  have lt₁ : x₁ < s₁ := lt_of_le_of_ne
    (le_csSup (bddFree x₁) (mem_connectedComponentIn hx₁))
    fun h => not_mem_stop_of_free hx₁ (h ▸ hs₁)
  have lt₂ : x₂ < s₁ := by
    rw [hs]
    exact lt_of_le_of_ne (le_csSup (bddFree x₂) (mem_connectedComponentIn hx₂))
      fun h => not_mem_stop_of_free hx₂ (h ▸ hs₂)
  exact cc_eq_of_mem (cc_reach_right hx₁ hc₁ ⟨le_max_left _ _, max_lt lt₁ lt₂⟩)
    (cc_reach_right hx₂ hc₂ ⟨le_max_right _ _, max_lt lt₁ lt₂⟩)

omit hw h01 in
/-- A free component reaching `b` leaves no stop component reaching `b`. -/
theorem no_stop_reach_of_free_reach {V K : Set ℝ} (hV : V ∈ components (freeSet a b w))
    (hVb : b ∈ closure V) (hK : K ∈ components (stopSet a b w)) : b ∉ closure K := by
  obtain ⟨x, hx, rfl⟩ := hV
  obtain ⟨z, hz, rfl⟩ := hK
  intro hKb
  have hm : max x z < b := max_lt (freeSet_sub hx).2 (stopSet_sub hz).2
  exact not_mem_stop_of_free
    (connectedComponentIn_subset _ _ (cc_reach_right hx hVb ⟨le_max_left _ _, hm⟩))
    (connectedComponentIn_subset _ _ (cc_reach_right hz hKb ⟨le_max_right _ _, hm⟩))

/-- **N6.** With at most `m` inner stop components the free set has at most `m + 1`
components. -/
theorem free_count {m : ℕ} (hm : (innerStops a b w).encard ≤ m) :
    (components (freeSet a b w)).encard ≤ m + 1 := by
  set Fb := {V | V ∈ components (freeSet a b w) ∧ b ∈ closure V}
  set F' := {V | V ∈ components (freeSet a b w) ∧ b ∉ closure V}
  set Sb := {K | K ∈ components (stopSet a b w) ∧ b ∈ closure K}
  have hsplit : components (freeSet a b w) ⊆ Fb ∪ F' := fun V hV => by
    by_cases h : b ∈ closure V
    · exact Or.inl ⟨hV, h⟩
    · exact Or.inr ⟨hV, h⟩
  have hFb : Fb.encard ≤ 1 := reach_right_le_one fun _ h => (freeSet_sub h).2
  have hSb : Sb.encard ≤ 1 := stop_reach_le_one.1
  have himg : after (a := a) (b := b) (w := w) '' F' ⊆ innerStops a b w ∪ Sb := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨hK, ha⟩ := after_mem hw h01 hV.1 hV.2
    by_cases h : b ∈ closure (after (a := a) (b := b) (w := w) V)
    · exact Or.inr ⟨hK, h⟩
    · exact Or.inl ⟨hK, ha, h⟩
  have hF' : F'.encard ≤ m + Sb.encard := by
    rw [← (after_injOn hw h01).encard_image]
    exact (encard_le_encard himg).trans ((encard_union_le _ _).trans (add_le_add hm le_rfl))
  have hpair : Fb.encard + Sb.encard ≤ 1 := by
    rcases Fb.eq_empty_or_nonempty with h | ⟨V, hV⟩
    · rw [h, encard_empty, zero_add]
      exact hSb
    · have : Sb = ∅ := eq_empty_of_forall_notMem fun K hK =>
        no_stop_reach_of_free_reach hV.1 hV.2 hK.1 hK.2
      rw [this, encard_empty, add_zero]
      exact hFb
  calc (components (freeSet a b w)).encard ≤ (Fb ∪ F').encard := encard_le_encard hsplit
    _ ≤ Fb.encard + F'.encard := encard_union_le _ _
    _ ≤ Fb.encard + (m + Sb.encard) := add_le_add le_rfl hF'
    _ = m + (Fb.encard + Sb.encard) := by ring
    _ ≤ m + 1 := add_le_add le_rfl hpair

omit hw h01 in
/-- With at most `m` inner stop components there are at most `m + 2` stop components. -/
theorem stop_count {m : ℕ} (hm : (innerStops a b w).encard ≤ m) :
    (components (stopSet a b w)).encard ≤ m + 2 := by
  set I := innerStops a b w
  set Sa := {K | K ∈ components (stopSet a b w) ∧ a ∈ closure K}
  set Sb := {K | K ∈ components (stopSet a b w) ∧ b ∈ closure K}
  have hSa : Sa.encard ≤ 1 := stop_reach_le_one.2
  have hSb : Sb.encard ≤ 1 := stop_reach_le_one.1
  have hsub : components (stopSet a b w) ⊆ (I ∪ Sa) ∪ Sb := fun K hK => by
    by_cases ha : a ∈ closure K
    · exact Or.inl (Or.inr ⟨hK, ha⟩)
    by_cases hb : b ∈ closure K
    · exact Or.inr ⟨hK, hb⟩
    · exact Or.inl (Or.inl ⟨hK, ha, hb⟩)
  have h1 : ((I ∪ Sa) ∪ Sb).encard ≤ I.encard + Sa.encard + Sb.encard :=
    (encard_union_le _ _).trans (add_le_add (encard_union_le _ _) le_rfl)
  have h2 : I.encard + Sa.encard + Sb.encard ≤ (m : ℕ∞) + 1 + 1 :=
    add_le_add (add_le_add hm hSa) hSb
  have h3 : (m : ℕ∞) + 1 + 1 = m + 2 := by ring
  exact (encard_le_encard hsub).trans (h1.trans (h2.trans h3.le))

/-- **N6.** At most `m` inner stop components (complete or singleton) leave at most `3 + 2m`
pieces: free components and stop components of positive length. -/
theorem gap_pieces {m : ℕ} (hm : (innerStops a b w).encard ≤ m) :
    (pieces a b w).encard ≤ (3 + 2 * m : ℕ) := by
  have hsub : pieces a b w ⊆ components (freeSet a b w) ∪ components (stopSet a b w) :=
    union_subset_union_right _ fun _ h => h.1
  calc (pieces a b w).encard
      ≤ (components (freeSet a b w) ∪ components (stopSet a b w)).encard := encard_le_encard hsub
    _ ≤ (components (freeSet a b w)).encard + (components (stopSet a b w)).encard :=
        encard_union_le _ _
    _ ≤ (m + 1) + (m + 2) := add_le_add (free_count hw h01 hm) (stop_count hm)
    _ = (3 + 2 * m : ℕ) := by push_cast; ring

end Free

section Example

/-- `(t³ - t/4)²`: zeros `-1/2, 0, 1/2` in `(-1, 1)`, values below one there. -/
noncomputable def seamSlope (t : ℝ) : ℝ := (t ^ 3 - t / 4) ^ 2

theorem seamSlope_eq_zero {t : ℝ} : seamSlope t = 0 ↔ t = -1 / 2 ∨ t = 0 ∨ t = 1 / 2 := by
  unfold seamSlope
  constructor
  · intro h
    have h' : t * ((t + 1 / 2) * (t - 1 / 2)) = 0 := by
      linear_combination (pow_eq_zero_iff two_ne_zero).1 h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inr (Or.inl h0)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem seamSlope_lt_one {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : seamSlope t < 1 := by
  obtain ⟨h1, h2⟩ := ht
  have ht2 : t ^ 2 < 1 := by nlinarith
  have e : seamSlope t = t ^ 2 * (t ^ 2 - 1 / 4) ^ 2 := by
    unfold seamSlope
    ring
  have h3 : (t ^ 2 - 1 / 4) ^ 2 ≤ 9 / 16 := by nlinarith [sq_nonneg t]
  rw [e]
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2 - 1 / 4)]

theorem seam_stopSet : stopSet (-1) 1 seamSlope = {-1 / 2, 0, 1 / 2} := by
  ext t
  simp only [stopSet, mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨ht, h | h⟩
    · exact seamSlope_eq_zero.1 h
    · exact absurd h (seamSlope_lt_one ht).ne
  · intro h
    refine ⟨?_, Or.inl (seamSlope_eq_zero.2 h)⟩
    rcases h with rfl | rfl | rfl <;> norm_num

theorem seam_free {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (h : seamSlope t ≠ 0) :
    t ∈ freeSet (-1) 1 seamSlope :=
  ⟨ht, lt_of_le_of_ne (sq_nonneg _) (Ne.symm h), seamSlope_lt_one ht⟩

theorem seam_separated {p q z : ℝ} (hp : p ∈ freeSet (-1) 1 seamSlope) (hpz : p < z) (hzq : z < q)
    (hz : seamSlope z = 0) :
    connectedComponentIn (freeSet (-1) 1 seamSlope) p ≠
      connectedComponentIn (freeSet (-1) 1 seamSlope) q := by
  intro h
  have hq : q ∈ connectedComponentIn (freeSet (-1) 1 seamSlope) p := by
    rw [h]
    refine mem_connectedComponentIn ?_
    by_contra hq
    rw [connectedComponentIn_eq_empty hq] at h
    exact (h ▸ mem_connectedComponentIn hp : p ∈ (∅ : Set ℝ))
  have hzU := connectedComponentIn_subset _ _
    ((cc_ordConnected _ _).out (mem_connectedComponentIn hp) hq ⟨hpz.le, hzq.le⟩)
  exact hzU.2.1.ne' hz

/-- **N6.** Singletons count. `(t³ - t/4)²` on `(-1, 1)` is continuous with values in `[0, 1]`,
has no stop component of positive length, and has at least four pieces: the bound `3 + 2m` with
`m` counting only stop components of positive length would give `3`. -/
theorem singleton_seams :
    ContinuousOn seamSlope (Ioo (-1) 1) ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, seamSlope t ∈ Icc 0 1) ∧
      {K | K ∈ innerStops (-1) 1 seamSlope ∧ K.Nontrivial}.encard = 0 ∧
      3 < (pieces (-1) 1 seamSlope).encard := by
  refine ⟨(by unfold seamSlope; fun_prop : Continuous seamSlope).continuousOn,
    fun t ht => ⟨sq_nonneg _, (seamSlope_lt_one ht).le⟩, ?_, ?_⟩
  · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro K ⟨⟨⟨x, -, rfl⟩, -⟩, ⟨p, hp, q, hq, hpq⟩⟩
    have hfin : (stopSet (-1) 1 seamSlope).Finite := by
      rw [seam_stopSet]
      exact toFinite _
    rcases lt_or_gt_of_ne hpq with h | h
    · exact Icc_infinite h (hfin.subset (((cc_ordConnected _ _).out hp hq).trans
        (connectedComponentIn_subset _ _)))
    · exact Icc_infinite h (hfin.subset (((cc_ordConnected _ _).out hq hp).trans
        (connectedComponentIn_subset _ _)))
  · set U := freeSet (-1) 1 seamSlope
    have f₁ : (-3 / 4 : ℝ) ∈ U := seam_free (by norm_num) (by norm_num [seamSlope])
    have f₂ : (-1 / 4 : ℝ) ∈ U := seam_free (by norm_num) (by norm_num [seamSlope])
    have f₃ : (1 / 4 : ℝ) ∈ U := seam_free (by norm_num) (by norm_num [seamSlope])
    have f₄ : (3 / 4 : ℝ) ∈ U := seam_free (by norm_num) (by norm_num [seamSlope])
    have z₁ : seamSlope (-1 / 2) = 0 := seamSlope_eq_zero.2 (Or.inl rfl)
    have z₂ : seamSlope 0 = 0 := seamSlope_eq_zero.2 (Or.inr (Or.inl rfl))
    have z₃ : seamSlope (1 / 2) = 0 := seamSlope_eq_zero.2 (Or.inr (Or.inr rfl))
    have d₁₂ := seam_separated f₁ (by norm_num) (by norm_num) z₁ (q := -1 / 4)
    have d₁₃ := seam_separated f₁ (by norm_num) (by norm_num) z₁ (q := 1 / 4)
    have d₁₄ := seam_separated f₁ (by norm_num) (by norm_num) z₁ (q := 3 / 4)
    have d₂₃ := seam_separated f₂ (by norm_num) (by norm_num) z₂ (q := 1 / 4)
    have d₂₄ := seam_separated f₂ (by norm_num) (by norm_num) z₂ (q := 3 / 4)
    have d₃₄ := seam_separated f₃ (by norm_num) (by norm_num) z₃ (q := 3 / 4)
    have h4 : ({connectedComponentIn U (-3 / 4), connectedComponentIn U (-1 / 4),
        connectedComponentIn U (1 / 4), connectedComponentIn U (3 / 4)} : Set (Set ℝ)).encard =
        4 := by
      rw [encard_insert_of_notMem (by rintro (h | h | h); exacts [d₁₂ h, d₁₃ h, d₁₄ h]),
        encard_insert_of_notMem (by rintro (h | h); exacts [d₂₃ h, d₂₄ h]),
        encard_pair d₃₄]
      rfl
    have hsub : ({connectedComponentIn U (-3 / 4), connectedComponentIn U (-1 / 4),
        connectedComponentIn U (1 / 4), connectedComponentIn U (3 / 4)} : Set (Set ℝ)) ⊆
        pieces (-1) 1 seamSlope := by
      intro K hK
      refine Or.inl ?_
      rcases hK with rfl | rfl | rfl | rfl
      · exact ⟨_, f₁, rfl⟩
      · exact ⟨_, f₂, rfl⟩
      · exact ⟨_, f₃, rfl⟩
      · exact ⟨_, f₄, rfl⟩
    calc (3 : ℕ∞) < 4 := by norm_num
      _ = _ := h4.symm
      _ ≤ _ := encard_le_encard hsub

end Example

end Gap

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
