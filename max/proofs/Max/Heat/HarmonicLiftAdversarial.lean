import Max.Heat.HarmonicLiftFrontierPolicy

/-!
# Traces of truthful prefix cuts

A trace lists upper bounds on the truthful demands taken by successive
prefix cuts along the negative path. The final bound is for the residue.
At a fork, interleave two child traces. Optionally buy both residues
together in one last cut. Such a cut need not be the first one.
-/

namespace Max.HarmonicLiftAdversarial

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftFrontier
open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {s t : Set A} {i j x y c d : ℕ}
  {cs ls rs : List ℕ}

/-- A demand upper bound, irrespective of the horizon at which it is used. -/
def Price (ask : Q → A → Prop) (s : Set A) (c : ℕ) : Prop :=
  ∃ x ≤ c, Profile ask s x

theorem Price.mono (h : Price ask s c) (le : c ≤ d) : Price ask s d := by
  obtain ⟨x, hx, p⟩ := h
  exact ⟨x, hx.trans le, p⟩

theorem Price.empty : Price ask (∅ : Set A) c :=
  ⟨0, Nat.zero_le _, by simpa using leaf (ask := ask) (Set.subsingleton_empty (α := A))⟩

theorem Price.zero (h : Price ask s 0) : s = ∅ := by
  obtain ⟨x, le, p⟩ := h
  have fit := (p 0 0).mpr ⟨le, by omega⟩
  simpa [Fits] using fit

theorem Price.one (h : Price ask s 1) : s.Subsingleton := by
  obtain ⟨x, le, p⟩ := h
  have fit := (p 0 1).mpr ⟨le, le⟩
  rcases fit with rfl | ⟨_, stop⟩
  · exact Set.subsingleton_empty
  exact stop

theorem merge_mono (room : x+y ≤ 2^i) (left : c ≤ x) (right : d ≤ y) :
    merge i c d ≤ merge i x y := by
  obtain ⟨l, r, h, hl, hr, eq⟩ := merge_alloc room
  rw [← eq]
  exact merge_le h (left.trans hl) (right.trans hr)

theorem Price.join (fork : Fork ask s t) (a : Price ask s x) (b : Price ask t y)
    (room : x+y ≤ 2^i) (cost : merge i x y ≤ c) : Price ask (s ∪ t) c := by
  obtain ⟨l, hl, pl⟩ := a
  obtain ⟨r, hr, pr⟩ := b
  exact ⟨merge i l r, (merge_mono room hl hr).trans cost,
    Profile.join fork pl pr (by omega)⟩

theorem Profile.unique (a : HarmonicLiftFrontier.Profile ask s x)
    (b : HarmonicLiftFrontier.Profile ask s y) : x = y := by
  have bound (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self).le
  exact le_antisymm (((a y y).mp ((b y y).mpr ⟨le_rfl, bound _⟩)).1)
    (((b x x).mp ((a x x).mpr ⟨le_rfl, bound _⟩)).1)

/-- A slot can be skipped. Otherwise the affirmative branch is taken
out of the local game and only the negative branch uses later slots. -/
def Trace (ask : Q → A → Prop) : Set A → List ℕ → ℕ → Prop
  | s, [], d => Price ask s d
  | s, c :: cs, d => Trace ask s cs d ∨ ∃ q,
      Price ask (s ∩ {x | ask q x}) c ∧ Trace ask (s \ {x | ask q x}) cs d

theorem Trace.empty : Trace ask (∅ : Set A) cs d := by
  induction cs with
  | nil => exact Price.empty
  | cons _ _ ih => exact .inl ih

/-- Interleave local cuts. A cut hitting both children consumes the
two residues and leaves the rest of the list unused. The merge uses
any sufficiently large bit horizon. -/
inductive Weave (i : ℕ) : List ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ → Prop
  | stop {x y d : ℕ} : x+y ≤ 2^i → merge i x y ≤ d → Weave i [] x [] y [] d
  | close {x y c d : ℕ} {cs : List ℕ} : x+y ≤ 2^i → merge i x y ≤ c → Weave i [] x [] y (c::cs) d
  | left {ls rs cs : List ℕ} {x y c d : ℕ} : Weave i ls x rs y cs d → Weave i (c::ls) x rs y (c::cs) d
  | right {ls rs cs : List ℕ} {x y c d : ℕ} : Weave i ls x rs y cs d → Weave i ls x (c::rs) y (c::cs) d

private theorem untouched {a b : Set A} (h : Disjoint a b) : a \ b = a := by
  ext x
  exact ⟨And.left, fun hx => ⟨hx, Set.disjoint_left.mp h hx⟩⟩

private theorem lift_left (f : Fork ask s t) (q : Q) (yes : Price ask (s ∩ {a | ask q a}) c)
    (next : Trace ask ((s \ {a | ask q a}) ∪ t) cs d) : Trace ask (s ∪ t) (c::cs) d := by
  rcases f.cuts q with miss | miss | cover
  · refine .inr ⟨q, ?_, ?_⟩
    · rwa [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp miss,
        Set.union_empty]
    rwa [Set.union_sdiff_distrib, untouched miss]
  · rw [untouched miss] at next
    exact .inl next
  obtain ⟨r, hit, avoid⟩ := f.left
  have full := Set.subset_union_left.trans cover
  rw [Set.inter_eq_self_of_subset_left full] at yes
  rw [Set.sdiff_eq_empty.mpr full] at next
  refine .inr ⟨r, ?_, ?_⟩
  · rwa [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp avoid,
      Set.union_empty, Set.inter_eq_self_of_subset_left hit]
  rwa [Set.union_sdiff_distrib, untouched avoid, Set.sdiff_eq_empty.mpr hit]

theorem Weave.combine (w : Weave i ls x rs y cs d) (f : Fork ask s t)
    (whole : ∃ q, s ∪ t ⊆ {a | ask q a})
    (a : Trace ask s ls x) (b : Trace ask t rs y) : Trace ask (s ∪ t) cs d := by
  induction w generalizing s t with
  | stop room cost => exact Price.join f a b room cost
  | close room cost =>
    obtain ⟨q, hit⟩ := whole
    refine .inr ⟨q, ?_, ?_⟩
    · rw [Set.inter_eq_self_of_subset_left hit]
      exact Price.join f a b room cost
    rw [Set.sdiff_eq_empty.mpr hit]
    exact Trace.empty
  | left _ ih =>
    rcases a with skip | ⟨q, yes, no⟩
    · exact .inl (ih f whole skip b)
    obtain ⟨r, hit⟩ := whole
    exact lift_left f q yes (ih (f.sub Set.sdiff_subset (Set.Subset.refl _))
      ⟨r, (Set.union_subset_union_left _ Set.sdiff_subset).trans hit⟩ no b)
  | right _ ih =>
    rcases b with skip | ⟨q, yes, no⟩
    · exact .inl (ih f whole a skip)
    obtain ⟨r, hit⟩ := whole
    rw [Set.union_comm]
    apply lift_left f.symm q yes
    rw [Set.union_comm]
    exact ih (f.sub (Set.Subset.refl _) Set.sdiff_subset)
      ⟨r, (Set.union_subset_union_right _ Set.sdiff_subset).trans hit⟩ a no

private theorem split (f : Fork ask s t)
    (left : ∀ a ⊆ s, Price ask a (2^i)) (right : ∀ b ⊆ t, Price ask b (2^i))
    (h : Trace ask (s ∪ t) cs d) :
    ∃ ls x rs y, Weave (i+1) ls x rs y cs d ∧ Trace ask s ls x ∧ Trace ask t rs y := by
  induction cs generalizing s t with
  | nil =>
    obtain ⟨x, hx, px⟩ := left s (Set.Subset.refl _)
    obtain ⟨y, hy, py⟩ := right t (Set.Subset.refl _)
    have room : x+y ≤ 2^(i+1) := by rw [Nat.pow_succ]; omega
    obtain ⟨z, hz, pz⟩ := show Price ask (s ∪ t) d from h
    rw [Profile.unique pz (Profile.join f px py room)] at hz
    exact ⟨[], x, [], y, .stop room hz, ⟨x, le_rfl, px⟩, ⟨y, le_rfl, py⟩⟩
  | cons c cs ih =>
    rcases h with skip | ⟨q, yes, no⟩
    · obtain ⟨ls, x, rs, y, w, l, r⟩ := ih f left right skip
      exact ⟨_, _, _, _, .left w, .inl l, r⟩
    rcases f.cuts q with miss | miss | hit
    · rw [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp miss,
        Set.union_empty] at yes
      rw [Set.union_sdiff_distrib, untouched miss] at no
      obtain ⟨ls, x, rs, y, w, l, r⟩ := ih (f.sub Set.sdiff_subset (Set.Subset.refl _))
        (fun a ha => left a (ha.trans Set.sdiff_subset)) right no
      exact ⟨_, _, _, _, .left w, .inr ⟨q, yes, l⟩, r⟩
    · rw [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp miss,
        Set.empty_union] at yes
      rw [Set.union_sdiff_distrib, untouched miss] at no
      obtain ⟨ls, x, rs, y, w, l, r⟩ := ih (f.sub (Set.Subset.refl _) Set.sdiff_subset)
        left (fun a ha => right a (ha.trans Set.sdiff_subset)) no
      exact ⟨_, _, _, _, .right w, l, .inr ⟨q, yes, r⟩⟩
    rw [Set.inter_eq_self_of_subset_left hit] at yes
    obtain ⟨x, hx, px⟩ := left s (Set.Subset.refl _)
    obtain ⟨y, hy, py⟩ := right t (Set.Subset.refl _)
    have room : x+y ≤ 2^(i+1) := by rw [Nat.pow_succ]; omega
    obtain ⟨z, hz, pz⟩ := yes
    rw [Profile.unique pz (Profile.join f px py room)] at hz
    exact ⟨[], x, [], y, .close room hz, ⟨x, le_rfl, px⟩, ⟨y, le_rfl, py⟩⟩

section Prefix

variable {Q : Type*} {ask : Q → Word → Prop} {p : Word} {n m : ℕ} {s t : Set Word}

theorem price_of_subset (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (sub : s ⊆ extensions p m) : Price ask s (2^m) := by
  let live : Word → Bool := fun w => decide (w ∈ s)
  have eq : region live p m = s := by
    ext w
    simp [region, live, and_iff_right_of_imp (fun h => sub h)]
  exact ⟨_, demand_bound live p m, eq ▸ demand_spec model sel len live⟩

/-- Exact bottom-up composition. The two child traces may leave
residues to be merged before the parent pays for a single final cut. -/
theorem trace_join (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + (m+1) = n)
    (left : s ⊆ extensions (p ++ [false]) m) (right : t ⊆ extensions (p ++ [true]) m) :
    Trace ask (s ∪ t) cs d ↔
      ∃ ls x rs y, Weave (m+1) ls x rs y cs d ∧ Trace ask s ls x ∧ Trace ask t rs y := by
  have f := (siblings model sel len).sub left right
  refine ⟨split f (fun _ h => price_of_subset model sel (by simp; omega) (h.trans left))
    (fun _ h => price_of_subset model sel (by simp; omega) (h.trans right)), ?_⟩
  rintro ⟨ls, x, rs, y, w, a, b⟩
  obtain ⟨q, test⟩ := sel p (by omega)
  have sub := Set.union_subset (left.trans (child _ _ _)) (right.trans (child _ _ _))
  exact w.combine f ⟨q, fun x hx => (test x (size len (sub hx))).mpr
    ((prefix_iff (size rfl (sub hx))).mpr (sub hx))⟩ a b

/-- Leaf rule. A live singleton must get one unit, either in a cut or
in the residue. Empty leaves admit every list by Trace.empty. -/
theorem trace_leaf (sel : Selects ask n) {w : Word} (len : w.length = n) :
    Trace ask {w} cs d ↔ 0 < d ∨ ∃ c ∈ cs, 0 < c := by
  have unit : Price ask {w} 1 :=
    ⟨1, le_rfl, by simpa using leaf (ask := ask) (s := {w}) Set.subsingleton_singleton⟩
  have pos {x : ℕ} (a : Price ask {w} x) : 0 < x := by
    by_contra! eq
    exact Set.singleton_ne_empty w (a.mono eq).zero
  induction cs with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨pos, fun h => unit.mono h⟩
  | cons c cs ih =>
    constructor
    · rintro (skip | ⟨q, yes, no⟩)
      · exact (show 0 < d ∨ ∃ b ∈ c::cs, 0 < b from
          (ih.mp skip).imp_right (fun ⟨b, h, hb⟩ => ⟨b, List.mem_cons_of_mem _ h, hb⟩))
      by_cases hit : ask q w
      · rw [Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (show w ∈ {x | ask q x} from hit))] at yes
        exact .inr ⟨c, List.mem_cons_self, pos yes⟩
      rw [untouched (Set.disjoint_singleton_left.mpr (show w ∉ {x | ask q x} from hit))] at no
      exact (ih.mp no).imp_right fun ⟨b, h, hb⟩ => ⟨b, List.mem_cons_of_mem _ h, hb⟩
    rintro (h | ⟨b, hb, pos⟩)
    · exact .inl (ih.mpr (.inl h))
    rcases List.mem_cons.mp hb with rfl | h
    · obtain ⟨q, test⟩ := sel [] (Nat.zero_le _)
      have all : ({w} : Set Word) ⊆ {x | ask q x} :=
        Set.singleton_subset_iff.mpr ((test w len).mpr (by simp))
      refine .inr ⟨q, ?_, ?_⟩
      · rw [Set.inter_eq_self_of_subset_left all]
        exact unit.mono pos
      rw [Set.sdiff_eq_empty.mpr all]
      exact Trace.empty
    exact .inl (ih.mpr (.inr ⟨b, h, pos⟩))

end Prefix

end Max.HarmonicLiftAdversarial
