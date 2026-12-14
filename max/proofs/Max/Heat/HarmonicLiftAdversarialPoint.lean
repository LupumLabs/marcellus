import Max.Heat.HarmonicLiftAdversarialContext

/-!
# One heavy outsider

With just one heavy exterior point, the trace bounds are fixed by the
horizon. The point occupies one truthful slot in every branch conflicting
with it. Even four truthful candidates distinguish this interface from
the scalar truthful demand.
-/

namespace Max.HarmonicLiftAdversarial

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRobust
open HarmonicLiftFrontier HarmonicLiftVacancies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {p z : Word} {n m k c d : ℕ}
  {s t : Set Word} {cs : List ℕ}

/-- With k probes remaining after a local cut, its affirmative answer
can accommodate demand at most 2^k - 1. -/
def slots : ℕ → List ℕ
  | 0 => []
  | k+1 => (2^k-1) :: slots k

noncomputable abbrev point (z : Word) : Word → ℕ := initial {z} 1

private theorem away (len : z.length = n) (out : z ∉ extensions p m) :
    Away n p m (point z) := by
  intro w hw
  by_cases h : w = z
  · subst w
    exact ⟨len, out⟩
  simp [point, initial, h] at hw

private theorem cap (z w : Word) : point z w ≤ 2 := by
  unfold point initial
  split <;> decide

private theorem spill_point (z : Word) : spillSet (point z) = {z} := by
  ext w
  simp [spillSet, point, initial]
  split <;> simp_all

private theorem point_fork (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (lz : z.length = n) (out : z ∉ extensions p m) :
    Fork ask (extensions p m) {z} := by
  obtain ⟨q, test⟩ := sel p (by omega)
  have cut (w : Word) (hw : w.length = n) : ask q w ↔ w ∈ extensions p m :=
    (test w hw).trans (prefix_iff (hw.trans len.symm))
  obtain ⟨r, hit⟩ := sel z (by omega)
  refine ⟨⟨q, fun w hw => (cut w (size len hw)).mpr hw,
    Set.disjoint_singleton_left.mpr ((cut z lz).not.mpr out)⟩,
    ⟨r, Set.singleton_subset_iff.mpr ((hit z lz).mpr (by simp)), Set.disjoint_left.mpr ?_⟩, ?_⟩
  · intro w hw yes
    have lw := size len hw
    have eq := (hit w lw).mp yes
    rw [lz, ← lw, List.take_length] at eq
    exact out (eq ▸ hw)
  intro u
  by_cases pos : ask u z
  case neg => exact .inl (Set.disjoint_singleton_left.mpr pos)
  by_cases other : ∃ w ∈ extensions p m, ask u w
  case neg => exact .inr (.inl (Set.disjoint_left.mpr fun w hw yes => other ⟨w, hw, yes⟩))
  obtain ⟨w, hw, yes⟩ := other
  have lw := size len hw
  refine .inr (.inr (Set.union_subset ?_ (Set.singleton_subset_iff.mpr pos)))
  intro x hx
  have lx := size len hx
  exact HarmonicLiftParity.laminar model q u w (mem_words.mpr lw) x (mem_words.mpr lx)
    z (mem_words.mpr lz) ((cut w lw).mpr hw) ((cut x lx).mpr hx) yes pos
    ((cut z lz).not.mpr out)

private theorem after_cut (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (lz : z.length = n) (out : z ∉ extensions p m)
    (sub : s ⊆ extensions p m) :
    Solves ask k (s ∪ {z}) ↔ Price ask s (2^k-1) := by
  obtain ⟨x, _, px⟩ := price_of_subset model sel len sub
  have single : Profile ask {z} 1 := by
    simpa using leaf (ask := ask) (s := {z}) Set.subsingleton_singleton
  rw [Profile.add ((point_fork model sel len lz out).sub sub (Set.Subset.refl _)) px single]
  have pos := Nat.two_pow_pos k
  constructor
  · intro le
    exact ⟨x, by omega, px⟩
  rintro ⟨y, hy, py⟩
  rw [Profile.unique py px] at hy
  omega

private theorem fixed_schedule (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (lz : z.length = n) (out : z ∉ extensions p m) :
    Schedule ask p m k (point z) (slots k) 0 := by
  induction k with
  | zero =>
    apply Schedule.finish
    have eq (w) (hw : 0 < point z w) : w = z := by
      by_contra h
      simp [point, initial, h] at hw
    exact fun _ hx _ hy => (eq _ hx).trans (eq _ hy).symm
  | succ k ih =>
    apply Schedule.inside _ ih
    intro a sub price
    rw [spill_point]
    exact (after_cut model sel len lz out sub).mpr price

private theorem whole (sel : Selects ask n) (yes : Price ask s c)
    (len : p.length + m = n) (sub : s ⊆ extensions p m) : Trace ask s (c::cs) d := by
  obtain ⟨q, test⟩ := sel [] (Nat.zero_le _)
  have hit : s ⊆ {w | ask q w} := fun w hw => (test w (size len (sub hw))).mpr (by simp)
  refine .inr ⟨q, ?_, ?_⟩
  · rwa [Set.inter_eq_self_of_subset_left hit]
  rw [Set.sdiff_eq_empty.mpr hit]
  exact Trace.empty

private theorem normalize (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (lz : z.length = n) (out : z ∉ extensions p m)
    (sub : s ⊆ extensions p m)
    (tr : Trace ask s cs d) (sched : Schedule ask p m k (point z) cs d) :
    Trace ask s (slots k) 0 := by
  induction k generalizing s cs d with
  | zero =>
    have done : Done (game s (point z)) :=
      sched.compose model sel len sub (away lz out) (cap z) tr
    have emp : s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have eq : z = x := done (by simp [game, point, initial]; split <;> decide :
        0 < game s (point z) z) (by simp [game, hx] : 0 < game s (point z) x)
      exact out (eq.symm ▸ sub hx)
    rw [emp]
    exact Trace.empty
  | succ k ih =>
    generalize eq : point z = v at sched
    cases sched with
    | finish =>
      rw [Price.zero tr]
      exact Trace.empty
    | single => exact (by simpa [point, initial] using congrFun eq z : False).elim
    | outside q b _ _ tail =>
      subst v
      have far : Away n p m (update ask (point z) q b) :=
        fun w hw => away lz out w (hw.trans_le (update_le q b w))
      have win := tail.compose model sel len sub far
        (fun w => (update_le q b w).trans (cap z w)) tr
      apply whole sel _ len sub
      apply (after_cut model sel len lz out sub).mp
      apply win.weaken
      intro w
      by_cases h : w ∈ s
      · simp [initial, game, h]
      by_cases h' : w = z
      · subst w
        simp [initial, game, point, update, h]
        split <;> omega
      simp [initial, game, h, h']
    | inside accept tail =>
      subst v
      rcases tr with skip | ⟨q, yes, no⟩
      · exact .inl (ih sub skip tail)
      have hit := accept _ (Set.inter_subset_left.trans sub) yes
      rw [spill_point] at hit
      exact .inr ⟨q, (after_cut model sel len lz out (Set.inter_subset_left.trans sub)).mp hit,
        ih (Set.sdiff_subset.trans sub) no tail⟩

/-- The entire one-lie game with a single heavy outsider reduces to
one list of local truthful demand bounds, independent of its location. -/
theorem point_budget (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (lz : z.length = n) (out : z ∉ extensions p m)
    (sub : s ⊆ extensions p m) :
    Wins ask k 0 (game s (point z)) ↔ Trace ask s (slots k) 0 := by
  constructor
  · intro win
    obtain ⟨_, _, tr, sched⟩ := decompose model sel len sub (away lz out) (cap z) win
    exact normalize model sel len lz out sub tr sched
  exact (fixed_schedule model sel len lz out).compose model sel len sub (away lz out) (cap z)

private theorem full_price (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) : Profile ask (extensions p m) (2^m) := by
  let live : Word → Bool := fun _ => true
  have h := demand_spec model sel len live
  rw [uniform (b := true) (fun _ _ => rfl)] at h
  simpa [region, live] using h

private theorem halves (p : Word) (m : ℕ) (a : Bool) : extensions p (m+1) =
    extensions (p ++ [a]) m ∪ extensions (p ++ [!a]) m := by
  apply Set.Subset.antisymm _ (Set.union_subset (child _ _ _) (child _ _ _))
  rintro _ ⟨_ | ⟨b, l⟩, hl, rfl⟩
  · simp at hl
  have ll : l.length = m := by simpa using hl
  rcases show b = a ∨ b = !a by cases a <;> cases b <;> decide with eq | eq
  · exact .inl ⟨l, ll, by simp [eq]⟩
  exact .inr ⟨l, ll, by simp [eq]⟩

private theorem separate (p : Word) (m : ℕ) (a : Bool) :
    Disjoint (extensions (p ++ [a]) m) (extensions (p ++ [!a]) m) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, _, rfl⟩ ⟨v, _, eq⟩
  cases a <;> simp at eq

private theorem missing_price (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) {u : Word} (inside : u ∈ extensions p m) :
    Profile ask (extensions p m \ {u}) (2^m-1) := by
  induction m generalizing p with
  | zero =>
    have eq : extensions p 0 \ {u} = ∅ := by
      simp [extensions] at inside ⊢
      simp [inside]
    rw [eq]
    simpa using leaf (ask := ask) (Set.subsingleton_empty (α := Word))
  | succ m ih =>
    obtain ⟨a, ha⟩ : ∃ a : Bool, u ∈ extensions (p ++ [a]) m := by
      rw [halves p m false] at inside
      rcases inside with h | h
      · exact ⟨_, h⟩
      exact ⟨_, h⟩
    have f : Fork ask (extensions (p ++ [!a]) m) (extensions (p ++ [a]) m) := by
      cases a
      · exact (siblings model sel len).symm
      exact siblings model sel len
    have miss := Set.disjoint_left.mp (separate p m a) ha
    have eq : extensions (p ++ [!a]) m \ {u} = extensions (p ++ [!a]) m := by
      ext x
      exact ⟨And.left, fun hx => ⟨hx, fun h => miss ((show x = u from h) ▸ hx)⟩⟩
    rw [halves p m a, Set.union_sdiff_distrib, eq, Set.union_comm]
    have room : 2^m + (2^m-1) ≤ 2^(m+1) := by rw [Nat.pow_succ]; omega
    have pair := Profile.join (f.sub (Set.Subset.refl _) Set.sdiff_subset)
      (full_price model sel (by simp; omega)) (ih (by simp; omega) ha) room
    have merge_eq : merge (m+1) (2^m) (2^m-1) = 2^(m+1)-1 := by
      by_cases h : 2^m-1 = 0
      · rw [h, merge_comm (by omega), merge_zero (by omega), Nat.pow_succ]
        have := Nat.two_pow_pos m
        omega
      rw [merge, if_neg (by omega), if_pos le_rfl, Nat.sub_self,
        merge_zero (Nat.sub_le _ _), Nat.pow_succ]
      omega
    rwa [merge_eq] at pair

/-- A full block loses at height plus one, whatever the location of
the heavy outsider. Every proper cut leaves a full child untouched. -/
theorem full_loses (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (lz : z.length = n) (out : z ∉ extensions p m) :
    ¬ Wins ask (m+1) 0 (game (extensions p m) (point z)) := by
  induction m generalizing p with
  | zero =>
    rw [point_budget model sel len lz out (Set.Subset.refl _)]
    have ep : extensions p 0 = {p} := by ext x; simp [extensions]
    rw [ep, trace_leaf sel (by simpa using len)]
    simp [slots]
  | succ m ih =>
    intro win
    have tr := (point_budget model sel len lz out (Set.Subset.refl _)).mp win
    have fails {a : Bool} {s : Set Word} (sub : s ⊆ extensions p (m+1))
        (inc : extensions (p ++ [a]) m ⊆ s) (tail : Trace ask s (slots (m+1)) 0) : False := by
      have wins := (point_budget model sel len lz out sub).mpr tail
      apply ih (p := p ++ [a]) (by simp; omega) (fun h => out (child _ _ _ h))
      apply wins.weaken
      intro x
      by_cases hx : x ∈ extensions (p ++ [a]) m
      · simp [game, hx, inc hx]
      by_cases hs : x ∈ s
      · have ne : x ≠ z := fun e => out (e ▸ sub hs)
        simp [game, point, initial, hx, hs, ne]
      simp [game, hx, hs]
    rcases tr with skip | ⟨q, yes, no⟩
    · exact fails (Set.Subset.refl _) (child _ _ false) skip
    rcases (siblings model sel len).cuts q with miss | miss | all
    · exact fails Set.sdiff_subset (fun _ h => ⟨child _ _ true h,
        Set.disjoint_left.mp miss h⟩) no
    · exact fails Set.sdiff_subset (fun _ h => ⟨child _ _ false h,
        Set.disjoint_left.mp miss h⟩) no
    have eq := halves p m false
    simp only [Bool.not_false] at eq
    rw [← eq] at all
    rw [Set.inter_eq_self_of_subset_left all] at yes
    obtain ⟨x, hx, px⟩ := yes
    rw [Profile.unique px (full_price model sel len)] at hx
    have := Nat.two_pow_pos (m+1)
    omega

/-- Relocate just one truthful leaf to the other child. Both interiors
have demand 2^m. With a heavy outsider the relocated one fits m+1
probes and the original one does not. For m=2 these are four truthful
candidates split 3+1 versus a full quartet. -/
theorem relocation (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + (m+1) = n) (high : 2 ≤ m)
    (lz : z.length = n) (out : z ∉ extensions p (m+1)) {u v : Word}
    (hu : u ∈ extensions (p ++ [false]) m) (hv : v ∈ extensions (p ++ [true]) m) :
    let a := extensions (p ++ [false]) m
    let b := (a \ {u}) ∪ {v}
    Profile ask a (2^m) ∧ Profile ask b (2^m) ∧
      ¬ Wins ask (m+1) 0 (game a (point z)) ∧ Wins ask (m+1) 0 (game b (point z)) := by
  let a := extensions (p ++ [false]) m
  let b := (a \ {u}) ∪ {v}
  have left : (p ++ [false]).length + m = n := by simp; omega
  have right : ({v} : Set Word) ⊆ extensions (p ++ [true]) m := Set.singleton_subset_iff.mpr hv
  have sub : b ⊆ extensions p (m+1) :=
    Set.union_subset (Set.sdiff_subset.trans (child _ _ _)) (right.trans (child _ _ _))
  have price := missing_price model sel left hu
  have one : Profile ask {v} 1 := by
    simpa using leaf (ask := ask) (s := {v}) Set.subsingleton_singleton
  have f : Fork ask (a \ {u}) {v} := (siblings model sel len).sub Set.sdiff_subset right
  have room : 2^m-1+1 ≤ 2^m := by have := Nat.two_pow_pos m; omega
  have pair := Profile.join f price one room
  have eq : merge m (2^m-1) 1 = 2^m := by
    have := merge_bounds room
    omega
  rw [eq] at pair
  refine ⟨full_price model sel left, pair,
    full_loses model sel left lz (fun h => out (child _ _ _ h)), ?_⟩
  apply (point_budget model sel len lz out sub).mpr
  obtain ⟨q, hit, miss⟩ := f.left
  refine .inr ⟨q, ?_, ?_⟩
  · unfold b
    rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left hit,
      Set.disjoint_iff_inter_eq_empty.mp miss, Set.union_empty]
    exact ⟨_, le_rfl, price⟩
  unfold b
  rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr hit, Set.empty_union]
  have same : {v} \ {w | ask q w} = ({v} : Set Word) := by
    ext w
    exact ⟨And.left, fun hw => ⟨hw, Set.disjoint_left.mp miss hw⟩⟩
  rw [same]
  cases m with
  | zero => omega
  | succ m =>
    have two : 1 < 2^m := Nat.one_lt_pow (by omega) (by decide)
    exact whole sel ⟨1, by omega, one⟩ len (right.trans (child _ _ _))

end Max.HarmonicLiftAdversarial
