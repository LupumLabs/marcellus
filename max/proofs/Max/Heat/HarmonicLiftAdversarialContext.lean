import Max.Heat.HarmonicLiftAdversarial

/-!
# Using truthful traces against arbitrary one-lie exteriors

Follow the answer keeping the truthful interior whenever the question
is constant there. On an interior cut follow no. The only branch leaving
this path that still contains interior candidates is a truthful game:
all surviving outsiders have just spent their last lie. Its interface
is a single truthful demand bound. This gives an exact factorization
into a local trace and a schedule determined by the exterior alone.
-/

namespace Max.HarmonicLiftAdversarial

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRobust
open HarmonicLiftFrontier HarmonicLiftVacancies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {p : Word} {n m k c d : ℕ}
  {s t z : Set Word} {v : Word → ℕ} {cs : List ℕ}

private theorem beside (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + (m+1) = n) (a : Bool) :
    Fork ask (extensions (p ++ [a]) m) (extensions (p ++ [!a]) m) := by
  cases a
  · exact siblings model sel len
  exact (siblings model sel len).symm

/-- A truthful demand decrease is safe even if the truthful exterior
occupies many different siblings on the path to the root. -/
theorem cheaper (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (src : s ⊆ extensions p m) (dst : t ⊆ extensions p m)
    (far : ∀ w ∈ z, w.length = n ∧ w ∉ extensions p m)
    (old : Profile ask s c) (new : Price ask t c)
    (win : Solves ask k (s ∪ z)) : Solves ask k (t ∪ z) := by
  induction p using List.reverseRecOn generalizing m s t z c with
  | nil =>
    have empty : z = ∅ := Set.eq_empty_of_forall_notMem fun w hw =>
      (far w hw).2 (by rw [extensions_nil]; simp at len; exact (far w hw).1.trans len.symm)
    rw [empty, Set.union_empty] at win ⊢
    obtain ⟨x, le, hx⟩ := new
    exact hx.solves.mpr (le.trans (old.solves.mp win))
  | append_singleton p a ih =>
    have up : p.length + (m+1) = n := by simpa [Nat.add_assoc, Nat.add_comm 1] using len
    let u := z ∩ extensions p (m+1)
    let r := z \ extensions p (m+1)
    have eq : z = u ∪ r := (Set.inter_union_sdiff z (extensions p (m+1))).symm
    have sibling : u ⊆ extensions (p ++ [!a]) m := by
      rintro w ⟨hz, ⟨_ | ⟨b, l⟩, hl, rfl⟩⟩
      · simp at hl
      have ll : l.length = m := by simpa using hl
      have ne : b ≠ a := by
        rintro rfl
        exact (far _ hz).2 ⟨l, ll, by simp⟩
      have e : b = !a := by cases b <;> cases a <;> simp_all
      exact ⟨l, ll, by simp [e]⟩
    obtain ⟨y, hy, py⟩ := price_of_subset model sel
      (by simp; omega : (p ++ [!a]).length + m = n) sibling
    obtain ⟨x, hx, px⟩ := price_of_subset model sel len src
    have small : c ≤ 2^m := (Profile.unique old px) ▸ hx
    have room : c+y ≤ 2^(m+1) := by rw [Nat.pow_succ]; omega
    have f := beside model sel up a
    rw [eq, ← Set.union_assoc] at win ⊢
    exact ih up (Set.union_subset (src.trans (child _ _ _)) (sibling.trans (child _ _ _)))
      (Set.union_subset (dst.trans (child _ _ _)) (sibling.trans (child _ _ _)))
      (fun w hw => ⟨(far w hw.1).1, hw.2⟩)
      (Profile.join (f.sub src sibling) old py room)
      (Price.join (f.sub dst sibling) new ⟨y, le_rfl, py⟩ room le_rfl) win

/-- Outside candidates carry their own allowances. Interior candidates
are truthful. -/
noncomputable def game (s : Set Word) (v : Word → ℕ) (w : Word) : ℕ :=
  if w ∈ s then 1 else v w

/-- The positive exterior after an interior affirmative answer. -/
def spillSet (v : Word → ℕ) : Set Word := {w | 1 < v w}

private theorem local_update (sub : s ⊆ extensions p m) (far : Away n p m v)
    (cap : ∀ w, v w ≤ 2) {q : Q} (miss : ∀ w, 0 < v w → ¬ask q w) :
    update ask (game s v) q True = initial ((s ∩ {w | ask q w}) ∪ spillSet v) 0 ∧
    update ask (game s v) q False = game (s \ {w | ask q w}) v := by
  have h (w : Word) : w ∈ s → v w = 0 := fun hw => Nat.eq_zero_of_not_pos
    fun hv => (far w hv).2 (sub hw)
  constructor <;> funext w <;> have := cap w <;> by_cases hw : w ∈ s
  all_goals
    first
    | have eq := h w (by assumption)
      by_cases a : ask q w <;> simp [game, update, initial, spillSet, hw, eq, a]
    | by_cases hv : 0 < v w
      · simp [game, update, initial, spillSet, hw, miss w hv]
        all_goals split <;> omega
      simp [game, update, initial, spillSet, hw, Nat.eq_zero_of_not_pos hv]

private theorem outside_update {q : Q} {b : Prop} (sub : s ⊆ extensions p m)
    (far : Away n p m v) (same : ∀ w ∈ extensions p m, ask q w = b) :
    update ask (game s v) q b = game s (update ask v q b) ∧
    update ask (game s v) q (¬b) = update ask v q (¬b) := by
  constructor <;> funext w <;> by_cases hw : w ∈ s
  all_goals
    first
    | have eq := same w (sub (by assumption))
      have zero : v w = 0 := Nat.eq_zero_of_not_pos fun hv => (far w hv).2 (sub hw)
      simp [game, update, hw, eq, zero]
    | simp [game, update, hw]

private theorem isolate (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v) (q : Q) :
    (∃ b : Prop, ∀ w ∈ extensions p m, ask q w = b) ∨ ∀ w, 0 < v w → ¬ask q w := by
  by_cases hit : ∃ x ∈ extensions p m, ask q x
  case neg => exact .inl ⟨False, fun w hw => eq_false fun h => hit ⟨w, hw, h⟩⟩
  by_cases other : ∃ z, 0 < v z ∧ ask q z
  case neg => exact .inr fun w hw h => other ⟨w, hw, h⟩
  obtain ⟨x, hx, yes⟩ := hit
  obtain ⟨z, hz, pos⟩ := other
  obtain ⟨r, test⟩ := sel p (by omega)
  have choose (w : Word) (lw : w.length = n) :=
    (test w lw).trans (prefix_iff (lw.trans len.symm))
  left
  refine ⟨True, fun w hw => eq_true ?_⟩
  have lx := size len hx
  have lw := size len hw
  obtain ⟨lz, out⟩ := far z hz
  exact HarmonicLiftParity.laminar model r q x (mem_words.mpr lx) w (mem_words.mpr lw)
    z (mem_words.mpr lz) ((choose x lx).mpr hx) ((choose w lw).mpr hw) yes pos
    ((choose z lz).not.mpr out)

/-- The exterior's part of a winning strategy. Constant probes follow
the reply keeping the interior. A slot of size c requires that every
truthful interior of price at most c fits alongside the current spill.
The test is independent of the particular interior being summarized. -/
inductive Schedule (ask : Q → Word → Prop) (p : Word) (m : ℕ) :
    ℕ → (Word → ℕ) → List ℕ → ℕ → Prop
  | finish {k : ℕ} {v : Word → ℕ} : Done v → Schedule ask p m k v [] 0
  | single {k : ℕ} : Schedule ask p m k 0 [] 1
  | outside {k d : ℕ} {v : Word → ℕ} {cs : List ℕ} (q : Q) (b : Prop) :
      (∀ w ∈ extensions p m, ask q w = b) →
      Wins ask k 0 (update ask v q (¬b)) →
      Schedule ask p m k (update ask v q b) cs d →
      Schedule ask p m (k+1) v cs d
  | inside {k c d : ℕ} {v : Word → ℕ} {cs : List ℕ} :
      (∀ a ⊆ extensions p m, Price ask a c → Solves ask k (a ∪ spillSet v)) →
      Schedule ask p m k v cs d → Schedule ask p m (k+1) v (c::cs) d

private theorem stop (sub : s ⊆ extensions p m) (far : Away n p m v)
    (h : Done (game s v)) : ∃ d, Trace ask s [] d ∧ Schedule ask p m k v [] d := by
  by_cases empty : s = ∅
  · subst s
    have eq : game ∅ v = v := by funext w; simp [game]
    rw [eq] at h
    exact ⟨0, Price.empty, .finish h⟩
  have live (w) (hw : w ∈ s) : 0 < game s v w := by simp [game, hw]
  have small : s.Subsingleton := fun _ hx _ hy => h (live _ hx) (live _ hy)
  have none : v = 0 := by
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr empty
    funext x
    apply Nat.eq_zero_of_not_pos
    intro hx
    have out := (far x hx).2
    have ne : x ∉ s := fun h => out (sub h)
    have eq : x = w := h (by simpa [game, ne] using hx : 0 < game s v x) (live _ hw)
    exact ne (eq.symm ▸ hw)
  rw [none]
  exact ⟨1, ⟨1, le_rfl, by simpa [empty] using leaf (ask := ask) small⟩, .single⟩

theorem decompose (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (sub : s ⊆ extensions p m)
    (far : Away n p m v) (cap : ∀ w, v w ≤ 2)
    (win : Wins ask k 0 (game s v)) :
    ∃ cs d, Trace ask s cs d ∧ Schedule ask p m k v cs d := by
  induction k generalizing s v with
  | zero => exact ⟨[], stop sub far win⟩
  | succ k ih =>
    rcases win with done | ⟨q, _, next⟩
    · exact ⟨[], stop sub far done⟩
    rcases isolate model sel len far q with ⟨b, same⟩ | miss
    · obtain ⟨keep, lose⟩ := outside_update sub far same
      have yes := next b
      have no := next (¬b)
      rw [keep] at yes
      rw [lose] at no
      obtain ⟨cs, d, tr, sched⟩ := ih sub
        (fun w hw => far w (hw.trans_le (update_le q b w)))
        (fun w => (update_le q b w).trans (cap w)) yes
      exact ⟨cs, d, tr, .outside q b same no sched⟩
    obtain ⟨cut, keep⟩ := local_update sub far cap miss
    have yes := next True
    have no := next False
    rw [cut] at yes
    rw [keep] at no
    obtain ⟨cs, d, tr, sched⟩ := ih (Set.sdiff_subset.trans sub) far cap no
    obtain ⟨c, _, price⟩ := price_of_subset model sel len
      (show s ∩ {w | ask q w} ⊆ extensions p m from Set.inter_subset_left.trans sub)
    exact ⟨c::cs, d, .inr ⟨q, ⟨c, le_rfl, price⟩, tr⟩,
      .inside (fun _ dst h => cheaper model sel len (Set.inter_subset_left.trans sub)
        dst (fun w hw => far w (lt_trans Nat.zero_lt_one hw)) price h yes) sched⟩

private theorem play (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (sub : s ⊆ extensions p m)
    (far : Away n p m v) (cap : ∀ w, v w ≤ 2)
    (q : Q) (yes : Solves ask k ((s ∩ {w | ask q w}) ∪ spillSet v))
    (no : Wins ask k 0 (game (s \ {w | ask q w}) v)) : Wins ask (k+1) 0 (game s v) := by
  have use (r : Q) (miss : ∀ w, 0 < v w → ¬ask r w)
      (pos : Solves ask k ((s ∩ {w | ask r w}) ∪ spillSet v))
      (neg : Wins ask k 0 (game (s \ {w | ask r w}) v)) : Wins ask (k+1) 0 (game s v) := by
    obtain ⟨cut, keep⟩ := local_update sub far cap miss
    apply step r
    intro b
    by_cases h : b
    · rw [eq_true h, cut]
      exact pos
    rw [eq_false h, keep]
    exact neg
  rcases isolate model sel len far q with ⟨b, same⟩ | miss
  case inr => exact use q miss yes no
  by_cases h : b
  · obtain ⟨r, test⟩ := sel p (by omega)
    have hit : s ⊆ {w | ask q w} := fun w hw => (same w (sub hw)).mpr h
    have all : s ⊆ {w | ask r w} := fun w hw =>
      (test w (size len (sub hw))).mpr ((prefix_iff (size rfl (sub hw))).mpr (sub hw))
    apply use r (fun w hw => (test w (far w hw).1).not.mpr
      ((prefix_iff ((far w hw).1.trans len.symm)).not.mpr (far w hw).2))
    · rwa [Set.inter_eq_self_of_subset_left all, ← Set.inter_eq_self_of_subset_left hit]
    rwa [Set.sdiff_eq_empty.mpr all, ← Set.sdiff_eq_empty.mpr hit]
  have eq : s \ {w | ask q w} = s := by
    ext w
    exact ⟨And.left, fun hw => ⟨hw, fun hit => h ((same w (sub hw)).mp hit)⟩⟩
  rw [eq] at no
  exact no.pad (Nat.le_succ _)

theorem Schedule.compose (sched : Schedule ask p m k v cs d)
    (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (sub : s ⊆ extensions p m)
    (far : Away n p m v) (cap : ∀ w, v w ≤ 2) (tr : Trace ask s cs d) :
    Wins ask k 0 (game s v) := by
  induction sched generalizing s with
  | @finish _ v h =>
    rw [Price.zero tr, show game ∅ v = v by funext w; simp [game]]
    exact done h
  | single =>
    have small := Price.one tr
    apply done
    have mem (w) (hw : 0 < game s 0 w) : w ∈ s := by
      by_contra h
      simp [game, h] at hw
    exact fun _ hx _ hy => small (mem _ hx) (mem _ hy)
  | outside q b same lose _ ih =>
    obtain ⟨keep, drop⟩ := outside_update sub far same
    apply step q
    intro a
    by_cases eq : a = b
    · rw [eq, keep]
      exact ih sub (fun w hw => far w (hw.trans_le (update_le q b w)))
        (fun w => (update_le q b w).trans (cap w)) tr
    rw [show a = (¬b) from propext (by tauto), drop]
    exact lose
  | inside accept _ ih =>
    rcases tr with skip | ⟨q, yes, no⟩
    · exact (ih sub far cap skip).pad (Nat.le_succ _)
    exact play model sel len sub far cap q (accept _ (Set.inter_subset_left.trans sub) yes)
      (ih (Set.sdiff_subset.trans sub) far cap no)

/-- The factors separate the two inputs. Only the trace depends on the
truthful support, and only the schedule depends on exterior weights. -/
theorem factor (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (sub : s ⊆ extensions p m)
    (far : Away n p m v) (cap : ∀ w, v w ≤ 2) :
    Wins ask k 0 (game s v) ↔ ∃ cs d, Trace ask s cs d ∧ Schedule ask p m k v cs d := by
  refine ⟨decompose model sel len sub far cap, ?_⟩
  rintro ⟨_, _, tr, sched⟩
  exact sched.compose model sel len sub far cap tr

/-- One truthful test suffices for the universal condition in an inside
slot. Use any realization of the largest permitted demand, available
by HarmonicLiftFrontier.realize. -/
theorem slot_test (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v)
    (sub : s ⊆ extensions p m) (probe : Profile ask s (min c (2^m))) :
    (∀ a ⊆ extensions p m, Price ask a c → Solves ask k (a ∪ spillSet v)) ↔
      Solves ask k (s ∪ spillSet v) := by
  refine ⟨fun h => h s sub ⟨_, min_le_left _ _, probe⟩, ?_⟩
  rintro win a ha ⟨x, hx, px⟩
  obtain ⟨y, hy, py⟩ := price_of_subset model sel len ha
  rw [Profile.unique py px] at hy
  exact cheaper model sel len sub ha (fun w hw => far w (lt_trans Nat.zero_lt_one hw))
    probe ⟨x, le_min hx hy, px⟩ win

theorem Schedule.length_le (sched : Schedule ask p m k v cs d) :
    cs.length ≤ k ∧ d ≤ 1 := by
  induction sched <;> simp_all; omega

/-- One-sided replacement at every budget. Only traces as long as
the budget, with a terminal bound of zero or one, can be observed. -/
theorem replace (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (src : s ⊆ extensions p m) (dst : t ⊆ extensions p m)
    (far : Away n p m v) (cap : ∀ w, v w ≤ 2)
    (lower : ∀ cs : List ℕ, cs.length ≤ k → ∀ d ≤ 1, Trace ask s cs d → Trace ask t cs d)
    (win : Wins ask k 0 (game s v)) : Wins ask k 0 (game t v) := by
  obtain ⟨cs, d, tr, sched⟩ := decompose model sel len src far cap win
  exact sched.compose model sel len dst far cap
    (lower cs sched.length_le.1 d sched.length_le.2 tr)

end Max.HarmonicLiftAdversarial
