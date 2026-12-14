import Max.Heat.HarmonicLiftVacancy

/-!
# Fragmented truthful regions with a one-lie exterior

A probe splitting a truthful prefix can be replaced by a membership check
at height plus one. If the exterior fits in the height and its heavy
leaves fill a smaller truthful game, one local saving inside the prefix
is necessary and sufficient. The vacant leaves need not be adjacent.
-/

namespace Max.HarmonicLiftVacancies

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRobust HarmonicLiftAdaptive
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h k : ℕ} {p : Word}
  {w v : Word → ℕ}

/-- Combine interior weights w with exterior weights v. -/
noncomputable def join (p : Word) (m : ℕ) (w v : Word → ℕ) (x : Word) : ℕ :=
  if x ∈ extensions p m then w x else v x

def Away (n : ℕ) (p : Word) (m : ℕ) (v : Word → ℕ) : Prop :=
  ∀ x, 0 < v x → x.length = n ∧ x ∉ extensions p m

private theorem size (len : p.length + m = n) {x : Word} (hx : x ∈ extensions p m) :
    x.length = n := by
  obtain ⟨u, hu, rfl⟩ := hx
  simp [hu, len]

private theorem child (p : Word) (m : ℕ) (b : Bool) :
    extensions (p ++ [b]) m ⊆ extensions p (m+1) := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨b :: u, by simp [hu], by simp⟩

private theorem children (b : Bool) {x : Word} (hx : x ∈ extensions p (m+1)) :
    x ∈ extensions (p ++ [b]) m ∨ x ∈ extensions (p ++ [!b]) m := by
  obtain ⟨u, hu, rfl⟩ := hx
  cases u with
  | nil => simp at hu
  | cons a v =>
    have hv : v.length = m := by simpa using hu
    rcases show a = b ∨ a = !b by cases a <;> cases b <;> decide with rfl | eq
    · exact .inl ⟨v, hv, by simp⟩
    exact .inr ⟨v, hv, by simp [eq]⟩

private theorem test (sel : Selects ask n) (len : p.length + m = n) :
    ∃ q, ∀ x : Word, x.length = n → (ask q x ↔ x ∈ extensions p m) := by
  obtain ⟨q, tq⟩ := sel p (by omega)
  exact ⟨q, fun x hx => (tq x hx).trans (prefix_iff (hx.trans len.symm))⟩

private theorem cross (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (q : Q) {x y z : Word}
    (hx : x ∈ extensions p m) (hy : y ∈ extensions p m)
    (lz : z.length = n) (out : z ∉ extensions p m) (hit : ask q x) (other : ask q z) :
    ask q y := by
  obtain ⟨u, tu⟩ := test sel len
  have lx := size len hx
  have ly := size len hy
  exact HarmonicLiftParity.laminar model u q x (mem_words.mpr lx) y (mem_words.mpr ly)
    z (mem_words.mpr lz) ((tu x lx).mpr hx) ((tu y ly).mpr hy) hit other
    (fun h => out ((tu z lz).mp h))

/-- A nonconstant probe misses a child and the entire exterior. -/
private theorem geometry (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (q : Q) :
    (∃ b : Prop, ∀ x ∈ extensions p m, ask q x = b) ∨
    (∃ d, m = d+1 ∧ ∃ a : Bool, (∀ x ∈ extensions (p ++ [a]) d, ¬ask q x) ∧
      ∀ x : Word, x.length = n → x ∉ extensions p m → ¬ask q x) := by
  by_cases hit : ∃ x ∈ extensions p m, ask q x
  case neg => exact .inl ⟨False, fun x hx => eq_false fun h => hit ⟨x, hx, h⟩⟩
  by_cases miss : ∃ y ∈ extensions p m, ¬ask q y
  case neg => exact .inl ⟨True, fun x hx => eq_true (by by_contra h; exact miss ⟨x, hx, h⟩)⟩
  obtain ⟨x, hx, yes⟩ := hit
  obtain ⟨y, hy, no⟩ := miss
  have outside (z : Word) (lz : z.length = n) (out : z ∉ extensions p m) : ¬ask q z :=
    fun h => no (cross model sel len q hx hy lz out yes h)
  cases m with
  | zero =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    simp [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hv] at no yes
    exact (no yes).elim
  | succ d =>
    right
    obtain ⟨a, ya⟩ : ∃ a : Bool, y ∈ extensions (p ++ [a]) d := by
      rcases children true hy with h | h
      · exact ⟨_, h⟩
      exact ⟨_, h⟩
    by_cases inner : ∃ z ∈ extensions (p ++ [a]) d, ask q z
    · obtain ⟨z, hz, pos⟩ := inner
      refine ⟨d, rfl, !a, ?_, outside⟩
      intro l hl hlq
      have dis : l ∉ extensions (p ++ [a]) d := by
        obtain ⟨u, _, rfl⟩ := hl
        rintro ⟨t, _, eq⟩
        cases a <;> simp at eq
      exact no (cross model sel (by simp; omega : (p ++ [a]).length + d = n) q hz ya
        (size len (child _ _ _ hl)) dis pos hlq)
    exact ⟨d, rfl, a, fun l hl h => inner ⟨l, hl, h⟩, outside⟩

private theorem Away.child' (far : Away n p (m+1) v) (a : Bool) :
    Away n (p ++ [a]) m v :=
  fun x hx => ⟨(far x hx).1, fun h => (far x hx).2 (child _ _ _ h)⟩

private theorem Away.sub (far : Away n p m v) : v ≤ join p m w v := by
  intro x
  by_cases hx : 0 < v x
  · simp [join, (far x hx).2]
  exact le_trans (le_of_not_gt hx) (Nat.zero_le _)

private theorem restrict (far : Away n p (m+1) v) {q : Q} {a : Bool}
    (miss : ∀ x ∈ extensions (p ++ [a]) m, ¬ask q x)
    (out : ∀ x : Word, x.length = n → x ∉ extensions p (m+1) → ¬ask q x) :
    join (p ++ [a]) m w v ≤ update ask (join p (m+1) w v) q False := by
  intro x
  by_cases hx : x ∈ extensions (p ++ [a]) m
  · simp [join, hx, child _ _ _ hx, update, miss x hx]
  by_cases hv : 0 < v x
  · obtain ⟨lx, away⟩ := far x hv
    simp [join, hx, away, update, out x lx away]
  simp [join, hx, Nat.eq_zero_of_not_pos hv]

/-- Ask for the other child. A no keeps the exterior with the selected child. -/
private theorem extend (sel : Selects ask n) (len : p.length + (m+1) = n)
    (far : Away n p (m+1) v) (truth : ∀ x ∈ extensions p (m+1), w x ≤ 1)
    (cap : ∀ x, v x ≤ 1) (a : Bool) (win : Wins ask m 0 (join (p ++ [a]) m w v)) :
    Wins ask (m+1) 0 (join p (m+1) w v) := by
  have side : (p ++ [!a]).length + m = n := by simp; omega
  obtain ⟨q, tq⟩ := test sel side
  apply step q
  intro b
  have bound (x) : join p (m+1) w v x ≤ 1 := by
    unfold join
    split
    · exact truth x ‹_›
    exact cap x
  have keep (x) (hx : 0 < update ask (join p (m+1) w v) q b x) :
      ask q x = b ∧ 0 < join p (m+1) w v x := by
    have := bound x
    unfold update at hx
    split at hx <;> first | exact ⟨by assumption, hx⟩ | omega
  by_cases yes : b
  · refine HarmonicLiftOneLie.clean sel side (fun x => (update_le _ _ x).trans (bound x)) ?_
    intro x hx
    obtain ⟨same, pos⟩ := keep x hx
    have lx : x.length = n := by
      unfold join at pos
      split at pos
      · exact size len ‹_›
      exact (far x pos).1
    exact (tq x lx).mp (same.mpr yes)
  apply win.weaken
  intro x
  by_cases pos : 0 < update ask (join p (m+1) w v) q b x
  case neg => exact le_trans (le_of_not_gt pos) (Nat.zero_le _)
  refine (update_le _ _ x).trans ?_
  by_cases mem : x ∈ extensions p (m+1)
  · have left := (children a mem).resolve_right fun hit =>
      yes ((keep x pos).1.mp ((tq x (size len mem)).mpr hit))
    simp [join, mem, left]
  simp [join, mem, show x ∉ extensions (p ++ [a]) m from fun h => mem (child _ _ _ h)]

/-- The acceptance branch of a membership check is unavoidable at height plus one. -/
theorem spill (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 2)
    (win : Wins ask (m+1) 0 (join p m w v)) :
    Wins ask m 0 (join p m w (fun x => v x - 1)) := by
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rcases win with stop | ⟨q, _, next⟩
    · apply (done (k := m) stop).weaken
      intro x
      by_cases hx : x ∈ extensions p m <;> simp [join, hx]
    rcases geometry model sel len q with ⟨b, same⟩ | ⟨d, rfl, a, miss, out⟩
    · apply (next b).weaken
      intro x
      by_cases hx : x ∈ extensions p m
      · simp [join, hx, update, same x hx]
      simp only [join, if_neg hx, update]
      split <;> omega
    apply extend sel len (fun x hx => far x (by omega)) truth
      (fun x => by have := cap x; omega) a
    exact ih d (by omega) (by simp; omega) (far.child' a)
      (fun x hx => truth x (child _ _ _ hx)) ((next False).weaken (restrict far miss out))

private theorem check (far : Away n p m v) (len : p.length + m = n)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (rest : Wins ask k 0 v)
    (accept : Wins ask k 0 (join p m w (fun x => v x - 1))) {q : Q}
    (tq : ∀ x : Word, x.length = n → (ask q x ↔ x ∈ extensions p m)) :
    ∀ b, Wins ask k 0 (update ask (join p m w v) q b) := by
  intro b
  by_cases yes : b
  · apply accept.weaken
    intro x
    by_cases hx : x ∈ extensions p m
    · simpa [join, hx] using (update_le (ask := ask) (w := join p m w v) q b x)
    by_cases hv : 0 < v x
    · have no := (tq x (far x hv).1).not.mpr hx
      simp [update, no, yes, join, hx]
    simp [update, join, hx, Nat.eq_zero_of_not_pos hv]
  apply rest.weaken
  intro x
  by_cases hx : x ∈ extensions p m
  · have hit := (tq x (size len hx)).mpr hx
    have := truth x hx
    simp [update, hit, yes, join, hx]
    omega
  simpa [join, hx] using (update_le (ask := ask) (w := join p m w v) q b x)

/-- If the outside game itself fits, checking the whole prefix is optimal at this budget. -/
theorem membership (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 2)
    (rest : Wins ask m 0 v) :
    Wins ask (m+1) 0 (join p m w v) ↔ Wins ask m 0 (join p m w (fun x => v x - 1)) := by
  refine ⟨spill model sel len far truth cap, ?_⟩
  intro accept
  obtain ⟨q, tq⟩ := test sel len
  exact step q (check far len truth rest accept tq)

/-- Without an exterior budget assumption the first probe may be taken
constant on the entire prefix. It may still split the exterior. -/
theorem first_move (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 2)
    (win : Wins ask (m+1) 0 (join p m w v)) :
    ∃ q, (∃ b : Prop, ∀ x ∈ extensions p m, ask q x = b) ∧
      ∀ b, Wins ask m 0 (update ask (join p m w v) q b) := by
  obtain ⟨q, tq⟩ := test sel len
  have const : ∃ b : Prop, ∀ x ∈ extensions p m, ask q x = b :=
    ⟨True, fun x hx => eq_true ((tq x (size len hx)).mpr hx)⟩
  have accept := spill model sel len far truth cap win
  rcases win with stop | ⟨r, _, next⟩
  · exact ⟨q, const, fun b => (done stop).weaken (update_le q b)⟩
  rcases geometry model sel len r with same | ⟨d, rfl, a, miss, out⟩
  · exact ⟨r, same, next⟩
  have rest : Wins ask (d+1) 0 v :=
    ((next False).weaken (restrict far miss out)).weaken (far.child' a).sub
  exact ⟨q, const, check far len truth rest accept tq⟩

/-- A path to an empty height-h region or a taller region saving one probe. -/
inductive Room (ask : Q → Word → Prop) (h : ℕ) (w : Word → ℕ) : Word → ℕ → Prop
  | empty {p : Word} : (∀ x ∈ extensions p h, w x = 0) → Room ask h w p h
  | save {p : Word} {d : ℕ} : h ≤ d → Wins ask d 0 (join p (d+1) w 0) → Room ask h w p (d+1)
  | descend {p : Word} {d : ℕ} (a : Bool) : Room ask h w (p ++ [a]) d → Room ask h w p (d+1)

/-- Route an exterior truthful strategy down the path, then separate it
from the local game. -/
theorem Room.fill (room : Room ask h w p m) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 1)
    (rest : Wins ask h 0 v) : Wins ask m 0 (join p m w v) := by
  induction room with
  | @empty p empty =>
    apply rest.weaken
    intro x
    by_cases hx : x ∈ extensions p h
    · simp [join, hx, empty x hx]
    simp [join, hx]
  | @save p d le win =>
    obtain ⟨q, tq⟩ := test sel len
    have accept : Wins ask d 0 (join p (d+1) w (fun x => v x - 1)) := by
      have eq : (fun x => v x - 1) = (0 : Word → ℕ) :=
        funext fun x => Nat.sub_eq_zero_of_le (cap x)
      rwa [eq]
    exact step q (check far len truth (rest.pad le) accept tq)
  | @descend p d a _ ih =>
    exact extend sel len far truth cap a
      (ih (by simp; omega) (far.child' a) (fun x hx => truth x (child _ _ _ hx)))

/-- At saturation an extra live candidate cannot fit. -/
private theorem full (win : Wins ask m 0 w) {f : Finset Word} (num : f.card = 2^m)
    (live : ∀ x ∈ f, 0 < w x) (z : Word) (hz : 0 < w z) : z ∈ f := by
  by_contra out
  have count := TreeLies.count win (insert z f) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hz
    exact live _ h)
  rw [Finset.card_insert_of_notMem out] at count
  omega

/-- Follow an untouched child until the strategy saves one local probe.
At height h the exterior already fills every transcript. -/
theorem room_of_win (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v) {f : Finset Word}
    (num : f.card = 2^h) (live : ∀ x ∈ f, 0 < v x)
    (win : Wins ask m 0 (join p m w v)) : Room ask h w p m := by
  have le : h ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (num ▸ TreeLies.count (win.weaken far.sub) f live)
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases eq : h = m
    · subst m
      apply Room.empty
      intro x hx
      by_contra! nz
      have sub : v ≤ join p h w v := far.sub
      have mem := full win num (fun y hy => (live y hy).trans_le (sub y)) x
        (by simpa [join, hx] using Nat.pos_of_ne_zero nz)
      exact (far x (live x mem)).2 hx
    cases m with
    | zero => omega
    | succ m =>
      rcases win with stop | ⟨q, _, next⟩
      · apply Room.save (by omega)
        apply (done stop).weaken
        intro x
        by_cases hx : x ∈ extensions p (m+1) <;> simp [join, hx]
      rcases geometry model sel len q with ⟨b, same⟩ | ⟨d, e, a, miss, out⟩
      · apply Room.save (by omega)
        apply (next b).weaken
        intro x
        by_cases hx : x ∈ extensions p (m+1)
        · simp [join, hx, update, same x hx]
        simp [join, hx]
      obtain rfl := Nat.succ.inj e
      apply Room.descend a
      apply ih m (by omega) (by simp; omega) (far.child' a)
        ((next False).weaken (restrict far miss out)) (by omega)

/-- Exactly 2^h exterior candidates can spend a lie and their truthful
game fits in h. Only the interior saving and the exterior budget matter. -/
theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 2)
    (rest : Wins ask m 0 v) {f : Finset Word} (num : f.card = 2^h)
    (heavy : ∀ x ∈ f, 1 < v x) (fit : Wins ask h 0 (fun x => v x - 1)) :
    Wins ask (m+1) 0 (join p m w v) ↔ Room ask h w p m := by
  rw [membership model sel len far truth cap rest]
  have away : Away n p m (fun x => v x - 1) := fun x hx => far x (hx.trans_le (Nat.sub_le _ _))
  exact ⟨room_of_win model sel len away num (fun x hx => by have := heavy x hx; omega),
    fun r => r.fill sel len away truth (fun x => by have := cap x; omega) fit⟩

private theorem full_truth (win : Wins ask m 0 w) (pos : 0 < m)
    {g : Finset Word} (num : g.card = 2^m) (live : ∀ x ∈ g, 0 < w x) :
    ∀ z, w z ≤ 1 := by
  cases m with
  | zero => omega
  | succ m =>
    rcases win with stop | ⟨q, _, next⟩
    · have small : g.card ≤ 1 := Finset.card_le_one_iff.mpr fun hx hy =>
        stop (live _ hx) (live _ hy)
      exact ((Nat.one_lt_pow pos.ne' (by decide : 1 < 2)).not_ge (num ▸ small)).elim
    have keep (b : Prop) (x) (hx : x ∈ g.filter fun x => ask q x = b) :
        0 < update ask w q b x := by
      obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hx
      rw [update, if_pos eq]
      exact live x mem
    have sat (b : Prop) : (g.filter fun x => ask q x = b).card = 2^m := by
      have a := TreeLies.count (next True) _ (keep True)
      have c := TreeLies.count (next False) _ (keep False)
      simp only [eq_iff_iff, iff_true, iff_false] at a c
      have eq := g.card_filter_add_card_filter_not (fun x => ask q x)
      rw [num, Nat.pow_succ] at eq
      by_cases hb : b
      · simp [hb]; omega
      simp [hb]; omega
    intro z
    by_contra! high
    have hit (b : Prop) : ask q z = b := by
      have mem := full (next b) (sat b) (keep b) z (by unfold update; split <;> omega)
      exact (Finset.mem_filter.mp mem).2
    exact iff_not_self (hit (¬ask q z)).to_iff

/-- When the spill fills the prefix, every exterior candidate must
answer against the prefix on a constant first probe. -/
theorem saturated_exterior (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (pos : 0 < m) (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 2)
    {g : Finset Word} (num : g.card = 2^m)
    (live : ∀ x ∈ g, 0 < join p m w (fun x => v x - 1) x)
    (win : Wins ask (m+1) 0 (join p m w v)) : Wins ask m 0 v := by
  obtain ⟨q, ⟨b, same⟩, next⟩ := first_move model sel len far truth cap win
  have keep (x) (hx : x ∈ g) : 0 < update ask (join p m w v) q b x := by
    have h := live x hx
    by_cases mem : x ∈ extensions p m
    · simpa [update, same x mem, join, mem] using (show 0 < w x by simpa [join, mem] using h)
    simp only [join, if_neg mem] at h
    simp only [update, join, if_neg mem]
    split <;> omega
  apply (next (¬b)).weaken
  intro x
  by_cases hx : 0 < v x
  case neg => exact le_trans (le_of_not_gt hx) (Nat.zero_le _)
  have out := (far x hx).2
  have diff : ask q x ≠ b := by
    intro eq
    have px : update ask (join p m w v) q b x = v x := by simp [update, eq, join, out]
    have bound := full_truth (next b) pos num keep x
    have mem := full (next b) num keep x (by omega)
    have high := live x mem
    simp only [join, if_neg out] at high
    omega
  have other : ask q x = (¬b) := by apply propext; tauto
  simp [update, other, join, out]

/-- At equal numbers of vacancies and heavy leaves, the exterior budget
is a conclusion of the test. The geometry of the vacancies still matters. -/
theorem saturated_budget (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (pos : 0 < m) (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 2)
    {g : Finset Word} (size : g.card = 2^m)
    (live : ∀ x ∈ g, 0 < join p m w (fun x => v x - 1) x)
    {f : Finset Word} (num : f.card = 2^h)
    (heavy : ∀ x ∈ f, 1 < v x) (fit : Wins ask h 0 (fun x => v x - 1)) :
    Wins ask (m+1) 0 (join p m w v) ↔ Wins ask m 0 v ∧ Room ask h w p m := by
  constructor
  · intro win
    have rest := saturated_exterior model sel len pos far truth cap size live win
    exact ⟨rest, (exact_budget model sel len far truth cap rest num heavy fit).mp win⟩
  rintro ⟨rest, room⟩
  exact (exact_budget model sel len far truth cap rest num heavy fit).mpr room

end Max.HarmonicLiftVacancies
