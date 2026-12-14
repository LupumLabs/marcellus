import Max.Heat.PrefixHistoryReplay

/-!
# A three-error residual where checking the fresh leaf costs an extra probe

Starting from all five-bit words with three errors, accept 0, 00000,
00000. The fresh leaf still has weight four. Its fifteen neighbors
under 0 have weight two, and the other half is truthful.

The only optimal opening tests 00. Both replies then cost exactly
eight. Every other opening, including the fresh check, costs ten
in total. Each visible erasure adds one to all these budgets.

The kernel replays both policies and refutations on a compressed
history. The opening classification also covers silent probes.
-/

namespace Max.HarmonicLiftThree

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftDesign HarmonicLiftAdaptive
open PrefixHistory

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {k u : ℕ} {w : Word → ℕ}

def fresh : Word := [false,false,false,false,false]

def state (x : Word) : ℕ :=
  if x.length = 5 then
    if x = fresh then 4 else if x.take 1 = [false] then 2 else 1
  else 0

/-- The test is specified only on the physical candidate space. -/
def Tests (ask : Q → Word → Prop) (q : Q) (p : Word) : Prop :=
  ∀ x : Word, x.length = 5 → (ask q x ↔ x.take p.length = p)

theorem reachable {a b : Q} (half : Tests ask a [false]) (leaf : Tests ask b fresh) :
    update ask (update ask (update ask (initial {x : Word | x.length = 5} 3) a True)
      b True) b True = state := by
  funext x
  by_cases len : x.length = 5
  · have eq : x.take fresh.length = x := List.take_of_length_le len.le
    by_cases f : x = fresh
    · subst x
      have l : ask b fresh := (leaf _ len).mpr eq
      have h : ask a fresh := (half _ len).mpr rfl
      simp [update, initial, state, l, h, len]
    by_cases h : x.take 1 = [false] <;>
      simp [update, initial, state, half _ len, leaf _ len, eq, len, f, h]
  simp [update, initial, state, len]

private def history : Trie 5 :=
  (((Trie.uniform 4).reply [false] true).reply fresh true).reply fresh true

private theorem weight_history : history.weight = state := by
  have test (p : Word) : Tests HarmonicLiftOrbit.cut p p := fun x _ => by
    rw [HarmonicLiftOrbit.cut, List.prefix_iff_eq_take, eq_comm]
  have h := reachable (test [false]) (test fresh)
  have init : (Trie.uniform 4 : Trie 5).weight = initial {x : Word | x.length = 5} 3 := by
    funext x
    simp [Trie.weight, initial]
  have reply (s : Trie 5) (p : Word) :
      update HarmonicLiftOrbit.cut s.weight p True = (s.reply p true).weight := by
    rw [show True = (true = true) by simp]
    exact s.physical (fun _ _ => Iff.rfl) true
  rwa [← init, reply, reply, reply] at h

private theorem update_eq {p : Word} {q : Q} (test : Tests ask q p) (b : Bool) :
    update ask state q (b = true) = (history.reply p b).weight := by
  rw [← weight_history]
  exact history.physical (fun x hx => by rw [test x hx, List.prefix_iff_eq_take, eq_comm]) b

private def bits (s : String) : Word := s.toList.map (· == '1')

section Upper

/-- On rejection, probe the sibling quarter. -/
private def rejected : Policy :=
  .query (bits "01")
    (.query fresh (.mixed [] fresh) .stop)
    (.query (bits "010")
      (.query (bits "011")
        (.mixed (bits "0") fresh)
        (.query (bits "0110")
          (.query (bits "0111")
            (.query (bits "00") (.truthful (bits "011")) .stop)
            (.mixed (bits "0111") (bits "0111")))
          (.mixed (bits "011") (bits "0110"))))
      (.mixed (bits "0") (bits "010")))

/-- On acceptance the fresh check becomes affordable. -/
private def accepted : Policy :=
  .query fresh
    (.query (bits "000")
      (.query (bits "001") (.mixed (bits "0") fresh) (.mixed (bits "00") (bits "001")))
      (.query fresh (.mixed (bits "00") (bits "000"))
        (.query fresh (.mixed (bits "000") fresh) .stop)))
    (.query fresh (.query fresh (.mixed (bits "00") fresh) .stop) .stop)

theorem quarter_wins (sel : Selects ask 5) {q : Q} (test : Tests ask q [false,false]) :
    ∀ b, Wins ask 8 0 (update ask state q b) := by
  rw [← weight_history]
  apply Policy.replies (p := [false,false]) (fun x hx => by
    rw [test x hx, List.prefix_iff_eq_take, eq_comm])
  · exact Policy.sound (plan := rejected) sel (by decide +kernel)
  exact Policy.sound (plan := accepted) sel (by decide +kernel)

theorem sufficient (sel : Selects ask 5) : Wins ask 9 0 state := by
  obtain ⟨q, test⟩ := sel [false,false] (by decide)
  exact step q (quarter_wins sel test)

end Upper

section Lower

private theorem cover (model : Represented ask 5) (q : Q) : ∃ p, Tests ask q p := by
  by_cases hit : (positive ask 5 q).Nonempty
  · obtain ⟨p, _, eq⟩ := positive_eq_region model q hit
    refine ⟨p, fun x hx => ?_⟩
    simpa [positive, PrefixDesign.Design.region, hx] using Set.ext_iff.mp eq x
  refine ⟨false :: fresh, fun x hx => ?_⟩
  have no : ¬ ask q x := fun yes => hit ⟨x, hx, yes⟩
  simp only [no, false_iff]
  intro eq
  have bad := congrArg List.length eq
  simp [hx, fresh] at bad

private def no (p : String) (t : Refutation := .over) : Word × Bool × Refutation := (bits p,false,t)

private def yes (p : String) (t : Refutation := .over) : Word × Bool × Refutation := (bits p,true,t)

-- In these certificates omitted subtrees close by the transcript bound.
-- For instance, after accepting 00 with seven probes left, accepting
-- 000 overloads the six-probe budget, as does rejecting either child
-- of 000 or any of the three maximal disjoint prefixes.
private def quarter : Refutation :=
  .split [no "0000", no "0001", yes "000", no "001", no "01", no "1"]

private def right : Refutation := .split [no "0", no "10", no "11", yes "1"]

private def left : Refutation := .split [no "000", no "001", yes "00", no "01", no "1"]

private def sibling : Refutation := .split [no "00", no "010", no "011", yes "01", no "1"]

private def pair : Refutation := .split [no "000", no "0010", no "0011", yes "001", no "01", no "1"]

private def opposite : Refutation :=
  .split [no "00", no "010", no "011", yes "01" sibling, no "1"]

private def single : Refutation :=
  .split [no "0000", no "0001", yes "000"
    (.split [no "00000", no "00001", yes "0000", no "0001", no "001", no "01", no "1"]),
    no "001", no "01", no "1"]

private def shared : Refutation :=
  .split [
    no "000" (.split [no "000", no "001", yes "00" pair, no "01", no "1"]),
    no "001" (.split [no "00" right, no "01", yes "0" left, no "1" left]),
    yes "00" (.split [no "000" pair, no "0010", no "0011", yes "001" pair, no "01", no "1"]),
    no "01", no "1" (.split [no "000", no "001" left, yes "00", no "01", no "1"])]

private def isolated : Refutation :=
  let rest := Refutation.split [no "00", no "01" right, yes "0", no "1"]
  .split [no "00", no "010" rest, no "011" rest, yes "01"
    (.split [no "00",
      no "010" (.split [no "00", no "010", no "0110", no "0111", yes "011", no "1"]),
      no "011" (.split [no "00", no "0100", no "0101", yes "010", no "011", no "1"]),
      yes "01", no "1"]), no "1"]

private def eight : Refutation :=
  .split [no "000", no "001", yes "00" quarter, no "01", no "1"]

private theorem deep_fails (model : Represented ask 5) :
    ¬ Wins ask 8 0 (history.reply [false,false,false] false).weight :=
  Refutation.sound model (t := .split [no "00" isolated, no "01" shared, yes "0" sibling, no "1" sibling])
    (by decide +kernel)

private theorem other_fails (model : Represented ask 5) :
    ¬ Wins ask 8 0 (history.reply [false,false,true] false).weight :=
  Refutation.sound model (t := .split [no "00" opposite, no "01" single, yes "0", no "1"])
    (by decide +kernel)

private theorem sibling_fails (model : Represented ask 5) :
    ¬ Wins ask 8 0 (history.reply [false,true] false).weight :=
  Refutation.sound model (t := .split [no "000" shared, no "001" single, yes "00" quarter, no "01",
    no "1" quarter]) (by decide +kernel)

private theorem half_fails (model : Represented ask 5) :
    ¬ Wins ask 8 0 (history.reply [true] false).weight :=
  Refutation.sound model (t := .split [no "000" sibling, no "001", yes "00" quarter, no "01" quarter,
    no "1"]) (by decide +kernel)

/-- The negative replies for 000, 001, 01 and 1 cover every strict
descendant of 00 and every disjoint prefix. Accepting 0 is equivalent
to rejecting 1, so this also excludes the ancestors of 00. -/
private theorem forced_quarter (model : Represented ask 5) {q : Q}
    (both : ∀ b, Wins ask 8 0 (update ask state q b)) : Tests ask q [false,false] := by
  obtain ⟨p,test⟩ := cover model q
  have choices : ∀ p : Word, p = [false,false] ∨ Covers p false [false,false,false] ∨
      Covers p false [false,false,true] ∨ Covers p false [false,true] ∨
      Covers p false [true] ∨ Covers p true [false] := by
    rintro (_ | ⟨(_ | _), _ | ⟨(_ | _), _ | ⟨(_ | _), tail⟩⟩⟩) <;>
      simp [Covers]
  have more {r : Word} {b : Bool} (h : Covers p b r) : Wins ask 8 0 (history.reply r b).weight := by
    have win := both (b = true)
    rw [update_eq test] at win
    exact win.weaken (PrefixHistory.weaken h)
  rcases choices p with rfl | h | h | h | h | h
  · exact test
  · exact (deep_fails model (more h)).elim
  · exact (other_fails model (more h)).elim
  · exact (sibling_fails model (more h)).elim
  · exact (half_fails model (more h)).elim
  have eq : (history.reply [false] true).weight = (history.reply [true] false).weight := by
    funext x
    rw [Trie.weight_reply, Trie.weight_reply]
    cases x with
    | nil => rfl
    | cons b t => cases b <;> rfl
  exact (half_fails model (eq ▸ more h)).elim

end Lower

theorem exact_budget (model : Represented ask 5) (sel : Selects ask 5) :
    Wins ask k u state ↔ 9+u ≤ k := by
  rw [← weight_history]
  exact PrefixHistory.exact_budget (k := 8) (plan := .query [false,false] rejected accepted)
    (t := eight) model sel (by decide +kernel) (by decide +kernel) k u

/-- Both replies to the optimal opening have the same exact cost. -/
theorem quarter_budget (model : Represented ask 5) (sel : Selects ask 5)
    {q : Q} (test : Tests ask q [false,false]) (b : Prop) :
    Wins ask k u (update ask state q b) ↔ 8+u ≤ k := by
  apply Wins.price (k := 7) (quarter_wins sel test b)
  by_cases h : b
  · rw [eq_true h, show True = (true = true) by simp, update_eq test]
    exact Refutation.sound model (t := quarter) (by decide +kernel)
  rw [eq_false h, show False = (false = true) by simp, update_eq test]
  exact Refutation.sound model (t := opposite) (by decide +kernel)

/-- Rejection of the fresh leaf preserves the full optimal cost.
In particular even an unrestricted continuation cannot repair this opening. -/
theorem fresh_rejection_budget (model : Represented ask 5) (sel : Selects ask 5)
    {q : Q} (test : Tests ask q fresh) :
    Wins ask k u (update ask state q False) ↔ 9+u ≤ k := by
  apply Wins.price (k := 8) ((sufficient sel).weaken (update_le _ _))
  rw [show False = (false = true) by simp, update_eq test]
  exact fun win => deep_fails model
    (win.weaken (PrefixHistory.weaken (by decide : Covers fresh false [false,false,false])))

/-- Fix the initial physical probe. The remaining budget k excludes this
probe. All continuations, including the one after erasure, are unrestricted. -/
def Opens (ask : Q → Word → Prop) (q : Q) (k u : ℕ) : Prop :=
  (0 < u → Wins ask k (u-1) state) ∧ ∀ b, Wins ask k u (update ask state q b)

/-- Exactly the probes selecting 00 attain the optimum. Every other
opening costs one extra step, independently of the erasure budget. -/
theorem opening_budget (model : Represented ask 5) (sel : Selects ask 5) (q : Q) :
    Opens ask q k u ↔ 9+u ≤ k ∨ (Tests ask q [false,false] ∧ 8+u ≤ k) := by
  constructor
  · intro h
    have cost := (exact_budget model sel).mp (show Wins ask (k+1) u state from .inr ⟨q,h⟩)
    by_cases enough : 9+u ≤ k
    · exact .inl enough
    refine .inr ⟨forced_quarter model ?_, by omega⟩
    intro b
    by_cases stop : Done (update ask state q b)
    · exact done stop
    exact ((h.2 b).strip stop).2.pad (by omega)
  rintro (le | ⟨test,le⟩)
  · exact ⟨fun _ => (exact_budget model sel).mpr (by omega),
      fun _ => ((exact_budget model sel).mpr le).weaken (update_le _ _)⟩
  exact ⟨fun _ => (exact_budget model sel).mpr (by omega),
    fun b => (quarter_budget model sel test b).mpr le⟩

end Max.HarmonicLiftThree
