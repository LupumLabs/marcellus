import Max.Heat.PrefixHistoryGreedy
import Max.Heat.PrefixHistorySplit

/-! # Tests of whole-state transport and competing summaries -/

namespace Max.PrefixHistory

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit

set_option autoImplicit false

namespace Embeds

private def move : Word → Word
  | _ :: b :: r => b :: false :: r
  | x => x

private def route : Word → Split
  | [] => ⟨[], false⟩
  | [b] => ⟨[false,b], false⟩
  | b :: _ :: r => ⟨false :: b :: r, false⟩

private def block : List Word :=
  [[false,false,false], [false,false,true], [false,true,false], [false,true,true]]

/-- The four heavy words of one physical block fit only by straddling
the two reference halves. Neither half has four heavy candidates. -/
theorem dispersed :
    let a : Trie 3 := ((Trie.uniform 2).reply [false] true).reply [false] true
    let b : Trie 3 := ((Trie.uniform 2).reply [false,true] false).reply [true,true] false
    Embeds a b move ∧ b.weight [false,true,false] = 1 ∧ b.weight [true,true,false] = 1 := by
  intro a b
  exact ⟨(checked (a := a) (b := b) (f := move) (xs := block) (route := route)
    (by decide +kernel)).embedding, rfl, rfl⟩

-- The cardinality alone would allow replacing an omitted word with a duplicate.
example : let a : Trie 3 := .fork (.uniform 2) (.uniform 0)
    check a a block id (fun q => ⟨q,false⟩) = true ∧
    check a a (block.drop 1) id (fun q => ⟨q,false⟩) = false ∧
    check a a (block.set 0 [false,false,true]) id (fun q => ⟨q,false⟩) = false ∧
    check a a block (fun _ => [false,false,false]) (fun _ => ⟨[],false⟩) = false := by
  decide +kernel

/-- Swapping the two local singleton tests charges the exterior survivor. -/
theorem exterior :
    let a : Trie 2 := (Trie.uniform 1).reply [true,true] false
    let s : Split := ⟨[false,true],true⟩
    s.matches [false,false] [false,false] [false,false] ∧
    s.matches [false,false] [false,true] [false,true] ∧
    ¬s.matches [false,false] [true,false] [true,false] ∧
    (a.reply [false,false] false).volume 0 = 2 ∧
    (a.reply s.probe true).volume 0 = 1 := by decide +kernel

/-- Rematching can transport every budget without any fixed injection. -/
theorem strict :
    let a := Trie.two 2 2
    let b := Trie.two 3 1
    (∀ h, Rematch h a b) ∧ ¬∃ f, Embeds a b f := by
  intro a b
  refine ⟨fun h => (Rematch.constant_required h).1.mono (Nat.le_succ _), ?_⟩
  rintro ⟨f, ab⟩
  obtain ⟨s, _, same⟩ := ab.pull [false]
  apply (Rematch.constant_required 0).2 s.probe (· ^^ s.flip)
    (fun r => (ab.reply same r).rematch 0)
  exact fun r => ⟨r ^^ s.flip, by simp⟩

end Embeds

private def adjacent : Trie 3 := (Trie.uniform 2).reply [true,true] true

private def separated : Trie 3 :=
  .fork (.uniform 1) (.fork (.fork (.uniform 1) (.uniform 2)) (.fork (.uniform 1) (.uniform 2)))

private def isolate (p : Word) : Policy := .query p (.truthful [true]) .stop

/-- Move one heavy word from 110 to 101. Even the full weight histogram
and tight transcript demand at four questions miss the extra question. -/
theorem geometry_gap {Q : Type*} {ask : Q → Word → Prop}
    (model : Represented ask 3) (sel : Selects ask 3) (k u : ℕ) :
    adjacent.volume 4 = 16 ∧ separated.volume 4 = 16 ∧
    (Wins ask k u adjacent.weight ↔ 4+u ≤ k) ∧
    (Wins ask k u separated.weight ↔ 5+u ≤ k) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact exact_budget model sel (k := 3)
      (plan := .query [true,true] (.truthful []) (.mixed [true,true] [true,true]))
      (t := .over) (by decide +kernel) (by decide +kernel) k u
  exact exact_budget model sel (k := 4)
    (plan := .query [true] (.truthful [])
      (.query [true,false] (isolate [true,true,true]) (isolate [true,false,true])))
    (t := (Refutation.greedy? (fun _ => 0) 4 separated).getD .over)
    (by decide +kernel) (by decide +kernel) k u

end Max.PrefixHistory
