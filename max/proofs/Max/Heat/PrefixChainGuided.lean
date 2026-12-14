import Max.Heat.PrefixChainCheck

/-! # Shared proofs for larger nested prefix plans

Search at elaboration time for a probe at each state. Construct proofs
only for the states reached by the selected probes. The kernel checks
the resulting applications of the plan constructors and padding, so
these upper bounds do not depend on the search being optimal. -/

namespace Max.PrefixChain

open Lean

set_option autoImplicit false

private theorem finish (size : ℕ) : Plan (List.replicate size 0) 0 :=
  .stop fun _ h => List.eq_of_mem_replicate h

private theorem pad (hs : List ℕ) (k d : ℕ) (p : Plan hs k) : Plan hs (k+d) :=
  p.pad (Nat.le_add_right _ _)

private abbrev Scores := Std.HashMap (List ℕ) (ℕ × Bool)

-- With nondecreasing heights, each reply decreases the sum of the
-- heights plus the length, except when confirmation repeats the state.
-- Skip that probe. Cache the budget and whether to split, breaking
-- ties in favor of confirmation to keep the proof small. Limit the gap
-- to the second height to two, or three when all older layers coincide.
-- These search restrictions are only used to find upper bounds.
private def score : ℕ → List ℕ → StateM Scores ℕ
  | 0, _ | _, [] => pure 0
  | fuel+1, h :: hs => do
    let s := h :: hs
    if let some (k, _) := (← get)[s]? then return k
    if s.all (· == 0) then return 0
    let init := s.dropLast
    let confirm := h :: init
    let mut best := fuel+1
    if confirm != s then
      best := max (← score fuel hs) (← score fuel confirm)
    let mut split := false
    let room := match hs with
      | [] => true
      | x :: xs => x < h+2 || (x == h+2 && xs.all (· == x))
    if h > 0 && room then
      let no ← score fuel ((h-1) :: hs)
      if no < best then
        let yes ← score fuel ((h-1) :: init)
        if yes < best then
          best := max no yes
          split := true
    modify (·.insert s (best+1, split))
    return best+1

private abbrev Proofs := Std.HashMap (List ℕ) Expr

-- Prove each reachable state once at its own budget. Extra budget
-- belongs to the incoming edge, so histories with different amounts
-- of slack can reuse exactly the same proof.
private def provePlan (scores : Scores) : ℕ → List ℕ → StateM Proofs Expr
  | 0, hs | _, hs@(.nil) => pure <| mkApp (mkConst ``finish) (toExpr hs.length)
  | fuel+1, h :: hs => do
    let s := h :: hs
    if let some p := (← get)[s]? then return p
    let (k, split) := scores.getD s (0, false)
    if k == 0 then return mkApp (mkConst ``finish) (toExpr s.length)
    let m := if split then h-1 else h
    let l := if split then m :: hs else hs
    let r := m :: s.dropLast
    let extend (x : List ℕ) (p : Expr) :=
      let j := (scores.getD x (0, false)).1
      if j+1 == k then p
      else mkApp4 (mkConst ``pad) (toExpr x) (toExpr j) (toExpr (k-1-j)) p
    let no := extend l (← provePlan scores fuel l)
    let yes := extend r (← provePlan scores fuel r)
    let p := mkApp5 (mkConst (if split then ``Plan.split else ``Plan.confirm))
      (toExpr m) (toExpr (k-1)) (toExpr hs) no yes
    modify (·.insert s p)
    return p

private def propose (n t : ℕ) : Elab.Term.TermElabM Expr := do
  let s := List.replicate (t+1) n
  let (k, scores) := (score ((n+1)*(t+1)) s).run {}
  return (provePlan scores k s).run' {}

theorem fourteen_six : Plan (List.replicate 7 14) 42 := by_elab propose 14 6

theorem fifteen_seven : Plan (List.replicate 8 15) 47 := by_elab propose 15 7

theorem sixteen_seven : Plan (List.replicate 8 16) 49 := by_elab propose 16 7

set_option maxHeartbeats 400000 in
theorem seventeen_eight : Plan (List.replicate 9 17) 54 := by_elab propose 17 8

set_option maxHeartbeats 400000 in
theorem eighteen_eight : Plan (List.replicate 9 18) 56 := by_elab propose 18 8

set_option maxHeartbeats 800000 in
theorem nineteen_nine : Plan (List.replicate 10 19) 61 := by_elab propose 19 9

end Max.PrefixChain
