import Max.Heat.PrefixHistoryGreedy
import Max.Heat.PrefixHistoryReserve

/-! # Propagating a three-lie obstruction

One losing three-lie game can propagate to larger heights when
the two-lie capacity bounds the other branch of the trade. -/

namespace Max.HarmonicLiftRoot

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRolling TreeLies PrefixHistory

set_option autoImplicit false

variable {n t k u : ℕ} {Q : Type*} {ask : Q → Word → Prop}

deriving instance Lean.ToExpr for Refutation

private def lower (s : Trie n) := s.reserve 0

private theorem fails (model : Represented ask n) {cert : Refutation}
    (ok : Refutation.check lower k (Trie.uniform (n := n) (t+1)) cert = true) :
    ¬ Sequential ask {x | x.length = n} k 0 t := by
  have init : initial {x : Word | x.length = n} t = (Trie.uniform (n := n) (t+1)).weight := by
    funext x
    simp [initial, Trie.weight]
  rw [Sequential, init]
  exact fun win => Refutation.excludes Trie.reserve_le ok
    (HarmonicLiftOrbit.to_cut model (Trie.support _) win)

-- Only proposals cross into the proof. The kernel checks the entire tree.
private def propose (n t k : ℕ) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let some cert := Refutation.greedy? lower k (Trie.uniform (n := n) (t+1))
    | throwError "no greedy refutation at height {n}, allowance {t}, budget {k}"
  return Lean.toExpr cert

private def eleven : Refutation := by_elab propose 11 3 24

theorem eleven_fails : ¬ Game 11 3 24 :=
  fails (prefix_represented 11) (cert := eleven) (by decide +kernel)

/-- At every height beyond the two-lie capacity h for q extra
questions, the credit branch of the trade costs at least n+q+4. -/
theorem propagate_three {h q : ℕ} (hp : 0 < h)
    (cap : capacity q 0 = some h) (base : ¬ Game h 3 (h+q+3))
    (le : h ≤ n) (win : Game n 3 k) : n+q+4 ≤ k := by
  induction n, le using Nat.le_induction generalizing k with
  | base =>
    by_contra! short
    exact base (win.pad (by omega))
  | succ n le ih =>
    obtain ⟨d,rfl⟩ : ∃ d, n = d+1 := ⟨n-1, by omega⟩
    rcases win.trade with ⟨j,rfl,old⟩ | ⟨j,rfl,lower⟩
    · have := ih old
      omega
    by_contra! short
    have fit := HarmonicLiftMinimax.necessary (prefix_represented (d+2))
      (k := d+2+q) (u := 0) (lower.pad (by omega))
    obtain ⟨a,eq,room⟩ := (fits_iff_capacity (h := d+2) (g := 0) (q := q)).mp fit
    rw [cap, Option.some.injEq] at eq
    omega

theorem three_lower (model : Represented ask n) (large : 11 ≤ n)
    (win : Sequential ask {x | x.length = n} k u 3) : n+14+u ≤ k := by
  have clean := transfer model (by omega) win
  have := propagate_three (q := 10) (by decide : 0 < 11) (by decide) eleven_fails large clean
  omega

end Max.HarmonicLiftRoot
