import Max.Hypotheses.PolyMax.Annulus.Envelope
import Max.Hypotheses.PolyMax.Annulus.Survival.Selection.Drop
import Max.Hypotheses.PolyMax.Annulus.Survival.Signs

/-! # A test for sign agreement with an adaptive choice of groups -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Selection
open scoped Classical

/-- Groups have a common size and are disjoint. The pool may be larger
than their union. -/
structure Blocks (n m k : ℕ) where
  count : 0 < m
  width : 0 < k
  index : (Fin m × Fin k) ↪ Fin n
  pool : Finset (Fin n)
  mem : ∀ ij, index ij ∈ pool

/-- A fixed fraction of the groups must pass before the test can be positive
on a controlled complex lift. -/
def fraction (B : ℕ) := Real.exp (-(2*(B:ℝ)+5)) / 2

theorem fraction_pos (B : ℕ) : 0 < fraction B := by unfold fraction; positivity

theorem fraction_le (B : ℕ) : fraction B ≤ 1 := by
  have := Real.exp_le_one_iff.mpr (show -(2*(B:ℝ)+5) ≤ 0 by linarith)
  unfold fraction
  linarith

namespace Blocks

variable {n m k : ℕ} (g : Blocks n m k)

def rep (i : Fin m) := g.index (i,⟨0,g.width⟩)

theorem rep_mem (i : Fin m) : g.rep i ∈ g.pool := g.mem _

theorem nonempty : g.pool.Nonempty :=
  ⟨_,g.rep_mem ⟨0,g.count⟩⟩

def peak (v : Fin n → ℝ) : ℝ := g.pool.sup' g.nonempty v

def largest (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (g.nonempty.mono (Finset.subset_univ _)) v

theorem peak_le (v : Fin n → ℝ) : g.peak v ≤ g.largest v :=
  Finset.sup'_le _ _ fun i _ => Finset.le_sup' _ (mem_univ i)

def deficit (v : Fin n → ℝ) (i : Fin m) := g.peak v - v (g.rep i)

theorem nonneg (v : Fin n → ℝ) (i : Fin m) : 0 ≤ g.deficit v i :=
  sub_nonneg.mpr (Finset.le_sup' v (g.rep_mem i))

def wallValue (r : Fin n → ℂ) (i : Fin m) (j : Fin k) : ℝ :=
  (r (g.index (i,j)) / r (g.rep i)).re

/-- Use closed inequalities for eligibility. At any strict improvement
over the baseline, the maximizing subset satisfies strict inequalities. -/
def eligible (v : Fin n → ℝ) (r : Fin n → ℂ) (s : Finset (Fin m)) : Prop :=
  ∀ i ∈ s, g.deficit v i ≤ 8 ∧ ∀ j, 0 ≤ g.wallValue r i j

def score (B : ℕ) (v : Fin n → ℝ) (s : Finset (Fin m)) : ℝ :=
  g.peak v + B + 4 + gain (fraction B) (g.deficit v) s

/-- This term vanishes on controlled lifts and protects the maximum
outside the range where the group estimates are available. -/
def baseline (B : ℕ) (v : Fin n → ℝ) := max 0 (g.largest v - B)

def value (B : ℕ) (v : Fin n → ℝ) (r : Fin n → ℂ) :=
  envelope (g.baseline B v) (g.eligible v r) (g.score B v)

/-- No control is needed when the global maximum exceeds the pool
maximum by too much. Then the baseline alone wins. -/
def Valid (B : ℕ) (v : Fin n → ℝ) (r : Fin n → ℂ) : Prop :=
  g.largest v ≤ g.peak v + (2*B+6:ℕ) →
    Sparse (fraction B) (g.deficit v) ∧
    ∀ i, g.deficit v i ≤ 8 → ∀ j, g.wallValue r i j ≠ 0

end Blocks

end
end Max.Hypotheses.PolyMax.Annulus.Survival
