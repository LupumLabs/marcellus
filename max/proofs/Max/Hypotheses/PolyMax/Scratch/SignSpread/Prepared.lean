import Max.Hypotheses.PolyMax.Scratch.SignSpread.ChamberShift
import Max.Hypotheses.PolyMax.Scratch.SignSpread.AxisAvoid

/-! # One simultaneous choice of all reversal lines

Keep every signed count. At the chosen signing, every reversal has
simple singularities and regular offsite fibers at site disappearance
and at neutrality. All reversal endpoints are regular. The two
boundary estimates have their required nonvanishing hypotheses.
No solution on a line of varying strengths lies on the axis joining
the varying site to another site.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Prepared

open Electrostatics Challenge Chamber Height Cube Physical Transport MeasureTheory

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def line (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : ℝ) : Path.P n :=
  (p,q) + Generic.axis i u

def time (q : Fin n → ℝ) (i : Fin n) (t : unitInterval) := -2 * (t : ℝ) * q i

theorem path (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : unitInterval) :
    line p q i (time q i t) = (p,move q i t) := by
  refine Prod.ext ?_ ?_
  · exact Generic.sites (p,q) i _
  change (line p q i (time q i t)).2 = move q i t
  funext j
  by_cases ne : j = i
  · subst j
    simp [line,Generic.axis,move,time]
    ring
  rw [line,Generic.charge _ i j _ ne,move,Function.update_of_ne ne]

structure Data (p : Fin n → Space) (q : Fin n → ℝ) : Prop where
  inj : Function.Injective p
  active : ∀ i, q i ≠ 0
  boundary : Residual.Clear p q
  initial : ∀ x, Equilibrium p q x → Nondegenerate p q x
  final : ∀ i x, Equilibrium p (move q i 1) x → Nondegenerate p (move q i 1) x
  simple : ∀ i t, Folds.Simple (line p q i) t
  regular : ∀ i t, t = -q i ∨ t = -∑ j, q j →
    ∀ x, Equilibrium (line p q i t).1 (line p q i t).2 x →
      Nondegenerate (line p q i t).1 (line p q i t).2 x
  clear : AxisAvoid.Clear (p,q)

theorem prepare (hn : 4 ≤ n) (good : AllGood (parameters p q)) (s : Vertex n) :
    ∃ (r : Fin n → Space) (w : Fin n → ℝ), AllGood (parameters r w) ∧
      count r w = count p q ∧ Data r (change w s) := by
  letI := Folds.volume_haar n
  have hn' : 2 ≤ n := by omega
  have rich := Measure.dense_of_ae (μ := volume)
    ((Generic.ae_simple hn').and ((Generic.ae_regular hn').and
      (AxisAvoid.generic (by omega : 3 ≤ n))))
  obtain ⟨r,w,g,same,pos,clear,sm,reg,avoid⟩ := ChamberShift.arrange hn' good s rich
  have main : Good (parameters r (change w s)) := g (mask s)
  refine ⟨r,w,g,same,main.injective,main.active,clear,main.regular,?_,
    sm main.injective main.active (.inl (pos.span hn)),reg main.active,avoid main.active⟩
  intro i
  have final : Good (parameters r (move (change w s) i 1)) := by
    apply (allGood_iff.mp g)
    intro j
    rw [Transport.finish,charges_parameters]
    by_cases ne : j = i
    · subst j
      rw [Function.update_self,abs_neg,Physical.charge]
      split <;> simp
    rw [Function.update_of_ne ne,Physical.charge]
    split <;> simp
  exact final.regular

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Prepared
