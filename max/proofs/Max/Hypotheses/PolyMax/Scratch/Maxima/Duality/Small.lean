import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallPlanar
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual

/-! # Opposite planar maxima with only four positive sites

Embed the six explicit sites in an orthonormal frame. The two observations
are now at zero and the first unit vector. Both satisfy the exact ambient
equilibrium predicate and have a negative definite tangential Hessian.

The counterexample refutes S1. Two certified maxima with four positive sites
do not contradict the bound M ≤ m. No minimality assertion is made here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Small

open Challenge Jet Actual SmallPlanar
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {v : Space} (B : Axes v)

/-- Explicit physical labels with the same six rational charges q. -/
def sites (B : Axes v) (i : Fin 6) := vector B (p i)

def side (B : Axes v) := vector B normal

theorem injective : Function.Injective (sites B) :=
  (Function.LeftInverse.injective (coord_vector B)).comp SmallPlanar.injective

theorem plane (i : Fin 6) : ⟪v, sites B i⟫ = 0 := flat B _

/-- Equilibrium and the exact restricted Hessian test used by the counting problem. -/
def Crest (B : Axes v) (x : Space) : Prop :=
  x ∈ equilibria q (sites B) ∧ ⟪v,x⟫ = 0 ∧
    ∀ u : Space, ⟪v,u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q (sites B)) x ![u,u] < 0

theorem transfer {z : V} (off : ∀ i, p i ≠ z) (h : MaxJet (load p z q)) :
    Crest B (vector B z) := by
  have away (i) : vector B z ≠ sites B i := by
    intro eq
    apply off i
    simpa [sites,coord_vector] using congrArg (coord B) eq.symm
  have g : MaxJet (load (coord B ∘ sites B) (coord B (vector B z)) q) := by
    rw [coord_vector,show coord B ∘ sites B = p from funext fun i => coord_vector B (p i)]
    exact h
  obtain ⟨a,b⟩ := crest_of_max B (plane B) (flat B z) away g
  exact ⟨a,flat B z,b⟩

theorem first : Crest B 0 := by
  simpa [vector] using transfer B at_zero.1 at_zero.2

theorem second : Crest B B.e := by
  simpa [vector,e] using transfer B at_one.1 at_one.2

private theorem project (a c : V) :
    ⟪side B, vector B c - vector B a⟫ = dot normal (c - a) := by
  rw [side,inner_sub_right,← coord_dot,← coord_dot,coord_vector]
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem orientation :
    ⟪v,side B⟫ = 0 ∧ ⟪side B,sites B 1 - sites B 0⟫ = 0 ∧
      0 < ⟪side B,(0 : Space) - sites B 0⟫ ∧ ⟪side B,B.e - sites B 0⟫ < 0 := by
  obtain ⟨d,a,b⟩ := SmallPlanar.orientation
  refine ⟨flat B normal,(project B _ _).trans d,?_,?_⟩
  · simpa [sites,vector] using a.trans_eq (project B (p 0) 0).symm
  simpa [sites,vector,e] using (project B (p 0) e).trans_lt b

/-- Both sides of the same marked line have a crest for this same potential. -/
theorem counterexample :
    Function.Injective (sites B) ∧ q 0 < 0 ∧ q 1 < 0 ∧
    (∀ i, i ≠ 0 → i ≠ 1 → 0 < q i) ∧ (∀ i, ⟪v,sites B i⟫ = 0) ∧
    ⟪v,side B⟫ = 0 ∧ ⟪side B,sites B 1 - sites B 0⟫ = 0 ∧
    0 < ⟪side B,(0 : Space) - sites B 0⟫ ∧ ⟪side B,B.e - sites B 0⟫ < 0 ∧
    Crest B 0 ∧ Crest B B.e := by
  obtain ⟨a,b,c,d⟩ := orientation B
  exact ⟨injective B,signs.1,signs.2.1,signs.2.2,plane B,a,b,c,d,first B,second B⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Small
