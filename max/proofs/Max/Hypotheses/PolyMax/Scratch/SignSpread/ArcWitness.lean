import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcDichotomy
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcHeight
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcProjection
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcSeparation

/-! # Every ordinary event supplies one isolated parameter test

The strength may vary freely from one event to another. The two functions
being tested are fixed in advance by the sites, the initial strengths,
the one moving label and the rational curve.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcWitness

open Electrostatics Challenge Folds Prepared Filter Topology Curve Polynomial

set_option autoImplicit false
noncomputable section


open ArcCoordinates ArcHeight ArcProjection

variable {n d : ℕ} {a : Coordinates} {b : ℝ[X]} {t : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

def Ordinary (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Prop :=
  ∃ u v, Critical (line p q i u) x v ∧ Fold (line p q i) u x v

theorem coeff_degree (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    (coeff a b p q i j).natDegree ≤ 6*d :=
  (natDegree_C_mul_le ..).trans (ArcDerivative.degree (square_degree ha hb p i)
    (dot_degree ha hb p i j) (square_degree ha hb p j))

theorem parameter (ht : b.eval t ≠ 0) (e : Ordinary p q i (rational a b t))
    (other : ∃ y ∈ Curve.chart a b, y ≠ rational a b t) :
    t ∈ Positive (square a b p) ∧
    (Single (fun y => test a b p q i y = 0) t ∨
     Single (fun y => tests a b p q i y = 0) t) := by
  obtain ⟨u,v,crit,fold⟩ := e
  obtain ⟨⟨off,_⟩,eq⟩ := Polar.characterize.mp crit.root
  have h := (positive_iff ht).mpr off
  have change : height a b p q i t = u := (evaluate ht q i).trans eq
  rw [← change] at crit fold
  have near := (positive_open _).eventually_mem h
  refine ⟨h,ArcDichotomy.either (H := height a b p q i) (w := rational a b)
    (c := multiplier a b p i) crit fold (ArcSeparation.smooth a ht)
    (ArcSeparation.avoid ht other) (near.mono fun _ hy => ArcHeight.slope hy q i)
    (good h i) ?_ ?_⟩
  · exact analytic_powers (coeff a b p q i) (fun _ => -(5:ℝ)/2) h
  filter_upwards [near,(analytic_eval b t).continuousAt.eventually_ne ht] with y hy den
  rw [evaluate den]
  exact polar den hy q i

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcWitness
