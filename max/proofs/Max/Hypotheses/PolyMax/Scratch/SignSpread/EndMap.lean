import Max.Hypotheses.PolyMax.Scratch.SignSpread.Trajectory
import Max.Hypotheses.PolyMax.Scratch.SignSpread.PolarRegular
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Incidence

/-! # The terminal position as a function of the start and label

At the terminal point the scalar increment has vanishing derivative
along a unit vector with nonzero radial projection. This is a property
of the fold itself. Neither small derivatives nor other spectral tests
on the starting equilibrium are required to persist along the path.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EndMap

open Electrostatics Challenge Folds Transport Component FoldCap FoldWindow Polar

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y z w : Space} {s t : unitInterval}

def Ends (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (x : Space) (t : unitInterval) (z : Space) :=
  Event p q i t z ∧ ∃ h : Nondegenerate p q x, (t,z) ∈ closure (arc h i)

theorem hit (e : Ends p q i x t z) : Hits p q i t x := by
  obtain ⟨h,hx,cl⟩ := e
  exact ⟨hx,z,h,cl⟩

theorem lift (h : Hits p q i t x) : ∃ z, Ends p q i x t z := by
  obtain ⟨hx,z,e,cl⟩ := h
  exact ⟨z,e,hx,cl⟩

theorem from_start (data : Prepared.Data p q) (a : Ends p q i x s z)
    (b : Ends p q i x t w) : s = t ∧ z = w := by
  have eq := Terminal.unique (hit a) (hit b)
  subst s
  exact ⟨rfl,FoldWindow.single data a.1 b.1⟩

theorem from_end (data : Prepared.Data p q) (a : Ends p q i x s z)
    (b : Ends p q j y t z) : i = j ∧ s = t :=
  PolarIntersection.labels data a.1 b.1

theorem radial (data : Prepared.Data p q) (e : Ends p q i x t z) :
    z ∈ locus p q i ∧ field p q z ≠ 0 ∧ increment p q i z = Prepared.time q i t ∧
    ∃ v : Space, ‖v‖^2 = 1 ∧ jacobian p (move q i t) z v = 0 ∧ ⟪z - p i,v⟫ ≠ 0 ∧
      DifferentiableAt ℝ (increment p q i) z ∧ fderiv ℝ (increment p q i) z v = 0 := by
  have l := level.mp e.1.1
  obtain ⟨v,crit⟩ := critical e.1
  have fold := (data.simple i _).fold z v crit
  refine ⟨l.1,Polar.nonzero data e.1,l.2,v,crit.unit,?_,
    PolarRegular.radial crit fold,PolarRegular.stationary crit⟩
  simpa only [Prepared.path] using crit.ker

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EndMap
