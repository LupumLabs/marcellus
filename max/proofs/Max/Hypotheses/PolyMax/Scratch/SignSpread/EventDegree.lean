import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventGeometry

/-! # A degree bound independent of the number of sources

With polynomial inputs of degree d, the entire cleared score has
total degree at most 6d+72 in three parameters. This includes both
squares and every factor of the normalizing mass.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventDegree

open Finset Conditioned Parabolic EventModel

set_option autoImplicit false
noncomputable section

variable {n d : ℕ}

theorem determinant (A : Parameter → Mat)
    (h : ∀ a b, Degree d (fun z => A z a b)) :
    Degree (3*d) (fun z => (A z).det) := by
  have trip (a b c : Axis) := ((h 0 a).mul (h 1 b)).mul (h 2 c)
  simp only [Matrix.det_fin_three]
  exact (((((trip 0 1 2).sub (trip 0 2 1)).sub (trip 1 0 2)).add (trip 1 2 0)).add
    (trip 2 0 1) |>.sub (trip 2 1 0)).mono (by omega)

theorem polynomial (c : Space) (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (w : Parameter → Fin n → ℝ) (δ : ℝ) (dw : ∀ j, Degree d (fun z => w z j)) :
    Degree (6*d+72) (fun z => score p q i (point c z) (w z) δ) := by
  have m : Degree (d+8) (fun z => mass p q i (point c z) (w z)) :=
    Degree.sum (g := fun j z => |q j| * w z j * massTerm (point c z) (p i) (p j))
      univ fun j _ => ((dw j).scale _).mul (EventGeometry.weight c _ _)
  have r (a) : Degree (d+10) (fun z => residual p q i (point c z) (w z) a) :=
    Degree.sum (g := fun j z => q j * w z j * forceTerm (point c z) (p i) (p j) a)
      univ fun j _ => ((dw j).scale _).mul (EventGeometry.force c _ _ a)
  have k (a b) : Degree (d+12) (fun z => matrix p q i (point c z) (w z) a b) :=
    Degree.sum (g := fun j z => q j * w z j * jacTerm (point c z) (p i) (p j) a b)
      univ fun j _ => ((dw j).scale _).mul (EventGeometry.jac c _ _ a b)
  have s := Degree.sum (g := fun a z => residual p q i (point c z) (w z) a ^ 2)
    univ fun a _ => (r a).pow 2
  have t := (determinant (fun z => matrix p q i (point c z) (w z)) k).pow 2
  have R := Degree.dist_sq c (p i)
  refine Degree.sub ?_ (Degree.add ?_ (t.mono (by omega)))
  · exact ((((R.pow 6).scale (δ^2)).mul (m.pow 6))).mono (by omega)
  · exact (((R.pow 5).mul (m.pow 4)).mul s).mono (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventDegree
