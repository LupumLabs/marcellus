import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Basic
import Max.Hypotheses.PolyMax.ComplexRoots.Differential

/-! # Polynomial families of the scaled systems -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Frame

variable {n : ℕ}

theorem pencil (D : ℂ → Frame n)
    (rate : ∀ i, CPoly (fun z : Vec (Option (Lift.Coord n)) => (D (z none)).rate i))
    (offset : ∀ i k, CPoly (fun z : Vec (Option (Lift.Coord n)) =>
      (D (z none)).offset i k))
    (mass : ∀ i, CPoly (fun z : Vec (Option (Lift.Coord n)) => (D (z none)).mass i))
    (target : ∀ i, CPoly (fun z : Vec (Option (Lift.Coord n)) => (D (z none)).target i)) :
    Pencil (fun t => (D t).system) := by
  have amp (i : Fin n) : CPoly (fun z : Vec (Option (Lift.Coord n)) =>
      invDist (z ∘ some) i) := CPoly.coord (some (Sum.inr i) : Option (Lift.Coord n))
  have de (i : Fin n) (k : Fin 3) : CPoly (fun z : Vec (Option (Lift.Coord n)) =>
      (D (z none)).delta (pos (z ∘ some)) i k) :=
    by
      simp only [delta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pos, Function.comp_apply]
      exact ((rate i).mul (CPoly.coord (some (Sum.inl k) : Option (Lift.Coord n)))).sub
        (offset i k)
  rintro (k|i)
  · simp only [system, pack, Sum.elim_inl, force, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact CPoly.sum _ fun i _ =>
      ((mass i).mul ((amp i).pow 3)).mul (de i k)
  simp only [system, pack, Sum.elim_inr, square_eq]
  exact (((amp i).pow 2).mul
    (CPoly.sum _ fun k _ => (de i k).pow 2)).sub (target i)

theorem analytic (D : Frame n) (z : Lift.Point n) : AnalyticAt ℂ D.system z :=
  (pencil (fun _ => D) (fun _ => CPoly.const _) (fun _ _ => CPoly.const _)
    (fun _ => CPoly.const _) (fun _ => CPoly.const _)).slice 0 z

end Frame

end
end Max.Hypotheses.PolyMax.ComplexDegree
