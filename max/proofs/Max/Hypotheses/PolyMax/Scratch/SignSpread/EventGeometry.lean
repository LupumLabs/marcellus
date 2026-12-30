import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventModel

/-! # Degrees of the spatial coefficients

In parabolic coordinates the displacements have degree two. A source
contributes at most eight degrees to the mass, ten to each force
residual and twelve to each entry of the cleared Jacobian.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventGeometry

open Conditioned Parabolic EventModel

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable (c a b : Space) (u v : Axis)

theorem displacement : Degree 2 (fun z => (point c z - a) u) :=
  (Degree.point_coord c u).sub ((Degree.const _).mono (by decide))

theorem dot : Degree 4 (fun z => ⟪point c z - a,point c z - b⟫) := by
  refine ((((Degree.dist_sq c a).add (Degree.dist_sq c b)).sub
    ((Degree.const (dist b a ^ 2)).mono (by decide))).scale (1/2)).congr ?_
  intro z
  have h := norm_sub_sq_real (point c z - a) (point c z - b)
  rw [show point c z - a - (point c z - b) = b - a by abel,
    ← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at h
  linarith

theorem tide : Degree 4 (fun z => tidal (point c z) a u v) := by
  exact ((Degree.dist_sq c a).mul (Degree.const _)).sub
    (((displacement c a u).scale 3).mul (displacement c a v))

theorem weight : Degree 8 (fun z => massTerm (point c z) a b) :=
  (Degree.dist_sq c b).mul ((Degree.dist_sq c a).add (Degree.dist_sq c b))

theorem force : Degree 10 (fun z => forceTerm (point c z) a b u) :=
  (Degree.dist_sq c b).mul (((Degree.dist_sq c a).mul (displacement c b u)).sub
    ((dot c a b).mul (displacement c a u)))

theorem jac : Degree 12 (fun z => jacTerm (point c z) a b u v) :=
  (((Degree.dist_sq c a).pow 2).mul (tide c b u v)).sub
    (((Degree.dist_sq c b).mul (dot c a b)).mul (tide c a u v))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventGeometry
