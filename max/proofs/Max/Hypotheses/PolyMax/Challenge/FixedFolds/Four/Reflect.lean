import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Meridian

/-! # Mirror pairs on a meridian

Reflection across the perpendicular bisector exchanges the poles and
the two dipoles. An off-bisector solution and its image exhaust the
planar solutions, which are therefore equidistant from every bisector
point, including points outside the meridian.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four

open Electrostatics Folds Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem reflect {V : Submodule ℝ Space} (dim : Module.finrank ℝ V = 2)
    {e v w X Y X' Y' : Space} (he : e ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (nv : v ≠ 0) (eq : w = v - (2*⟪e,v⟫ / ‖e‖^2) • e) (hx : X ∈ V) (hx' : X' ∈ V)
    (s : Site e v w X Y) (s' : Site e v w X' Y') (ne : X ≠ X') (no : ‖X‖ ≠ ‖Y‖)
    (Z : Space) (hZ : ‖Z‖ = ‖Z-e‖) :
    ‖Z-X‖ = ‖Z-X'‖ := by
  let R := (ℝ ∙ e)ᗮ.reflection
  have re : R (-e) = e := by
    rw [map_neg,show R e = -e from
      Submodule.reflection_orthogonalComplement_singleton_eq_neg e,neg_neg]
  have rv : R v = w := by
    unfold R
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,neg_sub,
      two_smul ℕ,← add_smul,← two_mul,← mul_div_assoc]
    exact eq.symm
  have rw' : R w = v := by rw [← rv]; exact Submodule.reflection_reflection _ _
  have nw : w ≠ 0 := rv ▸ R.map_ne_zero_iff.mpr nv
  have m := s.flip.map R
  rw [re,rw',rv] at m
  have ry : R Y ∈ V := by
    have hy : Y ∈ V := by rw [show Y = X-e by rw [← s.offset]; abel]; exact V.sub_mem hx he
    unfold R
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    exact V.neg_mem (V.sub_mem (V.nsmul_mem (V.smul_mem _ he) _) hy)
  have match' := Site.exhaust dim he hv hw nv nw hx hx' ry s s' m ne
  have image : R Y = X' := match'.resolve_left fun h => no (h ▸ R.norm_map Y)
  have fixed : R Z = Z-e := by
    have h := Submodule.reflection_sub hZ
    rwa [show Z - (Z-e) = e by abel] at h
  rw [← image,← R.norm_map (Z-X),map_sub,fixed,show Z - e - R X = Z - R Y by
    rw [← m.offset]; abel]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
