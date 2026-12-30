import Max.Hypotheses.PolyMax.Splitting.Planar.Basic
import Max.Hypotheses.PolyMax.Splitting.Planar.Equator
import Max.Hypotheses.PolyMax.WeightGeneric.Target
import Max.Hypotheses.PolyMax.Parametric

/-! # Targets on the equator of a polar zero

When the equatorial restriction takes values in its own plane and
never vanishes on the unit circle, it hits every target line. Sard's
lemma on the plane makes the hit regular there for almost every target.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Electrostatics Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x n : Space} {k : ℕ} {E : Submodule ℝ Space}

theorem normal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    (codim : Module.finrank ℝ S + 1 = Module.finrank ℝ V) :
    ∃ v : V, ‖v‖ = 1 ∧ S = (ℝ ∙ v)ᗮ := by
  have d : Module.finrank ℝ Sᗮ = 1 := by
    have h := S.finrank_add_finrank_orthogonal
    omega
  let e := (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr d)
  let v : V := e 0
  have hv : ‖v‖ = 1 := e.norm_eq_one 0
  have eq : ℝ ∙ v = Sᗮ := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (e 0).property))
    ((finrank_span_singleton (show v ≠ 0 by intro h; simp [h] at hv)).trans d.symm)
  exact ⟨v,hv,by rw [eq,Submodule.orthogonal_orthogonal]⟩

private theorem parallel (a : Principal f x H k) (dim : Module.finrank ℝ E = 2)
    (horizontal : ∀ y : E, H y ∈ E) (plane : E = (ℝ ∙ n)ᗮ) (unit : ‖n‖ = 1)
    (zero : H n = 0) (b : E) (hb : b ≠ 0) :
    ∃ u : E, (u : Space) ≠ 0 ∧ ∃ t : ℝ, t • (b : Space) = H u := by
  let s : Set (Fin 3) := {2}
  have h : Orthonormal ℝ (s.restrict (fun _ => n)) :=
    ⟨fun _ => unit, fun _ _ hij => (hij (Subsingleton.elim _ _)).elim⟩
  obtain ⟨e,he⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  have en : e 2 = n := he 2 rfl
  obtain ⟨w,_,ker⟩ := normal (ℝ ∙ b) (by rw [dim,finrank_span_singleton hb])
  obtain ⟨u,hu,ne,eq⟩ := equator (layer a) e (en.symm ▸ zero) w
  rw [en,← plane] at hu
  let v : E := ⟨u,hu⟩
  have hit : (⟨H v,horizontal v⟩ : E) ∈ ℝ ∙ b := by
    rw [ker,Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact eq
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hit
  exact ⟨v,ne,t,congrArg Subtype.val ht⟩

theorem ae_neg {P : E → Prop} (h : ∀ᵐ b : E, P b) : ∀ᵐ b : E, P (-b) :=
  ae_of_surjective_linear volume (-LinearMap.id : E →ₗ[ℝ] E)
    (fun b => ⟨-b,neg_neg b⟩) h

theorem polar (a : Principal f x H k) (dim : Module.finrank ℝ E = 2)
    (horizontal : ∀ y : E, H y ∈ E) (plane : E = (ℝ ∙ n)ᗮ) (unit : ‖n‖ = 1)
    (zero : H n = 0) (nz : ∀ u : E, (u : Space) ≠ 0 → H u ≠ 0) :
    ∀ᵐ b : E, b ≠ 0 → PlanarHit E H b := by
  let G (v : E) := E.orthogonalProjectionOnto (H v)
  have good : ∀ᵐ b : E, ∀ y, G y = b → Function.Bijective (fderiv ℝ G y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Parametric.critical_image volume G)]
      with b outside y hit
    have d : DifferentiableAt ℝ G y := E.orthogonalProjectionOnto.differentiableAt.comp y
      ((a.analytic y).differentiableAt.comp y E.subtypeL.differentiableAt)
    have inj : Function.Injective (fderiv ℝ G y) := fun _ _ eq =>
      by_contra fun ne => outside ⟨y,⟨d,fun hi => ne (hi eq)⟩,hit⟩
    exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  filter_upwards [good,ae_neg good] with b pos neg hb
  obtain ⟨u,hu,t,hit⟩ := parallel a dim horizontal plane unit zero b hb
  have ht : t ≠ 0 := by intro h; apply nz u hu; rw [← hit,h,zero_smul]
  have hp := inv_pos.mpr (abs_pos.mpr ht)
  let v : E := ((|t|⁻¹ : ℝ) ^ (k : ℝ)⁻¹) • u
  have eq : H v = b ∨ H v = -(b : Space) := by
    simp only [v,Submodule.coe_smul_of_tower,a.hom,Real.rpow_inv_natCast_pow hp.le a.pos.ne',← hit]
    rcases ht.lt_or_gt with hn | hn
    · right
      rw [abs_of_neg hn,inv_neg,neg_smul,inv_smul_smul₀ ht]
    · left
      rw [abs_of_pos hn,inv_smul_smul₀ ht]
  refine ⟨v,eq,?_⟩
  rcases eq with eq | eq
  · exact pos v (by simp [G,eq])
  · exact neg v (by simp [G,eq])


end
end Max.Hypotheses.PolyMax.PlaneTarget
