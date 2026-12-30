import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Polynomial

/-! # Preservation of simple roots by affine column changes and row scalings -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Local spatial coordinates and the independent scalings of inverse distances. -/
structure Scale (n : ℕ) where
  origin : V
  radius : ℂ
  factor : Fin n → ℂ

namespace Scale

def decode (S : Scale n) (z : Lift.Point n) : Lift.Point n :=
  pack (S.origin + S.radius • pos z) fun i => invDist z i / S.factor i

def encode (S : Scale n) (w : Lift.Point n) : Lift.Point n :=
  pack (S.radius⁻¹ • (pos w - S.origin)) fun i => S.factor i * invDist w i

structure Regular (S : Scale n) : Prop where
  spatial : S.radius ≠ 0
  radial : ∀ i, S.factor i ≠ 0

variable {S : Scale n}

theorem Regular.decode_encode (h : S.Regular) (z : Lift.Point n) :
    S.decode (S.encode z) = z := by
  apply point_ext
  · simp [encode, decode, smul_smul, h.spatial]
  funext i
  simp [encode, decode, pack, invDist, h.radial]

theorem Regular.encode_decode (h : S.Regular) (z : Lift.Point n) :
    S.encode (S.decode z) = z := by
  apply point_ext
  · simp [encode, decode, smul_smul, h.spatial]
  funext i
  change S.factor i * (invDist z i / S.factor i) = invDist z i
  rw [mul_comm, div_mul_cancel₀ _ (h.radial i)]

theorem diff_decode (S : Scale n) (z : Lift.Point n) :
    DifferentiableAt ℂ S.decode z := by
  apply differentiableAt_pi.mpr
  rintro (j | i)
  · exact (((hasFDerivAt_apply (.inl j : Lift.Coord n) z).differentiableAt.const_mul
      S.radius).const_add (S.origin j))
  change DifferentiableAt ℂ (fun w : Lift.Point n => w (.inr i) / S.factor i) z
  simp only [div_eq_mul_inv]
  exact (hasFDerivAt_apply (𝕜 := ℂ) (.inr i : Lift.Coord n) z).differentiableAt.mul_const _

theorem diff_encode (S : Scale n) (z : Lift.Point n) :
    DifferentiableAt ℂ S.encode z := by
  apply differentiableAt_pi.mpr
  rintro (j | i)
  · exact (((hasFDerivAt_apply (.inl j : Lift.Coord n) z).differentiableAt.sub_const
      (S.origin j)).const_mul (S.radius⁻¹))
  exact (hasFDerivAt_apply (.inr i : Lift.Coord n) z).differentiableAt.const_mul (S.factor i)

theorem simple {D : Frame n} {p : Fin n → Space} {a : Fin n → ℂ} {z : Lift.Point n}
    (h : S.Regular) (L : Lift.Point n →L[ℂ] Lift.Point n)
    (rel : ∀ u, Lift.system p a (S.decode u) = L (D.system u))
    (inj : Function.Injective L) (hz : Simple D.system z) :
    Simple (Lift.system p a) (S.decode z) := by
  refine ⟨by rw [rel, hz.root, map_zero], ?_⟩
  have f := (Lift.analytic_system p a _).differentiableAt.hasFDerivAt.comp z
    (S.diff_decode z).hasFDerivAt
  have g := L.hasFDerivAt.comp z (D.analytic z).differentiableAt.hasFDerivAt
  have eq := f.unique (g.congr_of_eventuallyEq (Eventually.of_forall rel))
  have left := S.diff_encode (S.decode z)
  have ider := (left.hasFDerivAt.comp z (S.diff_decode z).hasFDerivAt).unique
    ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall h.encode_decode))
  have inject : Function.Injective (fderiv ℂ S.decode z) := by
    intro u v e
    have a := congrArg (fderiv ℂ S.encode (S.decode z)) e
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ider] at a
    exact a
  have sur : Function.Surjective (fderiv ℂ S.decode z) :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective
      (fderiv ℂ S.decode z).toLinearMap from inject)
  intro u v e
  obtain ⟨u,rfl⟩ := sur u
  obtain ⟨v,rfl⟩ := sur v
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, eq] at e
  exact congrArg _ (hz.regular (inj e))

end Scale

end
end Max.Hypotheses.PolyMax.ComplexDegree
