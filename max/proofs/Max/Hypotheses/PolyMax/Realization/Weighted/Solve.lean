import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A local inverse with a real parameter -/

namespace Max.Hypotheses.PolyMax.Realization.Weighted

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear endomorphism whose image contains a neighborhood of zero is injective. -/
theorem injective_of_local_range {T : E →L[ℝ] E}
    (range : ∀ᶠ x in 𝓝 (0:E), ∃ y, T y = x) : Function.Injective T := by
  apply (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mpr
  intro x
  have near : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.smul (continuous_const (y := x))).continuousAt.tendsto
      |>.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
  obtain ⟨t, ⟨y,eq⟩, ht⟩ := ((near.eventually range).and self_mem_nhdsWithin).exists
  refine ⟨t⁻¹ • y, ?_⟩
  change T (t⁻¹ • y) = x
  rw [map_smul, eq, inv_smul_smul₀ (show 0 < t from ht).ne']

/-- At parameter zero we have an injective linear model. Retaining the
parameter as the first output makes the full differential invertible. -/
theorem solve {F : ℝ × E → E} (smooth : ContDiffAt ℝ 2 F (0,0))
    {B : E →L[ℝ] E} (inj : Function.Injective B) (model : ∀ᶠ x in 𝓝 (0:E), F (0,x) = B x) :
    ∃ g : ℝ × E → E, g (0,0) = 0 ∧ ContDiffAt ℝ 2 g (0,0) ∧
      ∀ᶠ u in 𝓝 ((0:ℝ),(0:E)), F (u.1,g u) = u.2 := by
  letI := FiniteDimensional.complete ℝ E
  let G (u : ℝ × E) := (u.1, F u)
  let A := fderiv ℝ F (0,0)
  let T := (ContinuousLinearMap.fst ℝ ℝ E).prod A
  have ha : HasFDerivAt F A (0,0) := (smooth.differentiableAt (by norm_num)).hasFDerivAt
  let J := ContinuousLinearMap.inr ℝ ℝ E
  have hj : HasFDerivAt F A (J 0) := ha
  have hb : HasFDerivAt (F ∘ J) B 0 :=
    B.hasFDerivAt.congr_of_eventuallyEq model
  have eq := (hj.comp 0 J.hasFDerivAt).unique hb
  have ker : LinearMap.ker T.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,x⟩ he
    have e : a = 0 := congrArg Prod.fst he
    subst a
    have hx : A (J x) = 0 := congrArg Prod.snd he
    have : B x = 0 := by rw [← eq]; exact hx
    rw [inj (this.trans (map_zero B).symm)]
    rfl
  let e := ContinuousLinearEquiv.ofBijective T ker
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp ker)))
  have cd : ContDiffAt ℝ 2 G (0,0) := contDiffAt_fst.prodMk smooth
  have hd : HasFDerivAt G (e : _ →L[ℝ] _) (0,0) := hasFDerivAt_fst.prodMk ha
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let H := cd.localInverse hd hn
  have zero : G (0,0) = (0,0) := Prod.ext rfl (model.self_of_nhds.trans (map_zero B))
  have val : H (0,0) = (0,0) := by
    have : H (G (0,0)) = (0,0) := cd.localInverse_apply_image hd hn
    rwa [zero] at this
  have ch : ContDiffAt ℝ 2 H (0,0) := by
    have : ContDiffAt ℝ 2 H (G (0,0)) := cd.to_localInverse hd hn
    rwa [zero] at this
  have right : ∀ᶠ u in 𝓝 (G (0,0)), G (H u) = u :=
    (cd.hasStrictFDerivAt' hd hn).eventually_right_inverse
  rw [zero] at right
  refine ⟨fun u => (H u).2, congrArg Prod.snd val, ch.snd, ?_⟩
  filter_upwards [right] with u hu
  have he := congrArg Prod.fst hu
  change (H u).1 = u.1 at he
  rw [← he]
  exact congrArg Prod.snd hu

end
end Max.Hypotheses.PolyMax.Realization.Weighted
