import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Contractive evolution and a domain-compatible lift

A short forward step compares the exact orbit with the lifted trajectory.
Only the lift needs to lie in the generator domain. A scalar mean value
estimate then controls the full error, with separate costs at the two endpoints.
-/

namespace Mhd.HallReversal

open Set Filter
open scoped Topology

noncomputable section

/-- A strongly continuous contraction semigroup. Values before zero are immaterial. -/
structure ContractiveFlow (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  S : ℝ → X →L[ℂ] X
  zero : ∀ v, S 0 v = v
  add : ∀ {h s : ℝ}, 0 ≤ h → 0 ≤ s → ∀ v, S (h + s) v = S h (S s v)
  contract : ∀ {h : ℝ}, 0 ≤ h → ∀ v, ‖S h v‖ ≤ ‖v‖
  strong : ∀ v, ContinuousOn (fun s => S s v) (Ici 0)

namespace ContractiveFlow

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- An inverse approximation gives a lift `K ∘ E ∘ B`. The limit inverse
only needs to invert the reduced operator on the embedded range. -/
theorem lift_bound_of_inverse_defect (E : Z →L[ℂ] X) (B : Z →L[ℂ] Z)
    (K K₀ : X →L[ℂ] X) {d : ℝ} (hE : ∀ x, ‖E x‖ ≤ ‖x‖)
    (hK₀ : ∀ x, K₀ (E (B x)) = E x) (hK : ‖K - K₀‖ ≤ d) (x : Z) :
    ‖K (E (B x)) - E x‖ ≤ ‖B‖ * d * ‖x‖ := by
  calc
    _ = ‖(K - K₀) (E (B x))‖ := by rw [sub_apply, hK₀]
    _ ≤ ‖K - K₀‖ * ‖E (B x)‖ := (K - K₀).le_opNorm _
    _ ≤ d * (‖B‖ * ‖x‖) :=
      mul_le_mul hK ((hE _).trans (B.le_opNorm _)) (norm_nonneg _) ((norm_nonneg _).trans hK)
    _ = _ := by ring

/-- A mild orbit compared to any continuous path with bounded generator residual.
The generator values along the path are supplied by right derivatives at zero. -/
theorem residual_le (F : ContractiveFlow X) (v₀ : X) (y dy Ay : ℝ → X)
    {t C : ℝ} (ht : 0 ≤ t) (hy : ContinuousOn y (Icc 0 t))
    (hdy : ∀ s ∈ Ico 0 t, HasDerivWithinAt y (dy s) (Ici s) s)
    (hAy : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun h => F.S h (y s)) (Ay s) (Ici 0) 0)
    (hC : ∀ s ∈ Ico 0 t, ‖dy s - Ay s‖ ≤ C) :
    ‖F.S t v₀ - y t‖ ≤ ‖v₀ - y 0‖ + t * C := by
  let f := fun s => ‖F.S s v₀ - y s‖
  have hf : ContinuousOn f (Icc 0 t) :=
    (((F.strong v₀).mono Icc_subset_Ici_self).sub hy).norm
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (B := fun s => ‖v₀ - y 0‖ + s * C) (B' := fun _ => C)
    hf (by simp [f, F.zero]) (by fun_prop) ?_ ?_ (right_mem_Icc.mpr ht)
  · intro s _
    simpa using (((hasDerivWithinAt_id s (Ici s)).mul_const C).const_add ‖v₀ - y 0‖)
  intro s hs r hr
  have hshift : HasDerivWithinAt (fun u => F.S (u - s) (y s)) (Ay s) (Ici s) s := by
    simpa only [Function.comp_def, one_smul, id_eq] using (hAy s hs).scomp_of_eq s
      ((hasDerivWithinAt_id s (Ici s)).sub_const s)
      (fun u hu => show 0 ≤ u - s from sub_nonneg.mpr hu) (sub_self s).symm
  have hdef : HasDerivWithinAt (fun u => y u - F.S (u - s) (y s)) (dy s - Ay s)
      (Ici s) s := (hdy s hs).sub hshift
  refine (hdef.liminf_right_slope_norm_le ((hC s hs).trans_lt hr)).mp ?_
  filter_upwards [self_mem_nhdsWithin] with u hu h
  have hstep : 0 ≤ u - s := sub_nonneg.mpr (le_of_lt hu)
  have hdiff : f u - f s ≤ ‖y u - F.S (u - s) (y s)‖ := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm, norm_sub_rev (y u)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F.S (u - s) (y s)) _).trans ?_
    apply add_le_add_left
    have hflow := F.add hstep hs.1 v₀
    rw [sub_add_cancel] at hflow
    rw [hflow, ← map_sub]
    exact F.contract hstep _
  simp only [sub_self, F.zero, norm_zero, sub_zero] at h
  rw [slope_def_field, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hstep)).trans_lt h

/-- An exact generator identity on the lift turns the spatial lift error into a
time-dependent residual. No spectral information about the reduced equation is used. -/
theorem lifted_error_le (F : ContractiveFlow X) (E J : Z →L[ℂ] X) (H : Z → Z)
    (z : ℝ → Z) (v₀ : X) {a M t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hlift : ∀ x, ‖J x - E x‖ ≤ a * ‖x‖)
    (hgen : ∀ x, HasDerivWithinAt (fun h => F.S h (J x)) (E (H x)) (Ici 0) 0)
    (hz : ContinuousOn z (Icc 0 t))
    (hdz : ∀ s ∈ Ico 0 t, HasDerivWithinAt z (H (z s)) (Ici s) s)
    (hspeed : ∀ s ∈ Ico 0 t, ‖H (z s)‖ ≤ M * ‖z 0‖) :
    ‖F.S t v₀ - J (z t)‖ ≤ ‖v₀ - J (z 0)‖ + t * (a * (M * ‖z 0‖)) := by
  refine F.residual_le v₀ (fun s => J (z s)) (fun s => J (H (z s)))
    (fun s => E (H (z s))) ht (J.continuous.comp_continuousOn hz) ?_
    (fun s _ => hgen (z s)) ?_
  · intro s hs
    exact (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hdz s hs)
  · intro s hs
    exact (hlift _).trans (mul_le_mul_of_nonneg_left (hspeed s hs) ha)

/-- The full field estimate for perturbed initial data. The two copies of the
lift bound pay for moving to the lift at zero and back to the field at time `t`. -/
theorem field_error_le (F : ContractiveFlow X) (E J : Z →L[ℂ] X) (H : Z → Z)
    (z : ℝ → Z) (v₀ : X) {a b M t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hlift : ∀ x, ‖J x - E x‖ ≤ a * ‖x‖)
    (hgen : ∀ x, HasDerivWithinAt (fun h => F.S h (J x)) (E (H x)) (Ici 0) 0)
    (hz : ContinuousOn z (Icc 0 t))
    (hdz : ∀ s ∈ Ico 0 t, HasDerivWithinAt z (H (z s)) (Ici s) s)
    (hspeed : ∀ s ∈ Ico 0 t, ‖H (z s)‖ ≤ M * ‖z 0‖)
    (hend : ‖z t‖ ≤ ‖z 0‖) (hinit : ‖v₀ - E (z 0)‖ ≤ b) :
    ‖F.S t v₀ - E (z t)‖ ≤ b + a * (2 + t * M) * ‖z 0‖ := by
  have hstart : ‖v₀ - J (z 0)‖ ≤ b + a * ‖z 0‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (E (z 0)) _).trans (add_le_add hinit ?_)
    rw [norm_sub_rev]
    exact hlift _
  have hfinish := (hlift (z t)).trans (mul_le_mul_of_nonneg_left hend ha)
  have hmid := F.lifted_error_le E J H z v₀ ht ha hlift hgen hz hdz hspeed
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J (z t)) _).trans ?_
  calc
    _ ≤ (b + a * ‖z 0‖ + t * (a * (M * ‖z 0‖))) + a * ‖z 0‖ :=
      add_le_add (hmid.trans (add_le_add_left hstart _)) hfinish
    _ = _ := by ring

/-- One bound valid throughout a closed time window, with the speed derived
from the reduced operator norm and contraction along the reduced orbit. -/
theorem field_error_le_on (F : ContractiveFlow X) (E J : Z →L[ℂ] X) (H : Z →L[ℂ] Z)
    (z : ℝ → Z) (v₀ : X) {a b T : ℝ} (ha : 0 ≤ a)
    (hlift : ∀ x, ‖J x - E x‖ ≤ a * ‖x‖)
    (hgen : ∀ x, HasDerivWithinAt (fun h => F.S h (J x)) (E (H x)) (Ici 0) 0)
    (hz : ContinuousOn z (Icc 0 T))
    (hdz : ∀ s ∈ Ico 0 T, HasDerivWithinAt z (H (z s)) (Ici s) s)
    (hcontract : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ ‖z 0‖) (hinit : ‖v₀ - E (z 0)‖ ≤ b) :
    ∀ t ∈ Icc 0 T, ‖F.S t v₀ - E (z t)‖ ≤ b + a * (2 + T * ‖H‖) * ‖z 0‖ := by
  intro t ht
  have hsub : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht.2
  have hspeed : ∀ s ∈ Ico 0 t, ‖H (z s)‖ ≤ ‖H‖ * ‖z 0‖ := fun s hs =>
    (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hcontract s (Ico_subset_Icc_self (hsub hs))) (norm_nonneg _))
  refine (F.field_error_le E J H z v₀ ht.1 ha hlift hgen
    (hz.mono (Icc_subset_Icc_right ht.2)) (fun s hs => hdz s (hsub hs)) hspeed
    (hcontract t ht) hinit).trans ?_
  gcongr
  exact ht.2

section Sharpness

open WithLp Real

private abbrev Plane := WithLp 2 (ℂ × ℂ)

private def pairMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (f g : W →L[ℂ] ℂ) : W →L[ℂ] Plane :=
  (prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm.toContinuousLinearMap.comp (f.prod g)

private def rotate (t : ℝ) : Plane →L[ℂ] Plane :=
  pairMap (fstL 2 ℂ ℂ ℂ) (Complex.exp (t * Complex.I) • sndL 2 ℂ ℂ ℂ)

private theorem rotate_apply (t : ℝ) (v : Plane) :
    rotate t v = toLp 2 (v.fst, Complex.exp (t * Complex.I) * v.snd) := rfl

private def rotation : ContractiveFlow Plane where
  S := rotate
  zero v := by
    simp [rotate_apply]
    rfl
  add _ _ v := by simp [rotate_apply, add_mul, Complex.exp_add, mul_assoc]
  contract _ v := by
    simp [rotate_apply, prod_norm_eq_of_L2, Complex.norm_exp_ofReal_mul_I]
  strong v := by
    simp only [rotate_apply]
    exact ((prod_continuous_toLp 2 ℂ ℂ).comp
      (continuous_const.prodMk (by fun_prop))).continuousOn

/-- The endpoint coefficient two is optimal under the abstract hypotheses, even
for an isometric embedding into a complex Hilbert plane and arbitrarily small
defect. The reduced orbit is constant, with zero generator. At time `π` the
microscopic rotation has reversed the component omitted by the lift. -/
theorem endpoint_factor_sharp {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ (F : ContractiveFlow (WithLp 2 (ℂ × ℂ))) (E J : ℂ →L[ℂ] WithLp 2 (ℂ × ℂ)),
      (∀ x, ‖E x‖ = ‖x‖) ∧
      (∀ x, ‖J x - E x‖ = a * ‖x‖) ∧
      (∀ x, HasDerivWithinAt (fun h => F.S h (J x)) (E 0) (Ici 0) 0) ∧
      ‖F.S π (E 1) - E 1‖ = 2 * a ∧ a < ‖F.S π (E 1) - E 1‖ := by
  let c : ℝ := √(1 - a ^ 2)
  let i := ContinuousLinearMap.id ℂ ℂ
  let E := pairMap ((c : ℂ) • i) ((a : ℂ) • i)
  let J := pairMap ((c : ℂ) • i) 0
  have hE (x : ℂ) : E x = toLp 2 ((c : ℂ) * x, (a : ℂ) * x) := rfl
  have hJ (x : ℂ) : J x = toLp 2 ((c : ℂ) * x, (0 : ℂ)) := rfl
  have hfinal : ‖rotation.S π (E 1) - E 1‖ = 2 * a := by
    change ‖rotate π (E 1) - E 1‖ = _
    rw [rotate_apply, hE]
    simp only [Complex.exp_pi_mul_I, neg_one_mul, mul_one, toLp_fst, toLp_snd,
      ← toLp_sub, Prod.mk_sub_mk, sub_self, norm_toLp_snd]
    rw [show -(a : ℂ) - a = -(2 * (a : ℂ)) by ring]
    simp [ha.le]
  refine ⟨rotation, E, J, ?_, ?_, ?_, hfinal, ?_⟩
  · intro x
    have hc : c ^ 2 = 1 - a ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ ha.le ha₁))
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2, hE]
    simp only [toLp_fst, toLp_snd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, hc]
    ring
  · intro x
    rw [hJ, hE, ← toLp_sub, Prod.mk_sub_mk, sub_self, zero_sub, norm_toLp_snd,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  · intro x
    have hconst (h : ℝ) : rotation.S h (J x) = J x := by
      change rotate h (J x) = _
      simp [rotate_apply, hJ]
    simp only [hconst, map_zero]
    exact hasDerivWithinAt_const _ _ _
  · rw [hfinal, two_mul]
    exact lt_add_of_pos_right _ ha

end Sharpness

end ContractiveFlow

end

end Mhd.HallReversal
