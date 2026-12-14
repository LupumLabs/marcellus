import Mhd.Hall.Layer.CellTransfer

/-!
# Uniqueness and signed midpoint dynamics for the inverse equation

Only the image under the inverse needs to have a derivative. For midpoint,
the two imaginary shifts have equal norms and, away from step zero, are
bijective. The zero step uses injectivity of the original operator.
-/

noncomputable section

namespace Mhd.HallLayer.CellLift

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H →L[ℂ] H} {g a : ℝ}

/-- The norm of `K (u t)` is constant without any continuity assumption on the state. -/
theorem WeakFlow.norm_map_eq {u : ℝ → H} (hu : WeakFlow K g u)
    (hK : K.toLinearMap.IsSymmetric) (t : ℝ) :
    ‖K (u t)‖ = ‖K (u 0)‖ := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ ⟪K (u r), K (u r)⟫_ℂ) 0 s := by
    have h : ⟪K (u s), u s⟫_ℂ = ⟪u s, K (u s)⟫_ℂ := hK _ _
    simpa only [inner_smul_left, inner_smul_right, h, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, add_neg_cancel, neg_add_cancel] using
      (hu s).inner ℂ (hu s)
  have eq := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq] using congrArg Complex.re eq

/-- Uniqueness among arbitrary competitors satisfying the pointwise inverse derivative law. -/
theorem WeakFlow.unique {u v : ℝ → H} (hu : WeakFlow K g u) (hv : WeakFlow K g v)
    (hK : K.toLinearMap.IsSymmetric) (hinj : Function.Injective K) (init : u 0 = v 0) :
    u = v := by
  have sub : WeakFlow K g (fun t ↦ u t - v t) := by
    intro t
    simp only [map_sub, smul_sub]
    exact (hu t).sub (hv t)
  funext t
  apply sub_eq_zero.mp
  apply hinj
  rw [map_zero, ← norm_eq_zero]
  simpa only [init, sub_self, map_zero, norm_zero] using sub.norm_map_eq hK t

theorem WeakFlow.zero_guide (x : H) : WeakFlow K 0 (fun _ ↦ x) := by
  intro t
  simpa using hasDerivAt_const t (K x)

/-- Noninjectivity permits nonconstant orbits even at zero guide and from zero data. -/
theorem WeakFlow.nonunique_of_kernel {x : H} (hx : K x = 0) (hne : x ≠ 0) :
    ∃ u v, WeakFlow K 0 u ∧ WeakFlow K 0 v ∧ u 0 = 0 ∧ v 0 = 0 ∧ u ≠ v := by
  refine ⟨fun t ↦ (t : ℂ) • x, fun _ ↦ 0, ?_, zero_guide 0, by simp, rfl, ?_⟩
  · intro t
    simpa only [map_smul, hx, smul_zero, Complex.ofReal_zero, mul_zero, zero_smul] using
      hasDerivAt_const t (0 : H)
  · intro eq
    exact hne (by simpa using congrFun eq 1)

/-- A kernel also makes midpoint nonunique at zero step. -/
theorem WeakSteps.nonunique_of_kernel {x : H} (hx : K x = 0) (hne : x ≠ 0) :
    ∃ u v, WeakSteps K 0 u ∧ WeakSteps K 0 v ∧ u 0 = 0 ∧ v 0 = 0 ∧ u ≠ v := by
  refine ⟨fun n ↦ (n : ℂ) • x, fun _ ↦ 0, ?_, ?_, by simp, rfl, ?_⟩
  · intro n
    simp [hx]
  · intro n
    simp
  · intro eq
    exact hne (by simpa using congrFun eq 1)

private def shift (K : H →L[ℂ] H) (a : ℝ) : H →L[ℂ] H :=
  K - (Complex.I * (a : ℂ)) • ContinuousLinearMap.id ℂ H

private theorem shift_apply (a : ℝ) (x : H) :
    shift K a x = K x - (Complex.I * (a : ℂ)) • x := rfl

private theorem shift_norm (hK : K.toLinearMap.IsSymmetric) (a : ℝ) (x : H) :
    ‖shift K a x‖ ^ 2 = ‖K x‖ ^ 2 + (|a| * ‖x‖) ^ 2 := by
  have hs : ⟪K x, x⟫_ℂ = ⟪x, K x⟫_ℂ := hK x x
  have him : (⟪x, K x⟫_ℂ).im = 0 := hK.im_inner_self_apply x
  rw [shift_apply, norm_sub_sq (𝕜 := ℂ), inner_smul_right, hs, norm_smul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  simp [him]

private theorem shift_anti (hK : K.toLinearMap.IsSymmetric) (ha : a ≠ 0) :
    AntilipschitzWith |a|⁻¹.toNNReal (shift K a) := by
  have pos := abs_pos.mpr ha
  apply (shift K a).antilipschitz_of_bound
  intro x
  rw [Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ pos]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [shift_norm hK]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable [CompleteSpace H]

private theorem shift_bijective (hK : K.toLinearMap.IsSymmetric) (ha : a ≠ 0) :
    Function.Bijective (shift K a) := by
  have anti := shift_anti hK ha
  have closed : IsClosed ((shift K a).range : Set H) :=
    anti.isClosed_range (shift K a).uniformContinuous
  haveI := closed.completeSpace_coe
  have orth : (shift K a).rangeᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    apply (shift_anti hK (neg_ne_zero.mpr ha)).injective
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    have adj (v : H) : ⟪v, shift K (-a) x⟫_ℂ = ⟪shift K a v, x⟫_ℂ := by
      have hs : ⟪K v, x⟫_ℂ = ⟪v, K x⟫_ℂ := hK v x
      rw [shift_apply, shift_apply, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, hs, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg, neg_mul, mul_neg]
    rw [adj]
    exact (Submodule.mem_orthogonal _ _).mp hx _ ⟨_, rfl⟩
  refine ⟨anti.injective, LinearMap.range_eq_top.mp ?_⟩
  rw [← (shift K a).range.orthogonal_orthogonal, orth, Submodule.bot_orthogonal_eq_top]

private theorem cayley_exists (hK : K.toLinearMap.IsSymmetric) (a : ℝ) :
    ∃ U : H ≃ₗᵢ[ℂ] H, (∀ x, shift K a (U x) = shift K (-a) x) ∧
      (a = 0 → ∀ x, U x = x) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨LinearIsometryEquiv.refl ℂ H, fun x ↦ by simp, fun _ _ ↦ rfl⟩
  let A := LinearEquiv.ofBijective (shift K a).toLinearMap (shift_bijective hK ha)
  let B := LinearEquiv.ofBijective (shift K (-a)).toLinearMap
    (shift_bijective hK (neg_ne_zero.mpr ha))
  have iso (x : H) : ‖(A.symm.trans B) x‖ = ‖x‖ := by
    obtain ⟨y, rfl⟩ := A.surjective x
    rw [LinearEquiv.trans_apply, A.symm_apply_apply]
    change ‖shift K (-a) y‖ = ‖shift K a y‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [shift_norm hK, shift_norm hK, abs_neg]
  refine ⟨⟨A.symm.trans B, iso⟩, fun x ↦ ?_, fun h ↦ (ha h).elim⟩
  obtain ⟨y, rfl⟩ := A.surjective x
  change shift K a (B (A.symm (A y))) = _
  rw [A.symm_apply_apply]
  change shift K a (shift K (-a) y) = shift K (-a) (shift K a y)
  simp only [shift_apply, map_sub, map_smul, smul_sub,
    smul_comm (Complex.I * (a : ℂ)) (Complex.I * ((-a : ℝ) : ℂ))]
  abel

/-- The unitary signed midpoint step. At zero we choose the identity even for singular `K`. -/
def weakCayley (hK : K.toLinearMap.IsSymmetric) (d : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (cayley_exists hK (d / 2)).choose

private theorem cayley_shift (hK : K.toLinearMap.IsSymmetric) (d : ℝ) (x : H) :
    shift K (d / 2) (weakCayley hK d x) = shift K (-(d / 2)) x :=
  (cayley_exists hK (d / 2)).choose_spec.1 x

theorem weakCayley_zero (hK : K.toLinearMap.IsSymmetric) (x : H) :
    weakCayley hK 0 x = x :=
  (cayley_exists hK (0 / 2)).choose_spec.2 (zero_div _) x

theorem weakCayley_reverse (hK : K.toLinearMap.IsSymmetric) (d : ℝ) (x : H) :
    weakCayley hK (-d) (weakCayley hK d x) = x := by
  by_cases hd : d = 0
  · simp only [hd, neg_zero, weakCayley_zero]
  apply (shift_anti hK (show -d / 2 ≠ 0 from div_ne_zero (neg_ne_zero.mpr hd) two_ne_zero)).injective
  rw [cayley_shift, neg_div, neg_neg, cayley_shift]

omit [CompleteSpace H] in
private theorem shift_iff_step (d : ℝ) (x y : H) :
    shift K (d / 2) y = shift K (-(d / 2)) x ↔
      K y - K x = (Complex.I * (d : ℂ)) • ((2 : ℂ)⁻¹ • (y + x)) := by
  rw [shift_apply, shift_apply, Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add,
    Complex.ofReal_div, Complex.ofReal_ofNat, div_eq_mul_inv, ← mul_assoc, smul_smul, smul_add]
  constructor
  · intro h
    rw [sub_eq_iff_eq_add.mp h]
    abel
  · intro h
    rw [sub_eq_iff_eq_add.mp h]
    abel

theorem weakCayley_step (hK : K.toLinearMap.IsSymmetric) (d : ℝ) (x : H) :
    K (weakCayley hK d x) - K x =
      (Complex.I * (d : ℂ)) • ((2 : ℂ)⁻¹ • (weakCayley hK d x + x)) :=
  (shift_iff_step d x _).mp (cayley_shift hK d x)

/-- The recurrence is forced also at a zero step, where injectivity is essential. -/
theorem WeakSchedule.next_eq {u : ℕ → H} {d : ℕ → ℝ} (hu : WeakSchedule K d u)
    (hK : K.toLinearMap.IsSymmetric) (hinj : Function.Injective K) (n : ℕ) :
    u (n + 1) = weakCayley hK (d n) (u n) := by
  by_cases hd : d n = 0
  · rw [hd, weakCayley_zero]
    apply hinj
    apply sub_eq_zero.mp
    simpa only [hd, Complex.ofReal_zero, mul_zero, zero_smul] using hu n
  apply (shift_anti hK (show d n / 2 ≠ 0 from div_ne_zero hd two_ne_zero)).injective
  rw [cayley_shift]
  exact (shift_iff_step _ _ _).mpr (hu n)

theorem WeakSchedule.norm_eq {u : ℕ → H} {d : ℕ → ℝ} (hu : WeakSchedule K d u)
    (hK : K.toLinearMap.IsSymmetric) (hinj : Function.Injective K) (n : ℕ) :
    ‖u n‖ = ‖u 0‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hu.next_eq hK hinj, LinearIsometryEquiv.norm_map, ih]

theorem WeakSchedule.unique {u v : ℕ → H} {d : ℕ → ℝ}
    (hu : WeakSchedule K d u) (hv : WeakSchedule K d v)
    (hK : K.toLinearMap.IsSymmetric) (hinj : Function.Injective K) (init : u 0 = v 0) :
    u = v := by
  funext n
  induction n with
  | zero => exact init
  | succ n ih => rw [hu.next_eq hK hinj, hv.next_eq hK hinj, ih]

/-- Arbitrary signed, varying steps, including any number of zero steps. -/
theorem WeakSchedule.existsUnique (hK : K.toLinearMap.IsSymmetric) (hinj : Function.Injective K)
    (d : ℕ → ℝ) (x : H) : ∃! u, WeakSchedule K d u ∧ u 0 = x := by
  let u : ℕ → H := Nat.rec x (fun n ↦ weakCayley hK (d n))
  have hu : WeakSchedule K d u := fun n ↦ weakCayley_step hK (d n) (u n)
  exact ⟨u, ⟨hu, rfl⟩, fun _ hv ↦ hv.1.unique hu hK hinj hv.2⟩

theorem WeakSteps.existsUnique (hK : K.toLinearMap.IsSymmetric) (hinj : Function.Injective K)
    (d : ℝ) (x : H) : ∃! u, WeakSteps K d u ∧ u 0 = x :=
  WeakSchedule.existsUnique hK hinj (fun _ ↦ d) x

end Mhd.HallLayer.CellLift
