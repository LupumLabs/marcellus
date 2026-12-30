import Max.Hypotheses.PolyMax.Meridian.Weighted.Limit
import Max.Hypotheses.PolyMax.Meridian.Persistence
import Max.Hypotheses.PolyMax.Splitting.Angular

/-! # A linear change in the strengths splits an off-axis meridian zero

At a zero of order k use observation scale t for a strength perturbation
of size t^k. The rescaled field tends to a complex power plus a constant.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Asymptotics

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {a q b : Fin n → ℝ} {x : ℝ × ℝ} {H : Space → Space}

namespace Splitting

private def chart (x : ℝ × ℝ) (E : ℂ →ₗᵢ[ℝ] Space) (t : ℝ) (z : ℂ) :=
  (x.1 + t * E z 0, x.2 + t * E z 1)

private theorem chart_eq {E : ℂ →ₗᵢ[ℝ] Space} (flat : ∀ z, E z 2 = 0) (t : ℝ) (z : ℂ) :
    plane (chart x E t z) = plane x + t • E z := by
  ext i
  fin_cases i <;> simp [chart, plane, flat]

private theorem chart_inj {E : ℂ →ₗᵢ[ℝ] Space} (flat : ∀ z, E z 2 = 0) {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (chart x E t) := by
  intro u v eq
  have e := congrArg plane eq
  rw [chart_eq flat, chart_eq flat] at e
  exact E.injective (smul_right_injective Space ht (add_left_cancel e))

private def sample (a q b : Fin n → ℝ) (x : ℝ × ℝ) (E : ℂ →ₗᵢ[ℝ] Space)
    (Q : Space →L[ℝ] ℂ) (k : ℕ) (t : ℝ) (z : ℂ) :=
  let y := plane x + t • E z
  Q ((t^k)⁻¹ • field (axis ∘ a) q y + field (axis ∘ a) b y)

private theorem sample_limit (h : Principal (field (axis ∘ a) q) (plane x) H k)
    (off : x.2 ≠ 0) {E : ℂ →ₗᵢ[ℝ] Space} {Q : Space →L[ℝ] ℂ}
    (power : ∀ z, Q (H (E z)) = z^k) (b : Fin n → ℝ) (z : ℂ) :
    Tendsto (Function.uncurry (sample a q b x E Q k)) (punctured z)
      (𝓝 (z^k + Q (field (axis ∘ a) b (plane x)))) := by
  let A := ContinuousLinearEquiv.refl ℝ Space
  let F := field (axis ∘ a) q
  have err : (fun y => F y - A (F y)) =o[𝓝 (plane x)] F := by simp [A]
  have u := E.continuous.continuousAt.tendsto.comp (second z)
  have lim := h.rescaled err (first z) u
  have atx : Tendsto (fun w : ℝ × ℂ => plane x + w.1 • E w.2) (punctured z) (𝓝 (plane x)) := by
    have ht := (first z).mono_right nhdsWithin_le_nhds
    simpa using! tendsto_const_nhds (x := plane x) |>.add (ht.smul u)
  have extra := (analyticAt_field (p := axis ∘ a) (Persistence.away off) b).continuousAt.tendsto.comp atx
  have result := Q.continuous.continuousAt.tendsto.comp (lim.add extra)
  rw [map_add, show A (H (E z)) = H (E z) from rfl, power] at result
  exact result

private theorem sample_zero {E : ℂ →ₗᵢ[ℝ] Space} {Q : Space →L[ℝ] ℂ}
    (flat : ∀ z, E z 2 = 0) (ker : ∀ y, y 2 = 0 → Q y = 0 → y = 0)
    {t : ℝ} (ht : t ≠ 0) {z : ℂ} (zero : sample a q b x E Q k t z = 0) :
    force a (q + t^k • b) (chart x E t z) = 0 := by
  let y := plane (chart x E t z)
  have eq : field (axis ∘ a) (q + t^k • b) y =
      field (axis ∘ a) q y + t^k • field (axis ∘ a) b y := by
    simp only [field, weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
      mul_div_assoc, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  have van : field (axis ∘ a) (q + t^k • b) y = 0 := by
    apply ker _ (Persistence.horizontal _ _ _)
    have h := congrArg (fun r : ℂ => t^k • r) zero
    change t^k • Q ((t^k)⁻¹ • _ + _) = t^k • (0 : ℂ) at h
    rw [← map_smul, smul_add, smul_inv_smul₀ (pow_ne_zero _ ht), smul_zero] at h
    rw [eq]
    unfold y
    rw [chart_eq flat]
    exact h
  exact Prod.ext (congrArg (fun u : Space => u 0) van) (congrArg (fun u : Space => u 1) van)

/-- Any direction in strength space whose field is nonzero at the center
splits the meridian zero into at least k distinct nearby zeros. -/
theorem at_scale (off : x.2 ≠ 0)
    (h : Principal (field (axis ∘ a) q) (plane x) H k)
    (active : field (axis ∘ a) b (plane x) ≠ 0)
    {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ y : Fin k → ℝ × ℝ, Function.Injective y ∧
      ∀ i, y i ∈ U ∧ (y i).2 ≠ 0 ∧ force a (q + t^k • b) (y i) = 0 := by
  obtain ⟨E,Q,flat,ker,power⟩ := Persistence.coordinates h (Persistence.horizontal_leading off h)
  let A (t : ℝ) (z : ℂ) := chart x E t z ∈ U ∧ (chart x E t z).2 ≠ 0
  have nz : Q (field (axis ∘ a) b (plane x)) ≠ 0 :=
    fun e => active (ker _ (Persistence.horizontal _ _ _) e)
  have good (z : ℂ) : ∀ᶠ w : ℝ × ℂ in 𝓝 (0,z),
      A w.1 w.2 ∧ (w.1 ≠ 0 → ContinuousAt (sample a q b x E Q k w.1) w.2) := by
    have cont : Continuous (Function.uncurry (chart x E)) := by
      unfold Function.uncurry chart
      fun_prop
    have tend : Tendsto (Function.uncurry (chart x E)) (𝓝 (0,z)) (𝓝 x) := by
      simpa [Function.uncurry,chart] using cont.tendsto (0,z)
    have near : ∀ᶠ w : ℝ × ℂ in 𝓝 (0,z), A w.1 w.2 :=
      (tend.eventually hu).and ((continuous_snd.continuousAt.tendsto.comp tend).eventually_ne off)
    filter_upwards [near] with w hw
    refine ⟨hw, fun _ => ?_⟩
    have safe : ∀ i, plane x + w.1 • E w.2 ≠ (axis ∘ a) i := by
      rw [← chart_eq flat]
      exact Persistence.away hw.2
    have pt : ContinuousAt (fun v => plane x + w.1 • E v) w.2 := by fun_prop
    have obs (d : Fin n → ℝ) :
        ContinuousAt (fun v => field (axis ∘ a) d (plane x + w.1 • E v)) w.2 :=
      (analyticAt_field safe d).continuousAt.comp (f := fun v => plane x + w.1 • E v) pt
    exact Q.continuous.continuousAt.comp (f := fun v =>
      (w.1^k)⁻¹ • field (axis ∘ a) q (plane x + w.1 • E v) +
      field (axis ∘ a) b (plane x + w.1 • E v))
      ((continuousAt_const.smul (obs q)).add (obs b))
  filter_upwards [many h.pos nz (sample_limit h off power b) good, self_mem_nhdsWithin]
    with t ⟨v,inj,hv⟩ ht
  exact ⟨chart x E t ∘ v,(chart_inj flat ht).comp inj, fun i =>
    ⟨(hv i).1.1, (hv i).1.2, sample_zero flat ker ht (hv i).2⟩⟩

theorem single_active (a : Fin n → ℝ) (off : x.2 ≠ 0) (l : Fin n) :
    field (axis ∘ a) (Pi.single l 1) (plane x) ≠ 0 := by
  have ne : plane x ≠ (axis ∘ a) l := Persistence.away off l
  rw [field, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · exact smul_ne_zero (div_ne_zero (by simp) (pow_ne_zero _ (dist_ne_zero.mpr ne)))
      (sub_ne_zero.mpr ne)
  · intro i _ hi
    simp [weight, hi]

theorem root_scale (hk : 0 < k) :
    Tendsto (fun s : ℝ => s ^ (k : ℝ)⁻¹) (𝓝[>] 0) (𝓝[≠] 0) := by
  have pos : 0 < (k : ℝ)⁻¹ := by positivity
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa [Real.zero_rpow pos.ne'] using!
      (Real.continuousAt_rpow_const 0 _ (Or.inr pos.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (Real.rpow_pos_of_pos (show 0 < s from hs) _).ne'

end Splitting

theorem split_direction (off : x.2 ≠ 0)
    (h : Principal (field (axis ∘ a) q) (plane x) H k)
    (active : field (axis ∘ a) b (plane x) ≠ 0)
    {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ y : Fin k → ℝ × ℝ, Function.Injective y ∧
      ∀ i, y i ∈ U ∧ (y i).2 ≠ 0 ∧ force a (q + s • b) (y i) = 0 := by
  filter_upwards [(Splitting.root_scale h.pos).eventually (Splitting.at_scale off h active hu),
    self_mem_nhdsWithin] with s he hs
  rwa [Real.rpow_inv_natCast_pow (show 0 < s from hs).le h.pos.ne'] at he

theorem split_one (off : x.2 ≠ 0)
    (h : Principal (field (axis ∘ a) q) (plane x) H k) (l : Fin n)
    {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ y : Fin k → ℝ × ℝ, Function.Injective y ∧
      ∀ i, y i ∈ U ∧ (y i).2 ≠ 0 ∧ force a (q + s • Pi.single l 1) (y i) = 0 :=
  split_direction off h (Splitting.single_active a off l) hu

end
end Max.Hypotheses.PolyMax.Meridian
