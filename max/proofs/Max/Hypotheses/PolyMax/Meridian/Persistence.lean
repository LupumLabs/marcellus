import Max.Hypotheses.PolyMax.Meridian.Persistence.Power
import Max.Hypotheses.PolyMax.Splitting.Winding

/-! # Persistence of meridional zeros under changes of all strengths

The principal field on a normal disk to the equilibrium circle is
a nonconstant complex power after a real-linear change of the target.
A strict winding estimate survives on a fixed small circle.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Metric Asymptotics

set_option autoImplicit false
noncomputable section

namespace Persistence

/-- A power to leading order has a zero nearby after any small continuous
change of the parameters. Uniformity is only needed on one circle. -/
theorem stable {A : Type*} [TopologicalSpace A] {f : A → ℂ → ℂ}
    {q : A} {k : ℕ} (pos : 0 < k)
    (err : (fun z => f q z - z^k) =o[𝓝 0] (fun z : ℂ => ‖z‖^k))
    {S : Set ℂ} (near : S ∈ 𝓝 0)
    (cont : ∀ z ∈ S, ∀ a, ContinuousAt (Function.uncurry f) (a,z)) :
    ∀ᶠ a in 𝓝 q, ∃ z ∈ S, f a z = 0 := by
  obtain ⟨R,posR,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem near (err.bound (by norm_num : (0 : ℝ) < 1/2)))
  let r := R/2
  have hr : 0 < r := half_pos posR
  have lt : r < R := half_lt_self posR
  have keep : ∀ᶠ a in 𝓝 q, ∀ z ∈ sphere (0 : ℂ) r, ‖f a z - z^k‖ < r^k := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    obtain ⟨mem,bd⟩ := sub (sphere_subset_ball lt hz)
    have strict : ‖f q z - z^k‖ < r^k := by
      change ‖_‖ ≤ _ * ‖‖z‖ ^ k‖ at bd
      rw [mem_sphere_zero_iff_norm.mp hz, Real.norm_of_nonneg (by positivity)] at bd
      exact bd.trans_lt (mul_lt_of_lt_one_left (by positivity) (by norm_num))
    exact ((cont z mem q).sub (continuousAt_snd.pow k)).norm.eventually (gt_mem_nhds strict)
  filter_upwards [keep] with a ha
  have c : ContinuousOn (f a) (ball (0 : ℂ) R) := by
    intro z hz
    exact ((cont z (sub hz).1 a).comp (f := fun w => (a,w))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨z,hz,zero⟩ := exists_zero_near_power pos hr lt c ha
  exact ⟨z,(sub hz).1,zero⟩

variable {n : ℕ}

private theorem continuous_field (a : Fin n → ℝ) (o : Space)
    (E : ℂ →ₗᵢ[ℝ] Space) {z : ℂ} (off : ∀ i, o + E z ≠ (axis ∘ a) i)
    (q : Fin n → ℝ) :
    ContinuousAt (fun y : (Fin n → ℝ) × ℂ => field (axis ∘ a) y.1 (o + E y.2)) (q,z) := by
  have hc : ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × ℂ => o + E y.2) (q,z) :=
    contDiffAt_const.add (E.toContinuousLinearMap.contDiff.contDiffAt.comp _ contDiffAt_snd)
  suffices h : ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × ℂ =>
      field (axis ∘ a) y.1 (o + E y.2)) (q,z) from h.continuousAt
  apply ContDiffAt.sum
  intro i _
  have coord := (contDiff_apply ℝ ℝ i).contDiffAt.comp (q,z) (contDiffAt_fst (n := 1))
  exact (coord.div ((hc.dist ℝ contDiffAt_const (off i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))).smul (hc.sub contDiffAt_const)

theorem persist_at {a q : Fin n → ℝ} {x : ℝ × ℝ} {k : ℕ} {H : Space → Space}
    (off : x.2 ≠ 0) (h : Principal (field (axis ∘ a) q) (plane x) H k)
    {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ q' in 𝓝 q, ∃ y ∈ U, force a q' y = 0 := by
  obtain ⟨E,Q,flat,ker,power⟩ := coordinates h (horizontal_leading off h)
  let chart (z : ℂ) := (x.1 + E z 0, x.2 + E z 1)
  have eq (z) : plane (chart z) = plane x + E z := by
    ext i
    fin_cases i <;> simp [chart, plane, flat]
  let S := {z | chart z ∈ U ∧ (chart z).2 ≠ 0}
  have near : S ∈ 𝓝 (0 : ℂ) := by
    have hc : Continuous chart := by unfold chart; fun_prop
    have lim : Tendsto chart (𝓝 0) (𝓝 x) := by simpa [chart] using hc.tendsto 0
    exact (lim.eventually hu).and
      ((continuous_snd.continuousAt.tendsto.comp lim).eventually_ne off)
  let f (b : Fin n → ℝ) (z : ℂ) := Q (field (axis ∘ a) b (plane x + E z))
  have err : (fun z => f q z - z^k) =o[𝓝 0] (fun z : ℂ => ‖z‖^k) := by
    have te : Tendsto E (𝓝 0) (𝓝 0) := by simpa using E.continuous.tendsto 0
    have rem := (Q.isBigO_comp _ _).trans_isLittleO (h.error.comp_tendsto te)
    simpa only [Function.comp_def, E.norm_map, map_sub, power] using! rem
  have cont (z) (hz : z ∈ S) (b : Fin n → ℝ) : ContinuousAt (Function.uncurry f) (b,z) := by
    apply Q.continuous.continuousAt.comp (f := fun u : (Fin n → ℝ) × ℂ =>
      field (axis ∘ a) u.1 (plane x + E u.2))
    exact continuous_field _ _ _ (by rw [← eq]; exact away hz.2) b
  filter_upwards [stable h.pos err near cont] with b hb
  obtain ⟨z,hz,zero⟩ := hb
  have van : field (axis ∘ a) b (plane (chart z)) = 0 := by
    apply ker _ (horizontal _ _ _)
    rw [eq]
    exact zero
  exact ⟨chart z,hz.1,by simp [force, van]⟩

end Persistence

/-- Every off-axis meridian zero of a nontrivial collinear configuration
persists locally, including zeros of order greater than one. -/
theorem persists {n : ℕ} {a q : Fin n → ℝ} {x : ℝ × ℝ} (ha : Function.Injective a)
    (act : ∃ i, q i ≠ 0) (off : x.2 ≠ 0) (zero : force a q x = 0)
    {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 x) : ∀ᶠ q' in 𝓝 q, ∃ y ∈ U, force a q' y = 0 := by
  have inj : Function.Injective (axis ∘ a) :=
    fun _ _ h => ha (congrArg (fun t : Space => t 0) h)
  obtain ⟨_,_,_,h⟩ := exists_coulomb_principal inj act (Persistence.equilibrium off zero)
  exact Persistence.persist_at off h hu

end
end Max.Hypotheses.PolyMax.Meridian
