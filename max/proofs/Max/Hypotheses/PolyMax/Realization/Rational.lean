import Max.Hypotheses.PolyMax.Planar.Geometry
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Rational spanning approximations on the unit sphere

Reflect a fixed rational pole across a plane with a rational normal.
Missing any prescribed affine plane requires only that the normal
avoid a nonzero quadratic. Choose points successively so that their
affine span grows until it fills the ambient space.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Filter Topology Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def axis (i : Fin 3) : Space := EuclideanSpace.single i 1
private def reflect (y : Space) := (ℝ ∙ y)ᗮ.reflection (axis 0)
private def cast (v : Fin 3 → ℚ) : Space := WithLp.toLp 2 (fun j => (v j : ℝ))

private theorem unit_axis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

private theorem formula (y : Space) :
    reflect y = axis 0 - (2 * ⟪axis 0,y⟫ / ‖y‖ ^ 2) • y := by
  rw [reflect, Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  change -(2 • (⟪y,axis 0⟫ / ‖y‖^2) • y - axis 0) = _
  rw [neg_sub, real_inner_comm y, mul_div_assoc, mul_smul, two_smul, two_smul]

private theorem preimage {x : Space} (hx : ‖x‖ = 1) :
    ∃ y : Space, y ≠ 0 ∧ reflect y = x := by
  by_cases e : axis 0 = x
  · refine ⟨axis 1, norm_ne_zero_iff.mp (by simp [unit_axis]), ?_⟩
    rw [formula, ← e]
    simp [axis, EuclideanSpace.inner_single_left]
  exact ⟨axis 0 - x, sub_ne_zero.mpr e, Submodule.reflection_sub ((unit_axis _).trans hx.symm)⟩

private theorem cast_dense : DenseRange cast := by
  have h : DenseRange (fun (v : Fin 3 → ℚ) j => (v j : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin 3 => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  have hs : Function.Surjective (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) :=
    fun x => ⟨x.ofLp, rfl⟩
  exact hs.denseRange.comp h (PiLp.continuous_toLp 2 (fun _ => ℝ))

private theorem reflect_cast (v : Fin 3 → ℚ) : ∃ w, cast w = reflect (cast v) := by
  refine ⟨fun j => (if j = 0 then 1 else 0) - (2 * v 0 / (∑ i, v i ^ 2)) * v j, ?_⟩
  have norm : ‖cast v‖^2 = ∑ i, (v i : ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by
      change ‖(v i : ℝ)‖^2 = _
      rw [Real.norm_eq_abs, sq_abs]
  rw [formula, norm]
  ext j
  by_cases hj : j = 0 <;> simp [cast, axis, EuclideanSpace.inner_single_left, hj]

private def equation (a : Space) (b : ℝ) (y : Space) :=
  (⟪a,axis 0⟫-b) * ⟪y,y⟫ - 2 * ⟪axis 0,y⟫ * ⟪a,y⟫

private theorem analytic (a : Space) (b : ℝ) :
    AnalyticOnNhd ℝ (equation a b) Set.univ := by
  intro x _
  apply ContDiffAt.analyticAt
  exact (contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_id)).sub
    ((contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id)).mul
      (contDiffAt_const.inner ℝ contDiffAt_id))

private theorem avoid {a : Space} (ha : ‖a‖ = 1) (b : ℝ) (y : Space) :
    ∃ᶠ z in 𝓝 y, equation a b z ≠ 0 := by
  by_contra! hz
  have eq (z : Space) : equation a b z = 0 :=
    (analytic a b).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ y) hz (Set.mem_univ z)
  have orth : ⟪axis 0,axis 1⟫ = 0 := by
    simp [axis, EuclideanSpace.inner_single_left]
  have val : ⟪a,axis 0⟫ = b := by
    simpa [equation, orth, unit_axis, sub_eq_zero] using eq (axis 1)
  have zero : b = 0 := by
    have e := eq (axis 0)
    rw [equation, val, real_inner_self_eq_norm_sq, unit_axis] at e
    linarith
  have e := eq (axis 0 + a)
  have symm : ⟪axis 0,a⟫ = b := (real_inner_comm _ _).trans val
  simp [equation, inner_add_right, symm, ha, unit_axis, val, zero] at e

private theorem single_near {x a : Space} (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (b : ℝ) :
    ∃ᶠ u in 𝓝 x, ‖u‖ = 1 ∧ (∃ v, cast v = u) ∧ ⟪a,u⟫ ≠ b := by
  obtain ⟨y, hy, rfl⟩ := preimage hx
  have ct : ContinuousAt reflect y := by
    simp only [show reflect = _ from funext formula]
    have nz : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
    fun_prop
  apply ct.tendsto.frequently
  have dense : ∃ᶠ z in 𝓝 y, z ∈ Set.range cast ∧ equation a b z ≠ 0 := by
    rw [← frequently_frequently_nhds]
    refine (avoid ha b y).mono fun z hz => ?_
    exact (mem_closure_iff_frequently.mp (cast_dense z)).and_eventually
      (((analytic a b) z (Set.mem_univ z)).continuousAt.eventually_ne hz)
  refine (dense.and_eventually (eventually_ne_nhds hy)).mono ?_
  rintro _ ⟨⟨⟨v, rfl⟩, ne⟩, nz⟩
  refine ⟨(LinearIsometryEquiv.norm_map _ _).trans (unit_axis _), reflect_cast v, fun e => ne ?_⟩
  rw [formula, inner_sub_right, real_inner_smul_right] at e
  have pos : ‖cast v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr nz)
  rw [equation, real_inner_self_eq_norm_sq]
  field_simp at e
  linarith

private def good {n : ℕ} (u : Fin n → Space) :=
  (∀ i, ‖u i‖ = 1 ∧ ∃ v, cast v = u i) ∧
    min (n-1) 3 ≤ finrank ℝ (vectorSpan ℝ (Set.range u))

private def prepend {n : ℕ} (z : Space) (u : Fin n → Space) : Fin (n+1) → Space :=
  Fin.cons z u

private theorem range_prepend {n : ℕ} (z : Space) (u : Fin n → Space) :
    Set.range (prepend z u) = insert z (Set.range u) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Set.mem_insert _ _
    | succ j => exact Set.mem_insert_of_mem _ (Set.mem_range_self j)
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

private theorem grow {s : Set Space} {a z : Space} {b : ℝ} (hs : s.Nonempty)
    (level : ∀ y ∈ s, ⟪a,y⟫ = b) (off : ⟪a,z⟫ ≠ b) :
    finrank ℝ (vectorSpan ℝ s) < finrank ℝ (vectorSpan ℝ (insert z s)) := by
  obtain ⟨x, hx⟩ := hs
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_iff_le_not_ge.mpr ⟨vectorSpan_mono ℝ (Set.subset_insert _ _), ?_⟩
  intro le
  have sub : vectorSpan ℝ s ≤ LinearMap.ker (innerₗ Space a) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change ⟪a,y-x⟫ = 0
    rw [inner_sub_right, level y hy, level x hx, sub_self]
  have bad := LinearMap.mem_ker.mp (sub (le (vsub_mem_vectorSpan ℝ
    (Set.mem_insert z s) (Set.mem_insert_of_mem z hx))))
  rw [innerₗ_apply_apply, vsub_eq_sub, inner_sub_right, level x hx] at bad
  exact off (sub_eq_zero.mp bad)

private theorem add_point {n : ℕ} {x : Space} (hx : ‖x‖ = 1)
    {u : Fin n → Space} (hu : good u) :
    ∃ᶠ z in 𝓝 x, good (prepend z u) := by
  have choose : ∃ a : Space, ‖a‖ = 1 ∧ ∃ b : ℝ, ∀ z, ⟪a,z⟫ ≠ b →
      min n 3 ≤ finrank ℝ (vectorSpan ℝ (insert z (Set.range u))) := by
    by_cases enough : min n 3 ≤ finrank ℝ (vectorSpan ℝ (Set.range u))
    · exact ⟨axis 0, unit_axis _, 0, fun z _ => enough.trans
        (Submodule.finrank_mono (vectorSpan_mono ℝ (Set.subset_insert _ _)))⟩
    have pos : 0 < n := by omega
    obtain ⟨a, ha, b, level⟩ := Planar.normal
      (s := Set.range u) (coplanar_iff_finrank_le_two.mpr (by omega))
    refine ⟨a, ha, b, fun z hz => ?_⟩
    have lt := grow ⟨_, Set.mem_range_self (⟨0, pos⟩ : Fin n)⟩ level hz
    have := hu.2
    omega
  obtain ⟨a, ha, b, bound⟩ := choose
  refine (single_near hx ha b).mono fun z hz => ⟨fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact ⟨hz.1, hz.2.1⟩
    | succ j => exact hu.1 j
  · rw [range_prepend, Nat.add_sub_cancel]
    exact bound _ hz.2.2

private theorem good_near {n : ℕ} (p : Fin n → Space) (unit : ∀ i, ‖p i‖ = 1) :
    ∃ᶠ u in 𝓝 p, good u := by
  induction n with
  | zero =>
    exact (Eventually.of_forall (fun u : Fin 0 → Space =>
      (show good u from ⟨fun i => Fin.elim0 i, by simp⟩))).frequently
  | succ n ih =>
    have tail : ∃ᶠ u in 𝓝 (Fin.tail p), good u :=
      ih _ (fun i => unit i.succ)
    have first : Continuous (prepend (n := n) (p 0)) :=
      Continuous.finCons continuous_const continuous_id
    have limit : Tendsto (prepend (p 0)) (𝓝 (Fin.tail p)) (𝓝 p) := by
      simpa only [prepend, Fin.cons_self_tail] using first.tendsto (Fin.tail p)
    rw [← frequently_frequently_nhds]
    apply limit.frequently
    refine tail.mono fun u hu => ?_
    have head : Continuous (fun z => prepend z u) :=
      Continuous.finCons continuous_id continuous_const
    exact (head.tendsto _).frequently (add_point (unit 0) hu)

/-- With four or more unit points, rational approximations can always
be chosen noncoplanar, including for initially coincident sites. -/
theorem rational_near_of_four {N : ℕ} (p : Fin N → Space) (unit : ∀ i, ‖p i‖ = 1)
    (size : 4 ≤ N) :
    ∃ᶠ u : Fin N → Space in 𝓝 p, (∀ i, ‖u i‖ = 1) ∧ (¬ Coplanar ℝ (Set.range u)) ∧
      ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = u i j := by
  refine (good_near p unit).mono fun u hu => ⟨fun i => (hu.1 i).1, fun plane => ?_, ?_⟩
  · have := hu.2
    have := plane.finrank_le_two
    omega
  · choose v hv using (fun i => (hu.1 i).2)
    exact ⟨v, fun i j => congrArg (fun x : Space => x j) (hv i)⟩

/-- Approximate a spanning unit configuration by spanning rational unit configurations. -/
theorem rational_near {N : ℕ} (p : Fin N → Space) (unit : ∀ i, ‖p i‖ = 1)
    (span : ¬ Coplanar ℝ (Set.range p)) :
    ∃ᶠ u : Fin N → Space in 𝓝 p, (∀ i, ‖u i‖ = 1) ∧ (¬ Coplanar ℝ (Set.range u)) ∧
      ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = u i j := by
  apply rational_near_of_four p unit
  cases N with
  | zero => exact False.elim (span (by simp [coplanar_empty]))
  | succ n =>
    have le := finrank_vectorSpan_range_le ℝ p (Fintype.card_fin (n+1))
    rw [coplanar_iff_finrank_le_two] at span
    omega

end
end Max.Hypotheses.PolyMax.Realization
