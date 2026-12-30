import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Detection
import Max.Hypotheses.PolyMax.LocalSlice.Coordinates

/-! # Weighted bounds in translated planes through a neighborhood -/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Filter Topology Multiple
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x v w : Space} {k : ℕ}
  {P : MvPolynomial (Fin 3) ℝ}

/-- A radial order lower bound. The implied constant and neighborhood
may depend on the direction. -/
def RayOrder (f : Space → Space) (x : Space) (j : ℕ) : Prop :=
  ∀ d : Space, ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f (x + t • d)‖ ≤ K * t ^ j

theorem ray_order (a : Principal f x H k) : RayOrder f x k := by
  intro d
  refine ⟨‖d‖ ^ k + ‖H d‖ + 1, by positivity, ?_⟩
  have lim : Tendsto (fun t : ℝ => t • d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := d))
  filter_upwards [self_mem_nhdsWithin, lim.eventually (a.error.bound zero_lt_one)] with t ht err
  change 0 < t at ht
  have le := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans err)
  rw [a.hom, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
    Real.norm_of_nonneg (pow_nonneg ht.le k)] at le
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ t ^ k * ‖d‖ ^ k)] at le
  linarith [pow_pos ht k]

universe a

/-- A single ball and all translates of the chosen plane. Each sampled
point of order at least `j` costs `j²` in the same count. -/
def WeightedBound (f : Space → Space) (x v w : Space) (δ : ℝ) (k : ℕ) : Prop :=
  ∀ {ι : Type a} [Fintype ι] (y : ι → Space) (j : ι → ℕ) (c : Space),
    Function.Injective y → (∀ i, y i ∈ Metric.ball x δ) →
    (∀ i, y i - c ∈ Submodule.span ℝ {v, w}) → (∀ i, 0 < j i) →
    (∀ i, RayOrder f (y i) (j i)) → ∑ i, j i ^ 2 ≤ k ^ 2

variable {δ : ℝ} {ι : Type a} [Fintype ι]

theorem WeightedBound.principal (bound : WeightedBound.{a} f x v w δ k)
    {y : ι → Space} {j : ι → ℕ} {c : Space} (inj : Function.Injective y)
    (near : ∀ i, y i ∈ Metric.ball x δ)
    (parallel : ∀ i, y i - c ∈ Submodule.span ℝ {v, w})
    (fields : ∀ i, ∃ K, Principal f (y i) K (j i)) : ∑ i, j i ^ 2 ≤ k ^ 2 := by
  choose K hK using fields
  exact bound y j c inj near parallel (fun i => (hK i).pos) (fun i => ray_order (hK i))

theorem WeightedBound.mono {δ' : ℝ} (bound : WeightedBound.{a} f x v w δ k)
    (le : δ' ≤ δ) : WeightedBound.{a} f x v w δ' k :=
  fun y j c inj near => bound y j c inj (fun i => Metric.ball_subset_ball le (near i))

private theorem profile_order {z : ℝ × ℝ} {y u : Space} {r : ℝ} {m : ℕ}
    (eq : x + r • planePoint v w u r z = y) (a : RayOrder f y (m + 1)) (b : Space) :
    Order (profile f x v w u r b) z m := by
  intro d
  obtain ⟨K, pos, bd⟩ := a (r • (d.1 • v + d.2 • w))
  refine ⟨K * ‖b‖ + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, bd] with t ht le
  change 0 < t at ht
  have move : x + r • planePoint v w u r (z + t • d) =
      y + t • (r • (d.1 • v + d.2 • w)) := by
    rw [← eq]
    simp only [planePoint, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      add_smul, smul_add, smul_eq_mul, mul_smul]
    rw [smul_comm r t, smul_comm r t]
    abel
  rw [profile, move, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans ?_)
  linarith [pow_pos ht (m + 1)]

/-- The weighted bound for an arbitrary analytic field with a transverse
principal potential. -/
theorem weighted_bound (h : Principal f x H k) (an : AnalyticAt ℝ f x)
    (pot : PrincipalPotential H k P) (plane : HarmonicForm.Transverse P v w) :
    ∃ δ > 0, WeightedBound.{a} f x v w δ k := by
  obtain ⟨p, hp⟩ := an
  obtain ⟨r, cert, hr⟩ := ((detection.{a} h hp pot plane).and eventually_mem_nhdsWithin).exists
  obtain ⟨δ, pos, coord⟩ := coordinates (pot.independent h plane) x hr
  refine ⟨δ, pos, ?_⟩
  intro J _ y j c inj near parallel positive orders
  cases isEmpty_or_nonempty J with
  | inl empty => simp
  | inr ne =>
    obtain ⟨i₀⟩ := ne
    obtain ⟨u, hu, coords⟩ := coord _ (near i₀)
    have diff (i : J) : y i - y i₀ ∈ Submodule.span ℝ {v, w} := by
      simpa using (Submodule.span ℝ {v, w}).sub_mem (parallel i) (parallel i₀)
    choose z small eq using fun i => coords _ (near i) (diff i)
    have zi : Function.Injective z := by
      intro i l e
      apply inj
      rw [← eq i, ← eq l, e]
    have order (b : Space) (i : J) :
        Order (profile f x v w u r b) (z i) (j i - 1) :=
      profile_order (eq i) (by rw [Nat.sub_add_cancel (positive i)]; exact orders i) b
    simpa only [Nat.sub_add_cancel (positive _)] using
      count (cert u hu) zi small (order v) (order w)

end
end Max.Hypotheses.PolyMax.LocalSlice
