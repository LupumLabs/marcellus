import Navier.Analysis.ShearColumnRollExist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Navier.Analysis.ShearColumnLadderSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Extend a slab solution and realize the observations of a real roll -/

namespace Navier.Shear.Nonlinear.Column

open Real Set Filter Topology

set_option autoImplicit false
noncomputable section

namespace RollExtension

variable {f g : ℝ → ℝ} {s t T M v : ℝ}

private def join (s : ℝ) (f g : ℝ → ℝ) (t : ℝ) := if t < s then f t else g t

private theorem join_at (hf : HasDerivAt f v s) (hg : HasDerivAt g v s)
    (eq : f s = g s) : HasDerivAt (join s f g) v s := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := s)]
  apply HasDerivWithinAt.union
  · apply hf.hasDerivWithinAt.congr
    · intro t ht
      rcases lt_or_eq_of_le (mem_Iic.mp ht) with h|rfl <;> simp_all [join]
    simp [join, eq]
  apply hg.hasDerivWithinAt.congr
  · intro t ht
    simp [join, not_lt.mpr (mem_Ici.mp ht)]
  simp [join]

private theorem join_lt (ht : t < s) : join s f g =ᶠ[𝓝 t] f := by
  filter_upwards [gt_mem_nhds ht] with u hu
  exact if_pos hu

private theorem join_gt (ht : s < t) : join s f g =ᶠ[𝓝 t] g := by
  filter_upwards [lt_mem_nhds ht] with u hu
  exact if_neg (not_lt.mpr (le_of_lt hu))

/-- A bounded continuation that matches the value and derivative at one end. -/
private def wing (f : ℝ → ℝ) (s t : ℝ) := f s + deriv f s * sin (t-s)

private theorem wing_rate (f : ℝ → ℝ) (s t : ℝ) :
    HasDerivAt (wing f s) (deriv f s * cos (t-s)) t := by
  simpa only [wing, mul_one] using! ((((hasDerivAt_id' t).sub_const s).sin.const_mul
    (deriv f s)).const_add (f s))

def extend (T : ℝ) (f : ℝ → ℝ) := join 0 (wing f 0) (join T f (wing f T))

theorem inside (ht : t ∈ Icc 0 T) : extend T f t = f t := by
  unfold extend join
  rw [if_neg (not_lt.mpr ht.1)]
  rcases lt_or_eq_of_le ht.2 with h|rfl
  · exact if_pos h
  simp [wing]

theorem rate (h : HasDerivAt f v t) (ht : t ∈ Icc 0 T) :
    HasDerivAt (extend T f) v t := by
  have right : HasDerivAt (join T f (wing f T)) v t := by
    rcases lt_or_eq_of_le ht.2 with a|rfl
    · exact h.congr_of_eventuallyEq (join_lt a)
    apply join_at h
    · simpa [h.deriv] using wing_rate f t t
    simp [wing]
  rcases lt_or_eq_of_le ht.1 with a|rfl
  · exact right.congr_of_eventuallyEq (join_gt a)
  refine join_at ?_ right ?_
  · simpa [h.deriv] using wing_rate f 0 0
  have eq := inside (f := f) ht
  simpa [extend, join, wing] using eq.symm

private theorem wing_bound (ha : |f s| ≤ M) (hb : |deriv f s| ≤ M) (t : ℝ) :
    DifferentiableAt ℝ (wing f s) t ∧ |wing f s t| ≤ 2*M ∧ |deriv (wing f s) t| ≤ M := by
  refine ⟨(wing_rate f s t).differentiableAt, ?_, ?_⟩
  · unfold wing
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [ha, hb, mul_le_of_le_one_right (abs_nonneg (deriv f s)) (abs_sin_le_one (t-s))]
  rw [(wing_rate f s t).deriv, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hb

theorem bounds (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ f s ∧ |f s| ≤ M ∧ |deriv f s| ≤ M) (t : ℝ) :
    DifferentiableAt ℝ (extend T f) t ∧ |extend T f t| ≤ 2*M ∧
      |deriv (extend T f) t| ≤ M := by
  by_cases neg : t < 0
  · have eq : extend T f =ᶠ[𝓝 t] wing f 0 := join_lt neg
    have start := (h 0 (left_mem_Icc.mpr hT)).2
    obtain ⟨hd,hv,hr⟩ := wing_bound start.1 start.2 t
    exact ⟨hd.congr_of_eventuallyEq eq, by rwa [eq.eq_of_nhds], by rwa [eq.deriv_eq]⟩
  by_cases big : T < t
  · have eq : extend T f =ᶠ[𝓝 t] wing f T :=
      (join_gt (hT.trans_lt big)).trans (join_gt big)
    have stop := (h T (right_mem_Icc.mpr hT)).2
    obtain ⟨hd,hv,hr⟩ := wing_bound stop.1 stop.2 t
    exact ⟨hd.congr_of_eventuallyEq eq, by rwa [eq.eq_of_nhds], by rwa [eq.deriv_eq]⟩
  have ht : t ∈ Icc 0 T := ⟨le_of_not_gt neg,le_of_not_gt big⟩
  obtain ⟨hd,hv,hr⟩ := h t ht
  have he := rate hd.hasDerivAt ht
  exact ⟨he.differentiableAt, by rw [inside ht]; linarith [abs_nonneg (f t)], by rwa [he.deriv]⟩

private theorem majorant {q : ℤ → ℝ → ℝ} {A σ : ℝ}
    (ha : 0 ≤ A) (smooth : ∀ j, Differentiable ℝ (q j))
    (cap : ∀ j t, |q j t| ≤ 2*(A/(1+(j:ℝ)^2)) ∧ |deriv (q j) t| ≤ A/(1+(j:ℝ)^2))
    (hs : σ ∈ ({-1,1} : Set ℝ)) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n t, ‖2 * foldRoll q σ n t * deriv (foldRoll q σ n) t‖ ≤ u n := by
  have series : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : (1:ℕ) < 2))
  refine ⟨_, series.mul_left (16*A^2), ?_⟩
  intro n t
  let j : ℤ := n+1
  let d := A/(1+(j:ℝ)^2)
  have hj : (j:ℝ) = (n:ℝ)+1 := by simp [j]
  have h1 := cap j t
  have h2 := cap (-j) t
  rw [Int.cast_neg, neg_sq] at h2
  have hs' : |σ * (-1)^(n+1)| = 1 := by
    rcases hs with h|h <;> simp_all only [mem_singleton_iff, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
  have fold (x y : ℝ) : |x + σ * (-1)^(n+1) * y| ≤ |x| + |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, hs', one_mul])
  have val : |foldRoll q σ n t| ≤ 4*d := by
    exact (fold _ _).trans (by unfold d; linarith only [h1.1, h2.1])
  have rate := (smooth j t).hasDerivAt.add
    ((smooth (-j) t).hasDerivAt.const_mul (σ * (-1)^(n+1)))
  have speed : |deriv (foldRoll q σ n) t| ≤ 2*d := by
    exact (congrArg abs rate.deriv).trans_le ((fold _ _).trans (by
      unfold d; linarith only [h1.2, h2.2]))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left val (by norm_num)) speed
    (abs_nonneg _) (by unfold d; positivity)).trans ?_
  unfold d
  rw [hj]
  field_simp
  nlinarith [sq_nonneg ((n:ℝ)+1), sq_nonneg (((n:ℝ)+1)^2)]

end RollExtension

open RollExtension

/-- A one-dimensional launch coordinate suffices along the passive
adjoint. Extra spend can include a constant drift. -/
theorem realize_roll {T b s : ℝ} (ht : 0 ≤ T) (hb : 0 ≤ b) (hs : b^2 ≤ s)
    {θ : ℝ → ℝ} (phase : Continuous θ) :
    ∃ c : Response ℝ, c.roll = b ∧ c.spend = s ∧
      ∃ p : RollLadder c T (exp (-T)*b), p.phase = θ := by
  let k := exp (-T)*b
  obtain ⟨q,A,hA,initial,rows,values,speeds⟩ := roll_exists ht (show 0 ≤ k by unfold k; positivity)
  let u := fun j => extend T (q j)
  have hu (j : ℤ) (t : ℝ) : DifferentiableAt ℝ (u j) t ∧
      |u j t| ≤ 2*(A/(1+(j:ℝ)^2)) ∧ |deriv (u j) t| ≤ A/(1+(j:ℝ)^2) := by
    refine bounds ht (fun x hx => ⟨(rows j x hx).differentiableAt, ?_, speeds j x hx⟩) t
    refine (values j x hx).trans (div_le_div_of_nonneg_left hA (by positivity) ?_)
    nlinarith [sq_nonneg (j:ℝ), sq_nonneg ((j:ℝ)^2)]
  have smooth (j : ℤ) : Differentiable ℝ (u j) := fun t => (hu j t).1
  let source := fun t => 6 * exp (-t) * (cos (θ t) * u 0 t)
  have ct : Continuous source := by
    have := (smooth 0).continuous
    unfold source
    fun_prop
  let W := fun t => ∫ x in (0:ℝ)..t, source x
  let mass := u 0 T ^ 2 + ∑' n : ℕ, (u (n+1) T ^ 2 + u (-(n+1)) T ^ 2)
  have pos : 0 ≤ mass := add_nonneg (sq_nonneg _) (tsum_nonneg fun n => by positivity)
  let c : Response ℝ := ⟨s, b, W T + source T, exp (-T)*√mass, hb, hs⟩
  refine ⟨c, rfl, rfl, {
    q := u, W := W, phase := θ, coupling := rfl, seed := ?_, row := ?_, smooth := smooth
    bound := fun σ hs => RollExtension.majorant hA smooth (fun j t => (hu j t).2) hs
    passive := ?_, start := by simp [W], source := ?_, forced := rfl }, rfl⟩
  · intro j
    exact (inside (left_mem_Icc.mpr ht)).trans (initial j)
  · intro j t h
    simp only [u, inside h]
    exact RollExtension.rate (rows j t h) h
  · change ‖exp (-T)*√mass‖^2 = exp (-T)^2 * mass
    rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt pos]
  · intro t _
    exact intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 t)
      ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt

end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.realize_roll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.realize_roll
