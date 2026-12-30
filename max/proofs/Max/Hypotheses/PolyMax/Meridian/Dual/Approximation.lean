import Max.Hypotheses.PolyMax.Meridian.Dual.Interpolation
import Max.Hypotheses.PolyMax.Meridian.Dual.Transfer

/-! # Coincident profiles and zero heights

First subtract a small common constant from the affine numerators.
The new sum is negative at every sampled zero and remains positive at
positive samples. Now move the heights to distinct positive values,
preserving these strict inequalities. The two-sided transfer lemma
gives the same bound for all isolated zeros in the original domain.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Dual

open Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def valid (a b : Fin n → ℝ) (t : ℝ) : Prop := ∀ i, 0 < (a i - t)^2 + b i ^ 2

private def height (b : Fin n → ℝ) (ε : ℝ) (i : Fin n) := |b i| + ((i.val:ℝ) + 1)*ε

private theorem distinct (b : Fin n → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Function.Injective (height b ε) := by
  suffices ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, height b ε i = height b ε j → i = j from
    this.mono fun _ h _ _ e => h _ _ e
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : |b i| = |b j|
  · filter_upwards [self_mem_nhdsWithin] with ε hε eq
    change 0 < ε at hε
    rw [height, height, e, add_right_inj, mul_left_inj' hε.ne', add_left_inj] at eq
    exact Fin.ext (by exact_mod_cast eq)
  have d : Continuous (fun ε => height b ε i - height b ε j) := by
    unfold height
    fun_prop
  have low : height b 0 i - height b 0 j ≠ 0 := by simpa [height, sub_ne_zero] using e
  filter_upwards [mem_nhdsWithin_of_mem_nhds (d.continuousAt.eventually_ne low)] with ε hε eq
  exact (hε (sub_eq_zero.mpr eq)).elim

private theorem lifted_cont (a b A B : Fin n → ℝ) {t : ℝ} (ok : valid a b t) :
    ContinuousAt (fun ε => profile a (height b ε) A B t) 0 := by
  unfold profile kernel
  rw [ContinuousAt]
  refine tendsto_finsetSum univ fun i _ => ?_
  apply ContinuousAt.mul continuousAt_const
  refine ContinuousAt.div continuousAt_const ?_ ?_
  · unfold height
    fun_prop
  exact pow_ne_zero _ (Real.sqrt_pos.mpr (by simpa [height] using ok i)).ne'

private theorem lift_zero (a b A B : Fin n → ℝ) (t : ℝ) :
    profile a (height b 0) A B t = profile a b A B t := by
  simp [profile, kernel, height]

private theorem continuous_profile (a b A B : Fin n → ℝ) (pos : ∀ i, 0 < b i) :
    Continuous (profile a b A B) := by
  unfold profile kernel
  apply continuous_finsetSum
  intro i _
  have := pos i
  fun_prop (disch := intros; positivity)

private theorem shift [NeZero n] (a b A B : Fin n → ℝ)
    (W : Finset ℝ) (ok : ∀ t ∈ W, valid a b t) :
    ∃ C : Fin n → ℝ, C 0 ≠ 0 ∧ ∀ t ∈ W,
      (profile a b A B t = 0 → profile a b C B t < 0) ∧
      (0 < profile a b A B t → 0 < profile a b C B t) := by
  let f := profile a b A B
  let rate (t) := ∑ i, kernel (a i) (b i) t
  have pos (t) (ht : t ∈ W) : 0 < rate t :=
    sum_pos (fun i _ => div_pos one_pos (pow_pos (Real.sqrt_pos.mpr (ok t ht i)) _))
      univ_nonempty
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ W, 0 < f t → δ * rate t < f t := by
    refine (eventually_all_finset W).mpr fun t ht => ?_
    by_cases h : 0 < f t
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos h (pos t ht)))]
        with δ hδ _ using (lt_div_iff₀ (pos t ht)).mp hδ
    simp [h]
  have diff : ∀ᶠ δ in 𝓝[>] (0:ℝ), A 0 ≠ δ := by
    by_cases e : A 0 = 0
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact e.trans_ne (show 0 < δ from hδ).ne
    exact ((eventually_ne_nhds (Ne.symm e)).mono (fun _ h => h.symm)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, ne, le⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from
    self_mem_nhdsWithin).and (diff.and small)).exists
  let C (i : Fin n) := A i - δ
  refine ⟨C, sub_ne_zero.mpr ne, fun t ht => ?_⟩
  have form : profile a b C B t = f t - δ * rate t := by
    unfold f rate profile
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold C; ring
  rw [form]
  refine ⟨fun h => ?_, fun h => sub_pos.mpr (le t ht h)⟩
  rw [show f t = 0 from h, zero_sub]
  exact neg_lt_zero.mpr (mul_pos hδ (pos t ht))

private theorem perturb [NeZero n] (a b A B : Fin n → ℝ) :
    Perturb (valid a b) (profile a b A B) (2*n-1) := by
  intro W ok
  obtain ⟨C, nz, signs⟩ := shift a b A B W ok
  have good : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ W,
      (profile a b A B t = 0 → profile a (height b ε) C B t < 0) ∧
      (0 < profile a b A B t → 0 < profile a (height b ε) C B t) := by
    refine (eventually_all_finset W).mpr fun t ht => ?_
    have lim : Tendsto (fun ε => profile a (height b ε) C B t) (𝓝[>] 0)
        (𝓝 (profile a b C B t)) := by
      simpa only [lift_zero] using
        (lifted_cont a b C B (ok t ht)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    rcases lt_trichotomy (profile a b A B t) 0 with h|h|h
    · exact Eventually.of_forall fun _ => ⟨fun e => (h.ne e).elim, fun e => (h.not_gt e).elim⟩
    · filter_upwards [lim.eventually (gt_mem_nhds ((signs t ht).1 h))] with ε hε
      exact ⟨fun _ => hε, fun e => (e.ne h.symm).elim⟩
    filter_upwards [lim.eventually (lt_mem_nhds ((signs t ht).2 h))] with ε hε
    exact ⟨fun e => (h.ne' e).elim, fun _ => hε⟩
  obtain ⟨ε, he, inj, keep⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from
    self_mem_nhdsWithin).and ((distinct b).and good)).exists
  have pos (i) : 0 < height b ε i := by unfold height; positivity
  refine ⟨_, continuous_profile a _ C B pos, keep, fun U zero => ?_⟩
  have card := count_positive a _ C B pos (fun _ _ e => inj (congrArg Prod.snd e))
    ⟨0, Or.inl nz⟩ U zero
  omega

/-- The same sharp bound holds on the punctured line for isolated zeros
with arbitrary heights, duplicate profiles and signed coefficients. -/
theorem count_isolated [NeZero n] (a b A B : Fin n → ℝ)
    (T : Finset ℝ) (zero : ∀ t ∈ T, valid a b t ∧ profile a b A B t = 0)
    (isolated : ∀ t ∈ T, ∀ᶠ u in 𝓝[≠] t, profile a b A B u ≠ 0) :
    T.card ≤ 2*n-1 := by
  have neg : (fun t => -profile a b A B t) = profile a b (-A) (-B) := by
    ext t
    simp only [profile, ← sum_neg_distrib, Pi.neg_apply]
    exact sum_congr rfl fun i _ => by ring
  refine transfer (perturb a b A B) (by rw [neg]; exact perturb _ _ _ _) T zero ?_
  intro t ht
  refine Eventually.and ?_ (isolated t ht)
  refine eventually_all.mpr fun i => ?_
  have ct : Continuous (fun u => (a i-u)^2 + b i ^ 2) := by fun_prop
  exact mem_nhdsWithin_of_mem_nhds (ct.continuousAt.eventually (lt_mem_nhds ((zero t ht).1 i)))

end
end Max.Hypotheses.PolyMax.Meridian.Dual
