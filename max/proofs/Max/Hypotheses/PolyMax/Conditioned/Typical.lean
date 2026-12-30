import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Conditioned
import Max.Hypotheses.PolyMax.Conditioned.Probability
import Max.Hypotheses.PolyMax.Conditioned.WeakSite
import Max.Hypotheses.PolyMax.Index

/-! # Almost sure regularity and the positive lower bound

For each fixed active site and ball, the probability that the site
witnesses a weak root tends to zero with increasing precision. Taking
countably many balls rules out degenerate equilibria everywhere. For
positive strengths the signed index then gives at least m - 1 roots.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Finset Filter Function MeasureTheory Topology

set_option autoImplicit false

variable {m : ℕ} {q : Fin m → ℝ}

namespace SectionBound

variable {μ : Measure (Fin m → Space)} {D : ENNReal} (law : SectionBound μ D)

include law

/-- An active linear combination of the sampled sites has no atoms. -/
theorem ae_sum_ne (active : ∃ i, q i ≠ 0) (b : Space) :
    ∀ᵐ p ∂μ, (∑ i, q i • p i) ≠ b := by
  obtain ⟨i,hi⟩ := active
  have cont : Continuous (fun p : Fin m → Space => ∑ j, q j • p j) := by fun_prop
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine ((law i (measurableSet_eq_fun cont.measurable measurable_const) (B := 0) ?_).trans_eq
    (mul_zero _)).antisymm bot_le
  intro p
  have eq (z : Space) : ∑ j, q j • update p i z j =
      q i • z + ∑ j ∈ univ.erase i, q j • p j := by
    rw [← add_sum_erase _ _ (mem_univ i), update_self]
    exact congrArg (q i • z + ·) (sum_congr rfl fun j hj => by
      rw [update_of_ne (mem_erase.mp hj).1])
  apply le_of_eq
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  change ∑ j, q j • update p i x j = b at hx
  change ∑ j, q j • update p i y j = b at hy
  rw [eq] at hx hy
  exact (smul_right_inj hi).mp (add_right_cancel (hx.trans hy.symm))

theorem ae_injective : ∀ᵐ p ∂μ, Function.Injective p := by
  suffices ∀ᵐ p ∂μ, ∀ i j, p i = p j → i = j from
    this.mono fun _ h _ _ => h _ _
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases e : i = j
  · exact ae_of_all _ fun _ _ => e
  let c (k : Fin m) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have active : ∃ k, c k ≠ 0 := ⟨i, by simp [c, e]⟩
  filter_upwards [law.ae_sum_ne active 0] with p hp
  simp [c, sub_smul, ite_smul, sum_sub_distrib] at hp
  exact fun h => (hp (sub_eq_zero.mpr h)).elim

private theorem ae_not_always_weak {i : Fin m} (hi : q i ≠ 0) (R : ℝ) :
    ∀ᵐ p ∂μ, ¬ ∀ L, WeakSite p q i L R := by
  have decay : Tendsto (fun L : ℕ => 96 * (m : ℝ)^3 / 2^L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have lim := ENNReal.Tendsto.mul_const (b := volume (Metric.closedBall (0 : Space) R))
    (ENNReal.tendsto_ofReal decay) (.inr measure_closedBall_lt_top.ne)
  rw [ENNReal.ofReal_zero, zero_mul] at lim
  rw [ae_iff]
  simp only [not_not]
  have meas : MeasurableSet {p | ∀ L, WeakSite p q i L R} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun L => measurableSet_weakSite q i L R)
  refine ((law i meas (B := 0) ?_).trans_eq (mul_zero _)).antisymm bot_le
  intro p
  refine ge_of_tendsto lim (Eventually.of_forall fun L => ?_)
  exact (measure_mono (show {z | ∀ k, WeakSite (update p i z) q i k R} ⊆
    {z | WeakSite (update p i z) q i L R} from fun _ h => h L)).trans
      (volume_weakSite p q i L R hi)

/-- All equilibria are regular almost surely, even if some strengths vanish. -/
theorem ae_regular (active : ∃ i, q i ≠ 0) :
    ∀ᵐ p ∂μ, ∀ x, Equilibrium p q x → Nondegenerate p q x := by
  have good : ∀ᵐ p ∂μ, ∀ i, q i ≠ 0 → ∀ R : ℕ, ¬ ∀ L, WeakSite p q i L R := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : q i = 0
    · exact ae_of_all _ fun _ hi' => (hi' hi).elim
    exact (ae_all_iff.mpr fun R : ℕ => law.ae_not_always_weak hi R).mono fun _ h _ => h
  filter_upwards [good] with p hp
  intro x root
  obtain ⟨j,hj⟩ := active
  obtain ⟨i,_,dom⟩ := exists_max_image univ (fun k => |q k| / dist x (p k)^3) ⟨j,mem_univ j⟩
  have hi : q i ≠ 0 := by
    have pos := (div_pos (abs_pos.mpr hj)
      (pow_pos (dist_pos.mpr (root.1 j)) 3)).trans_le (dom j (mem_univ j))
    intro h
    simp [h] at pos
  obtain ⟨R,hr⟩ := exists_nat_ge ‖x‖
  by_contra bad
  exact hp i hi R fun L => ⟨x,hr,root,fun h => bad (h.nondegenerate ⟨j,hj⟩),
    fun k => dom k (mem_univ k)⟩

end SectionBound

theorem ae_config_sum_ne (active : ∃ i, q i ≠ 0) (b : Space) :
    ∀ᵐ p ∂configLaw m, (∑ i, q i • p i) ≠ b :=
  (SectionBound.cube m).ae_sum_ne active b

theorem ae_config_injective (m : ℕ) : ∀ᵐ p ∂configLaw m, Function.Injective p :=
  (SectionBound.cube m).ae_injective

theorem ae_config_regular (active : ∃ i, q i ≠ 0) :
    ∀ᵐ p ∂configLaw m, ∀ x, Equilibrium p q x → Nondegenerate p q x :=
  (SectionBound.cube m).ae_regular active

theorem ae_config_finite (active : ∃ i, q i ≠ 0) :
    ∀ᵐ p ∂configLaw m, {x | Equilibrium p q x}.Finite := by
  filter_upwards [ae_config_regular active] with p reg
  exact (isolated_equilibria_finite p q).1.subset fun x hx =>
    ⟨hx,(reg x hx).isolated.mono fun _ h e => h e.2⟩

/-- Every fixed choice of positive strengths gives at least m - 1
nondegenerate equilibria almost surely under independent cube sampling. -/
theorem typical_positive [NeZero m] (hq : ∀ i, 0 < q i) :
    ∀ᵐ p ∂configLaw m, ((m - 1 : ℕ) : ℕ∞) ≤ (Challenge.nondegenerateEquilibria q p).encard := by
  filter_upwards [ae_config_injective m, ae_config_regular (q := q) ⟨0,(hq 0).ne'⟩] with p inj reg
  obtain ⟨s,zeros,num⟩ := Index.positive_count inj hq reg
  have sub : (s : Set Space) ⊆ Challenge.nondegenerateEquilibria q p := fun x hx =>
    Challenge.mem_nondegenerate_iff.mpr (reg x ((zeros x).mp hx))
  refine le_trans ?_ (Set.encard_le_encard sub)
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.coe_le_coe, num]
  exact Nat.le_add_right _ _

theorem typical (m : ℕ) (hm : 0 < m) :
    ∀ᵐ p ∂configLaw m, ((m - 1 : ℕ) : ℕ∞) ≤
      (Challenge.nondegenerateEquilibria (fun _ => 1) p).encard := by
  letI : NeZero m := ⟨hm.ne'⟩
  exact typical_positive (fun _ => zero_lt_one)

end Max.Hypotheses.PolyMax.Conditioned
