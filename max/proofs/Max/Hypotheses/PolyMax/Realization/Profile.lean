import Max.Hypotheses.PolyMax.Realization.Weights

/-! # A smooth physical realization of the nested polynomial -/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Topology Filter Finset

set_option autoImplicit false
noncomputable section

variable {D N : ℕ} {t : ℝ}

theorem potential_smooth {p : Fin N → Space} {x : Space}
    (away : ∀ i, x ≠ p i) (q : Fin N → ℝ) :
    ContDiffAt ℝ 2 (Kelvin.potential p q) x := by
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
    (dist_ne_zero.mpr (away i))

private def evaluate (p : Fin N → Space) (x : Space) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun q := Kelvin.potential p q x
  map_add' u v := by simp [Kelvin.potential, add_div, sum_add_distrib]
  map_smul' a v := by simp [Kelvin.potential, mul_sum, mul_div_assoc]

namespace Family

variable (F : Family D N t)

/-- The exact normalized potential, defined also at scale zero. -/
def profile (z : ℝ × Space) :=
  F.mass * z.1 * areaRemainder F.p F.w D z +
    (∑ k ∈ Icc 2 D, coefficient D t k * remainder F.p (F.v k) k z) +
    z.1 * Kelvin.potential F.p 1 (z.1 • z.2)

theorem smooth {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 F.profile (0,x) := by
  have away (i) : (0 : ℝ) • x ≠ F.p i := by
    rw [zero_smul, ne_comm]
    exact norm_ne_zero_iff.mp (by rw [F.unit]; norm_num)
  have e : ContDiffAt ℝ 2 (fun z : ℝ × Space => z.1 • z.2) (0,x) :=
    contDiffAt_fst.smul contDiffAt_snd
  have h : ContDiffAt ℝ 2 (fun z => ∑ k ∈ Icc 2 D,
      coefficient D t k * remainder F.p (F.v k) k z) (0,x) :=
    ContDiffAt.sum fun _ _ => contDiffAt_const.mul (remainder_smooth _ _ _ _)
  exact (((contDiffAt_const.mul contDiffAt_fst).mul
    (areaRemainder_smooth F.p F.w D hx)).add h).add
      (contDiffAt_fst.mul ((potential_smooth away 1).comp (0,x)
        (f := fun z : ℝ × Space => z.1 • z.2) (g := Kelvin.potential F.p 1) e))

theorem limit (x : Space) :
    F.profile (0,x) = HarmonicJet.nested D t (fun j => x j) := by
  simp only [profile, mul_zero, zero_mul, zero_add, add_zero, HarmonicJet.nested]
  refine sum_congr rfl fun k hk => ?_
  rw [remainder_zero, F.mode k hk, coefficient, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (factor_ne k)]

private theorem linear (s : ℝ) (y : Space) :
    Kelvin.potential F.p (F.charges s) y =
      F.mass * Kelvin.potential F.p F.w y +
      (∑ k ∈ Icc 2 D, (s^(D-k) * coefficient D t k) * Kelvin.potential F.p (F.v k) y) +
      s^(D+1) * Kelvin.potential F.p 1 y := by
  have h : F.charges s = mix D t F.mass F.w F.v s + s^(D+1) • (1 : Fin N → ℝ) := by
    ext i
    simp [charges]
  change evaluate F.p y (F.charges s) = _
  rw [h, mix, map_add, map_add, map_smul, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- The identity holds on a neighborhood in the two variables. It can
therefore be differentiated in space at each sufficiently small scale. -/
theorem realizes {x : Space} (hx : x ≠ 0) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,x), z.1 ≠ 0 →
      Kelvin.potential F.p (F.charges z.1) (z.1 • z.2) =
        F.mass + z.1^D * F.profile z := by
  have modes : ∀ᶠ z : ℝ × Space in 𝓝 (0,x), ∀ k ∈ Icc 2 D,
      Kelvin.potential F.p (F.v k) (z.1 • z.2) =
        z.1^k * remainder F.p (F.v k) k z := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    exact (F.cancels k hk).expand F.unit (by have := (mem_Icc.mp hk).1; omega) x
  have base : ∀ᶠ z : ℝ × Space in 𝓝 (0,x), z.1 ≠ 0 →
      F.mass * Kelvin.potential F.p F.w (z.1 • z.2) =
        F.mass * (1 + z.1^(D+1) * areaRemainder F.p F.w D z) := by
    by_cases e : F.mass = 0
    · simp [e]
    filter_upwards [(F.area e).expand F.unit hx] with z hz hs using congrArg _ (hz hs)
  filter_upwards [modes, base] with z hm ha hs
  have he (k) (hk : k ∈ Icc 2 D) :
      (z.1^(D-k) * coefficient D t k) * Kelvin.potential F.p (F.v k) (z.1 • z.2) =
        z.1^D * (coefficient D t k * remainder F.p (F.v k) k z) := by
    rw [hm k hk, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (mem_Icc.mp hk).2]
  rw [F.linear, ha hs, sum_congr rfl he, ← mul_sum, profile, pow_succ]
  ring

end Family
end
end Max.Hypotheses.PolyMax.Realization
