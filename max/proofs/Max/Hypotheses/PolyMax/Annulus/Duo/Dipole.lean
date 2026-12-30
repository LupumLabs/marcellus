import Max.Hypotheses.PolyMax.Annulus.Duo.Count

/-! # Equal strengths of opposite signs

The two strong sources then have no axial zero. An equilibrium outside the
weak balls is nearly balanced for them, which forces it beyond the fortieth
power of the bound. The weak balls remain background balls, so the number
of equilibria closer in is the number of active weak labels. Far away the
weak sources act as their total charge at the first strong site, up to a
term that decays like the field of the strong pair, with a small factor.
When all charges sum to zero no equilibrium lies outside the weak balls.
With a nonzero total charge the far region is not treated here.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric Conditioned.WeakSite Sheet

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b i : Fin n} {M : ℝ} {x : Space}

namespace Duo

/-- A shift of at most half the distance changes a source by at most a
constant times the shift over the cube of the distance. -/
theorem source_shift (c : ℝ) {z e : Space} (hz : z ≠ 0) (far : 2 * ‖e‖ ≤ ‖z‖) :
    ‖source c (z + e) - source c z‖ ≤ 32 * (|c| / ‖z‖^3) * ‖e‖ := by
  have pz := norm_pos_iff.mpr hz
  have low (y : Space) (hy : y ∈ closedBall z ‖e‖) : ‖z‖ / 2 ≤ ‖y‖ := by
    have t := norm_sub_norm_le z y
    have d := mem_closedBall.mp hy
    rw [dist_comm, dist_eq_norm] at d
    linarith only [t, d, far]
  have ne (y : Space) (hy : y ∈ closedBall z ‖e‖) : y ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (low y hy))
  have bound (y : Space) (hy : y ∈ closedBall z ‖e‖) :
      ‖derivative c y‖ ≤ 32 * (|c| / ‖z‖^3) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    apply (derivative_upper c (ne y hy) w).trans
    have cube : (‖z‖ / 2)^3 ≤ ‖y‖^3 := pow_le_pow_left₀ (by positivity) (low y hy) 3
    have inv : |c| / ‖y‖^3 ≤ 8 * (|c| / ‖z‖^3) := by
      rw [show 8 * (|c| / ‖z‖^3) = |c| / (‖z‖ / 2)^3 by field_simp; ring]
      exact div_le_div_of_nonneg_left (abs_nonneg c) (by positivity) cube
    calc
      _ ≤ 4 * (8 * (|c| / ‖z‖^3) * ‖w‖) := by gcongr
      _ = _ := by ring
  have mvt := (convex_closedBall z ‖e‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hasFDerivAt_source c (ne y hy)).hasFDerivWithinAt) bound
    (mem_closedBall_self (norm_nonneg e))
    (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]))
  rwa [add_sub_cancel_left] at mvt

namespace Wide

variable (h : Wide p q a b M)

include h

/-- The number of equilibria closer than half the separation scale to a weak
site is the number of active weak labels, when every weak ball is a
background ball. -/
theorem inner_count
    (bg : ∀ i, i ≠ a → i ≠ b → Dominant.Background p q a i (M^2) (1/(2*M))) :
    {x | Equilibrium p q x ∧ ¬ Outer p a b M x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) := by
  have hm := h.pos
  let s := ((univ.erase a).erase b).filter fun i => q i ≠ 0
  have ne (i) (hi : i ∈ s) : i ≠ a ∧ i ≠ b :=
    ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hi).1).2).1,
      (mem_erase.mp (mem_filter.mp hi).1).1⟩
  have one (i) (hi : i ∈ s) := (bg i (ne i hi).1 (ne i hi).2).unique (mem_filter.mp hi).2
  choose! z near root unique using one
  have inj : Set.InjOn z (s : Set (Fin n)) := by
    intro i hi j hj eq
    by_contra neq
    have e := h.ball_off (near i hi) j (Ne.symm neq)
    rw [eq] at e
    have r := mem_closedBall.mp (near j hj)
    rw [show 3/M = 1/(2*M) + 5/(2*M) by field_simp; ring] at e
    have pos : 0 < 5/(2*M) := by positivity
    linarith only [e, r, pos]
  have deep (i) (ia : i ≠ a) (ib : i ≠ b) {y : Space} (hy : y ∈ closedBall (p i) (1/(2*M)))
      (rt : Equilibrium p q y) : q i ≠ 0 ∧ dist y (p i) ≤ 1/M^20 := by
    obtain ⟨act, eq⟩ := (bg i ia ib).of_root hy rt
    refine ⟨act, ?_⟩
    rw [dist_eq_norm, ← eq]
    exact ((bg i ia ib).step_small act hy).trans_eq (by rw [← pow_mul])
  have all : {x | Equilibrium p q x ∧ ¬ Outer p a b M x} = z '' (s : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨hy, out⟩
      simp only [Outer, not_forall, not_le] at out
      obtain ⟨i, ia, ib, lt⟩ := out
      have mem : y ∈ closedBall (p i) (1/(2*M)) := mem_closedBall.mpr lt.le
      have hi : i ∈ s := mem_filter.mpr
        ⟨mem_erase.mpr ⟨ib, mem_erase.mpr ⟨ia, mem_univ _⟩⟩, (deep i ia ib mem hy).1⟩
      exact ⟨i, hi, (unique i hi y mem hy).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨root i hi, fun out => ?_⟩
      have d := (deep i (ne i hi).1 (ne i hi).2 (near i hi) (root i hi)).2
      have o := out i (ne i hi).1 (ne i hi).2
      have g := h.pow_gain (j := 1) (k := 19) (m := 20) rfl (c := 4) (by norm_num)
      rw [pow_one, show (4:ℝ) / M^20 = 4 * (1/M^20) by ring] at g
      rw [show 1/(2*M) = 1/2 * (1/M) by field_simp] at o
      have pos : 0 < 1/M := by positivity
      linarith only [d, o, g, pos]
  rw [all, inj.encard_image, Set.encard_coe_eq_coe_finsetCard]

private theorem anti_ratio (anti : q b = -q a) : ratio (q a) (q b) = 1 := by
  rw [ratio, anti, abs_neg, div_self (abs_ne_zero.mpr h.leading), Real.sqrt_one]

private theorem anti_differ (anti : q b = -q a) : q a * q b < 0 := by
  rw [anti, mul_neg, neg_lt_zero]
  exact mul_self_pos.mpr h.leading

/-- An equilibrium outside the weak balls is at least the fortieth power of
the bound away from the first strong site. -/
theorem dipole_far (anti : q b = -q a) (root : Equilibrium p q x) (out : Outer p a b M x) :
    M^40 ≤ dist x (p a) := by
  have hm := h.pos
  have esc := (h.outer_poised root out).escape h.upper (h.anti_differ anti)
  rw [h.anti_ratio anti, sub_self, zero_add, show x - p a - (x - p b) = p b - p a by abel,
    ← dist_eq_norm, ← dist_eq_norm] at esc
  have e := (h.sep b a h.distinct.symm).trans (mul_le_mul_of_nonneg_left esc hm.le)
  rw [show M * (3 * (1/M^41) * dist x (p a)) = 3 * dist x (p a) / M^40 by field_simp,
    le_div_iff₀ (by positivity)] at e
  have pos : 0 < M^40 := by positivity
  linarith only [e, pos]

/-- The scale of the strong sources survives in a weak ball up to the fourth
power of the bound. -/
theorem dipole_target (anti : q b = -q a) (hi : i ≠ a) (hib : i ≠ b)
    (hx : x ∈ closedBall (p i) (1/(2*M))) : |q a| / (M^2)^4 ≤ ‖target p q i x‖ := by
  have hm := h.pos
  have cube : 64 ≤ M^3 :=
    (by norm_num : (64:ℝ) ≤ 4^3).trans (pow_le_pow_left₀ (by norm_num) h.large 3)
  have off (j) (hj : j ≠ i) : x ≠ p j :=
    dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_off hx j hj))
  refine h.target_of_pair hi hib hx (le_of_lt ?_)
  by_contra neg
  have small : 1/(27*M^3) ≤ (1/100 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [cube]
  have bal : Poised (q a) (q b) (x - p a) (x - p b) (1/(27*M^3)) :=
    ⟨h.leading, h.active, sub_ne_zero.mpr (off a hi.symm), sub_ne_zero.mpr (off b hib.symm),
      by positivity, small, not_lt.mp neg⟩
  have esc := bal.escape h.upper (h.anti_differ anti)
  rw [h.anti_ratio anti, sub_self, zero_add, show x - p a - (x - p b) = p b - p a by abel,
    ← dist_eq_norm, ← dist_eq_norm] at esc
  have reach := h.ball_reach hx a
  have e := (h.sep b a h.distinct.symm).trans (mul_le_mul_of_nonneg_left esc hm.le)
  have grow : M * (3 * (1/(27*M^3)) * dist x (p a)) ≤ M * (3 * (1/(27*M^3)) * (5/4 * M)) := by
    gcongr
  rw [show M * (3 * (1/(27*M^3)) * (5/4 * M)) = 5/36 * (1/M) by field_simp; norm_num] at grow
  have one : 1/M ≤ 1/4 := by
    rw [div_le_div_iff₀ hm (by norm_num)]
    linarith only [h.large]
  linarith only [e, grow, one]

/-- Each weak ball is a background ball although the strong pair has no zero. -/
theorem dipole_background (anti : q b = -q a) (hi : i ≠ a) (hib : i ≠ b) :
    Dominant.Background p q a i (M^2) (1/(2*M)) :=
  h.background_of hi hib fun _ hx => h.dipole_target anti hi hib hx

/-- At least twice the bound away from the first strong site, the weak
sources act as their total charge placed at that site, up to a term that
decays like the inverse cube of the distance. -/
theorem far_field (far : 2 * M ≤ dist x (p a)) :
    ‖∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j) -
      source (∑ j ∈ (univ.erase a).erase b, q j) (x - p a)‖ ≤
        32 / M^46 * (|q a| / ‖x - p a‖^3) := by
  have hm := h.pos
  let T := (univ.erase a).erase b
  have sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b := fun j hj =>
    ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩
  have pu : 0 < ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [far, hm]
  have shift : source (∑ j ∈ T, q j) (x - p a) = ∑ j ∈ T, source (q j) (x - p a) := by
    simp only [source]
    rw [sum_div, sum_smul]
  have e : ∑ j ∈ T, source (q j) (x - p j) - source (∑ j ∈ T, q j) (x - p a) =
      ∑ j ∈ T, (source (q j) (x - p j) - source (q j) (x - p a)) := by
    rw [shift, sum_sub_distrib]
  have each (j) (hj : j ∈ T) : ‖source (q j) (x - p j) - source (q j) (x - p a)‖ ≤
      32 / M^47 * (|q a| / ‖x - p a‖^3) := by
    have w : |q j| ≤ |q a| / M^48 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h.weak j (sub j hj).1 (sub j hj).2]
    have d : ‖p a - p j‖ ≤ M := by
      rw [← dist_eq_norm]
      exact h.diam a j
    have reach : 2 * ‖p a - p j‖ ≤ ‖x - p a‖ := by
      rw [← dist_eq_norm x]
      linarith only [d, far]
    have s := source_shift (q j) (norm_pos_iff.mp pu) reach
    rw [show x - p a + (p a - p j) = x - p j by abel] at s
    apply s.trans
    calc
      _ ≤ 32 * (|q a| / M^48 / ‖x - p a‖^3) * M := by gcongr
      _ = _ := by field_simp
  have card : (T.card : ℝ) ≤ M :=
    le_trans (by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin n)) h.size
  change ‖∑ j ∈ T, source (q j) (x - p j) - source (∑ j ∈ T, q j) (x - p a)‖ ≤ _
  rw [e]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum each).trans
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ M * (32 / M^47 * (|q a| / ‖x - p a‖^3)) := by gcongr
    _ = _ := by field_simp

/-- With zero total charge no equilibrium lies outside the weak balls. -/
theorem neutral_inner (anti : q b = -q a) (neutral : ∑ j, q j = 0)
    (root : Equilibrium p q x) : ¬ Outer p a b M x := by
  intro out
  have hm := h.pos
  have far := h.dipole_far anti root out
  have big : 8 ≤ M^40 :=
    (by norm_num : (8:ℝ) ≤ 4^40).trans (pow_le_pow_left₀ (by norm_num) h.large 40)
  have two : 2 * M ≤ dist x (p a) := by
    have grow : M * 2 ≤ M * M^39 :=
      mul_le_mul_of_nonneg_left
        ((by norm_num : (2:ℝ) ≤ 4^39).trans (pow_le_pow_left₀ (by norm_num) h.large 39)) hm.le
    rw [show M * M^39 = M^40 by ring] at grow
    linarith only [grow, far]
  have pu : 0 < ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [two, hm]
  have mb : b ∈ univ.erase a := mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩
  have zero : ∑ j ∈ (univ.erase a).erase b, q j = 0 := by
    have total := neutral
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb, anti] at total
    linarith only [total]
  have none : source (0 : ℝ) (x - p a) = 0 := by
    rw [source, zero_div, zero_smul]
  have w := h.far_field two
  rw [zero, none, sub_zero] at w
  have z : ∑ j, source (q j) (x - p j) = 0 := by
    simpa only [field, weight, source, dist_eq_norm] using root.2
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb, ← add_assoc] at z
  have small : 32 / (M^46 * ‖x - p a‖) ≤ 1/100 := by
    have m46 : 400 ≤ M^46 :=
      (by norm_num : (400:ℝ) ≤ 4^46).trans (pow_le_pow_left₀ (by norm_num) h.large 46)
    have u8 : 8 ≤ ‖x - p a‖ := by
      rw [← dist_eq_norm]
      linarith only [far, big]
    have prod := mul_le_mul m46 u8 (by norm_num) (by positivity)
    rw [div_le_div_iff₀ (mul_pos (pow_pos hm 46) pu) (by norm_num)]
    linarith only [prod]
  have bal : Poised (q a) (q b) (x - p a) (x - p b) (32 / (M^46 * ‖x - p a‖)) := by
    refine ⟨h.leading, h.active, sub_ne_zero.mpr (root.1 a), sub_ne_zero.mpr (root.1 b),
      by positivity, small, ?_⟩
    rw [eq_neg_of_add_eq_zero_left z, norm_neg]
    exact w.trans_eq (by field_simp)
  have esc := bal.escape h.upper (h.anti_differ anti)
  rw [h.anti_ratio anti, sub_self, zero_add, show x - p a - (x - p b) = p b - p a by abel,
    show 3 * (32 / (M^46 * ‖x - p a‖)) * ‖x - p a‖ = 96 / M^46 by field_simp; norm_num,
    ← dist_eq_norm] at esc
  have e := (h.sep b a h.distinct.symm).trans (mul_le_mul_of_nonneg_left esc hm.le)
  rw [show M * (96 / M^46) = 96 * (1/M^45) by field_simp] at e
  have g := h.inv_pow_le (k := 45) (c := 96) (by norm_num) (by norm_num)
  linarith only [e, g]

end Wide

end Duo

/-- Equal strengths of opposite signs on the two strong labels. An equilibrium
closer to the first strong site than the fortieth power of the bound is regular. -/
theorem dipole_regular (h : Duo.Wide p q a b M) (anti : q b = -q a)
    (hx : Equilibrium p q x) (near : dist x (p a) < M^40) : Nondegenerate p q x := by
  by_cases out : Duo.Outer p a b M x
  · exact absurd near (not_lt.mpr (h.dipole_far anti hx out))
  simp only [Duo.Outer, not_forall, not_le] at out
  obtain ⟨i, ia, ib, lt⟩ := out
  exact (h.dipole_background anti ia ib).regular (mem_closedBall.mpr lt.le) hx

/-- Equal strengths of opposite signs on the two strong labels. The number of
equilibria closer to the first strong site than the fortieth power of the
bound is the number of active weak labels. Equilibria farther out are not
counted. -/
theorem dipole_count (h : Duo.Wide p q a b M) (anti : q b = -q a) :
    {x | Equilibrium p q x ∧ dist x (p a) < M^40}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) := by
  have hm := h.pos
  rw [← h.inner_count fun i ia ib => h.dipole_background anti ia ib]
  congr 1
  ext y
  refine ⟨fun ⟨root, lt⟩ => ⟨root, fun out => ?_⟩, fun ⟨root, out⟩ => ⟨root, ?_⟩⟩
  · exact not_lt.mpr (h.dipole_far anti root out) lt
  · simp only [Duo.Outer, not_forall, not_le] at out
    obtain ⟨i, -, -, lt⟩ := out
    have reach := h.ball_reach (mem_closedBall.mpr lt.le) a
    have grow : M * 2 ≤ M * M^39 :=
      mul_le_mul_of_nonneg_left
        ((by norm_num : (2:ℝ) ≤ 4^39).trans (pow_le_pow_left₀ (by norm_num) h.large 39)) hm.le
    rw [show M * M^39 = M^40 by ring] at grow
    change dist y (p a) < M^40
    linarith only [reach, grow, hm]

/-- Equal strengths of opposite signs on the two strong labels and zero total
charge. The number of equilibria is the number of active weak labels. -/
theorem neutral_count (h : Duo.Wide p q a b M) (anti : q b = -q a) (neutral : ∑ j, q j = 0) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) := by
  rw [← h.inner_count fun i ia ib => h.dipole_background anti ia ib]
  congr 1
  ext y
  exact ⟨fun root => ⟨root, h.neutral_inner anti neutral root⟩, fun r => r.1⟩

/-- Under the same hypotheses every equilibrium is regular. -/
theorem neutral_regular (h : Duo.Wide p q a b M) (anti : q b = -q a) (neutral : ∑ j, q j = 0)
    (hx : Equilibrium p q x) : Nondegenerate p q x := by
  have out := h.neutral_inner anti neutral hx
  simp only [Duo.Outer, not_forall, not_le] at out
  obtain ⟨i, ia, ib, lt⟩ := out
  exact (h.dipole_background anti ia ib).regular (mem_closedBall.mpr lt.le) hx

end Max.Hypotheses.PolyMax.Annulus
