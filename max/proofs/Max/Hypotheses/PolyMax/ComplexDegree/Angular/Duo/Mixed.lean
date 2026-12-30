import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Duo.Mass
import Max.Hypotheses.PolyMax.Annulus.Duo.Unlike

/-! # Positive grouped nonreal mass through equal strengths

The signings realize both relative signs of the two strong charges. With
like signs the equilibrium outside the weak balls is near the zero between
the strong sites, at every ratio of the strengths. With opposite signs it
depends on the ratio. From the factor 1 + 1/M^9 on it is near the zero
beyond the weaker site. Below that factor it is far from every site, at a
place that depends on the signing, and absent when the charges of the
signing sum to zero. Far points form one group whatever their mutual
distances, so the number of groups and the linear budget do not change.
-/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Metric Sheet Lift Electrostatics

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ}

private theorem exp_le {t : ℝ} (ht : t ≤ 1/9) : Real.exp t ≤ 9/8 :=
  ((Real.exp_le_exp.mpr ht).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))).trans_eq
      (by norm_num)

/-- One group per active weak site and two groups for the equilibria outside
the weak balls. For every signing the weak balls are background balls, and
every equilibrium of the signing outside them is its point in one of the
two groups. -/
theorem outer_mass (h : Duo.Wide p q a b M)
    (bg : ∀ (u : Signs n) (i : Fin n), i ≠ a → i ≠ b →
      Dominant.Background p (charges q u) a i (M^2) (1/(2*M)))
    (xt xf : Signs n → Space)
    (cover : ∀ (u : Signs n) (z : Space), Equilibrium p (charges q u) z →
      Duo.Outer p a b M z → z = xt u ∨ z = xf u)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-2 : ℕ) * (Real.exp (n / M^7) * 8) +
      ((∑ u, (kernel p e (univ.erase k) y (signed p u (xt u))).re) +
        ∑ u, (kernel p e (univ.erase k) y (signed p u (xf u))).re) := by
  classical
  have hm := h.pos
  have hn := h.two_le
  have hp := h.injective
  let S := ((univ.erase a).erase b).filter fun i => q i ≠ 0
  have ne (i) (hi : i ∈ S) : i ≠ a ∧ i ≠ b :=
    ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hi).1).2).1,
      (mem_erase.mp (mem_filter.mp hi).1).1⟩
  have rows (i) (hi : i ∈ S) (u : Signs n) :=
    (bg u i (ne i hi).1 (ne i hi).2).unique
      (mul_ne_zero (polarity_ne _) (mem_filter.mp hi).2)
  choose! x inside root only using rows
  let Y : Fin n ⊕ Bool → Signs n → Space := fun j u =>
    Sum.elim (fun i => x i u) (fun s => bif s then xt u else xf u) j
  have cover' (u : Signs n) (z) (hz : Nondegenerate p (charges q u) z) :
      ∃ j ∈ S.disjSum (univ : Finset Bool), Y j u = z := by
    by_cases out : Duo.Outer p a b M z
    · rcases cover u z hz.1 out with eq | eq
      · exact ⟨.inr true, inr_mem_disjSum.mpr (mem_univ _), eq.symm⟩
      · exact ⟨.inr false, inr_mem_disjSum.mpr (mem_univ _), eq.symm⟩
    · simp only [Duo.Outer, not_forall, not_le] at out
      obtain ⟨i, ia, ib, lt⟩ := out
      have mem : z ∈ closedBall (p i) (1/(2*M)) := mem_closedBall.mpr lt.le
      have active : q i ≠ 0 := right_ne_zero_of_mul
        (((bg u i ia ib).of_root mem hz.1).1 : polarity (u i) * q i ≠ 0)
      have hi : i ∈ S := mem_filter.mpr
        ⟨mem_erase.mpr ⟨ib, mem_erase.mpr ⟨ia, mem_univ _⟩⟩, active⟩
      exact ⟨.inl i, inl_mem_disjSum.mpr hi, (only i hi u z mem hz.1).symm⟩
  have weak (i) (hi : i ∈ S) :
      (∑ u, (kernel p e (univ.erase k) y (signed p u (x i u))).re) ≤
        Real.exp (n / M^7) * 8 := by
    refine cluster hn hm hp h.sep h.diam i (x i) (fun u => ?_) (fun u j hj => ?_) e k y
    · have d := bg u i (ne i hi).1 (ne i hi).2
      obtain ⟨act, eq⟩ := d.of_root (inside i hi u) (root i hi u)
      rw [dist_eq_norm, ← eq]
      exact ((d.step_small act (inside i hi u)).trans_eq (by rw [← pow_mul])).trans
        (h.pow_gain (j := 10) (k := 10) (m := 20) rfl (c := 1) (by norm_num))
    · have off := h.ball_off (inside i hi u) j hj
      refine le_trans ?_ off
      gcongr
      norm_num
  have size : S.card ≤ n - 2 := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  have first : (∑ i ∈ S, ∑ u, (kernel p e (univ.erase k) y (signed p u (Y (.inl i) u))).re) ≤
      (n-2 : ℕ) * (Real.exp (n / M^7) * 8) := by
    apply (sum_le_sum (s := S) fun i hi => weak i hi).trans
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  refine (mass_cover (S.disjSum univ) Y cover' e (univ.erase k) y).trans ?_
  rw [sum_disjSum, Fintype.sum_bool]
  exact add_le_add first le_rfl

/-- The linear budget, given one point per signing for the signings with
opposite strong signs. For such a signing the weak balls are background
balls and the point is the only possible equilibrium outside them. The
points have grouped mass at most 9/4. The signings with like strong signs
use the zero between the strong sites, which the weak sites keep away from. -/
theorem mixed_linear (h : Duo.Wide p q a b M)
    (like : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b true))
    (bg : ∀ u : Signs n, charges q u a * charges q u b < 0 → ∀ i, i ≠ a → i ≠ b →
      Dominant.Background p (charges q u) a i (M^2) (1/(2*M)))
    (xf : Signs n → Space)
    (only : ∀ u : Signs n, charges q u a * charges q u b < 0 → ∀ z,
      Equilibrium p (charges q u) z → Duo.Outer p a b M z → z = xf u)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space)
    (bound : (∑ u, (kernel p e (univ.erase k) y (signed p u (xf u))).re) ≤ 9/4) :
    realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (9:ℝ) := by
  have hm := h.pos
  have hn := h.two_le
  have hp := h.injective
  have peer : Duo.Peer p q a b M true := ⟨h, fun e => Bool.noConfusion e, like⟩
  have sign (u : Signs n) :
      0 < charges q u a * charges q u b ∨ charges q u a * charges q u b < 0 := by
    have ne : charges q u a * charges q u b ≠ 0 :=
      mul_ne_zero (mul_ne_zero (polarity_ne _) h.leading)
        (mul_ne_zero (polarity_ne _) h.active)
    exact (lt_or_gt_of_ne ne).symm
  have pu (u : Signs n) (same : 0 < charges q u a * charges q u b) :
      Duo.Peer p (charges q u) a b M (Duo.like (charges q u a) (charges q u b)) :=
    (h.sign u).alike same fun i ia ib => by
      simpa only [Duo.zero_charges] using like i ia ib
  have bg' (u : Signs n) (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) :
      Dominant.Background p (charges q u) a i (M^2) (1/(2*M)) := by
    rcases sign u with same | differ
    · exact (pu u same).background ia ib
    · exact bg u differ i ia ib
  have tops (u : Signs n) : ∃ z, dist z (Duo.zero p q a b true) ≤ 1/M^35 ∧
      (0 < charges q u a * charges q u b → ∀ y, Equilibrium p (charges q u) y →
        Duo.Outer p a b M y → y = z) := by
    by_cases same : 0 < charges q u a * charges q u b
    · have d := pu u same
      have center : Duo.saddle p (charges q u) a b = Duo.zero p q a b true := by
        rw [Duo.saddle, Duo.zero_charges,
          show Duo.like (charges q u a) (charges q u b) = true from decide_eq_true same]
      obtain ⟨z, near, -, only⟩ := d.saddle_unique
      rw [center] at near
      exact ⟨z, near, fun _ y ry out => only y (d.core_mem (d.outer_near ry out)) ry⟩
    · exact ⟨Duo.zero p q a b true, by rw [dist_self]; positivity, fun s => absurd s same⟩
  choose xt near top using tops
  have cover (u : Signs n) (z : Space) (root : Equilibrium p (charges q u) z)
      (out : Duo.Outer p a b M z) : z = xt u ∨ z = xf u := by
    rcases sign u with same | differ
    · exact Or.inl (top u same z root out)
    · exact Or.inr (only u differ z root out)
  have mass := outer_mass h bg' xt xf cover e k y
  have small : 2 * (1/M^35) ≤ 1/M^13 := by
    have g := h.pow_gain (j := 13) (k := 22) (m := 35) rfl (c := 2) (by norm_num)
    rw [show (2:ℝ) / M^35 = 2 * (1/M^35) by ring] at g
    exact g
  have strong := cloud hn hp (δ := 1/M^13) (η := 1/M^35) (by positivity) (by positivity)
    small h.diam (Duo.zero p q a b true) peer.zero_off xt near e k y
  rw [show 2 * (1/M^35) * M / (1/M^13)^2 = 2 / M^8 by field_simp] at strong
  have s₁ : n / M^7 ≤ (1/9 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, pow_succ M 6, mul_comm]
    exact mul_le_mul ((by norm_num : (9:ℝ) ≤ 4^6).trans (by gcongr; exact h.large))
      h.size (by positivity) (by positivity)
  have s₂ : n * (2 / M^8) ≤ (1/9 : ℝ) := by
    have le : n * (2 / M^8) ≤ M * (2 / M^8) :=
      mul_le_mul_of_nonneg_right h.size (by positivity)
    rw [show M * (2 / M^8) = 2 / M^7 by field_simp] at le
    refine le.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm 7) (by norm_num)]
    linarith only [(by norm_num : (18:ℝ) ≤ 4^7).trans (pow_le_pow_left₀ (by norm_num) h.large 7)]
  have cast : ((n-1 : ℕ) : ℝ) = (n-2 : ℕ) + 1 := by
    have : n - 1 = n - 2 + 1 := by omega
    rw [this]
    push_cast
    ring
  have count : (0:ℝ) ≤ (n-2 : ℕ) := Nat.cast_nonneg _
  have weak := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (exp_le s₁) (by norm_num : (0:ℝ) ≤ 8)) count
  have strong' := mul_le_mul_of_nonneg_right (exp_le s₂) (by norm_num : (0:ℝ) ≤ 2)
  rw [cast]
  linarith only [mass, strong, bound, weak, strong']

/-- The linear budget when the first strong charge is at most the factor
1 + 1/M^9 above the second in absolute value. The weak sites keep away from
the zero between the strong sites. Nothing is assumed about the zero for
opposite signs. -/
theorem flat_linear (h : Duo.Wide p q a b M)
    (like : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b true))
    (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (9:ℝ) := by
  have hm := h.pos
  have hn := h.two_le
  have hp := h.injective
  have m7 : 2 * M ≤ M^7 * M :=
    mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 4^7).trans
      (pow_le_pow_left₀ (by norm_num) h.large 7)) hm.le
  have m8 : M^7 * M = M^8 := by ring
  have spread {z : Space} (far : 2 * M^8 ≤ dist z (p a)) (j : Fin n) :
      M^8 ≤ dist z (p j) := by
    linarith only [dist_triangle z (p j) (p a), far, h.diam j a, m7, m8, hm]
  obtain ⟨c₀, far₀⟩ : ∃ c₀ : Space, 2 * M^8 ≤ dist c₀ (p a) := by
    have gap : 0 < ‖p b - p a‖ := by
      rw [← dist_eq_norm]
      exact dist_pos.mpr (h.injective.ne h.distinct.symm)
    refine ⟨p a + (2 * M^8 / ‖p b - p a‖) • (p b - p a), le_of_eq ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ gap.ne']
  have slots (u : Signs n) : ∃ z, 2 * M^8 ≤ dist z (p a) ∧
      (charges q u a * charges q u b < 0 → ∀ y, Equilibrium p (charges q u) y →
        Duo.Outer p a b M y → y = z) := by
    have hu := h.sign u
    have fu : |charges q u a| ≤ (1 + 1/M^9) * |charges q u b| := by
      simpa only [Duo.abs_charges] using flat
    by_cases differ : charges q u a * charges q u b < 0
    · by_cases neutral : ∑ j, charges q u j = 0
      · exact ⟨c₀, far₀, fun _ y ry out => absurd out (hu.flat_inner differ fu neutral ry)⟩
      · obtain ⟨z, rz, -, oz, only⟩ := hu.flat_outer differ fu neutral
        exact ⟨z, hu.flat_remote differ fu rz oz, fun _ y ry out => only y ry out⟩
    · exact ⟨c₀, far₀, fun d => absurd d differ⟩
  choose xf far only using slots
  refine mixed_linear h like (fun u differ i ia ib => (h.sign u).flat_background differ
    (by simpa only [Duo.abs_charges] using flat) ia ib) xf only e k y ?_
  have c := far_cloud hn hp hm (R := M^8) (by linarith only [m7, m8]) h.diam xf
    (fun u j => spread (far u) j) e k y
  have t : (n:ℝ) * (4 * M / M^8) ≤ 1/9 := by
    have le : (n:ℝ) * (4 * M / M^8) ≤ M * (4 * M / M^8) :=
      mul_le_mul_of_nonneg_right h.size (by positivity)
    rw [show M * (4 * M / M^8) = 4 / M^6 by field_simp] at le
    refine le.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm 6) (by norm_num)]
    linarith only [(by norm_num : (36:ℝ) ≤ 4^6).trans (pow_le_pow_left₀ (by norm_num) h.large 6)]
  linarith only [c, mul_le_mul_of_nonneg_right (exp_le t) (by norm_num : (0:ℝ) ≤ 2)]

/-- The linear budget when the first strong charge is larger than the second
by a factor between 1 + 1/M^9 and 1 + 1/M in absolute value. The weak sites
keep away from both zeros. -/
theorem slim_linear (h : Duo.Wide p q a b M)
    (like : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b true))
    (apart : (1 + 1/M^9) * |q b| ≤ |q a|) (close : |q a| ≤ (1 + 1/M) * |q b|)
    (unlike : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b false))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (9:ℝ) := by
  have hm := h.pos
  have hn := h.two_le
  have hp := h.injective
  have slim (u : Signs n) (differ : charges q u a * charges q u b < 0) :
      Duo.Slim p (charges q u) a b M :=
    (h.sign u).slim differ (by simpa only [Duo.abs_charges] using apart)
      (by simpa only [Duo.abs_charges] using close)
      fun i ia ib => by simpa only [Duo.zero_charges] using unlike i ia ib
  have slots (u : Signs n) : ∃ z, dist z (Duo.zero p q a b false) ≤ 1/M^18 ∧
      (charges q u a * charges q u b < 0 → ∀ y, Equilibrium p (charges q u) y →
        Duo.Outer p a b M y → y = z) := by
    by_cases differ : charges q u a * charges q u b < 0
    · have d := slim u differ
      obtain ⟨z, rz, -, oz, only⟩ := d.unique
      have near := d.outer_near rz oz
      rw [Duo.zero_charges] at near
      exact ⟨z, near, fun _ y ry out => only y ry out⟩
    · exact ⟨Duo.zero p q a b false, by rw [dist_self]; positivity, fun d => absurd d differ⟩
  choose xf near only using slots
  refine mixed_linear h like (fun u differ i ia ib => (slim u differ).background ia ib)
    xf only e k y ?_
  have one : 1/M ≤ 1 := by
    rw [div_le_iff₀ hm]
    linarith only [h.large]
  have four : |q a| ≤ 4 * |q b| := by
    linarith only [close, mul_le_mul_of_nonneg_right one (abs_nonneg (q b)), abs_nonneg (q b)]
  have small : 2 * (1/M^18) ≤ 1/M := by
    have g := h.pow_gain (j := 1) (k := 17) (m := 18) rfl (c := 2) (by norm_num)
    rwa [pow_one, show (2:ℝ) / M^18 = 2 * (1/M^18) by ring] at g
  have c := cloud hn hp (δ := 1/M) (η := 1/M^18) (by positivity) (by positivity) small
    h.diam (Duo.zero p q a b false) (h.unlike_off apart four unlike) xf near e k y
  rw [show 2 * (1/M^18) * M / (1/M)^2 = 2 / M^15 by field_simp] at c
  have t : (n:ℝ) * (2 / M^15) ≤ 1/9 := by
    have le : (n:ℝ) * (2 / M^15) ≤ M * (2 / M^15) :=
      mul_le_mul_of_nonneg_right h.size (by positivity)
    rw [show M * (2 / M^15) = 2 / M^14 by field_simp] at le
    refine le.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm 14) (by norm_num)]
    linarith only [(by norm_num : (18:ℝ) ≤ 4^14).trans
      (pow_le_pow_left₀ (by norm_num) h.large 14)]
  linarith only [c, mul_le_mul_of_nonneg_right (exp_le t) (by norm_num : (0:ℝ) ≤ 2)]

/-- A uniform linear budget in the wide class at every ratio of the two
strong strengths. The weak sites keep away from the zero between the strong
sites, and from the zero for opposite signs when it is within twice the
bound of the first strong site. -/
theorem wide_linear (h : Duo.Wide p q a b M)
    (like : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b true))
    (unlike : ∀ i, i ≠ a → i ≠ b → dist (Duo.zero p q a b false) (p a) ≤ 2 * M →
      1/M ≤ dist (p i) (Duo.zero p q a b false))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (9:ℝ) := by
  have clear := h.clear_of_near unlike
  rcases le_or_gt (|q a|) ((1 + 1/M^9) * |q b|) with flat | steep
  · exact flat_linear h like flat e k y
  rcases le_or_gt ((1 + 1/M) * |q b|) (|q a|) with apart | close
  · refine peer_linear (h.peer apart fun i ia ib s => ?_) e k y
    cases s
    · exact clear i ia ib
    · exact like i ia ib
  · exact slim_linear h like steep.le close.le clear e k y

/-- Uniform in the center and the path, in the wide class at every ratio of
the two strong strengths, under the clearance of `wide_linear`. The sign is
asserted only for the sum. -/
theorem mixed_positive (gp : General p) (four : 4 ≤ n) (h : Duo.Wide p q a b M)
    (like : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b true))
    (unlike : ∀ i, i ≠ a → i ≠ b → dist (Duo.zero p q a b false) (p a) ≤ 2 * M →
      1/M ≤ dist (p i) (Duo.zero p q a b false))
    (hq : ∀ i, q i ≠ 0) (full : Full p (fun i => (q i : ℂ)))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    0 < nonrealMass p q e (univ.erase k) y := by
  have big : (36:ℝ) < 9 * (n-1:ℕ) * (n-2:ℕ) + 16 := by
    have three : (3:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
    have two : (2:ℝ) ≤ (n-2:ℕ) := by exact_mod_cast (by omega : 2 ≤ n - 2)
    nlinarith [mul_le_mul three two (by norm_num) (by positivity)]
  have pos : 0 < ((n-1:ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  linarith only [path_split gp four hq full e k y, wide_linear h like unlike e k y,
    mul_lt_mul_of_pos_left big pos]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
