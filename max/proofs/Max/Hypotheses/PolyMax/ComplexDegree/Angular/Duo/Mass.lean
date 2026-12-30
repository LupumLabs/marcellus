import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Cluster
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Cover
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Duo.Cloud
import Max.Hypotheses.PolyMax.Annulus.Duo.Count

/-! # Positive grouped nonreal mass with two strong strengths

Group the real lifts by the active weak sites as with one dominant
strength. The remaining lifts lie near one of the two axial zeros,
according to the relative sign of the two strong charges. Both zeros
are off the sites, so their groups pay for no dropped edge. The signings
realize both relative signs, so the wide class is needed at both. For
opposite signs it asks for the factor 1 + 1/M between the two strengths.
-/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Metric Sheet Lift Electrostatics

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M η : ℝ}

/-- One group per active weak site and one group per axial zero.
A signing contributes its own point to the group of its relative sign
and the zero itself to the other group. For every signing the equilibria
outside the weak balls are assumed within η of the selected zero. -/
theorem saddle_mass (h : ∀ s, Duo.Peer p q a b M s) (hη : 0 ≤ η) (small : 2 * η ≤ 1/M^13)
    (near : ∀ (u : Signs n) (x : Space), Equilibrium p (charges q u) x →
      Duo.Outer p a b M x → dist x (Duo.saddle p (charges q u) a b) ≤ η)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-2 : ℕ) * (Real.exp (n / M^7) * 8) +
      2 * (Real.exp (n * (2 * η * M / (1/M^13)^2)) * 2) := by
  classical
  have wide := (h true).toWide
  have hm := wide.pos
  have hn := wide.two_le
  have hp := wide.injective
  let S := ((univ.erase a).erase b).filter fun i => q i ≠ 0
  have ne (i) (hi : i ∈ S) : i ≠ a ∧ i ≠ b :=
    ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hi).1).2).1,
      (mem_erase.mp (mem_filter.mp hi).1).1⟩
  let kind (u : Signs n) := Duo.like (charges q u a) (charges q u b)
  have peer (u : Signs n) : Duo.Peer p (charges q u) a b M
      (Duo.like (charges q u a) (charges q u b)) := (h _).sign u
  have rows (i) (hi : i ∈ S) (u : Signs n) :=
    ((peer u).background (ne i hi).1 (ne i hi).2).unique
      (mul_ne_zero (polarity_ne _) (mem_filter.mp hi).2)
  choose! x inside root only using rows
  have cores (u : Signs n) := (peer u).saddle_unique
  choose c cnear creg conly using cores
  let X : Fin n ⊕ Bool → Signs n → Space := fun j u =>
    Sum.elim (fun i => x i u) (fun s => if kind u = s then c u else Duo.zero p q a b s) j
  have center (u : Signs n) : Duo.saddle p (charges q u) a b = Duo.zero p q a b (kind u) :=
    Duo.zero_charges p q a b u _
  have cover (u : Signs n) (z) (hz : Nondegenerate p (charges q u) z) :
      ∃ j ∈ S.disjSum (univ : Finset Bool), X j u = z := by
    have d := peer u
    rcases d.localize hz.1 with ⟨i, ia, ib, mem⟩ | close
    · have active : q i ≠ 0 :=
        right_ne_zero_of_mul ((d.weak_root ia ib mem hz.1).1 : polarity (u i) * q i ≠ 0)
      have hi : i ∈ S := mem_filter.mpr
        ⟨mem_erase.mpr ⟨ib, mem_erase.mpr ⟨ia, mem_univ _⟩⟩, active⟩
      exact ⟨.inl i, inl_mem_disjSum.mpr hi, (only i hi u z mem hz.1).symm⟩
    · refine ⟨.inr (kind u), inr_mem_disjSum.mpr (mem_univ _), ?_⟩
      change (if kind u = kind u then c u else _) = z
      rw [if_pos rfl]
      exact (conly u z (d.core_mem close) hz.1).symm
  have weak (i) (hi : i ∈ S) :
      (∑ u, (kernel p e (univ.erase k) y (signed p u (x i u))).re) ≤
        Real.exp (n / M^7) * 8 := by
    refine cluster hn hm hp wide.sep wide.diam i (x i) (fun u => ?_) (fun u j hj => ?_) e k y
    · have deep :=
        ((peer u).weak_root (ne i hi).1 (ne i hi).2 (inside i hi u) (root i hi u)).2
      exact deep.trans (wide.pow_gain (j := 10) (k := 10) (m := 20) rfl (c := 1) (by norm_num))
    · have off := (peer u).ball_off (inside i hi u) j hj
      refine le_trans ?_ off
      gcongr
      norm_num
  have strong (s : Bool) :
      (∑ u, (kernel p e (univ.erase k) y (signed p u (X (.inr s) u))).re) ≤
        Real.exp (n * (2 * η * M / (1/M^13)^2)) * 2 := by
    have close (u : Signs n) : dist (X (.inr s) u) (Duo.zero p q a b s) ≤ η := by
      change dist (if kind u = s then c u else Duo.zero p q a b s) _ ≤ _
      split
      · rename_i eq
        rw [← eq, ← center u]
        exact near u (c u) (creg u).1 ((peer u).ball_outer ((peer u).core_mem (cnear u)))
      · rw [dist_self]
        exact hη
    exact cloud hn hp (δ := 1/M^13) (by positivity) hη small wide.diam
      (Duo.zero p q a b s) (h s).zero_off (fun u => X (.inr s) u) close e k y
  refine (mass_cover (S.disjSum univ) X cover e (univ.erase k) y).trans ?_
  rw [sum_disjSum, Fintype.sum_bool]
  have size : S.card ≤ n - 2 := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨wide.distinct.symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  have first : (∑ i ∈ S, ∑ u, (kernel p e (univ.erase k) y (signed p u (X (.inl i) u))).re) ≤
      (n-2 : ℕ) * (Real.exp (n / M^7) * 8) := by
    apply (sum_le_sum (s := S) fun i hi => weak i hi).trans
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  linarith only [first, strong true, strong false]

/-- The grouped bound in the wide class at both relative signs. -/
theorem peer_mass (h : ∀ s, Duo.Peer p q a b M s) (e : Equiv.Perm (Fin n)) (k : Fin n)
    (y : Space) :
    realMass p q e (univ.erase k) y ≤
      (n-2 : ℕ) * (Real.exp (n / M^7) * 8) + 2 * (Real.exp (n * (2 / M^8)) * 2) := by
  have wide := (h true).toWide
  have hm := wide.pos
  have small : 2 * (1/M^35) ≤ 1/M^13 := by
    have g := wide.pow_gain (j := 13) (k := 22) (m := 35) rfl (c := 2) (by norm_num)
    rw [show (2:ℝ) / M^35 = 2 * (1/M^35) by ring] at g
    exact g
  have bound := saddle_mass h (by positivity) small
    (fun u x root out => ((h _).sign u).outer_near root out) e k y
  rwa [show 2 * (1/M^35) * M / (1/M^13)^2 = 2 / M^8 by field_simp] at bound

/-- One group per active weak site and one group per axial zero.
A signing contributes its own point to the group of its relative sign
and the zero itself to the other group. -/
theorem duo_mass (h : Duo p q a b M) (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤
      (n-2 : ℕ) * (Real.exp (n / M^7) * 8) + 2 * (Real.exp (n * (2 / M^10)) * 2) := by
  have hm := h.pos
  have small : 2 * (1/M^37) ≤ 1/M^13 := by
    have g := h.pow_gain (j := 13) (k := 24) (m := 37) rfl (c := 2) (by norm_num)
    rw [show (2:ℝ) / M^37 = 2 * (1/M^37) by ring] at g
    exact g
  have bound := saddle_mass (fun s => h.peer s) (by positivity) small
    (fun u x root out => (h.sign u).outer_near root out) e k y
  rwa [show 2 * (1/M^37) * M / (1/M^13)^2 = 2 / M^10 by field_simp] at bound

/-- A uniform linear budget in the wide class at both relative signs, the
same as with one dominant strength. -/
theorem peer_linear (h : ∀ s, Duo.Peer p q a b M s) (e : Equiv.Perm (Fin n)) (k : Fin n)
    (y : Space) : realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (9:ℝ) := by
  have wide := (h true).toWide
  have hm := wide.pos
  have hn := wide.two_le
  have bound {t : ℝ} (ht : t ≤ 1/9) : Real.exp t ≤ 9/8 :=
    ((Real.exp_le_exp.mpr ht).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))).trans_eq
        (by norm_num)
  have s₁ : n / M^7 ≤ (1/9 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, pow_succ M 6, mul_comm]
    exact mul_le_mul ((by norm_num : (9:ℝ) ≤ 4^6).trans (by gcongr; exact wide.large))
      wide.size (by positivity) (by positivity)
  have s₂ : n * (2 / M^8) ≤ (1/9 : ℝ) := by
    have g := wide.pow_gain (j := 1) (k := 7) (m := 8) rfl (c := 18) (by norm_num)
    rw [pow_one, show (18:ℝ) / M^8 = 9 * (2 / M^8) by ring] at g
    have le : n * (2 / M^8) ≤ M * (2 / M^8) :=
      mul_le_mul_of_nonneg_right wide.size (by positivity)
    have one : M * (1/M) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left g hm.le]
  have cast : ((n-1 : ℕ) : ℝ) = (n-2 : ℕ) + 1 := by
    have : n - 1 = n - 2 + 1 := by omega
    rw [this]
    push_cast
    ring
  have count : (0:ℝ) ≤ (n-2 : ℕ) := Nat.cast_nonneg _
  have weak := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (bound s₁) (by norm_num : (0:ℝ) ≤ 8)) count
  have strong := mul_le_mul_of_nonneg_right (bound s₂) (by norm_num : (0:ℝ) ≤ 2)
  rw [cast]
  linarith only [peer_mass h e k y, weak, strong]

/-- A uniform linear budget, the same as with one dominant strength. -/
theorem duo_linear (h : Duo p q a b M) (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (9:ℝ) :=
  peer_linear (fun s => h.peer s) e k y

/-- Uniform in the center and the path, in the wide class at both relative
signs. The sign is asserted only for the sum. -/
theorem peer_positive (gp : General p) (four : 4 ≤ n) (h : ∀ s, Duo.Peer p q a b M s)
    (hq : ∀ i, q i ≠ 0) (full : Full p (fun i => (q i : ℂ)))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    0 < nonrealMass p q e (univ.erase k) y := by
  have big : (36:ℝ) < 9 * (n-1:ℕ) * (n-2:ℕ) + 16 := by
    have a : (3:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
    have b : (2:ℝ) ≤ (n-2:ℕ) := by exact_mod_cast (by omega : 2 ≤ n - 2)
    nlinarith [mul_le_mul a b (by norm_num) (by positivity)]
  have pos : 0 < ((n-1:ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  linarith only [path_split gp four hq full e k y, peer_linear h e k y,
    mul_lt_mul_of_pos_left big pos]

/-- Uniform in the center and the path. The sign is asserted only for the sum. -/
theorem duo_positive (gp : General p) (four : 4 ≤ n) (h : Duo p q a b M)
    (hq : ∀ i, q i ≠ 0) (full : Full p (fun i => (q i : ℂ)))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    0 < nonrealMass p q e (univ.erase k) y :=
  peer_positive gp four (fun s => h.peer s) hq full e k y

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
