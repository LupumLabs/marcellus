import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentGap

/-! # Gap bands for active distinct nonneutral integer arrays

If sites and charges are bounded by 2^h and h ≥ n, the nearest distance
at every equilibrium lies in [2^(−h−1), 2^(3h+5)). Thus 4h+6 bands
suffice without any hypothesis on singular equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentLattice

open Electrostatics LiftInteger SplitScale HeightMomentGap Finset

set_option autoImplicit false
noncomputable section

variable {n h : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {x : Space}

private theorem absolute (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem one {z : ℤ} (nz : (z:ℝ) ≠ 0) : 1 ≤ |(z : ℝ)| := by
  rw [absolute]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp nz))

theorem mass (H : HeightData.Data a q h) : ∑ i, |charges q i| ≤ ((2:ℝ)^h)^2 := by
  have le (i : Fin n) : |charges q i| ≤ (2:ℝ)^h := by
    rw [charges,absolute]
    exact_mod_cast H.charge i
  apply (sum_le_sum (s := univ) fun i _ => le i).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast HeightData.labels H) (by positivity)

theorem diameter (H : HeightData.Data a q h) (j i : Fin n) :
    dist (sites a j) (sites a i) ≤ 4*(2:ℝ)^h := by
  have le (k : Fin n) : ‖sites a k‖ ≤ 2*(2:ℝ)^h := by
    have cmp (u : Fin 3) : (sites a k u)^2 ≤ ((2:ℝ)^h)^2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      change |(a k u : ℝ)| ≤ _
      rw [absolute]
      exact_mod_cast H.coord k u
    have bd := sum_le_sum (s := univ) fun u _ => cmp u
    rw [← EuclideanSpace.real_norm_sq_eq,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] at bd
    nlinarith [sq_nonneg ((2:ℝ)^h), pow_pos (by norm_num : (0:ℝ) < 2) h]
  exact (dist_le_norm_add_norm _ _).trans (by linarith [le i,le j])

theorem separate (inj : Function.Injective (sites a)) {j i : Fin n} (ne : i ≠ j) :
    1 ≤ dist (sites a j) (sites a i) := by
  have diff : ∃ u, sites a j u ≠ sites a i u := by
    by_contra! eq
    exact ne.symm (inj (by ext u; exact eq u))
  obtain ⟨u,hu⟩ := diff
  rw [dist_eq_norm]
  apply le_trans _ (PiLp.norm_apply_le _ u)
  rw [Real.norm_eq_abs,PiLp.sub_apply]
  change 1 ≤ |(a j u : ℝ) - (a i u : ℝ)|
  rw [← Int.cast_sub]
  apply one
  rw [Int.cast_sub]
  exact sub_ne_zero.mpr hu

variable [NeZero n]

theorem lower (H : HeightData.Data a q h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges q i ≠ 0) (root : Equilibrium (sites a) (charges q) x) :
    ((2:ℝ)^(h+1))⁻¹ ≤ gap (sites a) x := by
  obtain ⟨j,_,hit⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (sites a i)
  rw [gap,hit,pow_succ,inv_le_iff_one_le_mul₀ (by positivity)]
  have dp := dist_pos.mpr (root.1 j)
  by_cases sm : dist x (sites a j) ≤ 1/2
  · have low := (inner root (fun _ ne => separate inj ne) sm).trans
      (mul_le_mul_of_nonneg_left (mass H) (by norm_num))
    rw [div_le_iff₀ (by positivity)] at low
    have unit := one (z := q j) (all j)
    apply le_of_sq_le_sq _ (by positivity)
    exact (by simpa [charges] using unit : (1:ℝ)^2 ≤ |charges q j|).trans
      (low.trans_eq (by ring))
  have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := h)
  nlinarith

theorem upper (H : HeightData.Data a q h) (nz : (∑ i, charges q i) ≠ 0)
    (root : Equilibrium (sites a) (charges q) x) :
    gap (sites a) x < (2:ℝ)^(3*h+5) := by
  have non : 1 ≤ |∑ i, charges q i| := by
    unfold charges at *
    rw [← Int.cast_sum] at nz ⊢
    exact one nz
  obtain ⟨j,_,hit⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (sites a i)
  have eq : gap (sites a) x = dist x (sites a j) := hit
  have lo := outer root (j := j) (fun i => eq ▸ nearest (sites a) x i) (diameter H j)
  rw [eq]
  refine (le_mul_of_one_le_left dist_nonneg non).trans_lt (lo.trans_lt ?_)
  refine (mul_le_mul_of_nonneg_left (mass H) (by positivity)).trans_lt ?_
  rw [pow_add,Nat.mul_comm 3 h,pow_mul]
  nlinarith [pow_pos (by positivity : (0:ℝ) < 2^h) 3]

theorem bands (H : HeightData.Data a q h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges q i ≠ 0) (nz : (∑ i, charges q i) ≠ 0)
    (root : Equilibrium (sites a) (charges q) x) :
    ((2:ℝ)^(h+1))⁻¹ ≤ gap (sites a) x ∧
      gap (sites a) x < 2^(4*h+6) * ((2:ℝ)^(h+1))⁻¹ := by
  refine ⟨lower H inj all root,(upper H nz root).trans_eq ?_⟩
  rw [show 4*h+6 = 3*h+5+(h+1) by omega,pow_add _ _ (h+1),mul_inv_cancel_right₀ (by positivity)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentLattice
