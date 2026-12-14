import Navier.CyclicTail.LongJump

/-! The signed return of a remote harmonic, including the leading constant. -/

namespace Navier.CyclicTail.Lattice.LongJump

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

variable {m : ℕ} {c η : ℝ}

private theorem stencil {I : Type} [Fintype I] (p : I → Equiv.Perm Wave)
    (d : I → Wave → ℝ) (A : I → ℝ) (ha : ∀ i, 0 ≤ A i) (x y z : Lattice)
    (hz : ∀ k, ⟪z k, y k⟫_ℝ = ∑ i, d i k)
    (hd : ∀ i k, |d i k| ≤ A i * (‖x (p i k)‖ * ‖y k‖)) :
    |⟪z, y⟫_ℝ| ≤ (∑ i, A i) * (‖x‖ * ‖y‖) := by
  have one (i : I) : ∃ C, C ≤ ‖x‖ * ‖y‖ ∧
      HasSum (fun k => ‖x (p i k)‖ * ‖y k‖) C := by
    obtain ⟨C, _, hc, hs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg
      (show Real.HolderConjugate 2 2 from ⟨by norm_num, by norm_num, by norm_num⟩)
      (norm_nonneg x) (norm_nonneg y) (fun k => norm_nonneg (x (p i k)))
      (fun k => norm_nonneg (y k))
      (by simp only [Real.rpow_two]; exact (p i).hasSum_iff.mpr (realization.parseval x))
      (by simp only [Real.rpow_two]; exact realization.parseval y)
    exact ⟨C, hc, hs⟩
  choose C hc hs using one
  rw [← Real.norm_eq_abs, Finset.sum_mul]
  refine ((lp.hasSum_inner (𝕜 := ℝ) z y).norm_le_of_bounded
    (hasSum_sum fun i _ => (hs i).mul_left (A i)) ?_).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (ha i))
  intro k
  rw [Real.norm_eq_abs, hz]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hd i k)

private def Site (m : ℕ) (k : Wave) : Prop :=
  (k 0).natAbs = m ∧ (k 1).natAbs = 3 ∧ k 2 = 0

private theorem shape (m : ℕ) (c : ℝ) (k : Wave) (h : harmonic m c probe k ≠ 0) :
    Site m k ∧ ∃ a : ℝ, harmonic m c probe k = a • portVec := by
  have loc (s t : Bool) (hk : k = jumpInput m t (portSite s)) : Site m k := by
    subst k
    cases s <;> cases t <;> simp [Site, jumpInput, portSite, sign]
  have part (s t : Bool) : ∃ a : ℝ, satellite m s t k = a • portVec ∧ (a = 0 ∨ Site m k) := by
    by_cases e : k = jumpInput m t (portSite s)
    · exact ⟨1, by rw [satellite, e, lp.single_apply_self, one_smul], Or.inr (loc s t e)⟩
    · exact ⟨0, by rw [satellite, lp.single_apply_ne _ _ _ e, zero_smul], Or.inl rfl⟩
  obtain ⟨a, ha, sa⟩ := part false false
  obtain ⟨b, hb, sb⟩ := part false true
  obtain ⟨d, hd, sd⟩ := part true false
  obtain ⟨e, he, se⟩ := part true true
  simp only [probe, map_add, harmonic_port, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ha, hb, hd, he, ← sub_smul, smul_smul,
    ← add_smul] at h ⊢
  refine ⟨?_, _, rfl⟩
  by_contra hn
  simp [sa.resolve_right hn, sb.resolve_right hn, sd.resolve_right hn, se.resolve_right hn] at h

private theorem row (x : Lattice) (k : Wave) :
    operator x k = x k + ∑ j, ∑ t, block k j t (x (neighbor k j t)) :=
  realization.action x k

/-- Neither the six unit shifts nor the harmonic connects two satellites. -/
theorem satellite_cancellation (hm : 3 < m) (c : ℝ) :
    let h := harmonic m c probe
    ⟪(drift + harmonic m c) h, h⟫_ℝ = 0 := by
  intro h
  rw [lp.inner_eq_tsum, ← tsum_zero (α := ℝ) (β := Wave)]
  apply tsum_congr
  intro k
  by_cases hk : h k = 0
  · rw [hk, inner_zero_right]
  have ⟨a, b, d⟩ := (shape m c k hk).1
  have zero (j : Fin 3) (s : Bool) : h (neighbor k j s) = 0 := by
    by_contra hn
    have ⟨e, f, g⟩ := (shape m c _ hn).1
    fin_cases j <;> cases s <;> simp [neighbor, sign] at e f g <;> omega
  have jump (s : Bool) : h (jumpInput m s k) = 0 := by
    by_contra hn
    have e := (shape m c _ hn).1.1
    cases s <;> simp [jumpInput, sign] at e <;> omega
  change ⟪operator h k - h k + harmonic m c h k, h k⟫_ℝ = 0
  rw [row]
  simp [zero, harmonic_apply, jump, block, project]

private def axisCap (m : ℕ) (j : Fin 3) : ℝ := ![(3 : ℝ), 0, m] j

private theorem near (hm : 3 < m) (k : Wave) (j : Fin 3) (s : Bool)
    (h : Site m (neighbor k j s) ∨ Site m k) :
    ((m : ℝ) - 1) ^ 2 ≤ (weight (neighbor k j s) : ℝ) ∧
      |(k (j + 1) : ℝ)| ≤ axisCap m j := by
  constructor
  · have hh : (m : ℤ) - 1 ≤ ((neighbor k j s 0).natAbs : ℤ) := by
      rcases h with h | h
      · rw [h.1]; omega
      · have e := h.1
        unfold neighbor
        split
        · cases s <;> simp only [sign, if_true, if_false, Bool.false_eq_true] <;> omega
        · omega
    have e := pow_le_pow_left₀ (by omega) hh 2
    rw [Int.natAbs_sq] at e
    exact_mod_cast e.trans (component_le_weight _ _)
  · have h' : neighbor k j s (j + 1) = k (j + 1) :=
      if_neg ((by decide : ∀ i : Fin 3, i + 1 ≠ i) j)
    have eq (l : Wave) (hl : Site m l) : |(l (j + 1) : ℝ)| ≤ axisCap m j := by
      obtain ⟨a, b, d⟩ := hl
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      fin_cases j <;> simp [axisCap, a, b, d, show (2 : Fin 3) + 1 = 0 from rfl]
    exact h.elim (fun e => h' ▸ eq _ e) (eq _)

private theorem local_drift (hm : 3 < m) {x y : Lattice}
    (h : x = harmonic m c probe ∨ y = harmonic m c probe) :
    |⟪drift x, y⟫_ℝ| ≤ (6 * (m + 6 : ℝ) / (m - 1 : ℝ) ^ 2) * (‖x‖ * ‖y‖) := by
  let p (i : Fin 3 × Bool) : Equiv.Perm Wave :=
    ⟨fun k => neighbor k i.1 i.2, fun k => neighbor k i.1 (!i.2),
      fun k => neighbor_reverse k i.1 i.2, fun k => by simpa using neighbor_reverse k i.1 (!i.2)⟩
  let A (i : Fin 3 × Bool) := 3 / (m - 1 : ℝ) ^ 2 * (axisCap m i.1 + 1)
  have ha (i) : 0 ≤ A i := by
    have : 0 ≤ axisCap m i.1 := by
      rcases i with ⟨j, s⟩
      fin_cases j <;> simp [axisCap]
    unfold A
    positivity
  have total : (∑ i, A i) = 6 * (m + 6 : ℝ) / (m - 1 : ℝ) ^ 2 := by
    simp [A, axisCap, Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  rw [← total]
  refine stencil p (fun i k => ⟪block k i.1 i.2 (x (p i k)), y k⟫_ℝ) A ha x y _ ?_ ?_
  · intro k
    change ⟪operator x k - x k, y k⟫_ℝ = _
    rw [row, add_sub_cancel_left]
    simp only [sum_inner, Fintype.sum_prod_type, p, Equiv.coe_fn_mk]
  rintro ⟨j, s⟩ k
  by_cases hy : y k = 0
  · simp [hy]
  by_cases hx : x (neighbor k j s) = 0
  · simp [p, hx, block, project]
  obtain ⟨hw, hk⟩ := near hm k j s (h.imp (fun e => (shape _ _ _ (e ▸ hx)).1)
    (fun e => (shape _ _ _ (e ▸ hy)).1))
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have pos := lt_of_lt_of_le (by positivity : (0 : ℝ) < (m - 1 : ℝ) ^ 2) hw
  apply (abs_real_inner_le_norm _ _).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖block k j s (x (neighbor k j s))‖ ≤ _
  dsimp only [block]
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    unfold A
    rw [mul_assoc]
    apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hw)
      ((norm_project_le _ _).trans ((norm_add_le _ _).trans ?_)) (norm_nonneg _) (by positivity)
    have hs : |(sign s : ℝ)| = 1 := by cases s <;> simp [sign]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
      PiLp.norm_single, norm_one, mul_one, add_mul, one_mul]
    exact add_le_add (mul_le_mul hk (norm_project_le _ _) (norm_nonneg _) ((abs_nonneg _).trans hk))
      ((PiLp.norm_apply_le _ _).trans (norm_project_le _ _))
  · rw [norm_zero]
    exact mul_nonneg (ha _) (norm_nonneg _)

/-- A satellite at either end erases the growing stretching coefficient. -/
private theorem local_jump {x y : Lattice}
    (h : x = harmonic m c probe ∨ y = harmonic m c probe) :
    |⟪harmonic m c x, y⟫_ℝ| ≤ (2 * |c| / 3) * (‖x‖ * ‖y‖) := by
  let p (s : Bool) : Equiv.Perm Wave :=
    ⟨jumpInput m s, jumpInput m (!s), jumpInput_reverse m s, fun k => by
      simpa using jumpInput_reverse m (!s) k⟩
  have total : (∑ _s : Bool, |c| / 3) = 2 * |c| / 3 := by rw [Fintype.sum_bool]; ring
  rw [← total]
  refine stencil p (fun s k => c * ⟪jumpBlock m s k (x (p s k)), y k⟫_ℝ)
    (fun _ => |c| / 3) (fun _ => by positivity) x y _ ?_ ?_
  · intro k
    rw [harmonic_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]
    rfl
  intro s k
  let l := jumpInput m s k
  have ortho (v : Lattice) (r : Wave) (e : v = harmonic m c probe) :
      project r (v r) 0 = 0 ∧ ⟪(EuclideanSpace.single 1 1 : Vec), project r (v r)⟫_ℝ = 0 := by
    by_cases hz : v r = 0
    · simp [hz, project]
    subst v
    obtain ⟨hr, a, ha⟩ := shape _ _ _ hz
    rw [ha, project_of_transverse (by simp [transverse, portVec, hr.2.2]),
      EuclideanSpace.inner_single_left]
    simp [portVec]
  have erase : project l (x l) 0 = 0 ∨
      ⟪(EuclideanSpace.single 1 1 : Vec), project k (y k)⟫_ℝ = 0 :=
    h.imp (fun e => (ortho x l e).1) (fun e => (ortho y k e).2)
  change |c * ⟪jumpBlock m s k (x l), y k⟫_ℝ| ≤ |c| / 3 * (‖x l‖ * ‖y k‖)
  dsimp only [jumpBlock]
  split
  · rename_i ht
    have hw : (9 : ℝ) ≤ weight l := by exact_mod_cast tail_weight ht.2
    have hp : (0 : ℝ) < weight l := by linarith
    have hy : |(k 1 : ℝ)| ^ 2 ≤ (weight l : ℝ) := by
      rw [sq_abs, ← show l 1 = k 1 from rfl]
      exact_mod_cast component_le_weight _ _
    have coef : 1 / (weight l : ℝ) * |(k 1 : ℝ)| ≤ 1 / 3 := by
      rw [one_div, inv_mul_le_iff₀ hp]
      linarith only [hw, hy, sq_nonneg (|(k 1 : ℝ)| - 3)]
    have hs : |(sign s : ℝ)| = 1 := by cases s <;> simp [sign]
    have hz : (m : ℝ) * project l (x l) 0 *
        ⟪(EuclideanSpace.single 1 1 : Vec), project k (y k)⟫_ℝ = 0 := by
      rcases erase with e | e <;> rw [e] <;> ring
    rw [real_inner_smul_left, project_inner, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hz, add_zero, abs_mul, abs_mul, abs_mul, abs_mul, hs,
      one_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / weight l), ← mul_assoc (1 / _),
      show |c| / 3 = |c| * (1 / 3) by ring, mul_assoc |c|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul coef
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_project_le _ _)
        (norm_project_le _ _) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _) (by norm_num))
      (abs_nonneg _)
  · rw [inner_zero_left, mul_zero, abs_zero]
    positivity

/-- One interaction with the four satellites of the fixed real probe. -/
def scattering (m : ℕ) (c : ℝ) : ℝ :=
  6 * (m + 6 : ℝ) / (m - 1 : ℝ) ^ 2 + 2 * |c| / 3

/-- The same estimate holds on a satellite input or a satellite readout. -/
theorem satellite_interaction (hm : 3 < m) {x y : Lattice}
    (h : x = harmonic m c probe ∨ y = harmonic m c probe) :
    |⟪(drift + harmonic m c) x, y⟫_ℝ| ≤ scattering m c * (‖x‖ * ‖y‖) := by
  rw [add_apply, inner_add_left, scattering, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (local_drift hm h) (local_jump h))

-- For z = H⁻¹h, price z - h once on each side. The direct term vanishes.
private theorem remainder (hm : 3 < m) (he : ‖harmonic m c‖ ≤ η) (hη : η < 16 / 25)
    (z : Lattice) (hz : (operator + harmonic m c) z = harmonic m c probe) :
    let h := harmonic m c probe
    (16 / 25 - η) * |⟪z, h⟫_ℝ - ‖h‖ ^ 2| ≤ scattering m c ^ 2 * ‖h‖ ^ 2 := by
  intro h
  let B := drift + harmonic m c
  let w := z - h
  have split (x : Lattice) : (operator + harmonic m c) x = x + B x := by
    change operator x + harmonic m c x = x + (operator x - x + harmonic m c x)
    abel
  have cost : (16 / 25 - η) * ‖w‖ ≤ scattering m c * ‖h‖ := by
    by_cases hw : w = 0
    · rw [hw, norm_zero, mul_zero]
      unfold scattering
      positivity
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
    have heq : (operator + harmonic m c) w = -B h := by
      unfold w
      rw [map_sub, hz, split h]
      change h - (h + B h) = _
      abel
    have energy := hybrid_floor _ he w
    rw [heq, inner_neg_left] at energy
    rw [mul_assoc, ← sq, mul_assoc]
    exact energy.trans ((neg_le_abs _).trans (satellite_interaction hm (Or.inl rfl)))
  have eq : ⟪z, h⟫_ℝ - ‖h‖ ^ 2 = -⟪B w, h⟫_ℝ := by
    have e : z + B z = h := (split z).symm.trans hz
    have t := congrArg (fun u => ⟪u, h⟫_ℝ) e
    have loop : ⟪B h, h⟫_ℝ = 0 := satellite_cancellation hm c
    unfold w
    rw [map_sub, inner_sub_left, loop]
    simp only [inner_add_left, real_inner_self_eq_norm_sq] at t
    linarith only [t]
  rw [eq, abs_neg]
  refine (mul_le_mul_of_nonneg_left (satellite_interaction hm (x := w) (y := h) (c := c)
    (Or.inr rfl)) (sub_pos.mpr hη).le).trans ?_
  have hs : 0 ≤ scattering m c := by unfold scattering; positivity
  linarith only [mul_le_mul_of_nonneg_right cost (mul_nonneg hs (norm_nonneg h))]

/-- The scalar error of the true compressed solve at every radius with 3 ≤ N < m.
The leading term includes both signs of the field and both signs of the port. -/
theorem signed_return (hm : 3 < m) (he : ‖harmonic m c‖ ≤ η) (hη : η < 16 / 25)
    {x : Lattice} (hx : (operator + harmonic m c) x = source) :
    (16 / 25 - η) * |((m : ℝ) ^ 2 + 9) * ⟪probe - x, readout⟫_ℝ - 4 * c ^ 2| ≤
      scattering m c ^ 2 * (4 * c ^ 2) := by
  let h := harmonic m c probe
  let z := probe - x
  have hz : (operator + harmonic m c) z = h := by
    unfold z
    rw [map_sub, hx, source, add_apply, add_sub_cancel_left]
  have h0 : ⟪h, probe⟫_ℝ = 0 := by
    obtain ⟨hp, hr⟩ := finite_solve (le_refl 3) hm c
    rw [add_apply, source, add_sub_cancel_left] at hr
    exact supported_inner hr hp
  have back : ⟪harmonic m c z, probe⟫_ℝ =
      -(9 / ((m : ℝ) ^ 2 + 9)) * ⟪z, h⟫_ℝ := by
    unfold h
    rw [probe, inner_add_right, harmonic_reciprocal, harmonic_reciprocal, map_add,
      inner_add_right, mul_add]
  have id : ((m : ℝ) ^ 2 + 9) * ⟪z, readout⟫_ℝ = 9 * ⟪z, h⟫_ℝ := by
    rw [← hz, add_apply, inner_add_left, back] at h0
    rw [readout, adjoint_inner_right,
      show ⟪operator z, probe⟫_ℝ = 9 / ((m : ℝ) ^ 2 + 9) * ⟪z, h⟫_ℝ by linarith only [h0],
      ← mul_assoc, mul_div_cancel₀ _ (by positivity : (m : ℝ) ^ 2 + 9 ≠ 0)]
  have mass : 4 * c ^ 2 = 9 * ‖h‖ ^ 2 := by
    unfold h
    rw [outgoing_mass (by omega)]
    ring
  rw [id, mass, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9),
    mul_left_comm _ (9 : ℝ), mul_left_comm _ (9 : ℝ) (‖h‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (remainder hm he hη z hz) (by norm_num)

/-- At a saturated weighted budget the scalar error is proportional to
`η²/(m⁴W²)`. After the displayed rescaling the relative error bound
is 68/m², at most 0.68 percent from distance 100. -/
theorem weighted_response {W : ℝ} (hm : 100 ≤ m) (hw : 1 ≤ W)
    (hη₀ : 0 < η) (hη : η ≤ 1 / 100) :
    ∃ (c : ℝ) (x : Lattice),
      2 * |c| * (1 / 3 + (m : ℝ) / 9) * W = η ∧
      (operator + harmonic m c) x = source ∧
      (∀ N : ℕ, 3 ≤ N → N < m → exterior N probe = 0 ∧
        exterior N ((operator + harmonic m c) probe - source) =
          (operator + harmonic m c) probe - source) ∧
      (m : ℝ) ^ 2 * |(((m : ℝ) + 3) * W) ^ 2 *
        (((m : ℝ) ^ 2 + 9) * ⟪probe - x, readout⟫_ℝ) - 81 * η ^ 2| ≤ 68 * (81 * η ^ 2) := by
  let c := η / (2 * (1 / 3 + (m : ℝ) / 9) * W)
  have hw₀ : 0 < W := zero_lt_one.trans_le hw
  have hc : 0 < c := by unfold c; positivity
  have budget : 2 * |c| * (1 / 3 + (m : ℝ) / 9) * W = η := by
    rw [abs_of_pos hc]
    unfold c
    field_simp
  have cap := (le_mul_of_one_le_right (by positivity) hw).trans_eq budget
  have he := (harmonic_norm m c).trans cap
  have small : η < 16 / 25 := by linarith only [hη]
  obtain ⟨H, hH, _⟩ := hybrid_inverse _ he small
  let x := H.symm source
  have hx : (operator + harmonic m c) x = source := by rw [← hH]; exact H.apply_symm_apply _
  refine ⟨c, x, budget, hx, fun _ hN hNm => finite_solve hN hNm c, ?_⟩
  have hm' : 100 ≤ (m : ℝ) := by exact_mod_cast hm
  have base : (m : ℝ) * (6 * (m + 6 : ℝ) / (m - 1 : ℝ) ^ 2) ≤ 13 / 2 := by
    have : (1 : ℝ) < m := by linarith only [hm']
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hm', sq_nonneg ((m : ℝ) - 100)]
  have bound : (m : ℝ) * scattering m c ≤ 653 / 100 := by
    rw [scattering, mul_add]
    linarith only [base, cap, abs_nonneg c, hη]
  have cost : (m : ℝ) ^ 2 * scattering m c ^ 2 ≤ 68 * (16 / 25 - η) := by
    have hs : 0 ≤ scattering m c := by unfold scattering; positivity
    rw [← mul_pow]
    linarith only [pow_le_pow_left₀ (by positivity) bound 2, hη]
  have scale : (((m : ℝ) + 3) * W) ^ 2 * (4 * c ^ 2) = 81 * η ^ 2 := by
    rw [abs_of_pos hc] at budget
    rw [← budget]
    ring
  rw [← scale, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
    mul_left_comm, mul_left_comm (68 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have result := signed_return (by omega) he small hx
  apply le_of_mul_le_mul_left _ (sub_pos.mpr small)
  linarith only [mul_le_mul_of_nonneg_left result (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_right cost (show 0 ≤ 4 * c ^ 2 by positivity)]

end

end Navier.CyclicTail.Lattice.LongJump

/-- info: 'Navier.CyclicTail.Lattice.LongJump.satellite_cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.LongJump.satellite_cancellation

/-- info: 'Navier.CyclicTail.Lattice.LongJump.satellite_interaction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.LongJump.satellite_interaction

/-- info: 'Navier.CyclicTail.Lattice.LongJump.signed_return' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.LongJump.signed_return

/-- info: 'Navier.CyclicTail.Lattice.LongJump.weighted_response' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.LongJump.weighted_response
