import Navier.CyclicTail.DirectGram
import Navier.CyclicTail.DirectBoundary

/-! The direct Schur test for the symmetric drift on the full lattice. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- One exterior estimate and one corrected finite section. Only upper
bounds are needed. The outgoing norm includes every omitted mode. -/
structure Direct (N : ℕ) (q t : ℝ) : Prop where
  gap : t < q
  exterior_bound : ∀ v, exterior N v = v → ⟪symDrift v, v⟫_ℝ ≤ t * ‖v‖ ^ 2
  core : ∀ u, exterior N u = 0 →
    ⟪symDrift u, u⟫_ℝ + ‖exterior N (symDrift u)‖ ^ 2 / (q - t) ≤ q * ‖u‖ ^ 2

namespace Direct

variable {N : ℕ} {q t : ℝ}

private theorem upper_add (h : Direct N q t) (u v : Lattice)
    (hu : exterior N u = 0) (hv : exterior N v = v) :
    ⟪symDrift (u + v), u + v⟫_ℝ ≤ q * ‖u + v‖ ^ 2 := by
  have orth : ⟪u, v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact supported_inner hv hu
  have cross : ⟪symDrift u, v⟫_ℝ = ⟪exterior N (symDrift u), v⟫_ℝ := by
    rw [exterior_inner, hv]
  have pos := sub_pos.mpr h.gap
  have charge : 2 * ⟪symDrift u, v⟫_ℝ - (q - t) * ‖v‖ ^ 2 ≤
      ‖exterior N (symDrift u)‖ ^ 2 / (q - t) := by
    rw [cross, le_div_iff₀ pos]
    linarith only [sq_nonneg (‖exterior N (symDrift u)‖ - (q - t) * ‖v‖),
      mul_le_mul_of_nonneg_right (real_inner_le_norm (exterior N (symDrift u)) v) pos.le]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    symDrift_inner v u, real_inner_comm (symDrift u) v, norm_add_sq_real, orth]
  linarith only [h.core u hu, h.exterior_bound v hv, charge]

theorem upper (h : Direct N q t) (x : Lattice) :
    ⟪symDrift x, x⟫_ℝ ≤ q * ‖x‖ ^ 2 := by
  have he := exterior_idem N x
  simpa only [sub_add_cancel] using h.upper_add (x - exterior N x) (exterior N x)
    (by rw [map_sub, he, sub_self]) he

/-- The missing sign comes from the checkerboard isometry. -/
theorem radius (h : Direct N q t) (x : Lattice) :
    |⟪drift x, x⟫_ℝ| ≤ q * ‖x‖ ^ 2 := by
  have lo := h.upper (checker x)
  rw [symDrift_energy, energy_flip, checker.norm_map, neg_le] at lo
  exact abs_le.mpr ⟨lo, (symDrift_energy x).symm.trans_le (h.upper x)⟩

theorem floor (h : Direct N q t) :
    ∀ x, (1 - q) * ‖x‖ ^ 2 ≤ ⟪operator x, x⟫_ℝ :=
  (floor_iff_radius q).mpr h.radius

theorem inverse (h : Direct N q t) (hq : q < 1) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = operator ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (1 - q)⁻¹ :=
  AccretiveSchurReturn.inverse_of_floor _ (sub_pos.mpr hq) h.floor

/-- The finite matrix is a congruence in the given columns. Their norms
need not be one, including for reflection orbits with a stabilizer. -/
def entry (N : ℕ) (q t : ℝ) (u v : Lattice) : ℝ :=
  q * ⟪u, v⟫_ℝ - ⟪symDrift u, v⟫_ℝ -
    ⟪exterior N (symDrift u), exterior N (symDrift v)⟫_ℝ / (q - t)

theorem entry_symm (u v : Lattice) : entry N q t u v = entry N q t v u := by
  unfold entry
  rw [real_inner_comm u v, symDrift_inner u v, real_inner_comm (symDrift v) u,
    real_inner_comm (exterior N (symDrift u))]

private theorem entry_sum {ι : Type*} [Fintype ι] (u : ι → Lattice) (v : Lattice) :
    entry N q t (∑ i, u i) v = ∑ i, entry N q t (u i) v := by
  simp only [entry, map_sum, sum_inner, Finset.mul_sum, Finset.sum_div, Finset.sum_sub_distrib]

private theorem entry_smul (a b : ℝ) (u v : Lattice) :
    entry N q t (a • u) (b • v) = entry N q t u v * a * b := by
  simp only [entry, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem retained (x : Lattice) : exterior 2 (symDrift x) = symDrift x := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  split
  · rfl
  · rename_i hk
    have ht : ¬tail k := hk
    simp [symDrift_apply, symBlock, ht]

theorem retained_le (hq : 0 ≤ q) (u : Lattice) :
    entry N q t (exterior 2 u) (exterior 2 u) ≤ entry N q t u u := by
  have eq : symDrift (exterior 2 u) = symDrift u := by
    apply ext_inner_right ℝ
    intro v
    rw [symDrift_inner, exterior_inner, retained, symDrift_inner]
  have hn : ‖exterior 2 u‖ ≤ ‖u‖ := by
    refine lp.norm_mono (by norm_num) fun k => ?_
    rw [exterior_apply]
    split <;> simp
  unfold entry
  rw [eq, ← exterior_inner (x := symDrift u) (y := u), retained,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq u]
  gcongr

/-- Construct the certificate from exterior rows and a finite family of
sectors. The columns must span the retained core. Cross-sector entries
must vanish for the full corrected form. -/
theorem of_sectors {w : Wave → ℝ} {c : Wave → Wave → ℝ}
    (gap : t < q) (hq : 0 ≤ q) (rows : DirectRows N t w c)
    {σ : Type*} [Fintype σ] {ι : σ → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    (P : ∀ s, ι s → Lattice) (M Z : ∀ s, ι s → ι s → ℤ)
    (span : ∀ u, exterior N u = 0 → ∃ x : ∀ s, ι s → ℝ,
      exterior 2 u = ∑ s, ∑ i, x s i • P s i)
    (orth : ∀ s r, s ≠ r → ∀ i j, entry N q t (P s i) (P r j) = 0)
    (gram : ∀ s, DirectGram (fun i j => entry N q t (P s i) (P s j)) (M s) (Z s)) :
    Direct N q t := by
  classical
  refine ⟨gap, rows.bound, fun u hu => ?_⟩
  suffices h : 0 ≤ entry N q t u u by
    rw [entry, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    linarith only [h]
  refine le_trans ?_ (retained_le hq u)
  obtain ⟨x, hx⟩ := span u hu
  let v := fun s => ∑ i, x s i • P s i
  rw [hx, entry_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  change 0 ≤ entry N q t (v s) (∑ r, v r)
  rw [entry_symm, entry_sum, Finset.sum_eq_single s]
  · unfold v
    rw [entry_sum]
    refine (gram s).nonneg (x s) |>.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [entry_symm, entry_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [entry_smul, entry_symm (P s i) (P s j), mul_right_comm]
  · intro r _ hrs
    unfold v
    rw [entry_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [entry_symm, entry_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [entry_smul, orth s r (Ne.symm hrs), zero_mul, zero_mul]
  · simp

end Direct

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.Direct.floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.floor

/-- info: 'Navier.CyclicTail.Lattice.Direct.inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.inverse

/-- info: 'Navier.CyclicTail.Lattice.Direct.of_sectors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.of_sectors
