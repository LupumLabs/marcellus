import Navier.CyclicTail.DirectionalWeight
import Navier.CyclicTail.HybridBounds

/-! Two-way localization with bounded weights. One coordinate at a time
keeps the commutator cost independent of the other four shifts. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

/-- Exact inverse and true zero-extended Galerkin inverse with their
low-to-low operator error. The finite equations hold for every input. -/
def LowReturnBound (E : Lattice →L[ℝ] Lattice) (R : ℕ) (ε : ℝ) : Prop :=
  ∃ (H : Lattice ≃L[ℝ] Lattice) (F : Lattice →L[ℝ] Lattice),
    H.toContinuousLinearMap = operator + E ∧
    (∀ f, exterior R (F f) = 0 ∧
      exterior R ((operator + E) (F f) - f) = (operator + E) (F f) - f) ∧
    ‖(inside 3).comp ((H.symm.toContinuousLinearMap - F).comp (inside 3))‖ ≤ ε

theorem LowReturnBound.mono {E : Lattice →L[ℝ] Lattice} {R : ℕ} {ε ε' : ℝ}
    (h : LowReturnBound E R ε) (le : ε ≤ ε') : LowReturnBound E R ε' := by
  obtain ⟨H, F, he, hf, hn⟩ := h
  exact ⟨H, F, he, hf, hn.trans le⟩

namespace DirectionalProfile

variable {p : ℕ → ℝ} {m N : ℕ} {δ L : ℝ} (h : DirectionalProfile p m δ L)

private theorem commute (i : Fin 3) (N : ℕ) (x : Lattice) :
    exterior N (h.T i x) = h.T i (exterior N x) := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply, T_apply, T_apply, exterior_apply]
  split <;> simp

private theorem low (i : Fin 3) (hm : 3 ≤ m) {x : Lattice} (hx : exterior 3 x = 0) :
    h.T i x = x := by
  refine lp.ext (funext fun k => ?_)
  rw [T_apply]
  by_cases hk : (k i).natAbs ≤ 3
  · rw [h.flat _ (hk.trans hm), one_smul]
  · have hz := congrArg (fun y : Lattice => y k) hx
    change exterior 3 x k = 0 at hz
    rw [exterior_apply, if_pos ⟨i, lt_of_not_ge hk⟩] at hz
    rw [hz, smul_zero]

private theorem exterior_estimate (plateau : ∀ t, N < t → p t = L)
    (x : Lattice) {B : ℝ} (hb : 0 ≤ B) (cost : ∀ i, ‖h.T i x‖ ≤ B) :
    L * ‖exterior N x‖ ≤ Real.sqrt 3 * B := by
  have hL := (h.pos 0).trans_le (h.le_cap 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  apply cube_bound N x (sq_nonneg _)
  intro i
  have eq : slab i N (h.T i x) = L • slab i N x := by
    refine lp.ext (funext fun k => ?_)
    rw [slab_apply, T_apply, lp.coeFn_smul, Pi.smul_apply, slab_apply]
    split
    · rw [plateau _ (by assumption)]
    · rw [smul_zero]
  have b := (slab_le_exterior i N (h.T i x)).trans ((norm_exterior_le _ _).trans (cost i))
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos hL] at b
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) b 2

private theorem weighted_norm {α : ℝ} (ha : α < 16 / 25)
    {z v a f : Lattice} (floor : 16 / 25 * ‖z‖ ^ 2 ≤ ⟪a, z⟫_ℝ)
    (defect : ‖v - a‖ ≤ α * ‖z‖) (pair : ⟪v, z⟫_ℝ = ⟪f, z⟫_ℝ) :
    ‖z‖ ≤ ‖f‖ / (16 / 25 - α) := by
  rw [le_div_iff₀ (sub_pos.mpr ha)]
  by_cases hz : z = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have d := (real_inner_le_norm (a - v) z).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev a v).trans_le defect) (norm_nonneg _))
  rw [inner_sub_left, pair] at d
  linarith only [floor, d, real_inner_le_norm f z]

private theorem perturb {a b : ℝ} {u v w : Lattice}
    (hs : ‖u - v‖ ≤ a) (he : ‖w‖ ≤ b) : ‖u + w - v‖ ≤ a + b := by
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hs he)

/-- If the directional weights reach L outside the cube, each leg gains
one factor L. The quantity α includes the reference commutator loss. -/
theorem return_bound (hm : 3 ≤ m) (hN : m ≤ N + 1)
    (plateau : ∀ t, N + 1 < t → p t = L)
    (E : Lattice →L[ℝ] Lattice) {η C : ℝ} (hE : ‖E‖ ≤ η)
    (weighted : ∀ i x, ‖h.T i (E x)‖ ≤ η * ‖h.T i x‖ ∧
      ‖h.T i (adjoint E x)‖ ≤ η * ‖h.T i x‖)
    (ha : 3 * δ / ((m : ℝ) - 1) + η < 16 / 25)
    (hC : 0 ≤ C) (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * C ^ 2)
    {f x w : Lattice} (hx : (operator + E) x = f) (hf : exterior 3 f = 0)
    (hw : exterior (N + 1) w = 0)
    (hr : exterior (N + 1) ((operator + E) w - f) = (operator + E) w - f) :
    let α := 3 * δ / ((m : ℝ) - 1) + η
    (L * (16 / 25 - α)) ^ 2 * ‖inside 3 (w - x)‖ ≤ 3 * (C + α) * ‖f‖ := by
  intro α
  let R := (operator + E) w - f
  let g := inside 3 (w - x)
  let γ := 16 / 25 - α
  have hη := (norm_nonneg _).trans hE
  have hd := h.delta_nonneg
  have md : (0 : ℝ) < m - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have ha₀ : 0 ≤ α := by unfold α; positivity
  have hγ : 0 < γ := sub_pos.mpr ha
  have hL := (h.pos 0).trans_le (h.le_cap 0)
  have hg : exterior 3 g = 0 := by simp [g, inside, exterior_idem]
  have lt : η < 16 / 25 := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) ha
  obtain ⟨y, hy, _⟩ := dual_of_inverse (hybrid_inverse _ hE lt) g
  have dual : L * ‖exterior (N + 1) y‖ ≤ Real.sqrt 3 * (‖g‖ / γ) := by
    refine h.exterior_estimate plateau y (by positivity) fun i => ?_
    have floor := square_floor (h.T i y)
    rw [real_inner_comm, ← adjoint_inner_left] at floor
    refine weighted_norm ha floor (v := h.T i (adjoint (operator + E) y)) ?_
      (by rw [hy, h.low i hm hg])
    rw [map_add, add_apply, map_add, add_mul]
    exact perturb (h.commutator_adjoint (by omega) i y) (weighted i y).2
  have outgoing : L * ‖R‖ ≤ Real.sqrt 3 * ((C + α) * (‖f‖ / γ)) := by
    have er : exterior (N + 1) R = R := hr
    conv_lhs => rhs; arg 1; rw [← er]
    refine h.exterior_estimate plateau R (by positivity) fun i => ?_
    let z := h.T i w
    let v := h.T i ((operator + E) w)
    have support : exterior (N + 1) z = 0 := by unfold z; rw [commute, hw, map_zero]
    have diff : ‖v - operator z‖ ≤ α * ‖z‖ := by
      unfold v α
      rw [add_apply, map_add, add_mul]
      exact perturb (h.commutator (by omega) i w) (weighted i w).1
    have ext : exterior (N + 1) (h.T i R) = h.T i R := by rw [commute, er]
    have pair := supported_inner ext support
    have eq : h.T i R = v - f := by unfold R; rw [map_sub, h.low i hm hf]
    rw [eq, inner_sub_left, sub_eq_zero] at pair
    have zn : ‖z‖ ≤ ‖f‖ / γ := weighted_norm ha (square_floor z) diff pair
    have ff : exterior (N + 1) f = 0 := by
      refine lp.ext (funext fun k => ?_)
      rw [exterior_apply]
      split
      · rename_i hk
        obtain ⟨j, hj⟩ := hk
        have hk₃ : 3 < (k j).natAbs := by omega
        have hz := congrArg (fun u : Lattice => u k) hf
        change exterior 3 f k = 0 at hz
        rwa [exterior_apply, if_pos ⟨j, hk₃⟩] at hz
      · rfl
    rw [← ext, eq, map_sub, ff, sub_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left zn (add_nonneg hC ha₀))
    rw [← sub_add_cancel v (operator z), map_add, add_mul, add_comm (C * _)]
    exact (norm_add_le _ _).trans (add_le_add ((norm_exterior_le _ _).trans diff)
      ((outgoing_shell N hC hc support).trans
        (mul_le_mul_of_nonneg_left (norm_exterior_le _ _) hC)))
  have pair : ‖g‖ ^ 2 = ⟪R, exterior (N + 1) y⟫_ℝ := by
    have eq : ‖g‖ ^ 2 = ⟪w - x, g⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => lhs; unfold g inside; rw [sub_apply, id_apply]
      rw [inner_sub_left, exterior_inner, hg, inner_zero_right, sub_zero]
    rw [eq, ← exterior_inner, show exterior (N + 1) R = R from hr, ← hy, adjoint_inner_right,
      map_sub, hx]
  by_cases hz : g = 0
  · change _ * ‖g‖ ≤ _
    rw [hz, norm_zero, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  change (L * γ) ^ 2 * ‖g‖ * ‖g‖ ≤ _
  rw [mul_assoc, ← sq, pair]
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg _)).trans ?_
  rw [mul_pow, mul_right_comm (L ^ 2), sq L, mul_mul_mul_comm L L]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul outgoing dual (by positivity) (by positivity))
    (sq_nonneg γ)).trans_eq ?_
  rw [mul_mul_mul_comm (Real.sqrt 3), ← sq, Real.sq_sqrt (by norm_num)]
  field_simp

/-- Operator bound for the exact finite section, extended by zero. -/
theorem return_block (hm : 3 ≤ m) (hN : m ≤ N + 1)
    (plateau : ∀ t, N + 1 < t → p t = L)
    (E : Lattice →L[ℝ] Lattice) {η C : ℝ} (hE : ‖E‖ ≤ η)
    (weighted : ∀ i x, ‖h.T i (E x)‖ ≤ η * ‖h.T i x‖ ∧
      ‖h.T i (adjoint E x)‖ ≤ η * ‖h.T i x‖)
    (ha : 3 * δ / ((m : ℝ) - 1) + η < 16 / 25)
    (hC : 0 ≤ C) (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * C ^ 2) :
    let α := 3 * δ / ((m : ℝ) - 1) + η
    LowReturnBound E (N + 1) (3 * (C + α) / (L * (16 / 25 - α)) ^ 2) := by
  intro α
  have hη := (norm_nonneg _).trans hE
  have hd := h.delta_nonneg
  have md : (0 : ℝ) < m - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have ha₀ : 0 ≤ α := by unfold α; positivity
  have hγ : 0 < 16 / 25 - α := sub_pos.mpr ha
  have hL := (h.pos 0).trans_le (h.le_cap 0)
  have lt : η < 16 / 25 := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) ha
  obtain ⟨H, hH, _⟩ := hybrid_inverse E hE lt
  obtain ⟨F, hF⟩ := galerkin_map_of_floor _ (sub_pos.mpr lt) (by linarith only [hη])
    (hybrid_floor E hE) (N + 1)
  refine ⟨H, F, hH, hF, opNorm_le_bound _ (by positivity) fun v => ?_⟩
  let f := inside 3 v
  have hs : exterior 3 f = 0 := by simp [f, inside, exterior_idem]
  have hf : ‖f‖ ≤ ‖v‖ := by
    refine lp.norm_mono (by norm_num) fun k => ?_
    change ‖(v - exterior 3 v) k‖ ≤ _
    rw [lp.coeFn_sub, Pi.sub_apply, exterior_apply]
    split <;> simp
  have hx : (operator + E) (H.symm f) = f := by rw [← hH]; exact H.apply_symm_apply f
  change ‖inside 3 (H.symm f - F f)‖ ≤ _
  rw [map_sub, norm_sub_rev, ← map_sub, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact (h.return_bound hm hN plateau E hE weighted ha hC hc hx hs (hF f).1 (hF f).2).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))

end DirectionalProfile

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.DirectionalProfile.return_block' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DirectionalProfile.return_block
