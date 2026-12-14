import Navier.CyclicTail.Shell
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Bounded weights along one Fourier coordinate. Only the two shifts
parallel to that coordinate contribute to the commutator. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

structure DirectionalProfile (p : ℕ → ℝ) (m : ℕ) (δ L : ℝ) : Prop where
  one_le : ∀ t, 1 ≤ p t
  le_cap : ∀ t, p t ≤ L
  flat : ∀ t, t ≤ m → p t = 1
  forward : ∀ t, p (t + 1) ≤ (1 + δ) * p t
  reverse : ∀ t, p t ≤ (1 + δ) * p (t + 1)

namespace DirectionalProfile

private def diagonal (i : Fin 3) (p : ℕ → ℝ) (L : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hL : ∀ t, p t ≤ L) : Lattice →L[ℝ] Lattice :=
  let f (x : Lattice) (k : Wave) := p (k i).natAbs • x k
  have hL₀ := (hp 0).trans (hL 0)
  have bound (x : Lattice) (k : Wave) : ‖f x k‖ ≤ ‖(L • x) k‖ := by
    change ‖p (k i).natAbs • x k‖ ≤ ‖L • x k‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp _),
      abs_of_nonneg hL₀]
    exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
  ({ toFun := fun x => ⟨f x, (lp.memℓp (L • x)).norm.mono (bound x)⟩
     map_add' := fun x y => lp.ext (funext fun k => smul_add (p (k i).natAbs) (x k) (y k))
     map_smul' := fun c x => lp.ext (funext fun k => smul_comm (p (k i).natAbs) c (x k))
     } : Lattice →ₗ[ℝ] Lattice).mkContinuous L fun x => by
    rw [← show ‖L • x‖ = L * ‖x‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL₀]]
    exact lp.norm_mono (by norm_num) (bound x)

variable {p : ℕ → ℝ} {m : ℕ} {δ L : ℝ} (h : DirectionalProfile p m δ L)

include h in
theorem delta_nonneg : 0 ≤ δ := by
  have e := h.forward 0
  rw [h.flat 0 (Nat.zero_le _), mul_one] at e
  linarith only [e, h.one_le (0 + 1)]

include h in
theorem pos (t : ℕ) : 0 < p t := lt_of_lt_of_le zero_lt_one (h.one_le t)

def T (i : Fin 3) : Lattice →L[ℝ] Lattice :=
  diagonal i p L (fun t => (h.pos t).le) h.le_cap

def invT (i : Fin 3) : Lattice →L[ℝ] Lattice :=
  diagonal i (fun t => (p t)⁻¹) 1 (fun t => inv_nonneg.mpr (h.pos t).le)
    (fun t => inv_le_one_of_one_le₀ (h.one_le t))

theorem T_apply (i : Fin 3) (x : Lattice) (k : Wave) :
    h.T i x k = p (k i).natAbs • x k := rfl

theorem invT_apply (i : Fin 3) (x : Lattice) (k : Wave) :
    h.invT i x k = (p (k i).natAbs)⁻¹ • x k := rfl

@[simp] theorem invT_T (i : Fin 3) (x : Lattice) : h.invT i (h.T i x) = x := by
  apply lp.ext
  funext k
  rw [invT_apply, T_apply, inv_smul_smul₀ (h.pos _).ne']

@[simp] theorem T_invT (i : Fin 3) (x : Lattice) : h.T i (h.invT i x) = x := by
  apply lp.ext
  funext k
  rw [T_apply, invT_apply, smul_inv_smul₀ (h.pos _).ne']

theorem T_inner (i : Fin 3) (x y : Lattice) :
    ⟪h.T i x, y⟫_ℝ = ⟪x, h.T i y⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  rw [T_apply, T_apply, real_inner_smul_left, real_inner_smul_right]

include h in
theorem near (a b : ℕ) (ha : a ≤ b + 1) (hb : b ≤ a + 1) :
    p a ≤ (1 + δ) * p b := by
  rcases lt_trichotomy a b with lt | eq | gt
  · rw [show b = a + 1 by omega]
    exact h.reverse a
  · rw [eq]
    linarith only [mul_nonneg h.delta_nonneg (h.pos b).le]
  · rw [show a = b + 1 by omega]
    exact h.forward b

private theorem block_scale (k : Wave) (j : Fin 3) (s : Bool) (c : ℝ) (v : Vec) :
    block k j s (c • v) = c • block k j s v := by
  have proj (l : Wave) : project l (c • v) = c • project l v := by
    apply ext_inner_right ℝ
    intro u
    simp only [project_inner, real_inner_smul_left]
  apply ext_inner_right ℝ
  intro u
  simp only [real_inner_smul_left, block_inner, proj, edge]
  split
  · rw [real_inner_smul_right, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [mul_zero]

private theorem neighbor_mass (i : Fin 3) (s : Bool) (x : Lattice) :
    HasSum (fun k => ‖x (neighbor k i s)‖ ^ 2) (‖x‖ ^ 2) := by
  let e : Wave ≃ Wave :=
    { toFun := fun k => neighbor k i s
      invFun := fun k => neighbor k i (!s)
      left_inv := fun k => neighbor_reverse k i s
      right_inv := fun k => by simpa using neighbor_reverse k i (!s) }
  exact e.hasSum_iff.mpr (realization.parseval x)

private theorem commutator_row (i : Fin 3) (S : Lattice →L[ℝ] Lattice)
    (hS : ∀ x k, S x k = p (k i).natAbs • x k) (x : Lattice) (k : Wave) :
    (S (operator x) - operator (S x)) k =
      ∑ s, (p (k i).natAbs - p (neighbor k i s i).natAbs) •
        block k i s (x (neighbor k i s)) := by
  have row (v : Lattice) :
      operator v k = v k + ∑ j, ∑ s, block k j s (v (neighbor k j s)) :=
    realization.action v k
  simp only [lp.coeFn_sub, Pi.sub_apply, hS, row, smul_add, Finset.smul_sum, block_scale,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul]
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact Finset.sum_eq_zero fun s _ => by simp [neighbor, Ne.symm hj]
  · simp

private theorem near_diff (hp : ∀ t, 0 ≤ p t) (hd : 0 ≤ δ)
    (step : ∀ a b, a ≤ b + 1 → b ≤ a + 1 → p a ≤ (1 + δ) * p b)
    (a b : ℕ) (ha : a ≤ b + 1) (hb : b ≤ a + 1) :
    |p a - p b| ≤ δ * p b := by
  apply abs_le.mpr
  constructor
  · rcases le_total (p a) (p b) with hle | hle
    · linarith only [step b a hb ha, mul_le_mul_of_nonneg_left hle hd]
    · linarith only [hle, mul_nonneg hd (hp b)]
  · linarith only [step a b ha hb]

private theorem commutator_edge (hm : 2 ≤ m) (hd : 0 ≤ δ) (hp : ∀ t, 0 ≤ p t)
    (flat : ∀ t, t ≤ m → p t = 1)
    (step : ∀ a b, a ≤ b + 1 → b ≤ a + 1 → p a ≤ (1 + δ) * p b)
    (i : Fin 3) (k : Wave) (s : Bool) (v : Vec) :
    ‖(p (k i).natAbs - p (neighbor k i s i).natAbs) • block k i s v‖ ≤
      3 * δ / ((m : ℝ) - 1) / 2 * ‖p (neighbor k i s i).natAbs • v‖ := by
  let a := (k i).natAbs
  let b := (neighbor k i s i).natAbs
  have adj : a ≤ b + 1 ∧ b ≤ a + 1 := by
    cases s <;> simp [a, b, neighbor, sign] <;> omega
  have hm' : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [this]
  by_cases small : b < m
  · rw [flat a (by omega), flat b small.le, sub_self, zero_smul, norm_zero]
    positivity
  have cross := block_face i (m - 2) k s v (by change m - 2 + 2 ≤ b; omega)
  rw [Nat.cast_sub hm, Nat.cast_ofNat] at cross
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp b)]
  refine (mul_le_mul_of_nonneg_right (near_diff hp hd step a b adj.1 adj.2)
    (norm_nonneg _)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left cross (mul_nonneg hd (hp b))]

private theorem pair_bound (u v : Vec) {a b c : ℝ} (hu : ‖u‖ ≤ c / 2 * a)
    (hv : ‖v‖ ≤ c / 2 * b) : ‖u + v‖ ^ 2 ≤ c ^ 2 / 2 * (a ^ 2 + b ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hu hv)) 2).trans ?_
  linarith only [sq_nonneg (c * a - c * b)]

private theorem two_shifts (i : Fin 3) (x y : Lattice) {c : ℝ} (hc : 0 ≤ c)
    (row : ∀ k, ‖y k‖ ^ 2 ≤ c ^ 2 / 2 *
      (‖x (neighbor k i true)‖ ^ 2 + ‖x (neighbor k i false)‖ ^ 2)) :
    ‖y‖ ≤ c * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  refine (hasSum_le row (realization.parseval y)
    (((neighbor_mass i true x).add (neighbor_mass i false x)).mul_left (c ^ 2 / 2))).trans_eq ?_
  ring

private theorem commutator_aux (hm : 2 ≤ m) (hd : 0 ≤ δ) (hp : ∀ t, 0 ≤ p t)
    (flat : ∀ t, t ≤ m → p t = 1)
    (step : ∀ a b, a ≤ b + 1 → b ≤ a + 1 → p a ≤ (1 + δ) * p b)
    (i : Fin 3) (S : Lattice →L[ℝ] Lattice) (hS : ∀ x k, S x k = p (k i).natAbs • x k)
    (x : Lattice) :
    ‖S (operator x) - operator (S x)‖ ≤ 3 * δ / ((m : ℝ) - 1) * ‖S x‖ := by
  let c := 3 * δ / ((m : ℝ) - 1)
  have hc : 0 ≤ c := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_nonneg (by positivity) (by linarith)
  have edge (k : Wave) (s : Bool) :
      ‖(p (k i).natAbs - p (neighbor k i s i).natAbs) • block k i s (x (neighbor k i s))‖ ≤
        c / 2 * ‖S x (neighbor k i s)‖ := by
    rw [hS]
    exact commutator_edge hm hd hp flat step i k s _
  refine two_shifts i (S x) _ hc fun k => ?_
  rw [commutator_row i S hS, Fintype.sum_bool]
  exact pair_bound _ _ (edge k true) (edge k false)

/-- The two parallel shifts each pay a face estimate of 3/(2(m-1)). -/
theorem commutator (hm : 2 ≤ m) (i : Fin 3) (x : Lattice) :
    ‖h.T i (operator x) - operator (h.T i x)‖ ≤ 3 * δ / ((m : ℝ) - 1) * ‖h.T i x‖ :=
  commutator_aux hm h.delta_nonneg (fun t => (h.pos t).le) h.flat h.near i _ (h.T_apply i) x

theorem commutator_inv (hm : 2 ≤ m) (i : Fin 3) (x : Lattice) :
    ‖h.invT i (operator x) - operator (h.invT i x)‖ ≤
      3 * δ / ((m : ℝ) - 1) * ‖h.invT i x‖ := by
  refine commutator_aux (p := fun n => (p n)⁻¹) hm h.delta_nonneg
    (fun t => inv_nonneg.mpr (h.pos t).le) ?_ ?_ i _ (h.invT_apply i) x
  · intro t ht
    rw [h.flat t ht, inv_one]
  · intro a b ha hb
    rw [← div_eq_mul_inv, le_div_iff₀ (h.pos b), inv_mul_eq_div, div_le_iff₀ (h.pos a)]
    exact h.near b a hb ha

/-- Testing against the reciprocal commutator requires no bound on L
in the final constant. -/
theorem commutator_adjoint (hm : 2 ≤ m) (i : Fin 3) (x : Lattice) :
    ‖h.T i (adjoint operator x) - adjoint operator (h.T i x)‖ ≤
      3 * δ / ((m : ℝ) - 1) * ‖h.T i x‖ := by
  let z := h.T i (adjoint operator x) - adjoint operator (h.T i x)
  have hc : 0 ≤ 3 * δ / ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by norm_num) h.delta_nonneg) (by linarith)
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    positivity
  have eq : ‖z‖ ^ 2 = ⟪h.T i x, h.invT i (operator (h.T i z)) - operator z⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold z
    rw [inner_sub_left, h.T_inner, adjoint_inner_left, adjoint_inner_left, inner_sub_right,
      h.T_inner i x (h.invT i _), T_invT]
  have b := h.commutator_inv hm i (h.T i z)
  rw [invT_T] at b
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  change ‖z‖ * ‖z‖ ≤ _
  rw [← sq, eq]
  exact ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))).trans_eq
    (by ring)

end DirectionalProfile

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.DirectionalProfile.commutator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DirectionalProfile.commutator

/-- info: 'Navier.CyclicTail.Lattice.DirectionalProfile.commutator_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DirectionalProfile.commutator_adjoint
