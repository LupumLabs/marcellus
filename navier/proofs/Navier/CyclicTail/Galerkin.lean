import Navier.CyclicTail.FiniteSection
import Navier.CyclicTail.Propagation
import Navier.CyclicTail.Certificate

/-! Error of a finite cube solve observed on a smaller cube. The outgoing residual
and the response to it cross the intervening layers in opposite directions. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap NavierCyclicTailCapture hom_poly.cyclic

set_option autoImplicit false

noncomputable section

private theorem slab_exterior (i : Fin 3) {n m : ℕ} (h : n ≤ m) (x : Lattice) :
    slab i m (exterior n x) = slab i m x := by
  apply lp.ext
  funext k
  rw [slab_apply, slab_apply, exterior_apply]
  split
  · exact if_pos ⟨i, by omega⟩
  · rfl

private theorem cold {r j : ℕ} {f : Lattice} (hf : exterior r f = 0)
    (i : Fin 3) (hj : r ≤ j) (x : Lattice) : ⟪f, slab i j x⟫_ℝ = 0 := by
  rw [← slab_inner, ← slab_exterior i hj, hf, map_zero, inner_zero_left]

private theorem Galerkin.orthogonal {N r : ℕ} {f z : Lattice} (hz : Galerkin N f z)
    (hf : exterior r f = 0) (i : Fin 3) (j : ℕ) (hj : r ≤ j) :
    ⟪operator z, slab i j z⟫_ℝ = 0 := by
  have comm : exterior N (slab i j z) = slab i j (exterior N z) := by
    apply lp.ext
    funext k
    simp only [exterior_apply, slab_apply]
    split_ifs <;> rfl
  have h := supported_inner hz.residual (show exterior N (slab i j z) = 0 by
    rw [comm, hz.supported, map_zero])
  rwa [inner_sub_left, cold hf i hj, sub_zero] at h

private theorem slab_bound (i : Fin 3) (n : ℕ) (x : Lattice) :
    ‖slab i n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine pow_le_pow_left₀ (by positivity) (lp.norm_mono (by norm_num) ?_) 2
  intro k
  rw [slab_apply]
  split <;> simp

theorem cube_bound (n : ℕ) (x : Lattice) {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, a * ‖slab i n x‖ ^ 2 ≤ b) :
    a * ‖exterior n x‖ ^ 2 ≤ 3 * b := by
  refine (mul_le_mul_of_nonneg_left (exterior_le_slabs n x) ha).trans ?_
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

/-- The residual lives on the first omitted layer. -/
theorem Galerkin.outgoing (r d : ℕ) (f z : Lattice) (hf : exterior r f = 0)
    (hz : Galerkin (r + d + 1) f z) :
    attenuation .Primal r d * (r + d : ℝ) ^ 2 * ‖operator z - f‖ ^ 2 ≤
      3 * ((3 / 2 : ℝ) ^ 2 * ‖z‖ ^ 2) := by
  have pos := attenuation_pos .Primal r d
  conv_lhs => rhs; lhs; arg 1; rw [← hz.residual]
  refine cube_bound _ _ (by positivity) fun i => ?_
  have prop := (propagate .Primal i r d z
    (fun j hj _ => hz.orthogonal hf i j hj.le)).trans (slab_bound i r z)
  rcases Nat.eq_zero_or_pos (r+d) with h | h
  · rw [← Nat.cast_add, h, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    positivity
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have hf' : slab i (n + 2) f = 0 := by
    rw [← slab_exterior i (show r ≤ n+2 by omega), hf, map_zero]
  have hz' : slab i (n + 2) z = 0 := by
    rw [← slab_exterior i (show r+d+1 ≤ n+2 by omega), hz.supported, map_zero]
  have cross := slab_cross_sq i n z
  rw [hz', sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at cross
  rw [hn] at prop
  rw [← Nat.cast_add, hn, Nat.cast_succ, map_sub, hf', sub_zero, mul_assoc]
  exact (mul_le_mul_of_nonneg_left cross pos.le).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left prop (by positivity))

private theorem Galerkin.norm_le {N : ℕ} {f z : Lattice} (hz : Galerkin N f z) :
    ‖z‖ ≤ 5000 / 2451 * ‖f‖ := by
  by_cases h : z = 0
  · rw [h, norm_zero]
    positivity
  have he := supported_inner hz.residual hz.supported
  rw [inner_sub_left, sub_eq_zero] at he
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  linarith only [floor z, he, real_inner_le_norm f z]

theorem dual_of_inverse {A : Lattice →L[ℝ] Lattice} {B : ℝ}
    (inv : ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = A ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ B) (g : Lattice) :
    ∃ y, adjoint A y = g ∧ ‖y‖ ≤ B * ‖g‖ := by
  obtain ⟨H, hH, bound⟩ := inv
  let V := H.symm.toContinuousLinearMap
  have hi : V.comp A = ContinuousLinearMap.id ℝ Lattice := by
    rw [← hH]
    exact ContinuousLinearMap.ext H.symm_apply_apply
  refine ⟨adjoint V g, ?_, (le_opNorm _ g).trans ?_⟩
  · rw [← comp_apply, ← adjoint_comp, hi, adjoint_id, id_apply]
  · rw [adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)

theorem adjoint_exterior_sq (r d : ℕ) {g y : Lattice}
    (hg : exterior r g = 0) (hy : adjoint operator y = g) :
    attenuation .Adjoint r d * ‖exterior (r + d) y‖ ^ 2 ≤ 3 * ‖y‖ ^ 2 := by
  apply cube_bound _ _ (attenuation_pos _ _ _).le
  intro i
  refine (propagate .Adjoint i r d y ?_).trans (slab_bound i r y)
  intro j hj _
  change ⟪adjoint operator y, _⟫_ℝ = 0
  rw [hy]
  exact cold hg i hj.le y

/-- The two products use different face indices. The final primal crossing is
charged once, with no inverse factor on the omitted side. -/
theorem Galerkin.return_sq (r d : ℕ) (f g x z : Lattice)
    (hf : exterior r f = 0) (hg : exterior r g = 0)
    (hx : operator x = f) (hz : Galerkin (r + d + 1) f z) :
    attenuation .Primal r d * (r + d : ℝ) ^ 2 * attenuation .Adjoint r (d + 1) *
      ⟪z - x, g⟫_ℝ ^ 2 ≤ (9 / 2 * (5000 / 2451) ^ 2 * ‖f‖ * ‖g‖) ^ 2 := by
  let N := r + d + 1
  obtain ⟨y, hy, yn⟩ := dual_of_inverse inverse g
  have iden : ⟪z - x, g⟫_ℝ = ⟪operator z - f, exterior N y⟫_ℝ := by
    rw [← hy, adjoint_inner_right, map_sub, hx, ← exterior_inner, hz.residual]
  have ap := attenuation_pos .Primal r d
  have aq := attenuation_pos .Adjoint r (d + 1)
  have back := adjoint_exterior_sq r (d + 1) hg hy
  rw [← Nat.add_assoc] at back
  rw [iden, ← sq_abs ⟪operator z - f, exterior N y⟫_ℝ]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2) (by positivity)).trans ?_
  rw [mul_pow, mul_mul_mul_comm (_ * _) (attenuation .Adjoint _ _)]
  refine (mul_le_mul (hz.outgoing r d f z hf) back (by positivity) (by positivity)).trans ?_
  calc
    _ ≤ 3 * ((3 / 2 : ℝ) ^ 2 * (5000 / 2451 * ‖f‖) ^ 2) *
        (3 * (5000 / 2451 * ‖g‖) ^ 2) := by gcongr; exact hz.norm_le
    _ = _ := by ring

/-- An admission inequality for a requested low-mode tolerance. -/
theorem Galerkin.low_error (r d : ℕ) (f x z : Lattice) {ε : ℝ} (hε : 0 ≤ ε)
    (budget : (9 / 2 * (5000 / 2451) ^ 2 : ℝ) ^ 2 ≤
      attenuation .Primal r d * (r + d : ℝ) ^ 2 * attenuation .Adjoint r (d + 1) * ε ^ 2)
    (hf : exterior r f = 0) (hx : operator x = f) (hz : Galerkin (r + d + 1) f z) :
    ‖inside r (z - x)‖ ≤ ε * ‖f‖ := by
  let g := (z - x) - exterior r (z - x)
  have hg : exterior r g = 0 := by simp [g, exterior_idem]
  have hid : ⟪z - x, g⟫_ℝ = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; unfold g
    rw [inner_sub_left (z - x), exterior_inner, hg, inner_zero_right, sub_zero]
  by_cases h : g = 0
  · change ‖g‖ ≤ _
    rw [h, norm_zero]
    positivity
  have pos : 0 < attenuation .Primal r d * (r + d : ℝ) ^ 2 * attenuation .Adjoint r (d + 1) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) budget) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos pos (pow_pos (norm_pos_iff.mpr h) 2))
  have hb := hz.return_sq r d f g x z hf hg hx
  rw [hid] at hb
  change _ * ‖g‖ ^ 2 ≤ _
  rw [mul_assoc _ (‖g‖ ^ 2), ← sq (‖g‖ ^ 2)]
  refine hb.trans ?_
  rw [mul_pow, mul_pow, mul_pow ε]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (sq_nonneg ‖f‖))
    (sq_nonneg ‖g‖)).trans_eq (by ring)

/-- Exact cube-20 solve with forcing and readout in cube three. -/
theorem Galerkin.cube_twenty (f x z : Lattice) (hf : exterior 3 f = 0)
    (hx : operator x = f) (hz : Galerkin 20 f z) :
    ‖inside 3 (z - x)‖ ≤ 1 / 10 ^ 18 * ‖f‖ := by
  refine hz.low_error 3 16 f x z (by norm_num) ?_ hf hx
  norm_num [attenuation, Finset.prod_range_succ, loss, face]

/-- A candidate incurs the residual on the retained cube only. Truncation is
accounted for by comparing with the exact finite solution first. -/
theorem Galerkin.approximate {N : ℕ} {f z : Lattice} (hz : Galerkin N f z)
    (w x : Lattice) (hw : exterior N w = 0) (r : ℕ) :
    ‖inside r (w - x)‖ ≤
      5000 / 2451 * ‖inside N (operator w - f)‖ + ‖inside r (z - x)‖ := by
  have diff : Galerkin N (inside N (operator w - f)) (w - z) := by
    refine ⟨by rw [map_sub, hw, hz.supported, sub_zero], ?_⟩
    have eq : operator (w - z) - inside N (operator w - f) =
        exterior N (operator w - f) - (operator z - f) := by
      rw [map_sub]
      change _ - (operator w - f - exterior N (operator w - f)) = _
      abel
    rw [eq, map_sub, exterior_idem, hz.residual]
  have cut : ‖inside r (w - z)‖ ≤ ‖w - z‖ := by
    refine lp.norm_mono (by norm_num) fun k => ?_
    change ‖(w - z - exterior r (w - z)) k‖ ≤ _
    rw [lp.coeFn_sub, Pi.sub_apply, exterior_apply]
    split <;> simp
  rw [← sub_add_sub_cancel w z x, map_add]
  exact (norm_add_le _ _).trans (add_le_add (cut.trans diff.norm_le) le_rfl)

/-- Inexact cube-20 solve with no residual measurements beyond the truncation. -/
theorem cube_twenty_error (f x w : Lattice) (hf : exterior 3 f = 0)
    (hx : operator x = f) (hw : exterior 20 w = 0) :
    ‖inside 3 (w - x)‖ ≤
      5000 / 2451 * ‖inside 20 (operator w - f)‖ + 1 / 10 ^ 18 * ‖f‖ := by
  obtain ⟨z, hz⟩ := galerkin_exists 20 f
  exact (hz.approximate w x hw 3).trans (add_le_add le_rfl (hz.cube_twenty f x z hf hx))

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.Galerkin.cube_twenty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Galerkin.cube_twenty

/-- info: 'Navier.CyclicTail.Lattice.cube_twenty_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.cube_twenty_error
