import Navier.CyclicTail.HybridBounds

/-! Operator norms for a family of candidates and for the exact low inverse block. -/

namespace Navier.CyclicTail.Lattice

open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

/-- The input space can index any number of right-hand sides. The residual
bounds are operator norms on this same space. -/
theorem hybrid_block_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r d : ℕ) (E : Lattice →L[ℝ] Lattice) {η D : ℝ}
    (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) (hD : 0 ≤ D)
    (hb : 3 * (25 / 16 : ℝ) ^ 2 ≤ attenuation .Adjoint r (d + 1) * D ^ 2)
    (F X W : V →L[ℝ] Lattice) (hx : ∀ v, (operator + E) (X v) = F v) :
    ‖(inside r).comp (W - X)‖ ≤
      ‖(inside (r + d + 1)).comp ((operator + E).comp W - F)‖ / (16 / 25 - η) +
      (D + η * (25 / 16) / (16 / 25 - η)) *
        ‖(exterior (r + d + 1)).comp ((operator + E).comp W - F)‖ := by
  let R := (operator + E).comp W - F
  let P := (inside (r + d + 1)).comp R
  let Q := (exterior (r + d + 1)).comp R
  have hη₀ := (norm_nonneg E).trans hE
  have hγ := sub_pos.mpr hη
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  refine (hybrid_error r d E hE hη hD hb (F v) (X v) (W v) (hx v)).trans ?_
  calc
    _ ≤ ‖P‖ * ‖v‖ / (16 / 25 - η) +
        (D + η * (25 / 16) / (16 / 25 - η)) * (‖Q‖ * ‖v‖) :=
      add_le_add (div_le_div_of_nonneg_right (P.le_opNorm v) hγ.le)
        (mul_le_mul_of_nonneg_left (Q.le_opNorm v) (by positivity))
    _ = _ := by unfold P Q R; ring

/-- W is the zero-extended inverse of the true finite section. Its defining
equations hold for every input, including exterior forcing. -/
theorem hybrid_block (r d : ℕ) (E : Lattice →L[ℝ] Lattice) {η D C A : ℝ}
    (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) (hD : 0 ≤ D)
    (hb : 3 * (25 / 16 : ℝ) ^ 2 ≤ attenuation .Adjoint r (d + 1) * D ^ 2)
    (hC : 0 ≤ C) (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (r + d : ℝ) ^ 2 * C ^ 2)
    (hA : 0 ≤ A) (ha : 3 * ((3 / 2 : ℝ) ^ 2 * (25 / 16) ^ 2) ≤
      attenuation .Primal r d * (r + d : ℝ) ^ 2 * A ^ 2) :
    ∃ (H : Lattice ≃L[ℝ] Lattice) (W : Lattice →L[ℝ] Lattice),
      H.toContinuousLinearMap = operator + E ∧
      (∀ f, exterior (r + d + 1) (W f) = 0 ∧
        exterior (r + d + 1) ((operator + E) (W f) - f) = (operator + E) (W f) - f) ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (16 / 25 - η)⁻¹ ∧ ‖W‖ ≤ (16 / 25 - η)⁻¹ ∧
      ‖(inside r).comp ((H.symm.toContinuousLinearMap - W).comp (inside r))‖ ≤
        (D + η * (25 / 16) / (16 / 25 - η)) *
        (A + Real.sqrt (1 + (C * (25 / 16)) ^ 2) * η / (16 / 25 - η)) := by
  have hη₀ := (norm_nonneg E).trans hE
  have hγ := sub_pos.mpr hη
  obtain ⟨H, hH, hn⟩ := hybrid_inverse E hE hη
  obtain ⟨W, hW⟩ := galerkin_map_of_floor _ hγ (by linarith only [hη₀])
    (hybrid_floor E hE) (r + d + 1)
  refine ⟨H, W, hH, hW, hn, opNorm_le_bound _ (by positivity) fun f =>
    finite_norm_of_floor _ hγ (hybrid_floor E hE) (hW f).1 (hW f).2, ?_⟩
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  let f := inside r v
  have hs : exterior r f = 0 := by simp [f, inside, exterior_idem]
  have hf : ‖f‖ ≤ ‖v‖ := by
    refine lp.norm_mono (by norm_num) fun k => ?_
    change ‖(v - exterior r v) k‖ ≤ _
    rw [lp.coeFn_sub, Pi.sub_apply, exterior_apply]
    split <;> simp
  have hx : (operator + E) (H.symm f) = f := by rw [← hH]; exact H.apply_symm_apply f
  change ‖inside r (H.symm f - W f)‖ ≤ _
  rw [map_sub, norm_sub_rev, ← map_sub]
  exact (hybrid_apriori r d E hE hη hD hb hC hc hA ha f (H.symm f) (W f) hx hs
    (hW f).1 (hW f).2).trans (mul_le_mul_of_nonneg_left hf (by positivity))

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.hybrid_block_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.hybrid_block_error

/-- info: 'Navier.CyclicTail.Lattice.hybrid_block' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.hybrid_block
