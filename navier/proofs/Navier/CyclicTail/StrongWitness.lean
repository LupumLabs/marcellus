import Navier.CyclicTail.StrongTest

/-! Two sparse retained Gram forms suffice for the amplitude-twenty test.
Write A = PHP, B = PHQ, C = QHP on the retained/exterior decomposition.
For the exact retained inverse S the defect vanishes. Congruence by A turns
the norm and directed boundary checks into lower tests for AA* and
(21/25)² AA* - (B + AC*)(B + AC*)*. This avoids storing a dense inverse.
-/

namespace Navier.CyclicTail.Lattice.StrongTest

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

private theorem inside_inner (n : ℕ) (x y : Lattice) :
    ⟪inside n x, y⟫_ℝ = ⟪x, inside n y⟫_ℝ := by
  simp only [inside, sub_apply, id_apply, inner_sub_left, inner_sub_right, exterior_inner]

private theorem inside_eq {n : ℕ} {x : Lattice} (hx : exterior n x = 0) :
    inside n x = x := by simp [inside, hx]

private theorem inside_le (n : ℕ) (x : Lattice) : ‖inside n x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [split_mass n x]
  exact le_add_of_nonneg_right (sq_nonneg _)

private def retained (n : ℕ) := LinearMap.ker (exterior n).toLinearMap

private theorem finite_retained (n : ℕ) : FiniteDimensional ℝ (retained n) := by
  let cube := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) n)
  let coord : retained n →ₗ[ℝ] (↥cube → Vec) :=
    { toFun := fun x k => x.val k.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective coord fun x y eq => Subtype.ext (lp.ext (funext fun k => ?_))
  by_cases hk : k ∈ cube
  · exact congrFun eq ⟨k, hk⟩
  have h : ∃ i, n < (k i).natAbs := by
    by_contra! hn
    exact hk (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (by specialize hn i; omega))
  have off (z : retained n) : z.val k = 0 := by
    have hz : exterior n z.val = 0 := z.property
    rw [← if_pos h (e := (0 : Vec)) (t := z.val k), ← exterior_apply, hz]
    rfl
  exact (off x).trans (off y).symm

/-- The actual retained adjoint. Its input will always be supported in the cube. -/
def dual (n : ℕ) (H : Lattice →L[ℝ] Lattice) :=
  (inside n).comp (adjoint H)

/-- The adjoint of B + AC*. The second term uses the forward, outgoing action. -/
def directed (n : ℕ) (H : Lattice →L[ℝ] Lattice) :=
  (exterior n).comp (adjoint H + H.comp (dual n H))

structure Sparse (n : ℕ) (H : Lattice →L[ℝ] Lattice) : Prop where
  norm : ∀ p, exterior n p = 0 → (16 / 49) * ‖p‖ ^ 2 ≤ ‖dual n H p‖ ^ 2
  cross : ∀ p, exterior n p = 0 → ‖directed n H p‖ ^ 2 ≤ (441 / 625) * ‖dual n H p‖ ^ 2

variable {n : ℕ} {H : Lattice →L[ℝ] Lattice}

private theorem Sparse.solve (h : Sparse n H) :
    ∃ T : Lattice →L[ℝ] Lattice, ∀ x, exterior n (T x) = 0 ∧ dual n H (T x) = inside n x := by
  letI := finite_retained n
  let P := (inside n).codRestrict (retained n) (support n)
  let A : retained n →ₗ[ℝ] retained n :=
    (P.comp ((adjoint H).comp (retained n).subtypeL)).toLinearMap
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro p hp
    have he : dual n H p.val = 0 := congrArg Subtype.val hp
    have hn := h.norm p.val p.property
    rw [he, norm_zero] at hn
    apply Subtype.ext
    exact norm_eq_zero.mp (by nlinarith only [hn, norm_nonneg p.val])
  let E := LinearEquiv.ofBijective A ⟨inj, LinearMap.surjective_of_injective inj⟩
  let T := (retained n).subtypeL.comp (E.symm.toLinearMap.toContinuousLinearMap.comp P)
  exact ⟨T, fun x => ⟨(E.symm (P x)).property, congrArg Subtype.val (E.apply_symm_apply (P x))⟩⟩

private theorem adj_inside (n : ℕ) : adjoint (inside n) = inside n := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, inside_inner]

private theorem adj_exterior (n : ℕ) : adjoint (exterior n) = exterior n := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, exterior_inner]

/-- Both estimates use the same exact solve. There is no rounding term in either test. -/
theorem Sparse.witness (h : Sparse n H) :
    ∃ S : Lattice →L[ℝ] Lattice, ‖core n S‖ ≤ 7 / 4 ∧
      (core n S).comp (H.comp (inside n)) = inside n ∧ ‖boundary n S H‖ ≤ 21 / 50 := by
  obtain ⟨T, ht⟩ := h.solve
  let S := adjoint T
  have sol (x : Lattice) :
      exterior n (adjoint (core n S) x) = 0 ∧
      dual n H (adjoint (core n S) x) = inside n x := by
    have t := ht (inside n x)
    rw [inside_eq (support n x)] at t
    simp only [S, core, adjoint_comp, adj_inside, adjoint_adjoint, comp_apply, inside_eq t.1]
    exact t
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [← adjoint.norm_map (core n S)]
    refine opNorm_le_bound _ (by norm_num) fun x => ?_
    have d := h.norm _ (sol x).1
    rw [(sol x).2] at d
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d, pow_le_pow_left₀ (norm_nonneg _) (inside_le n x) 2]
  · apply adjoint.injective
    rw [adjoint_comp, adjoint_comp, adj_inside]
    exact ContinuousLinearMap.ext fun x => (sol x).2
  · rw [← adjoint.norm_map (boundary n S H)]
    refine opNorm_le_bound _ (by norm_num) fun x => ?_
    have eq : adjoint (boundary n S H) x =
        (1 / 2 : ℝ) • directed n H (adjoint (core n S) x) := by
      simp only [boundary, directed, map_smul, smul_apply, map_add,
        adjoint_comp, adj_exterior, adj_inside, adjoint_adjoint, add_apply, comp_apply, (sol x).2]
    have d := h.cross _ (sol x).1
    rw [(sol x).2] at d
    rw [eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d, pow_le_pow_left₀ (norm_nonneg _) (inside_le n x) 2]

theorem Sparse.record (h : Sparse 5 (atAmplitude 20)) :
    ∃ S : Lattice →L[ℝ] Lattice, Record S := by
  obtain ⟨S, hn, hd, hc⟩ := h.witness
  exact ⟨S, hn, by rw [hd, sub_self, norm_zero]; norm_num, hc⟩

end
end Navier.CyclicTail.Lattice.StrongTest

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Sparse.witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Sparse.witness

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Sparse.record' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Sparse.record
