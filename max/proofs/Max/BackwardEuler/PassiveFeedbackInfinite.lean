import Max.BackwardEuler.PassiveFeedback
import Max.Arithmetic.ExclusionCompleteness

/-! # Lossless feedback with infinitely many internal ports

Two finitely supported rational sequences carry waves in opposite directions. The child puts
the exterior input at the head of the first sequence and returns the head of the second
sequence to the exterior. This coordinate permutation is a bijective isometry. Identity
feedback would propagate a nonzero exterior input through the entire first sequence.
-/

namespace Max.PassiveFeedback.InfiniteDim

set_option autoImplicit false

open LinearMap (BilinForm)
open ExclusionCompleteness.InfiniteDim (Seq energy energy_apply energy_posSemidef energy_single)

/-- The two propagation directions of the interior. -/
abbrev Interior := Seq × Seq

/-- Interior energy sums the coordinate dot products in the two directions. -/
noncomputable def interiorMetric : BilinForm ℚ Interior := productForm energy energy

private theorem seq_metric : IsMetric energy where
  symm := energy_posSemidef.isSymm
  pos v hv := by
    apply lt_of_le_of_ne (energy_posSemidef.isNonneg.nonneg v)
    intro zero
    have null := (energy.apply_apply_same_eq_zero_iff energy_posSemidef.isNonneg.nonneg
      (LinearMap.BilinForm.isSymm_iff.mp energy_posSemidef.isSymm)).mp zero.symm
    apply hv
    exact Finsupp.ext fun i => (energy_single i v).symm.trans
      (LinearMap.congr_fun (LinearMap.mem_ker.mp null) _)

theorem interior_metric : IsMetric interiorMetric where
  symm := ⟨fun u v => congrArg₂ (· + ·) (seq_metric.symm.eq u.1 v.1)
    (seq_metric.symm.eq u.2 v.2)⟩
  pos := by
    rintro ⟨u, v⟩ ne
    change 0 < energy u u + energy v v
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun h => ne (Prod.ext hu h)
      exact add_pos_of_nonneg_of_pos (energy_posSemidef.isNonneg.nonneg u) (seq_metric.pos v hv)
    · exact add_pos_of_pos_of_nonneg (seq_metric.pos u hu) (energy_posSemidef.isNonneg.nonneg v)

private noncomputable def prependMap : ℚ × Seq →ₗ[ℚ] Seq :=
  (Finsupp.lsingle 0).coprod (Finsupp.lmapDomain ℚ ℚ Nat.succ)

private theorem prepend_zero (x : ℚ) (v : Seq) : prependMap (x, v) 0 = x := by
  have shift : (Finsupp.mapDomain Nat.succ v) 0 = 0 :=
    Finsupp.mapDomain_notin_range v 0 (by simp)
  simp [prependMap, shift]

private theorem prepend_succ (x : ℚ) (v : Seq) (i : ℕ) : prependMap (x, v) i.succ = v i := by
  simp [prependMap, Finsupp.mapDomain_apply Nat.succ_injective]

/-- Inserting the head and removing it are mutually inverse on finitely supported sequences. -/
private noncomputable def prepend : (ℚ × Seq) ≃ₗ[ℚ] Seq :=
  { prependMap with
    invFun := fun v => (v 0, Finsupp.comapDomain Nat.succ v Nat.succ_injective.injOn)
    left_inv := by
      rintro ⟨x, v⟩
      exact Prod.ext (prepend_zero x v) (Finsupp.ext (prepend_succ x v))
    right_inv := by
      intro v
      ext i
      cases i with
      | zero => exact prepend_zero _ _
      | succ i => exact prepend_succ _ _ i }

private theorem prepend_pairing (p q : ℚ × Seq) :
    energy (prepend p) (prepend q) = p.1 * q.1 + energy p.2 q.2 := by
  change energy (Finsupp.single 0 p.1 + Finsupp.mapDomain Nat.succ p.2) (prependMap q) = _
  rw [map_add, LinearMap.add_apply, energy_apply, Finsupp.sum_single_index (zero_mul _),
    energy_apply, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ a b => add_mul a b _)]
  obtain ⟨z, w⟩ := q
  simp only [prepend_zero, prepend_succ, energy_apply]

private noncomputable def joinInput : (ℚ × Interior) ≃ₗ[ℚ] (Seq × Seq) :=
  (LinearEquiv.prodAssoc ℚ ℚ Seq Seq).symm.trans (prepend.prodCongr (.refl ℚ Seq))

/-- The child is a reversible shift. The inward half receives the exterior wave and the
outward half supplies the exterior output. -/
noncomputable def child : (ℚ × Interior) ≃ₗ[ℚ] (ℚ × Interior) :=
  let swapHalves := (LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.prodComm ℚ Seq Seq)
  let joinOutput := (swapHalves.trans joinInput).trans (LinearEquiv.prodComm ℚ Seq Seq)
  joinInput.trans joinOutput.symm

private theorem child_apply (x : ℚ) (u v : Seq) :
    child (x, u, v) = ((prepend.symm v).1, prepend (x, u), (prepend.symm v).2) := rfl

theorem child_lossless :
    Preserves (productForm (LinearMap.mul ℚ ℚ) interiorMetric) child.toLinearMap := by
  rintro ⟨x, u, v⟩ ⟨z, w, t⟩
  have tail := prepend_pairing (prepend.symm v) (prepend.symm t)
  rw [prepend.apply_symm_apply, prepend.apply_symm_apply] at tail
  simp only [LinearEquiv.coe_coe, child_apply, productForm_apply, interiorMetric]
  change (prepend.symm v).1 * (prepend.symm t).1 +
    (energy (prepend (x, u)) (prepend (z, w)) + energy (prepend.symm v).2 (prepend.symm t).2) =
    x * z + (energy u w + energy v t)
  rw [prepend_pairing, tail]
  ring

/-- The first internal sequence would have to equal the unit input at every index. -/
theorem unit_incompatible : ¬ ∃ y : Interior, Compatible child.toLinearMap LinearMap.id 1 y := by
  rintro ⟨⟨u, v⟩, h⟩
  have forward : u = prependMap (1, u) := congrArg Prod.fst h
  have ones : ∀ i : ℕ, u i = 1 := by
    intro i
    induction i with
    | zero => exact (DFunLike.congr_fun forward 0).trans (prepend_zero 1 u)
    | succ i ih => exact (DFunLike.congr_fun forward i.succ).trans ((prepend_succ 1 u i).trans ih)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset u.support
  exact zero_ne_one ((Finsupp.notMem_support_iff.mp hi).symm.trans (ones i))

/-- All the finite-dimensional existence theorem's metric and passivity hypotheses hold.
The child is even bijective. With infinitely many internal ports the unit input has no
compatible internal wave. -/
theorem finite_interior_needed :
    ¬ FiniteDimensional ℚ Interior ∧
    IsMetric (LinearMap.mul ℚ ℚ) ∧ IsMetric interiorMetric ∧
    Function.Bijective child.toLinearMap ∧
    Preserves (productForm (LinearMap.mul ℚ ℚ) interiorMetric) child.toLinearMap ∧
    Preserves interiorMetric LinearMap.id ∧
    ¬ ∃ y : Interior, Compatible child.toLinearMap LinearMap.id 1 y := by
  have scalar : IsMetric (LinearMap.mul ℚ ℚ) :=
    ⟨⟨mul_comm⟩, fun x hx => mul_self_pos.mpr hx⟩
  have returnIso : Preserves interiorMetric LinearMap.id := fun _ _ => rfl
  refine ⟨?_, scalar, interior_metric, child.bijective, child_lossless, returnIso, unit_incompatible⟩
  intro finite
  letI := finite
  have first : Module.Finite ℚ Seq := Module.Finite.of_surjective (LinearMap.fst ℚ Seq Seq)
    (fun v => ⟨(v, 0), rfl⟩)
  exact (Module.finite_finsupp_self_iff.mp first).elim (not_subsingleton ℚ) Finite.false

end Max.PassiveFeedback.InfiniteDim

/-- info: 'Max.PassiveFeedback.InfiniteDim.finite_interior_needed' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.InfiniteDim.finite_interior_needed
