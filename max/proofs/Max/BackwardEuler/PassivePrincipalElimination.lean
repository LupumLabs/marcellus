import Max.BackwardEuler.PassiveFeedback

/-! Principal elimination in orthogonal input and output coordinates. A joint energy bound
controls the retained component of the feedback and a separate physical output. -/

namespace Max.PassivePrincipalElimination

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric productForm productForm_apply)

set_option autoImplicit false

variable {k A Z T : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup Z] [Module k Z] [AddCommGroup T] [Module k T]

/-- The principal pivot `I - K_aa` on the removed coordinates. -/
def pivot (K : A × Z →ₗ[k] A × Z) : A →ₗ[k] A :=
  LinearMap.id - LinearMap.fst k A Z ∘ₗ K ∘ₗ LinearMap.inl k A Z

/-- The retained coordinates drive the principal equation through `K_az`. -/
def drive (K : A × Z →ₗ[k] A × Z) : Z →ₗ[k] A :=
  LinearMap.fst k A Z ∘ₗ K ∘ₗ LinearMap.inr k A Z

/-- The retained response and the physical output of a supplied principal lift. -/
def effective (K : A × Z →ₗ[k] A × Z) (G : A × Z →ₗ[k] T) (Y : Z →ₗ[k] A) : Z →ₗ[k] Z × T :=
  ((LinearMap.snd k A Z ∘ₗ K).prod G) ∘ₗ Y.prod LinearMap.id

private def swapped (K : A × Z →ₗ[k] A × Z) : Z × A →ₗ[k] Z × A :=
  (LinearEquiv.prodComm k A Z).toLinearMap ∘ₗ K ∘ₗ (LinearEquiv.prodComm k Z A).toLinearMap

theorem pivot_eq_drive_iff (K : A × Z →ₗ[k] A × Z) (a : A) (z : Z) :
    pivot K a = drive K z ↔ a = (K (a, z)).1 :=
  (PassiveFeedback.compatible_iff (S := swapped K) (U := LinearMap.id) (x := z) (y := a)).symm

variable [LinearOrder k] [IsStrictOrderedRing k]
  {BA : BilinForm k A} {BZ : BilinForm k Z} {BT : BilinForm k T}
  {K : A × Z →ₗ[k] A × Z} {G : A × Z →ₗ[k] T}

/-- Feedback and physical output share the incoming energy budget. -/
def JointContractive (BA : BilinForm k A) (BZ : BilinForm k Z) (BT : BilinForm k T)
    (K : A × Z →ₗ[k] A × Z) (G : A × Z →ₗ[k] T) : Prop :=
  ∀ x, productForm BA BZ (K x) (K x) + BT (G x) (G x) ≤ productForm BA BZ x x

omit [IsStrictOrderedRing k] in
private theorem metric_nonneg {B : BilinForm k T} (hB : IsMetric B) (t : T) : 0 ≤ B t t := by
  by_cases h : t = 0
  · simp [h]
  · exact (hB.pos t h).le

private theorem swapped_contractive (hT : IsMetric BT) (passive : JointContractive BA BZ BT K G) :
    PassiveFeedback.Contractive BZ BA (swapped K) := by
  rintro ⟨z, a⟩
  have joint := passive (a, z)
  change BZ (K (a, z)).2 (K (a, z)).2 + BA (K (a, z)).1 (K (a, z)).1 ≤ BZ z z + BA a a
  simp only [productForm_apply] at joint
  linarith only [joint, metric_nonneg hT (G (a, z))]

/-- In finite removed dimension a linear lift solves every principal drive, including
when the pivot is singular. -/
theorem exists_principal_lift [FiniteDimensional k A] (hA : IsMetric BA) (hZ : IsMetric BZ)
    (hT : IsMetric BT) (passive : JointContractive BA BZ BT K G) :
    ∃ Y : Z →ₗ[k] A, pivot K ∘ₗ Y = drive K := by
  obtain ⟨Y, hY⟩ := PassiveFeedback.exists_lift hZ hA (swapped_contractive hT passive)
    (U := LinearMap.id) (fun _ _ => rfl)
  exact ⟨Y, PassiveFeedback.isLift_iff.mp hY⟩

theorem range_drive_le_range_pivot [FiniteDimensional k A] (hA : IsMetric BA) (hZ : IsMetric BZ)
    (hT : IsMetric BT) (passive : JointContractive BA BZ BT K G) :
    LinearMap.range (drive K) ≤ LinearMap.range (pivot K) := by
  obtain ⟨Y, hY⟩ := exists_principal_lift hA hZ hT passive
  rw [← hY]
  exact LinearMap.range_comp_le_range _ _

/-- A hidden principal mode produces zero retained feedback and zero physical output. -/
theorem hidden_outputs (hZ : IsMetric BZ) (hT : IsMetric BT)
    (passive : JointContractive BA BZ BT K G) {n : A} (hidden : pivot K n = 0) :
    (K (n, 0)).2 = 0 ∧ G (n, 0) = 0 := by
  have fixed : n = (K (n, 0)).1 := sub_eq_zero.mp hidden
  have joint := passive (n, 0)
  simp only [productForm_apply, ← fixed, map_zero, add_zero] at joint
  constructor
  · by_contra ne
    linarith only [joint, hZ.pos _ ne, metric_nonneg hT (G (n, 0))]
  · by_contra ne
    linarith only [joint, metric_nonneg hZ (K (n, 0)).2, hT.pos _ ne]

/-- On any exact linear lift, the retained feedback and physical output satisfy the same
joint energy inequality in the retained input metric. -/
theorem effective_contractive (passive : JointContractive BA BZ BT K G) {Y : Z →ₗ[k] A}
    (checked : pivot K ∘ₗ Y = drive K) (z : Z) :
    productForm BZ BT (effective K G Y z) (effective K G Y z) ≤ BZ z z := by
  have fixed := (pivot_eq_drive_iff K (Y z) z).mp (LinearMap.congr_fun checked z)
  have joint := passive (Y z, z)
  simp only [productForm_apply, ← fixed] at joint
  change BZ (K (Y z, z)).2 (K (Y z, z)).2 + BT (G (Y z, z)) (G (Y z, z)) ≤ BZ z z
  linarith only [joint]

/-- info: 'Max.PassivePrincipalElimination.exists_principal_lift' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_principal_lift

/-- info: 'Max.PassivePrincipalElimination.range_drive_le_range_pivot' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms range_drive_le_range_pivot

/-- info: 'Max.PassivePrincipalElimination.hidden_outputs' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hidden_outputs

/-- info: 'Max.PassivePrincipalElimination.effective_contractive' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms effective_contractive

end Max.PassivePrincipalElimination
