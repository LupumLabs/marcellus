import Max.Remeshing.RemeshingHaloExtensionObstructionMetric

/-!
# Exponentially small projection tails can have fixed exact extension cost

In this rational path family a complete one-dimensional detail couples to a single
coarse row. The mass adjoint has unit gain and preserves every weighted recurrence.
The projection tail is exponentially cheap in the original metric. Preserving the
recurrence while copying even one exterior coordinate forces the entire old-edge
map, which has squared gain two. This is an algebraic family.
-/

namespace Max.RemeshingHaloExtensionObstruction

open LinearMap (BilinForm IsAdjointPair)
open PassiveFeedback (IsMetric)
open RemeshingWriteHalo (DetailCoordinates NestedMass detailSchur orthogonalDetails)

set_option autoImplicit false

abbrev Fine (n : ℕ) := Coarse n × ℚ

def injection (n : ℕ) : Coarse n →ₗ[ℚ] Fine n := LinearMap.inl ℚ (Coarse n) ℚ

def oldEdge (n : ℕ) : Fine n →ₗ[ℚ] Coarse n := LinearMap.fst ℚ (Coarse n) ℚ

def detail (n : ℕ) : ℚ →ₗ[ℚ] Fine n := LinearMap.inr ℚ (Coarse n) ℚ

def extract (n : ℕ) : Fine n →ₗ[ℚ] ℚ := LinearMap.snd ℚ (Coarse n) ℚ

theorem detailCoordinates (n : ℕ) :
    DetailCoordinates (injection n) (oldEdge n) (detail n) (extract n) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  apply LinearMap.ext
  intro x
  change (x.1, (0 : ℚ)) + ((0 : Coarse n), x.2) = x
  simp

def projectedDetail (n : ℕ) : ℚ →ₗ[ℚ] Coarse n :=
  (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (mode n)

def projection (n : ℕ) : Fine n →ₗ[ℚ] Coarse n :=
  oldEdge n + (projectedDetail n).comp (extract n)

@[simp] theorem projection_apply {n : ℕ} (x : Fine n) :
    projection n x = x.1 + x.2 • mode n := rfl

def fineMass (n : ℕ) : BilinForm ℚ (Fine n) :=
  (coarseMass n).comp (oldEdge n) (oldEdge n) +
    scalarMass.comp (extract n) ((head n).comp (oldEdge n)) +
    scalarMass.comp ((head n).comp (oldEdge n)) (extract n) +
    (2 : ℚ) • scalarMass.comp (extract n) (extract n)

theorem fineMass_apply {n : ℕ} (x y : Fine n) :
    fineMass n x y =
      coarseMass n x.1 y.1 + x.2 * y.1 0 + x.1 0 * y.2 + 2 * (x.2 * y.2) := rfl

theorem load_from_detail {n : ℕ} (c : Coarse n) (z : ℚ) :
    fineMass n (injection n c) (detail n z) =
      coarseMass n c (projectedDetail n z) ∧ fineMass n (injection n c) (detail n z) = c 0 * z := by
  change fineMass n (c, 0) (0, z) = coarseMass n c (z • mode n) ∧
    fineMass n (c, 0) (0, z) = c 0 * z
  simp [fineMass_apply, mul_comm]

theorem fineMass_split {n : ℕ} (x y : Fine n) :
    fineMass n x y = coarseMass n (projection n x) (projection n y) + x.2 * y.2 := by
  simp only [fineMass_apply, projection_apply, BilinForm.add_left, BilinForm.add_right,
    BilinForm.smul_left, BilinForm.smul_right, coarseMass_mode_left, coarseMass_mode_right, mode_head]
  ring

theorem fineMass_nonneg {n : ℕ} (x : Fine n) : 0 ≤ fineMass n x x := by
  rw [fineMass_split]
  exact add_nonneg (coarseMass_nonneg _) (mul_self_nonneg x.2)

theorem fineMetric (n : ℕ) : IsMetric (fineMass n) := by
  refine ⟨⟨fun x y => ?_⟩, fun x hx => ?_⟩
  · rw [fineMass_split, fineMass_split, coarseMass_symm (projection n x) (projection n y),
      mul_comm x.2 y.2]
  · rw [fineMass_split]
    by_cases scalarZero : x.2 = 0
    · have coarseNonzero : x.1 ≠ 0 := fun zero => hx (Prod.ext zero scalarZero)
      simpa [scalarZero] using (coarseMetric n).pos x.1 coarseNonzero
    · exact add_pos_of_nonneg_of_pos (coarseMass_nonneg _) (mul_self_pos.mpr scalarZero)

theorem nestedMass (n : ℕ) : NestedMass (coarseMass n) (fineMass n) (injection n) := by
  refine ⟨coarseMetric n, fineMetric n, fun x y => ?_⟩
  change fineMass n (x, 0) (y, 0) = coarseMass n x y
  simp [fineMass_apply]

theorem massAdjoint (n : ℕ) :
    IsAdjointPair (coarseMass n) (fineMass n) (injection n) (projection n) := by
  intro c x
  change fineMass n (c, 0) x = coarseMass n c (projection n x)
  simp [fineMass_split]

@[simp] theorem projection_orthogonalDetail (n : ℕ) (z : ℚ) :
    projection n (orthogonalDetails (injection n) (projection n) (detail n) z) = 0 := by
  change projection n (((0 : Coarse n), z) - ((0 : Coarse n) + z • mode n, (0 : ℚ))) = 0
  simp

/-- The independent detail coordinate has physical Schur mass one. -/
theorem detailSchur_eq (n : ℕ) (z w : ℚ) :
    detailSchur (fineMass n) (injection n) (projection n) (detail n) z w = z * w := by
  change fineMass n (orthogonalDetails (injection n) (projection n) (detail n) z)
    (orthogonalDetails (injection n) (projection n) (detail n) w) = _
  rw [fineMass_split, projection_orthogonalDetail, projection_orthogonalDetail]
  change coarseMass n 0 0 + (z - 0) * (w - 0) = _
  simp

def fineConstraint (n : ℕ) : Fine n →ₗ[ℚ] (Fin n → ℚ) :=
  (recurrence n).comp (oldEdge n)

def Reproduces (n : ℕ) (R : Fine n → Coarse n) : Prop := ∀ x, R (x, 0) = x

def Preserves (n : ℕ) (R : Fine n → Coarse n) : Prop :=
  ∀ x, recurrence n (R x) = fineConstraint n x

def Copies (n : ℕ) (rows : Set (Fin (n + 1))) (R : Fine n → Coarse n) : Prop :=
  ∀ i ∈ rows, ∀ x, R x i = x.1 i

def SquaredGainAtMost (n : ℕ) (R : Fine n → Coarse n) (g : ℚ) : Prop :=
  ∀ x, coarseMass n (R x) (R x) ≤ g * fineMass n x x

theorem projection_reproduces (n : ℕ) : Reproduces n (projection n) := by
  intro x
  simp

theorem projection_preserves (n : ℕ) : Preserves n (projection n) := by
  intro x
  change recurrence n (x.1 + x.2 • mode n) = recurrence n x.1
  rw [map_add, map_smul, recurrence_mode, smul_zero, add_zero]

theorem projection_gain_one (n : ℕ) : SquaredGainAtMost n (projection n) 1 := by
  intro x
  rw [one_mul]
  exact (nestedMass n).energy_nonincreasing (massAdjoint n) x

/-- The coarse Riesz lift restricted to homogeneous corrections has the same tiny
squared norm as the required detail row. Their quotient, the excess cost, is one. -/
theorem restricted_copy_certificate {n : ℕ} (i : Fin (n + 1)) :
    let lift := mode n i • mode n
    recurrence n lift = 0 ∧
    (∀ v, recurrence n v = 0 → coarseMass n lift v = v i) ∧
    0 < coarseMass n lift lift ∧
    (oldEdge n (orthogonalDetails (injection n) (projection n) (detail n) 1) i) ^ 2 =
      coarseMass n lift lift ∧
    coarseMass n lift lift = (1 / 4 : ℚ) ^ i.val := by
  dsimp only
  have energy := coarseMass_mode_smul (n := n) (mode n i)
  refine ⟨by simp, ?_, energy ▸ sq_pos_of_ne_zero (mode_pos i).ne', ?_, ?_⟩
  · intro v allowed
    rw [BilinForm.smul_left, coarseMass_mode_left]
    have atRow := congrFun (eq_smul_mode_of_recurrence_zero allowed) i
    change v i = v 0 * mode n i at atRow
    simpa only [mul_comm] using atRow.symm
  · rw [energy]
    change (0 - ((0 : Coarse n) + (1 : ℚ) • mode n) i) ^ 2 = _
    simp
  · rw [energy, pow_two, mode, ← mul_pow]
    norm_num

/-- One exact exterior row already fixes the entire output, even for nonlinear maps. -/
theorem eq_oldEdge_of_constrained_copy {n : ℕ} {R : Fine n → Coarse n}
    (preserves : Preserves n R) (i : Fin (n + 1)) (copies : ∀ x, R x i = x.1 i) :
    R = oldEdge n := by
  funext x
  change R x = x.1
  have allowed : recurrence n (R x - x.1) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (preserves x)
  have copied : (R x - x.1) i = 0 * mode n i := by simp [copies x]
  have zero := eq_smul_mode_of_recurrence_zero_of_copy allowed i copied
  exact sub_eq_zero.mp (by simpa only [zero_smul] using zero)

/-- The old-edge map has an exact quadratic-form certificate at squared gain two. -/
theorem oldEdge_gain_defect {n : ℕ} (x : Fine n) :
    2 * fineMass n x x - coarseMass n (oldEdge n x) (oldEdge n x) =
      coarseMass n (x.1 + (2 * x.2) • mode n) (x.1 + (2 * x.2) • mode n) := by
  change 2 * fineMass n x x - coarseMass n x.1 x.1 = _
  simp only [fineMass_apply, BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left,
    BilinForm.smul_right, coarseMass_mode_left, coarseMass_mode_right, mode_head]
  ring

theorem oldEdge_gain_two (n : ℕ) : SquaredGainAtMost n (oldEdge n) 2 := by
  intro x
  apply sub_nonneg.mp
  rw [oldEdge_gain_defect]
  exact coarseMass_nonneg _

/-- The full fine metric also has uniform bounds in the original coefficients. -/
theorem fineMass_bounds {n : ℕ} (x : Fine n) :
    (coefficientSquare x.1 + x.2 ^ 2) / 12 ≤ fineMass n x x ∧
    fineMass n x x ≤ (9 / 2) * (coefficientSquare x.1 + x.2 ^ 2) := by
  obtain ⟨coarseLower, coarseUpper⟩ := coarseMass_bounds x.1
  have detailLower : x.2 ^ 2 ≤ fineMass n x x := by
    rw [fineMass_split, pow_two]
    exact le_add_of_nonneg_left (coarseMass_nonneg _)
  have coarseBound : coarseMass n x.1 x.1 ≤ 2 * fineMass n x x := oldEdge_gain_two n x
  have headBound : (x.1 0) ^ 2 ≤ coarseMass n x.1 x.1 := by
    rw [coarseMass_apply, pow_two]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  constructor
  · linarith
  · rw [fineMass_apply]
    nlinarith [sq_nonneg (x.1 0 - x.2), sq_nonneg x.2]

/-- The original input `(2p,-1)` attains squared gain two. -/
theorem oldEdge_attains_two (n : ℕ) :
    fineMass n ((2 : ℚ) • mode n, -1) ((2 : ℚ) • mode n, -1) = 2 ∧
    coarseMass n (oldEdge n ((2 : ℚ) • mode n, -1)) (oldEdge n ((2 : ℚ) • mode n, -1)) = 4 := by
  change fineMass n ((2 : ℚ) • mode n, -1) ((2 : ℚ) • mode n, -1) = 2 ∧
    coarseMass n ((2 : ℚ) • mode n) ((2 : ℚ) • mode n) = 4
  norm_num [fineMass_apply, BilinForm.smul_left, BilinForm.smul_right, Pi.smul_apply]

theorem reproduces_gain_lower_bound {n : ℕ} {R : Fine n → Coarse n} {g : ℚ}
    (reproduces : Reproduces n R) (gain : SquaredGainAtMost n R g) : 1 ≤ g := by
  simpa [reproduces (mode n), fineMass_apply] using gain (mode n, 0)

def exterior (n r : ℕ) : Set (Fin (n + 1)) := {i | r < i.val}

theorem exterior_iff_unreachable {n r : ℕ} (i : Fin (n + 1)) :
    i ∈ exterior n r ↔ ¬ ∃ k ≤ r, Reaches n k i := by
  rw [reaches_iff_within_radius]
  change r < i.val ↔ ¬ i.val ≤ r
  omega

/-- An exact extension of the exterior discrepancy `z p` has full mass `z²`. -/
theorem exterior_trace_extension {n r : ℕ} (nonempty : r < n) (z : ℚ) (v : Coarse n)
    (allowed : recurrence n v = 0) (agrees : ∀ i ∈ exterior n r, v i = z * mode n i) :
    v = z • mode n ∧ coarseMass n v v = z ^ 2 := by
  have fixed := eq_smul_mode_of_recurrence_zero_of_copy allowed (Fin.last n) (agrees _ nonempty)
  exact ⟨fixed, by rw [fixed, coarseMass_mode_smul]⟩

def AdmitsSquaredGain (n r : ℕ) (g : ℚ) : Prop :=
  ∃ R : Fine n →ₗ[ℚ] Coarse n, Reproduces n R ∧ Preserves n R ∧
    Copies n (exterior n r) R ∧ SquaredGainAtMost n R g

/-- The whole sharp radius curve. The exterior is nonempty exactly for `r < n`. -/
theorem admitsSquaredGain_iff (n r : ℕ) (g : ℚ) :
    AdmitsSquaredGain n r g ↔ (if r < n then 2 else 1) ≤ g := by
  unfold AdmitsSquaredGain
  by_cases nonempty : r < n
  · rw [if_pos nonempty]
    constructor
    · rintro ⟨R, _, preserves, copies, gain⟩
      let firstExterior : Fin (n + 1) := ⟨r + 1, Nat.succ_lt_succ nonempty⟩
      have outside : firstExterior ∈ exterior n r := Nat.lt_succ_self r
      have fixed := eq_oldEdge_of_constrained_copy preserves firstExterior (copies _ outside)
      have atWitness := gain ((2 : ℚ) • mode n, -1)
      rw [fixed, (oldEdge_attains_two n).1, (oldEdge_attains_two n).2] at atWitness
      linarith
    · intro budget
      exact ⟨oldEdge n, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
        fun x => (oldEdge_gain_two n x).trans (mul_le_mul_of_nonneg_right budget (fineMass_nonneg x))⟩
  · rw [if_neg nonempty]
    constructor
    · rintro ⟨R, reproduces, _, _, gain⟩
      exact reproduces_gain_lower_bound reproduces gain
    · intro budget
      refine ⟨projection n, projection_reproduces n, projection_preserves n, ?_, ?_⟩
      · intro i outside
        have beyond : r < i.val := outside
        exact False.elim (nonempty (beyond.trans_le (Nat.le_of_lt_succ i.isLt)))
      · intro x
        exact (projection_gain_one n x).trans (mul_le_mul_of_nonneg_right budget
          (fineMass_nonneg x))

theorem admitsExcess_iff (n r : ℕ) (ε : ℚ) :
    AdmitsSquaredGain n r (1 + ε) ↔ (if r < n then 1 else 0) ≤ ε := by
  rw [admitsSquaredGain_iff]
  split <;> constructor <;> intro h <;> linarith

theorem least_passing_radius (n : ℕ) {ε : ℚ} (nonnegative : 0 ≤ ε) :
    IsLeast {r : ℕ | AdmitsSquaredGain n r (1 + ε)} (if ε < 1 then n else 0) := by
  by_cases belowOne : ε < 1
  · rw [if_pos belowOne]
    refine ⟨(admitsExcess_iff n n ε).2 (by simpa using nonnegative), ?_⟩
    intro r passes
    have budget := (admitsExcess_iff n r ε).1 passes
    by_contra! outside
    exact belowOne.not_ge (by simpa [outside] using budget)
  · rw [if_neg belowOne]
    refine ⟨(admitsExcess_iff n 0 ε).2 ?_, fun r _ => Nat.zero_le r⟩
    split
    · exact le_of_not_gt belowOne
    · exact nonnegative

theorem uniform_budget_iff (r : ℕ) (ε : ℚ) :
    (∀ n, AdmitsSquaredGain n r (1 + ε)) ↔ 1 ≤ ε := by
  constructor
  · intro uniform
    simpa [Nat.lt_succ_self r] using (admitsExcess_iff (r + 1) r ε).1 (uniform (r + 1))
  · intro sufficient n
    apply (admitsExcess_iff n r ε).2
    split <;> linarith

/-- At every radius choose the path with its last coordinate one layer farther.
The exponential tail then coexists with refusal at every excess budget below one. -/
theorem arbitrarily_far_refusal (r : ℕ) {ε : ℚ} (budget : ε < 1) :
    coarseMass (r + 1) (discardedTail (r + 1) r) (discardedTail (r + 1) r) =
      (1 / 4 : ℚ) ^ (r + 1) ∧ ¬ AdmitsSquaredGain (r + 1) r (1 + ε) := by
  have outside : r < r + 1 := Nat.lt_succ_self r
  refine ⟨discardedTail_energy outside, ?_⟩
  rw [admitsExcess_iff, if_pos outside]
  exact not_le.mpr budget

/-- At the two-coordinate path the exact squared threshold moves from two to one
as the only exterior row is released. -/
theorem two_coordinate_control :
    ¬ AdmitsSquaredGain 1 0 (3 / 2) ∧ AdmitsSquaredGain 1 0 2 ∧ AdmitsSquaredGain 1 1 1 := by
  norm_num [admitsSquaredGain_iff]

end Max.RemeshingHaloExtensionObstruction

/-- info: 'Max.RemeshingHaloExtensionObstruction.detailCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.detailCoordinates

/-- info: 'Max.RemeshingHaloExtensionObstruction.massAdjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.massAdjoint

/-- info: 'Max.RemeshingHaloExtensionObstruction.detailSchur_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.detailSchur_eq

/-- info: 'Max.RemeshingHaloExtensionObstruction.restricted_copy_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.restricted_copy_certificate

/-- info: 'Max.RemeshingHaloExtensionObstruction.admitsSquaredGain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.admitsSquaredGain_iff

/-- info: 'Max.RemeshingHaloExtensionObstruction.uniform_budget_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.uniform_budget_iff

/-- info: 'Max.RemeshingHaloExtensionObstruction.arbitrarily_far_refusal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.arbitrarily_far_refusal
