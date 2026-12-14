import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.FiniteDimensional

/-! A fixed initial field space can have a finite restriction test even when the
target spaces range over infinitely many layouts. Each target may test several
initial ancestors. The kernels are taken in the initial space, while every step
and every distance use the same ambient inner product. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H₀ : Submodule ℝ E} {T A : Type*} {V : A → Type*}
variable [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]

/-- On a dyadic RT₀ mesh, `H₀` is the initial conforming space, `active t`
lists its strict ancestors that are leaves of `t`, and each residual removes
the local RT₀ polynomial projection from the restricted field. The two
geometric obligations place those local checks in the global physical norm. -/
structure AncestorGeometry (H₀ : Submodule ℝ E) (T A : Type*) (V : A → Type*)
    [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] where
  ancestors : Finset A
  residual : (a : A) → H₀ →ₗ[ℝ] V a
  space : T → Submodule ℝ E
  active : T → Finset A
  active_subset : ∀ t, active t ⊆ ancestors
  representable : ∀ t (v : H₀), (∀ a ∈ active t, residual a v = 0) → (v : E) ∈ space t
  residual_le : ∀ t (a : A), a ∈ active t → ∀ (v : H₀) (y : E), y ∈ space t →
    ‖residual a v‖ ≤ ‖(v : E) - y‖

namespace AncestorGeometry

/-- Build the geometric certificate from contractive cell restrictions and local
orthogonal polynomial projections. The remaining mesh facts are that every target
field is polynomial on its tested cells, and that those tests glue an initial
field into the conforming target space. For dyadic RT₀ this gluing uses exact
polynomial restriction on finer leaves, zero cell divergence, matching normal
traces on each positive-length overlap and the inherited exterior trace. -/
def ofRestrictions {B : A → Type*} [∀ a, NormedAddCommGroup (B a)]
    [∀ a, InnerProductSpace ℝ (B a)] (H₀ : Submodule ℝ E) (ancestors : Finset A)
    (space : T → Submodule ℝ E) (active : T → Finset A) (allowed : ∀ t, active t ⊆ ancestors)
    (restrict : (a : A) → E →L[ℝ] B a) (polys : (a : A) → Submodule ℝ (B a))
    [∀ a, (polys a).HasOrthogonalProjection] (contractive : ∀ a x, ‖restrict a x‖ ≤ ‖x‖)
    (localPolynomial : ∀ t, ∀ a ∈ active t, ∀ y ∈ space t, restrict a y ∈ polys a)
    (glue : ∀ t (v : H₀), (∀ a ∈ active t, restrict a v ∈ polys a) → (v : E) ∈ space t) :
    AncestorGeometry H₀ T A B where
  ancestors := ancestors
  residual a := ((polys a)ᗮ.starProjection.toLinearMap.comp (restrict a).toLinearMap).comp H₀.subtype
  space := space
  active := active
  active_subset := allowed
  representable t v tests := glue t v (by
    intro a ha
    have h := tests a ha
    change (polys a)ᗮ.starProjection (restrict a (v : E)) = 0 at h
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at h
    exact (polys a).starProjection_eq_self_iff.mp h.symm)
  residual_le t a ha v y hy := by
    have zero := (polys a).starProjection_orthogonal_apply_eq_zero (localPolynomial t a ha y hy)
    change ‖(polys a)ᗮ.starProjection (restrict a (v : E))‖ ≤ ‖(v : E) - y‖
    calc
      _ = ‖(polys a)ᗮ.starProjection (restrict a ((v : E) - y))‖ := by
        rw [map_sub, map_sub, zero, sub_zero]
      _ ≤ ‖restrict a ((v : E) - y)‖ := (polys a)ᗮ.norm_starProjection_apply_le _
      _ ≤ _ := contractive _ _

variable (g : AncestorGeometry H₀ T A V)

/-- Representability on a target is exactly its family of zero residuals. -/
theorem mem_space_iff (t : T) (v : H₀) :
    (v : E) ∈ g.space t ↔ ∀ a ∈ g.active t, g.residual a v = 0 := by
  refine ⟨fun hv a ha => ?_, g.representable t v⟩
  have h := g.residual_le t a ha v v hv
  simpa only [sub_self, norm_zero, norm_le_zero_iff] using h

/-- Common initial-space kernel of an ancestor family. -/
def kernel (F : Finset A) : Submodule ℝ H₀ :=
  ⨅ a : F, LinearMap.ker (g.residual a.val)

theorem mem_kernel {F : Finset A} {v : H₀} :
    v ∈ g.kernel F ↔ ∀ a ∈ F, g.residual a v = 0 := by
  simp only [kernel, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

/-- One simultaneous residual-to-distance bound, uniform over initial ancestor subsets. -/
def SimultaneousRegular (L : ℝ) : Prop :=
  ∀ F ⊆ g.ancestors, ∀ (u : H₀) (r : ℝ), 0 ≤ r → (∀ a ∈ F, ‖g.residual a u‖ ≤ r) →
    ∃ z ∈ g.kernel F, ‖(u : E) - z‖ ≤ L * r

private theorem regular_one_family [FiniteDimensional ℝ H₀] (F : Finset A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : H₀) (r : ℝ), 0 ≤ r → (∀ a ∈ F, ‖g.residual a u‖ ≤ r) →
      ∃ z ∈ g.kernel F, ‖(u : E) - z‖ ≤ K * r := by
  classical
  let W := g.kernel F
  let rows : Wᗮ →ₗ[ℝ] ((a : F) → V a.val) :=
    LinearMap.pi fun a => (g.residual a.val).comp Wᗮ.subtype
  have injective : LinearMap.ker rows = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    have mem : (v : H₀) ∈ W := g.mem_kernel.mpr fun a ha =>
      congrFun (LinearMap.mem_ker.mp hv) (⟨a, ha⟩ : F)
    exact (Submodule.mem_left_iff_eq_zero_of_disjoint W.orthogonal_disjoint).mp mem
  obtain ⟨K, _, hK⟩ := rows.exists_antilipschitzWith injective
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro u r hr small
  let z := W.starProjection u
  have hz : z ∈ W := W.starProjection_apply_mem u
  let w : Wᗮ := ⟨u - z, W.sub_starProjection_mem_orthogonal u⟩
  have bound : ‖rows w‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).2
    intro a
    change ‖g.residual a.val (u - z)‖ ≤ r
    rw [map_sub, g.mem_kernel.mp hz a.val a.property, sub_zero]
    exact small a.val a.property
  exact ⟨z, hz, (ZeroHomClass.bound_of_antilipschitz rows hK w).trans
    (mul_le_mul_of_nonneg_left bound K.coe_nonneg)⟩

/-- Finite dimension of the initial space alone gives existence of a simultaneous
modulus. Each restricted joint residual is injective on its kernel complement. -/
theorem exists_simultaneousRegular [FiniteDimensional ℝ H₀] :
    ∃ L : ℝ, 1 ≤ L ∧ g.SimultaneousRegular L := by
  classical
  choose K nonneg resolves using g.regular_one_family
  let L := ∑ F ∈ g.ancestors.powerset, K F
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro F hF u r hr small
  obtain ⟨z, hz, hb⟩ := resolves F u r hr small
  have single : K F ≤ L :=
    Finset.single_le_sum (fun G _ => nonneg G) (Finset.mem_powerset.mpr hF)
  exact ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_right (single.trans (le_max_right _ _)) hr)⟩

/-- All restriction rows encountered in the first `k` target visits. -/
def encountered (word : ℕ → T) (k : ℕ) : Finset A := by
  classical
  exact (Finset.range k).biUnion (fun i => g.active (word i))

theorem mem_encountered {word : ℕ → T} {k : ℕ} {a : A} :
    a ∈ g.encountered word k ↔ ∃ i < k, a ∈ g.active (word i) := by
  classical
  simp only [encountered, Finset.mem_biUnion, Finset.mem_range]

theorem encountered_mono (word : ℕ → T) : Monotone (g.encountered word) := by
  intro k m hkm a ha
  obtain ⟨i, hi, ha⟩ := g.mem_encountered.mp ha
  exact g.mem_encountered.mpr ⟨i, hi.trans_le hkm, ha⟩

theorem encountered_subset (word : ℕ → T) (k : ℕ) : g.encountered word k ⊆ g.ancestors := by
  intro a ha
  obtain ⟨i, _, ha⟩ := g.mem_encountered.mp ha
  exact g.active_subset (word i) ha

/-- The common initial fields after a prefix are precisely the fields lying in
every target visited along that prefix. -/
theorem mem_encountered_kernel_iff {word : ℕ → T} {k : ℕ} {z : H₀} :
    z ∈ g.kernel (g.encountered word k) ↔ ∀ i < k, (z : E) ∈ g.space (word i) := by
  constructor
  · intro hz i hi
    exact g.representable _ z fun a ha => g.mem_kernel.mp hz a (g.mem_encountered.mpr ⟨i, hi, ha⟩)
  · intro hz
    refine g.mem_kernel.mpr fun a ha => ?_
    obtain ⟨i, hi, ha⟩ := g.mem_encountered.mp ha
    exact (g.mem_space_iff _ z).mp (hz i hi) a ha

/-- Number of visits which strictly shrink the common initial-space kernel.
One visit can impose any finite number of new rows. -/
def drops (word : ℕ → T) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.range k).filter fun i =>
    g.kernel (g.encountered word (i + 1)) ≠ g.kernel (g.encountered word i)).card

@[simp] theorem drops_zero (word : ℕ → T) : g.drops word 0 = 0 := by
  classical
  simp [drops]

private theorem drops_succ (word : ℕ → T) (k : ℕ) :
    g.drops word (k + 1) = g.drops word k +
      (if g.kernel (g.encountered word (k + 1)) = g.kernel (g.encountered word k) then 0 else 1) := by
  classical
  by_cases h : g.kernel (g.encountered word (k + 1)) = g.kernel (g.encountered word k) <;>
    simp [drops, Finset.range_add_one, Finset.filter_insert, h]

/-- Each strict kernel decrease introduces at least one previously unseen ancestor. -/
theorem drops_le_card (word : ℕ → T) (n : ℕ) : g.drops word n ≤ g.ancestors.card := by
  suffices h : g.drops word n ≤ (g.encountered word n).card from
    h.trans (Finset.card_le_card (g.encountered_subset word n))
  induction n with
  | zero => simp
  | succ n ih =>
    classical
    have sub := g.encountered_mono word (Nat.le_succ n)
    by_cases h : g.kernel (g.encountered word (n + 1)) = g.kernel (g.encountered word n)
    · simpa only [drops_succ, if_pos h, Nat.add_zero] using ih.trans (Finset.card_le_card sub)
    · have different : g.encountered word n ≠ g.encountered word (n + 1) :=
        fun he => h (congrArg g.kernel he.symm)
      have strict := Finset.card_lt_card (lt_of_le_of_ne sub different)
      rw [drops_succ, if_neg h]
      exact Nat.succ_le_of_lt (ih.trans_lt strict)

/-- Each strict discovery lowers the common initial dimension. A known retained
one-dimensional space therefore saves at least one step in the dimension bound. -/
theorem drops_add_finrank_le [FiniteDimensional ℝ H₀] (word : ℕ → T) (n : ℕ) :
    g.drops word n + Module.finrank ℝ (g.kernel (g.encountered word n)) ≤ Module.finrank ℝ H₀ := by
  induction n with
  | zero =>
    rw [g.drops_zero, Nat.zero_add]
    exact (Submodule.finrank_mono (show g.kernel (g.encountered word 0) ≤ ⊤ from le_top)).trans_eq
      (finrank_top ℝ H₀)
  | succ n ih =>
    classical
    have sub : g.kernel (g.encountered word (n + 1)) ≤ g.kernel (g.encountered word n) :=
      fun z hz => g.mem_kernel.mpr fun a ha =>
        g.mem_kernel.mp hz a (g.encountered_mono word (Nat.le_succ n) ha)
    by_cases h : g.kernel (g.encountered word (n + 1)) = g.kernel (g.encountered word n)
    · rw [g.drops_succ, if_pos h, Nat.add_zero, h]
      exact ih
    · rw [g.drops_succ, if_neg h]
      have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub h)
      exact (by omega : g.drops word n + 1 + Module.finrank ℝ (g.kernel (g.encountered word (n + 1))) ≤
        g.drops word n + Module.finrank ℝ (g.kernel (g.encountered word n))).trans ih

/-- A common positive-dimensional initial subspace, such as the four-root space
once its geometric embedding is checked, supplies the one-dimension improvement. -/
theorem drops_le_min_of_common [FiniteDimensional ℝ H₀] (word : ℕ → T) (n : ℕ)
    (U : Submodule ℝ H₀) (positive : 1 ≤ Module.finrank ℝ U)
    (common : ∀ v ∈ U, ∀ i < n, (v : E) ∈ g.space (word i)) :
    g.drops word n ≤ min g.ancestors.card (Module.finrank ℝ H₀ - 1) := by
  have keep : U ≤ g.kernel (g.encountered word n) :=
    fun v hv => g.mem_encountered_kernel_iff.mpr (common v hv)
  have pos := positive.trans (Submodule.finrank_mono keep)
  have rank := g.drops_add_finrank_le word n
  exact le_min (g.drops_le_card word n) (by omega)

/-- An incompatible target has a positive ancestor residual, bounded by the
distance from the initial field to every field representable on that target. -/
theorem first_departure {t : T} {u : H₀} (absent : (u : E) ∉ g.space t) :
    ∃ a ∈ g.active t, 0 < ‖g.residual a u‖ ∧
      ∀ y ∈ g.space t, ‖g.residual a u‖ ^ 2 ≤ ‖(u : E) - y‖ ^ 2 := by
  classical
  have fails : ¬ ∀ a ∈ g.active t, g.residual a u = 0 := fun tests => absent (g.representable t u tests)
  push Not at fails
  obtain ⟨a, ha, hp⟩ := fails
  exact ⟨a, ha, norm_pos_iff.mpr hp, fun y hy =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (g.residual_le t a ha u y hy)⟩

/-- The set of nonzero ancestor residual norms at a fixed initial field. -/
def positiveResiduals (u : H₀) : Finset ℝ := by
  classical
  exact (g.ancestors.image (fun a => ‖g.residual a u‖)).filter (0 < ·)

/-- When the initial field has no positive ancestor defect, every target contains it. -/
theorem mem_all_of_positiveResiduals_empty {u : H₀} (empty : g.positiveResiduals u = ∅) (t : T) :
    (u : E) ∈ g.space t := by
  classical
  by_contra absent
  obtain ⟨a, ha, hp, _⟩ := g.first_departure absent
  have mem : ‖g.residual a u‖ ∈ g.positiveResiduals u :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (g.active_subset t ha), hp⟩
  simp only [empty, Finset.notMem_empty] at mem

/-- Minimum nonzero ancestor defect at the fixed field. When every defect is zero,
the field is representable on every target and one serves as a positive threshold. -/
def firstDepartureRadius (u : H₀) : ℝ := by
  classical
  exact if h : (g.positiveResiduals u).Nonempty then (g.positiveResiduals u).min' h else 1

theorem firstDepartureRadius_pos (u : H₀) : 0 < g.firstDepartureRadius u := by
  classical
  by_cases h : (g.positiveResiduals u).Nonempty
  · rw [firstDepartureRadius, dif_pos h]
    exact (Finset.mem_filter.mp ((g.positiveResiduals u).min'_mem h)).2
  · simp [firstDepartureRadius, h]

/-- The minimum positive residual bounds the physical squared cost of any
incompatible destination. The comparison field may be any point in that target. -/
theorem fixed_field_threshold (u : H₀) (t : T) (absent : (u : E) ∉ g.space t)
    (y : E) (hy : y ∈ g.space t) : g.firstDepartureRadius u ^ 2 ≤ ‖(u : E) - y‖ ^ 2 := by
  classical
  obtain ⟨a, ha, hp, bound⟩ := g.first_departure absent
  have mem : ‖g.residual a u‖ ∈ g.positiveResiduals u :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (g.active_subset t ha), hp⟩
  have lower : g.firstDepartureRadius u ≤ ‖g.residual a u‖ := by
    rw [firstDepartureRadius, dif_pos ⟨_, mem⟩]
    exact Finset.min'_le _ _ mem
  exact ((sq_le_sq₀ (g.firstDepartureRadius_pos u).le hp.le).2 lower).trans (bound y hy)

/-- If all initial defects vanish, every accepted edit that fixes representable
incoming fields preserves this field throughout the word, at any budget. -/
theorem fixed_field_identity_of_zero_residuals {u : H₀} (empty : g.positiveResiduals u = ∅)
    (word : ℕ → T) (x : ℕ → E) (n : ℕ) (initial : x 0 = u)
    (fixes : ∀ i < n, x i ∈ g.space (word i) → x (i + 1) = x i) : ∀ k ≤ n, x k = u := by
  intro k hk
  induction k with
  | zero => exact initial
  | succ k ih =>
    have hk' : k < n := by omega
    have prev := ih hk'.le
    exact (fixes k hk' (prev ▸ g.mem_all_of_positiveResiduals_empty empty (word k))).trans prev

/-- First departure only uses acceptance into the target and retention of an
already representable incoming field. This also covers a local rule when its
inherited constraints establish both premises for each accepted edit. -/
theorem fixed_field_identity_of_feasible_steps (u : H₀) (word : ℕ → T) (x : ℕ → E) (n : ℕ)
    (initial : x 0 = u) (enters : ∀ i < n, x (i + 1) ∈ g.space (word i))
    (fixes : ∀ i < n, x i ∈ g.space (word i) → x (i + 1) = x i)
    (small : squaredLoss x n < g.firstDepartureRadius u ^ 2) : ∀ k ≤ n, x k = u := by
  intro k hk
  induction k with
  | zero => exact initial
  | succ k ih =>
    have hk' : k < n := by omega
    have prev := ih hk'.le
    by_cases mem : (u : E) ∈ g.space (word k)
    · exact (fixes k hk' (prev ▸ mem)).trans prev
    · have cost := g.fixed_field_threshold u (word k) mem _ (enters k hk')
      rw [← prev] at cost
      have recorded : ‖x k - x (k + 1)‖ ^ 2 ≤ squaredLoss x n :=
        Finset.single_le_sum (fun j (_ : j ∈ Finset.range n) => sq_nonneg ‖x j - x (j + 1)‖)
          (Finset.mem_range.mpr hk')
      exact False.elim (small.not_ge (cost.trans recorded))

private theorem libraryFactor_mono {L : ℝ} (hL : 0 ≤ L) : Monotone (libraryFactor L) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact libraryFactor_nonneg hL 1
  | succ k ih =>
    exact mul_le_mul_of_nonneg_left (add_le_add_left ih 1) (mul_nonneg (by norm_num) hL)

variable [∀ t, (g.space t).HasOrthogonalProjection]

/-- Orthogonal projection contracts distance to every field in the visited space. -/
private theorem projection_closer (t : T) (x z : E) (hz : z ∈ g.space t) :
    ‖(g.space t).starProjection x - z‖ ≤ ‖x - z‖ := by
  calc
    ‖(g.space t).starProjection x - z‖ = ‖(g.space t).starProjection (x - z)‖ := by
      rw [map_sub, (g.space t).starProjection_eq_self_iff.mpr hz]
    _ ≤ _ := (g.space t).norm_starProjection_apply_le _

private theorem prefix_closer (word : ℕ → T) (x : ℕ → E) (n : ℕ)
    (step : ∀ i < n, x (i + 1) = (g.space (word i)).starProjection (x i))
    {k : ℕ} (hk : k ≤ n) {z : H₀} (hz : z ∈ g.kernel (g.encountered word k)) :
    ‖x k - z‖ ≤ ‖x 0 - z‖ := by
  have common := g.mem_encountered_kernel_iff.mp hz
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have previous := g.mem_encountered_kernel_iff.mpr (fun i (hi : i < k) => common i (by omega))
    rw [step k (by omega)]
    exact (g.projection_closer _ _ _ (common k (by omega))).trans
      (ih (by omega) previous (fun i (hi : i < k) => common i (by omega)))

/-- A global orthogonal-projection history below the fixed-field threshold never
departs its initial field. This result needs no simultaneous regularity modulus. -/
theorem fixed_field_identity_of_small_loss (u : H₀) (word : ℕ → T) (x : ℕ → E) (n : ℕ)
    (initial : x 0 = u) (step : ∀ i < n, x (i + 1) = (g.space (word i)).starProjection (x i))
    (small : squaredLoss x n < g.firstDepartureRadius u ^ 2) : ∀ k ≤ n, x k = u := by
  apply g.fixed_field_identity_of_feasible_steps u word x n initial _ _ small
  · intro i hi
    rw [step i hi]
    exact (g.space _).starProjection_apply_mem _
  · intro i hi mem
    exact (step i hi).trans ((g.space _).starProjection_eq_self_iff.mpr mem)

/-- The displacement factor depends only on strict initial-space kernel discoveries.
The target index type can be infinite. The step bound is measured in the ambient norm. -/
theorem displacement_le_of_step_bound {L δ : ℝ} (hL : 0 ≤ L) (regular : g.SimultaneousRegular L)
    (hδ : 0 ≤ δ) (u : H₀) (word : ℕ → T) (x : ℕ → E) (n : ℕ) (initial : x 0 = u)
    (step : ∀ i < n, x (i + 1) = (g.space (word i)).starProjection (x i))
    (small : ∀ i < n, ‖x i - x (i + 1)‖ ≤ δ) :
    ‖x 0 - x n‖ ≤ libraryFactor L (g.drops word n) * δ := by
  classical
  have endpoint {k : ℕ} (hk : k ≤ n) {z : H₀} (hz : z ∈ g.kernel (g.encountered word k)) :
      ‖x 0 - x k‖ ≤ 2 * ‖(u : E) - z‖ := by
    have close := g.prefix_closer word x n step hk hz
    calc
      ‖x 0 - x k‖ ≤ ‖x 0 - z‖ + ‖z - x k‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 2 * ‖(u : E) - z‖ := by rw [norm_sub_rev (z : E), ← initial]; linarith
  have nearby (k : ℕ) (hk : k ≤ n) : ∃ z ∈ g.kernel (g.encountered word k),
      2 * ‖(u : E) - z‖ ≤ libraryFactor L (g.drops word k) * δ := by
    induction k with
    | zero =>
      exact ⟨u, g.mem_encountered_kernel_iff.mpr (by simp), by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, bound⟩ := ih (by omega)
      by_cases same : g.kernel (g.encountered word (k + 1)) = g.kernel (g.encountered word k)
      · exact ⟨z, same.symm ▸ hz, by simpa only [g.drops_succ, if_pos same, Nat.add_zero] using bound⟩
      · let C := libraryFactor L (g.drops word k)
        have hk' : k < n := by omega
        have old : ‖(u : E) - z‖ ≤ C * δ := by linarith only [bound, norm_nonneg ((u : E) - z)]
        have newRow (a : A) (ha : a ∈ g.active (word k)) : ‖g.residual a u‖ ≤ (C + 1) * δ := by
          have mem : x (k + 1) ∈ g.space (word k) := by
            rw [step k hk']
            exact (g.space _).starProjection_apply_mem _
          calc ‖g.residual a u‖ ≤ ‖(u : E) - x (k + 1)‖ := g.residual_le _ a ha u _ mem
            _ ≤ ‖x 0 - x k‖ + ‖x k - x (k + 1)‖ := by rw [← initial]; exact norm_sub_le_norm_sub_add_norm_sub ..
            _ ≤ C * δ + δ := add_le_add ((endpoint hk'.le hz).trans bound) (small k hk')
            _ = _ := by ring
        have rows (a : A) (ha : a ∈ g.encountered word (k + 1)) : ‖g.residual a u‖ ≤ (C + 1) * δ := by
          obtain ⟨i, hi, ha⟩ := g.mem_encountered.mp ha
          by_cases eq : i = k
          · exact newRow a (eq ▸ ha)
          · have inside := g.mem_encountered_kernel_iff.mp hz i (by omega)
            exact (g.residual_le _ a ha u z inside).trans (old.trans (by
              rw [add_mul, one_mul]
              exact le_add_of_nonneg_right hδ))
        have nonneg : 0 ≤ (C + 1) * δ :=
          mul_nonneg (add_nonneg (libraryFactor_nonneg hL _) zero_le_one) hδ
        obtain ⟨z', hz', hb⟩ := regular _ (g.encountered_subset word _) u _ nonneg rows
        refine ⟨z', hz', ?_⟩
        rw [g.drops_succ, if_neg same, libraryFactor_succ]
        change 2 * ‖(u : E) - z'‖ ≤ 2 * L * (C + 1) * δ
        calc 2 * ‖(u : E) - z'‖ ≤ 2 * (L * ((C + 1) * δ)) := by linarith
          _ = _ := by ring
  obtain ⟨z, hz, bound⟩ := nearby n le_rfl
  exact (endpoint le_rfl hz).trans bound

/-- Global physical orthogonal projections satisfy the squared-displacement
certificate with the sharper strict-discovery count. -/
theorem displacement_sq_le_drops {L : ℝ} (hL : 0 ≤ L) (regular : g.SimultaneousRegular L)
    (u : H₀) (word : ℕ → T) (x : ℕ → E) (n : ℕ) (initial : x 0 = u)
    (step : ∀ i < n, x (i + 1) = (g.space (word i)).starProjection (x i)) :
    ‖x 0 - x n‖ ^ 2 ≤ libraryFactor L (g.drops word n) ^ 2 * squaredLoss x n := by
  have loss : 0 ≤ squaredLoss x n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound := g.displacement_le_of_step_bound hL regular (Real.sqrt_nonneg (squaredLoss x n))
    u word x n initial step (fun i hi => Real.le_sqrt_of_sq_le <|
      Finset.single_le_sum (fun j (_ : j ∈ Finset.range n) => sq_nonneg ‖x j - x (j + 1)‖)
        (Finset.mem_range.mpr hi))
  have sqBound := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (libraryFactor_nonneg hL _) (Real.sqrt_nonneg _))).2 bound
  rwa [mul_pow, Real.sq_sqrt loss] at sqBound

/-- The initial ancestor count gives a single displacement factor independent of
the starting field, number of targets, history length and maximum target depth. -/
theorem displacement_sq_le_ancestors {L : ℝ} (hL : 0 ≤ L) (regular : g.SimultaneousRegular L)
    (u : H₀) (word : ℕ → T) (x : ℕ → E) (n : ℕ) (initial : x 0 = u)
    (step : ∀ i < n, x (i + 1) = (g.space (word i)).starProjection (x i)) :
    ‖x 0 - x n‖ ^ 2 ≤ libraryFactor L g.ancestors.card ^ 2 * squaredLoss x n := by
  refine (g.displacement_sq_le_drops hL regular u word x n initial step).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (sq_le_sq₀ (libraryFactor_nonneg hL _) (libraryFactor_nonneg hL _)).2
    (libraryFactor_mono hL (g.drops_le_card word n))

/-- A finite target word supplies only its actual visits. An empty word is admitted
even when the target index type is empty. -/
theorem displacement_sq_le_word {L : ℝ} (hL : 0 ≤ L) (regular : g.SimultaneousRegular L)
    (u : H₀) (word : List T) (x : ℕ → E) (initial : x 0 = u)
    (step : ∀ i : Fin word.length, x (i.val + 1) = (g.space word[i.val]).starProjection (x i.val)) :
    ‖x 0 - x word.length‖ ^ 2 ≤ libraryFactor L g.ancestors.card ^ 2 * squaredLoss x word.length := by
  cases word with
  | nil => simp [squaredLoss]
  | cons first tail =>
    let visit (i : ℕ) := ((first :: tail)[i]?).getD first
    apply g.displacement_sq_le_ancestors hL regular u visit x _ initial
    intro i hi
    simpa only [visit, List.getElem?_eq_getElem hi, Option.getD_some] using step ⟨i, hi⟩

/-- One modulus for the fixed initial geometry certifies the endpoint and the
strict sign of any continuous linear observation on every finite target word. -/
theorem finite_initial_certificate [FiniteDimensional ℝ H₀] :
    ∃ L : ℝ, 1 ≤ L ∧ g.SimultaneousRegular L ∧
      ∀ (u : H₀) (word : List T) (x : ℕ → E), x 0 = u →
      (∀ i : Fin word.length, x (i.val + 1) = (g.space word[i.val]).starProjection (x i.val)) →
      let B := libraryFactor L g.ancestors.card ^ 2 * squaredLoss x word.length
      ‖x 0 - x word.length‖ ^ 2 ≤ B ∧ ∀ row : E →L[ℝ] ℝ, 0 < row (x 0) →
        ‖row‖ ^ 2 * B < (row (x 0)) ^ 2 → 0 < row (x word.length) := by
  obtain ⟨L, hL, regular⟩ := g.exists_simultaneousRegular
  refine ⟨L, hL, regular, ?_⟩
  intro u word x initial step
  have bound := g.displacement_sq_le_word (zero_le_one.trans hL) regular u word x initial step
  exact ⟨bound, fun row => positive_of_endpoint_sq row bound⟩

end AncestorGeometry

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets
