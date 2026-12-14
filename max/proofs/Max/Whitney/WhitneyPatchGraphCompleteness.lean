import Max.Arithmetic.ExclusionCompleteness
import Max.Whitney.WhitneyPatchGraphSoundness

/-! # Completeness of balanced exclusion on seam graphs

Throughout, the field is ordered where budgets appear, patches are indexed by `Fin (n + 1)` and
the seam index type is finite.
`WhitneyPatchGraphSoundness.Balanced.excludes` is sound on every declared seam list for positive
semidefinite patch energies. For positive semidefinite patch energies, finite active supports and
a nonnegative budget, on every seam list the certificates are complete for the matched product
fields (`matched_exclusion_iff`). At a negative budget the abstract analogue fails
(`ExclusionCompleteness.NegativeBudget.excluded_without_certificate`). On a glued cover the
matched fields are the global ones, so under the same hypotheses a true exclusion has a
certificate in full patch coordinates (`exclusion_iff`) and through any patch charts
(`balanced_exclusion_iff`). On a glued cover, with active supports of any size, a work is
unreachable exactly when a `Separator` with nonzero pairing exists: one work covector and one
reaction per seam that cancel on every patch (`unreachable_iff`). Admitted rooted trees, chains
with interval occurrences and the physical layer over `ℝ` are instances.

The ambient edge type may be infinite. Off a glued cover a true exclusion can lack a certificate
(`WhitneyPatchGraphCompletenessRegressions.Ball.tree_incomplete`).
-/

namespace Max.WhitneyPatchGraphCompleteness

set_option autoImplicit false

open LinearMap (BilinForm)
open PatchCurlChartSoundness (Chart)
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainForm_apply chainWork
  chainWork_apply chainForm_isPosSemidef)
open WhitneyPatchGraphTopology (Glued)
open WhitneyPatchGraphSoundness (seam jump Matched mem_ker_jump restrict_matched
  matched_iff_restrict Reactions rowCovector range_restrict_eq_ker trace reaction reaction_sum
  lifted reducedEnergy energy_lifted matched_project Balanced)

noncomputable section

variable {n : ℕ} {E F σ : Type*} [Field F] (active : Fin (n + 1) → Set E)
  (left right : σ → Fin (n + 1)) [Fintype σ]
  {W : Type*} [AddCommGroup W] [Module F W]
  (A : (i : Fin (n + 1)) → BilinForm F (Local active F i))
  (work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W)

/-- Every covector on the jump rows is assembled from one covector per declared seam. -/
theorem rowCovector_components [DecidableEq σ]
    (μ : ((s : σ) → seam active left right s → F) →ₗ[F] F) :
    rowCovector active left right
      (fun s => μ ∘ₗ LinearMap.single F (fun s => seam active left right s → F) s) = μ := by
  refine LinearMap.ext fun z => ?_
  simp only [rowCovector, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply]
  rw [← map_sum, Finset.univ_sum_single]

/-- Balance on every product field gives the local balance of each patch. -/
theorem local_of_rows {q : Fields active F} {y : W →ₗ[F] F}
    {ρ : Reactions (F := F) active left right}
    (balance : ∀ x, chainForm active A q x = y (chainWork active work x) +
      rowCovector active left right ρ (jump active left right x))
    (i : Fin (n + 1)) (v : Local active F i) :
    A i (q i) v = y (work i v) +
      reaction active left right ρ i (trace active left right i v) := by
  have energy : ∑ j, A j (q j) ((Pi.single i v : Fields active F) j) = A i (q i) v := by
    rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero],
      Pi.single_eq_same]
  have works : ∑ j, work j ((Pi.single i v : Fields active F) j) = work i v := by
    rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero],
      Pi.single_eq_same]
  have reactions : ∑ j, reaction active left right ρ j
      (trace active left right j ((Pi.single i v : Fields active F) j)) =
      reaction active left right ρ i (trace active left right i v) := by
    rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, map_zero],
      Pi.single_eq_same]
  have h := balance (Pi.single i v)
  rw [← reaction_sum, chainForm_apply, chainWork_apply, energy, works, reactions] at h
  exact h

/-! ## Unreachable works -/

/-- A separator in patch coordinates: one covector on the work space and one reaction per seam
whose local identity holds on every patch variation. -/
structure Separator (ρ : Reactions (F := F) active left right) (η : W →ₗ[F] F) : Prop where
  vanish : ∀ i v, η (work i v) + reaction active left right ρ i (trace active left right i v) = 0

namespace Separator

variable {active left right work} {ρ : Reactions (F := F) active left right} {η : W →ₗ[F] F}

/-- Testing the identities on a basis of each patch suffices. -/
theorem ofBasis {I : Fin (n + 1) → Type*} (basis : ∀ i, Module.Basis (I i) F (Local active F i))
    (rows : ∀ i a, η (work i (basis i a)) +
      reaction active left right ρ i (trace active left right i (basis i a)) = 0) :
    Separator active left right work ρ η := by
  refine ⟨fun i => ?_⟩
  have eq : η ∘ₗ work i + reaction active left right ρ i ∘ₗ trace active left right i = 0 :=
    (basis i).ext fun a => rows i a
  exact LinearMap.congr_fun eq

variable (h : Separator active left right work ρ η)
include h

/-- The identities in row form, on every product field. -/
theorem rows (x : Fields active F) :
    η (chainWork active work x) + rowCovector active left right ρ (jump active left right x) =
      0 := by
  rw [← reaction_sum, chainWork_apply, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => h.vanish i (x i)

/-- The covector annihilates the work of every global field. No gluing is needed. -/
theorem annihilates (g : E → F) : η (chainWork active work (restrict active g)) = 0 := by
  have row := h.rows (restrict active g)
  rwa [LinearMap.mem_ker.mp ((mem_ker_jump active left right _).mpr
    (restrict_matched active left right g)), map_zero, add_zero] at row

/-- Soundness of the separator: a nonzero pairing makes the work unreachable. -/
theorem unreachable {b : W} (pairing : η b ≠ 0) :
    ¬ ∃ g : E → F, chainWork active work (restrict active g) = b :=
  fun ⟨g, hg⟩ => pairing (hg ▸ h.annihilates g)

end Separator

/-- On a glued cover with finitely many patches and seams, and active supports of any size, an
unreachable work has a separator with nonzero pairing. -/
theorem exists_separator (glued : Glued left right active) {b : W}
    (unreach : ¬ ∃ g : E → F, chainWork active work (restrict active g) = b) :
    ∃ (ρ : Reactions (F := F) active left right) (η : W →ₗ[F] F),
      Separator active left right work ρ η ∧ η b ≠ 0 := by
  classical
  obtain ⟨η, zero, pairing⟩ := ExclusionCompleteness.exists_separator
    ((chainWork active work).comp (restrict (F := F) active)) (b := b)
    fun ⟨g, hg⟩ => unreach ⟨g, hg⟩
  have vanish : LinearMap.ker (jump active left right) ≤
      LinearMap.ker (-(η ∘ₗ chainWork active work)) := by
    rw [← range_restrict_eq_ker active left right glued]
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    exact LinearMap.congr_fun zero g
  obtain ⟨μ, hμ⟩ := ExclusionCompleteness.exists_factor_of_ker_le _ _ vanish
  let ρ : Reactions (F := F) active left right :=
    fun s => μ ∘ₗ LinearMap.single F (fun s => seam active left right s → F) s
  have balance (x : Fields active F) : chainForm active (fun _ => 0) 0 x =
      η (chainWork active work x) + rowCovector active left right ρ (jump active left right x) := by
    have row := LinearMap.congr_fun hμ x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at row
    rw [map_zero, LinearMap.zero_apply, rowCovector_components, row, add_neg_cancel]
  refine ⟨ρ, η, ⟨fun i v => ?_⟩, pairing⟩
  have local_balance := local_of_rows active left right (fun _ => 0) work balance i v
  simp only [LinearMap.zero_apply] at local_balance
  exact local_balance.symm

/-- On a glued cover, a work is unreachable exactly when a separator with nonzero pairing
exists. -/
theorem unreachable_iff (glued : Glued left right active) (b : W) :
    (¬ ∃ g : E → F, chainWork active work (restrict active g) = b) ↔
      ∃ (ρ : Reactions (F := F) active left right) (η : W →ₗ[F] F),
        Separator active left right work ρ η ∧ η b ≠ 0 :=
  ⟨exists_separator active left right work glued, fun ⟨_, _, h, pairing⟩ => h.unreachable pairing⟩

variable {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}

/-- Through any charts, `Balanced` with the zero adjoint is exactly a separator for the same
reactions and covector. -/
theorem balanced_zero_iff (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i))
    (ρ : Reactions (F := F) active left right) (η : W →ₗ[F] F) :
    Balanced active left right c ρ 0 η ↔ Separator active left right work ρ η := by
  constructor
  · intro h
    refine ⟨fun i v => ?_⟩
    have local_balance := h.full_local active left right i v
    rw [Pi.zero_apply, map_zero, map_zero, LinearMap.zero_apply] at local_balance
    exact local_balance.symm
  · intro h
    refine ⟨fun i q => ?_⟩
    rw [Pi.zero_apply, map_zero, LinearMap.zero_apply]
    exact (h.vanish i _).symm

/-! ## Completeness of exclusion -/

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- Through any charts, a separator with nonzero pairing is `Balanced` with the zero adjoint and
passes the strict test at every budget. The strict test is
`ExclusionCompleteness.unreachable_excludes` for the global problem. -/
theorem Separator.excludes {ρ : Reactions (F := F) active left right} {η : W →ₗ[F] F}
    (h : Separator active left right work ρ η)
    (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i)) {b : W}
    (pairing : η b ≠ 0) (budget : F) :
    Balanced active left right c ρ 0 η ∧
      budget * reducedEnergy active left right c 0 < (η b) ^ 2 := by
  refine ⟨(balanced_zero_iff active left right A work c ρ η).mpr h, ?_⟩
  have zero : reducedEnergy active left right c 0 =
      (chainForm active A).compl₁₂ (restrict (F := F) active) (restrict active) 0 0 := by
    simp only [reducedEnergy, Pi.zero_apply, map_zero, Finset.sum_const_zero]
  rw [zero]
  exact (ExclusionCompleteness.unreachable_excludes
    (T := (chainWork active work).comp (restrict active)) (LinearMap.ext h.annihilates)
    pairing).2

/-- For positive semidefinite patch energies, a `Balanced` adjoint of zero reduced energy is a
separator for its own reactions and covector. -/
theorem separator_of_zero_energy (psd : ∀ i, (A i).IsPosSemidef)
    {c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i)}
    {ρ : Reactions (F := F) active left right} {z : (i : Fin (n + 1)) → S i} {y : W →ₗ[F] F}
    (h : Balanced active left right c ρ z y) (zero : reducedEnergy active left right c z = 0) :
    Separator active left right work ρ y := by
  refine ⟨fun i v => ?_⟩
  rw [reducedEnergy] at zero
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    ((c j).sectionOf.reducedForm_isPosSemidef (psd j)).isNonneg.nonneg (z j)).mp zero i
    (Finset.mem_univ i)
  have radical : (c i).lift (z i) ∈ LinearMap.ker (A i) :=
    ((A i).apply_apply_same_eq_zero_iff (psd i).isNonneg.nonneg
      (LinearMap.BilinForm.isSymm_iff.mp (psd i).isSymm)).mp each
  have local_balance := h.full_local active left right i v
  rw [LinearMap.mem_ker.mp radical, LinearMap.zero_apply] at local_balance
  exact local_balance.symm

/-- Soundness on matched product fields, on any seam list, for positive semidefinite patch
energies at any budget. -/
theorem excludes_matched (psd : ∀ i, (A i).IsPosSemidef) {q : Fields active F} {y : W →ₗ[F] F}
    {ρ : Reactions (F := F) active left right}
    (balance : ∀ x, chainForm active A q x = y (chainWork active work x) +
      rowCovector active left right ρ (jump active left right x))
    {b : W} {budget : F} (strict : budget * chainForm active A q q < (y b) ^ 2) :
    ¬ ∃ x : Fields active F, Matched active left right x ∧ chainWork active work x = b ∧
      chainForm active A x x ≤ budget :=
  fun ⟨x, agree, hw, he⟩ => ExclusionCompleteness.Rows.excludes_ker (jump active left right)
    (chainForm active A) (chainWork active work) (chainForm_isPosSemidef active psd) balance
    strict ⟨x, LinearMap.mem_ker.mp ((mem_ker_jump active left right x).mpr agree), hw, he⟩

/-- For positive semidefinite patch energies, a `Balanced` certificate passing the strict test
excludes every matched product field, on any seam list. -/
theorem balanced_excludes_matched {c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i)}
    {ρ : Reactions (F := F) active left right} {z : (i : Fin (n + 1)) → S i} {y : W →ₗ[F] F}
    (h : Balanced active left right c ρ z y) (psd : ∀ i, (A i).IsPosSemidef) (b : W) (budget : F)
    (strict : budget * reducedEnergy active left right c z < (y b) ^ 2) :
    ¬ ∃ x : Fields active F, Matched active left right x ∧ chainWork active work x = b ∧
      chainForm active A x x ≤ budget :=
  excludes_matched active left right A work psd (h.balance active left right)
    (by rw [energy_lifted]; exact strict)

/-- Completeness on matched product fields, on any seam list with finite active supports and
positive semidefinite patch energies. An exclusion over the matched fields at a nonnegative budget
has a certificate with matched adjoint, one work covector and one reaction per declared seam. -/
theorem exists_excluding_matched [∀ i, Finite (active i)] (psd : ∀ i, (A i).IsPosSemidef)
    {b : W} {budget : F} (nonneg : 0 ≤ budget)
    (none : ¬ ∃ x : Fields active F, Matched active left right x ∧ chainWork active work x = b ∧
      chainForm active A x x ≤ budget) :
    ∃ (q : Fields active F) (y : W →ₗ[F] F) (ρ : Reactions (F := F) active left right),
      Matched active left right q ∧
      (∀ x, chainForm active A q x = y (chainWork active work x) +
        rowCovector active left right ρ (jump active left right x)) ∧
      budget * chainForm active A q q < (y b) ^ 2 := by
  classical
  obtain ⟨q, y, μ, conform, balance, strict⟩ :=
    ExclusionCompleteness.Rows.exists_excluding_ker (jump active left right) (chainForm active A)
      (chainWork active work) (chainForm_isPosSemidef active psd) nonneg
      fun ⟨x, hj, hw, he⟩ =>
        none ⟨x, (mem_ker_jump active left right x).mp (LinearMap.mem_ker.mpr hj), hw, he⟩
  refine ⟨q, y, fun s => μ ∘ₗ LinearMap.single F (fun s => seam active left right s → F) s,
    (mem_ker_jump active left right q).mp (LinearMap.mem_ker.mpr conform), fun x => ?_, strict⟩
  rw [rowCovector_components]
  exact balance x

/-- On any seam list with finite active supports and positive semidefinite patch energies,
exclusion over the matched product fields at a nonnegative budget is equivalent to a row
certificate. -/
theorem matched_exclusion_iff [∀ i, Finite (active i)] (psd : ∀ i, (A i).IsPosSemidef)
    {b : W} {budget : F} (nonneg : 0 ≤ budget) :
    (¬ ∃ x : Fields active F, Matched active left right x ∧ chainWork active work x = b ∧
      chainForm active A x x ≤ budget) ↔
    ∃ (q : Fields active F) (y : W →ₗ[F] F) (ρ : Reactions (F := F) active left right),
      (∀ x, chainForm active A q x = y (chainWork active work x) +
        rowCovector active left right ρ (jump active left right x)) ∧
      budget * chainForm active A q q < (y b) ^ 2 := by
  refine ⟨fun none => ?_, fun ⟨_, _, _, balance, strict⟩ =>
    excludes_matched active left right A work psd balance strict⟩
  obtain ⟨q, y, ρ, -, balance, strict⟩ :=
    exists_excluding_matched active left right A work psd nonneg none
  exact ⟨q, y, ρ, balance, strict⟩

/-- Completeness. On a glued cover with finite active supports and positive semidefinite patch
energies, a true exclusion at a nonnegative budget has a certificate with conforming adjoint, one
work covector and one reaction per declared seam. -/
theorem exists_excluding [∀ i, Finite (active i)] (glued : Glued left right active)
    (psd : ∀ i, (A i).IsPosSemidef) {b : W} {budget : F} (nonneg : 0 ≤ budget)
    (none : ¬ ∃ g : E → F, chainWork active work (restrict active g) = b ∧
      chainForm active A (restrict active g) (restrict active g) ≤ budget) :
    ∃ (q : Fields active F) (y : W →ₗ[F] F) (ρ : Reactions (F := F) active left right),
      Matched active left right q ∧
      (∀ x, chainForm active A q x = y (chainWork active work x) +
        rowCovector active left right ρ (jump active left right x)) ∧
      budget * chainForm active A q q < (y b) ^ 2 :=
  exists_excluding_matched active left right A work psd nonneg fun ⟨x, agree, hw, he⟩ => by
    obtain ⟨g, rfl⟩ := (matched_iff_restrict active left right glued x).mp agree
    exact none ⟨g, hw, he⟩

/-- On a glued cover with finite active supports and positive semidefinite patch energies,
exclusion at a nonnegative budget is equivalent to a row certificate. The reverse direction is
`excludes_matched`, which needs no gluing. -/
theorem exclusion_iff [∀ i, Finite (active i)] (glued : Glued left right active)
    (psd : ∀ i, (A i).IsPosSemidef) {b : W} {budget : F} (nonneg : 0 ≤ budget) :
    (¬ ∃ g : E → F, chainWork active work (restrict active g) = b ∧
      chainForm active A (restrict active g) (restrict active g) ≤ budget) ↔
    ∃ (q : Fields active F) (y : W →ₗ[F] F) (ρ : Reactions (F := F) active left right),
      (∀ x, chainForm active A q x = y (chainWork active work x) +
        rowCovector active left right ρ (jump active left right x)) ∧
      budget * chainForm active A q q < (y b) ^ 2 := by
  constructor
  · intro none
    obtain ⟨q, y, ρ, -, balance, strict⟩ :=
      exists_excluding active left right A work glued psd nonneg none
    exact ⟨q, y, ρ, balance, strict⟩
  · rintro ⟨q, y, ρ, balance, strict⟩ ⟨g, hw, he⟩
    exact excludes_matched active left right A work psd balance strict
      ⟨restrict active g, restrict_matched active left right g, hw, he⟩

/-- A minimizer is an adjoint. On a glued cover with positive semidefinite patch energies, a
global field `g` of least energy on its work fiber has a work covector and seam reactions
balancing `restrict g`, with pairing equal to that least energy. The adjoint entry at `(i, e)` is
`g e`. There are finitely many patches and seams. The active edge supports and the ambient edge
type may be infinite. -/
theorem exists_tight_of_isMin (glued : Glued left right active) (psd : ∀ i, (A i).IsPosSemidef)
    {g : E → F} (least : ∀ f : E → F, chainWork active work (restrict active f) =
      chainWork active work (restrict active g) →
      chainForm active A (restrict active g) (restrict active g) ≤
        chainForm active A (restrict active f) (restrict active f)) :
    ∃ (y : W →ₗ[F] F) (ρ : Reactions (F := F) active left right),
      (∀ x, chainForm active A (restrict active g) x = y (chainWork active work x) +
        rowCovector active left right ρ (jump active left right x)) ∧
      y (chainWork active work (restrict active g)) =
        chainForm active A (restrict active g) (restrict active g) := by
  classical
  have whole := chainForm_isPosSemidef active psd
  let pullback : BilinForm F (E → F) :=
    (chainForm active A).compl₁₂ (restrict (F := F) active) (restrict active)
  have pulled : pullback.IsPosSemidef :=
    { eq := fun u v => whole.isSymm.eq (restrict active u) (restrict active v)
      nonneg := fun u => whole.isNonneg.nonneg (restrict active u) }
  obtain ⟨y, hy⟩ := ExclusionCompleteness.exists_multiplier_of_isMin
    (T := (chainWork active work).comp (restrict active)) pulled (v := g) least
  have vanish : LinearMap.ker (jump active left right) ≤
      LinearMap.ker (chainForm active A (restrict active g) - y ∘ₗ chainWork active work) := by
    rw [← range_restrict_eq_ker active left right glued]
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    exact hy f
  obtain ⟨μ, hμ⟩ := ExclusionCompleteness.exists_factor_of_ker_le _ _ vanish
  refine ⟨y, fun s => μ ∘ₗ LinearMap.single F (fun s => seam active left right s → F) s,
    fun x => ?_, (hy g).symm⟩
  rw [rowCovector_components]
  have row := LinearMap.congr_fun hμ x
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply] at row
  rw [row]
  ring

/-! ## Chart-reduced certificates -/

/-- For positive semidefinite patch energies, projecting a row-balanced adjoint through patch
charts gives a `Balanced` adjoint of the same energy. -/
theorem balanced_project (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i))
    (psd : ∀ i, (A i).IsPosSemidef) {q : Fields active F} {y : W →ₗ[F] F}
    {ρ : Reactions (F := F) active left right}
    (balance : ∀ x, chainForm active A q x = y (chainWork active work x) +
      rowCovector active left right ρ (jump active left right x)) :
    Balanced active left right c ρ (fun i => P i (q i)) y ∧
      reducedEnergy active left right c (fun i => P i (q i)) = chainForm active A q q := by
  have full := local_of_rows active left right A work balance
  have same : ∀ i v, A i ((c i).lift (P i (q i))) v = A i (q i) v := by
    intro i v
    obtain ⟨d, hd⟩ : ∃ d, d = q i - (c i).lift (P i (q i)) := ⟨_, rfl⟩
    have tr : trace active left right i d = 0 := by
      rw [hd, map_sub, ← (c i).traceFactor, sub_self]
    have wk : work i d = 0 := by rw [hd, map_sub, ← (c i).workFactor, sub_self]
    have pd : P i d = 0 := by rw [hd, map_sub, (c i).project, sub_self]
    have one : A i (q i) d = 0 := by rw [full i d, wk, tr, map_zero, map_zero, add_zero]
    have two : A i ((c i).lift (P i (q i))) d = 0 := by
      rw [(c i).energyFactor, pd, map_zero, map_zero]
    have split : A i d d = A i (q i) d - A i ((c i).lift (P i (q i))) d := by
      have expand := LinearMap.congr_fun (map_sub (A i) (q i) ((c i).lift (P i (q i)))) d
      rw [LinearMap.sub_apply, ← hd] at expand
      exact expand
    have radical : d ∈ LinearMap.ker (A i) :=
      ((A i).apply_apply_same_eq_zero_iff (psd i).isNonneg.nonneg
        (LinearMap.BilinForm.isSymm_iff.mp (psd i).isSymm)).mp (by rw [split, one, two, sub_zero])
    have zero := LinearMap.congr_fun (LinearMap.mem_ker.mp radical) v
    rw [hd, map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at zero
    exact zero.symm
  refine ⟨⟨fun i => ((c i).adjoint_iff _ y _).mpr fun v => ?_⟩, ?_⟩
  · rw [same i v]
    exact full i v
  · rw [chainForm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show A i ((c i).lift (P i (q i))) ((c i).lift (P i (q i))) = A i (q i) (q i)
    rw [same i, (psd i).isSymm.eq (q i) _, same i]

/-- Completeness in chart coordinates. For any patch charts, a true exclusion at a nonnegative
budget on a glued cover with finite active supports and positive semidefinite patch energies has
a `Balanced` certificate whose lifted adjoint conforms. This is existence over the exact field in
chart coordinates. It says nothing about whether the certificate fits the bounded words of a
checker. -/
theorem exists_balanced [∀ i, Finite (active i)]
    (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i))
    (glued : Glued left right active) (psd : ∀ i, (A i).IsPosSemidef) {b : W} {budget : F}
    (nonneg : 0 ≤ budget)
    (none : ¬ ∃ g : E → F, chainWork active work (restrict active g) = b ∧
      chainForm active A (restrict active g) (restrict active g) ≤ budget) :
    ∃ (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F)
      (ρ : Reactions (F := F) active left right),
      Balanced active left right c ρ z y ∧
      Matched active left right (lifted active left right c z) ∧
      budget * reducedEnergy active left right c z < (y b) ^ 2 := by
  obtain ⟨q, y, ρ, matched, balance, strict⟩ :=
    exists_excluding active left right A work glued psd nonneg none
  obtain ⟨balanced, energy⟩ := balanced_project active left right A work c psd balance
  exact ⟨_, y, ρ, balanced, matched_project active left right c matched,
    by rw [energy]; exact strict⟩

/-- On a glued cover with finite active supports, positive semidefinite patch energies and any
patch charts, exclusion at a nonnegative budget is equivalent to a `Balanced` certificate passing
the strict product test. -/
theorem balanced_exclusion_iff [∀ i, Finite (active i)]
    (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i))
    (glued : Glued left right active) (psd : ∀ i, (A i).IsPosSemidef) {b : W} {budget : F}
    (nonneg : 0 ≤ budget) :
    (¬ ∃ g : E → F, chainWork active work (restrict active g) = b ∧
      chainForm active A (restrict active g) (restrict active g) ≤ budget) ↔
    ∃ (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F)
      (ρ : Reactions (F := F) active left right),
      Balanced active left right c ρ z y ∧
      budget * reducedEnergy active left right c z < (y b) ^ 2 := by
  constructor
  · intro none
    obtain ⟨z, y, ρ, balanced, -, strict⟩ :=
      exists_balanced active left right A work c glued psd nonneg none
    exact ⟨z, y, ρ, balanced, strict⟩
  · rintro ⟨z, y, ρ, balanced, strict⟩
    exact Balanced.excludes active left right balanced psd b budget strict

/-- On a glued cover with finite active supports and positive semidefinite patch energies, at a
nonnegative budget and through any charts, at least one holds: admission by a global field,
reachability together with a `Balanced` certificate, or a separator with nonzero pairing, which
makes the work unreachable (`Separator.unreachable`). -/
theorem verdict [∀ i, Finite (active i)]
    (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i))
    (glued : Glued left right active) (psd : ∀ i, (A i).IsPosSemidef) (b : W) {budget : F}
    (nonneg : 0 ≤ budget) :
    (∃ g : E → F, chainWork active work (restrict active g) = b ∧
      chainForm active A (restrict active g) (restrict active g) ≤ budget) ∨
    ((∃ g : E → F, chainWork active work (restrict active g) = b) ∧
      ∃ (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F)
        (ρ : Reactions (F := F) active left right),
        Balanced active left right c ρ z y ∧
        budget * reducedEnergy active left right c z < (y b) ^ 2) ∨
    ∃ (ρ : Reactions (F := F) active left right) (η : W →ₗ[F] F),
      Separator active left right work ρ η ∧ η b ≠ 0 := by
  by_cases admit : ∃ g : E → F, chainWork active work (restrict active g) = b ∧
      chainForm active A (restrict active g) (restrict active g) ≤ budget
  · exact Or.inl admit
  by_cases reach : ∃ g : E → F, chainWork active work (restrict active g) = b
  · obtain ⟨z, y, ρ, balanced, -, strict⟩ :=
      exists_balanced active left right A work c glued psd nonneg admit
    exact Or.inr (Or.inl ⟨reach, z, y, ρ, balanced, strict⟩)
  · exact Or.inr (Or.inr (exists_separator active left right work glued reach))

end Ordered
end

/-! ## Rooted trees and chains -/

namespace Tree

open WhitneyPatchTreeTopology (Admitted)

variable {n : ℕ} {E F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  (active : Fin (n + 1) → Set E) (parent : Fin n → Fin (n + 1))
  {W : Type*} [AddCommGroup W] [Module F W]
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {A : (i : Fin (n + 1)) → BilinForm F (Local active F i)}
  {work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W}
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
  (c : ∀ i, Chart (A i) (WhitneyPatchTreeSoundness.trace active parent i) (work i) (P i))

/-- On an admitted rooted tree with finite active supports, positive semidefinite patch energies
and any charts, exclusion at a nonnegative budget is equivalent to a tree adjoint certificate,
rooted and matched, passing the strict test. -/
theorem exclusion_iff [∀ i, Finite (active i)] (admitted : Admitted active parent)
    (psd : ∀ i, (A i).IsPosSemidef) {b : W} {budget : F} (nonneg : 0 ≤ budget) :
    (¬ ∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget) ↔
    ∃ (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F)
      (ρ : WhitneyPatchTreeSoundness.Reactions (F := F) active parent),
      WhitneyPatchTreeSoundness.ReducedAdjoint active parent c ρ z y ∧
      budget * WhitneyPatchTreeSoundness.reducedEnergy active parent c z < (y b) ^ 2 := by
  constructor
  · intro none
    obtain ⟨z, y, ρ, balanced, matched, strict⟩ := exists_balanced active parent Fin.succ A work c
      (WhitneyPatchGraphSoundness.Tree.glued active parent admitted) psd nonneg none
    exact ⟨z, y, ρ, ⟨admitted.rooted, matched, balanced.station⟩, strict⟩
  · rintro ⟨z, y, ρ, adj, strict⟩
    exact adj.excludes active parent psd b budget strict

end Tree

namespace Chain

variable {n : ℕ} {E F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  (active : Fin (n + 1) → Set E)
  {W : Type*} [AddCommGroup W] [Module F W]
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {A : (i : Fin (n + 1)) → BilinForm F (Local active F i)}
  {work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W}
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
  (c : ∀ i, Chart (A i) (WhitneyPatchChainSoundness.trace active i) (work i) (P i))

/-- On a chain with interval occurrences, finite active supports, positive semidefinite patch
energies and any charts, exclusion at a nonnegative budget is equivalent to a chain adjoint
certificate passing the strict test. The proof passes through the path tree. -/
theorem exclusion_iff [∀ i, Finite (active i)]
    (interval : WhitneyPatchChainSoundness.RunningIntersection active)
    (psd : ∀ i, (A i).IsPosSemidef) {b : W} {budget : F} (nonneg : 0 ≤ budget) :
    (¬ ∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget) ↔
    ∃ (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F)
      (ρ : WhitneyPatchChainSoundness.Reactions (F := F) active),
      WhitneyPatchChainSoundness.ReducedAdjoint active c ρ z y ∧
      budget * WhitneyPatchChainSoundness.reducedEnergy active c z < (y b) ^ 2 :=
  (Tree.exclusion_iff active Fin.castSucc c
    ((WhitneyPatchTreeSoundness.Path.admitted_iff active).mpr interval) psd nonneg).trans
    (exists_congr fun z => exists_congr fun y => exists_congr fun ρ =>
      and_congr_left' (WhitneyPatchTreeSoundness.Path.reducedAdjoint_iff active c ρ z y))

end Chain

/-! ## The physical layer -/

namespace Physical

open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl
open WhitneyPatchMeshAssembly WhitneyPatchPhysicalSoundness
open WhitneyPatchChainSoundness.Physical (active curl work)
open WhitneyPatchGraphSoundness.Physical (PatchChart)

noncomputable section

variable {n : ℕ} {C E W σ : Type*} [Fintype C] [Fintype E] [Fintype σ] {cells : C → Tet}
  (frame : Frame cells E) (tests : W → E → ℝ) (owner : C → Fin (n + 1))
  (left right : σ → Fin (n + 1)) (h : ℝ)
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℝ (S i)]
  {P : ∀ i, Local (active frame owner) ℝ i →ₗ[ℝ] S i}
  (c : ∀ i, PatchChart frame tests owner left right h P i)

/-- Completeness over `ℝ` for the physical target field and its distributional curl, with
finitely many cells, edges and seams. On a certified mesh and a glued seam graph, infeasibility at
a nonnegative budget is equivalent to a `Balanced` certificate passing the strict test, for every
signed work vector. -/
theorem exclusion_iff (mesh : CertifiedMesh frame h)
    (glued : Glued left right (active frame owner)) (b : W → ℝ) {budget : ℝ}
    (nonneg : 0 ≤ budget) :
    ¬ Feasible frame tests h b budget ↔
      ∃ (z : ∀ i, S i) (y : (W → ℝ) →ₗ[ℝ] ℝ)
        (ρ : Reactions (F := ℝ) (active frame owner) left right),
        Balanced (active frame owner) left right c ρ z y ∧
        budget * reducedEnergy (active frame owner) left right c z < (y b) ^ 2 := by
  rw [feasible_iff_assembled frame tests h mesh]
  simpa only [WhitneyPatchChainSoundness.Physical.partition_work,
    WhitneyPatchChainSoundness.Physical.partition_curl] using
    balanced_exclusion_iff (active frame owner) left right (curl frame owner h)
      (work frame tests owner h) c glued
      (fun i => localCurl_isPosSemidef frame _ h mesh.facets.positive) nonneg

/-- On a certified mesh and a glued seam graph, a signed work vector is infeasible at every budget
exactly when a separator with nonzero pairing exists. -/
theorem unreachable_iff (mesh : CertifiedMesh frame h)
    (glued : Glued left right (active frame owner)) (b : W → ℝ) :
    (∀ budget, ¬ Feasible frame tests h b budget) ↔
      ∃ (ρ : Reactions (F := ℝ) (active frame owner) left right) (η : (W → ℝ) →ₗ[ℝ] ℝ),
        Separator (active frame owner) left right (work frame tests owner h) ρ η ∧ η b ≠ 0 := by
  rw [← WhitneyPatchGraphCompleteness.unreachable_iff (active frame owner) left right
    (work frame tests owner h) glued b]
  simp only [feasible_iff_assembled frame tests h mesh,
    WhitneyPatchChainSoundness.Physical.partition_work]
  constructor
  · rintro none ⟨g, hg⟩
    exact none _ ⟨g, hg, le_rfl⟩
  · rintro none _ ⟨g, hg, -⟩
    exact none ⟨g, hg⟩

/-- On a certified mesh and a glued seam graph, at a nonnegative budget, at least one holds:
physical feasibility, feasibility at some budget together with a `Balanced` certificate, or a
separator with nonzero pairing, which by `unreachable_iff` makes the work infeasible at every
budget. -/
theorem verdict (mesh : CertifiedMesh frame h) (glued : Glued left right (active frame owner))
    (b : W → ℝ) {budget : ℝ} (nonneg : 0 ≤ budget) :
    Feasible frame tests h b budget ∨
    ((∃ budget', Feasible frame tests h b budget') ∧
      ∃ (z : ∀ i, S i) (y : (W → ℝ) →ₗ[ℝ] ℝ)
        (ρ : Reactions (F := ℝ) (active frame owner) left right),
        Balanced (active frame owner) left right c ρ z y ∧
        budget * reducedEnergy (active frame owner) left right c z < (y b) ^ 2) ∨
    ∃ (ρ : Reactions (F := ℝ) (active frame owner) left right) (η : (W → ℝ) →ₗ[ℝ] ℝ),
      Separator (active frame owner) left right (work frame tests owner h) ρ η ∧ η b ≠ 0 := by
  by_cases feasible : Feasible frame tests h b budget
  · exact Or.inl feasible
  by_cases reach : ∃ budget', Feasible frame tests h b budget'
  · exact Or.inr (Or.inl ⟨reach,
      (exclusion_iff frame tests owner left right h c mesh glued b nonneg).mp feasible⟩)
  · exact Or.inr (Or.inr ((unreachable_iff frame tests owner left right h mesh glued b).mp
      fun budget' hf => reach ⟨budget', hf⟩))

end
end Physical

end Max.WhitneyPatchGraphCompleteness

/-- info: 'Max.WhitneyPatchGraphCompleteness.exists_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.exists_separator

/-- info: 'Max.WhitneyPatchGraphCompleteness.unreachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.unreachable_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.balanced_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.balanced_zero_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.Separator.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.Separator.excludes

/-- info: 'Max.WhitneyPatchGraphCompleteness.separator_of_zero_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.separator_of_zero_energy

/-- info: 'Max.WhitneyPatchGraphCompleteness.matched_exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.matched_exclusion_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.exclusion_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.exists_tight_of_isMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.exists_tight_of_isMin

/-- info: 'Max.WhitneyPatchGraphCompleteness.exists_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.exists_balanced

/-- info: 'Max.WhitneyPatchGraphCompleteness.balanced_exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.balanced_exclusion_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.verdict

/-- info: 'Max.WhitneyPatchGraphCompleteness.Tree.exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.Tree.exclusion_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.Chain.exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.Chain.exclusion_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.Physical.exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.Physical.exclusion_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.Physical.unreachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.Physical.unreachable_iff

/-- info: 'Max.WhitneyPatchGraphCompleteness.Physical.verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompleteness.Physical.verdict
