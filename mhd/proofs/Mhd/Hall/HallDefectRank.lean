import Mhd.Hall.HallMidpointDirectional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sparse coefficient defects in a Hall guide solve

At each changed site the electric perturbation is a cross product with a
fixed vector, so its image has at most two dimensions. The staggered scatter
and curl can spread the defect but cannot increase its rank. Right
preconditioning by the reference solve therefore confines every Krylov
sequence to a space of dimension at most twice the defect count plus one.

These are exact real-arithmetic statements about a fixed linear operator.
They give no rounding-error estimates or iteration guarantees when the
background, preconditioner or nonlinear state varies between iterations.
-/

namespace Mhd.HallDefectRank

open HallAdjoint (Triple hallCross)
open HallMidpoint NativeHallGuide
open Module (finrank)
open scoped Classical

noncomputable section

private def crossMap (g : Triple) : Module.End ℝ Triple where
  toFun x := hallCross 1 x g
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross] <;> ring
  map_smul' r x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross, smul_eq_mul] <;> ring

private theorem cross_rank (g : Triple) : finrank ℝ (LinearMap.range (crossMap g)) ≤ 2 := by
  by_cases hg : g = 0
  · have hz : crossMap g = 0 := by
      apply LinearMap.ext
      intro u
      simp [hg, crossMap, hallCross]
    rw [hz, LinearMap.range_zero, finrank_bot]
    norm_num
  have hk : Submodule.span ℝ {g} ≤ LinearMap.ker (crossMap g) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [crossMap, hallCross, mul_comm]
  have h := Submodule.finrank_mono hk
  rw [finrank_span_singleton hg] at h
  have he := (crossMap g).finrank_range_add_finrank_ker
  norm_num [Triple, Module.finrank_prod] at he
  omega

variable {Site : Type*}

/-- Keep only vectors reachable by the local cross products at changed sites. -/
private abbrev Sources (s : Finset Site) (g : Density Site) :=
  ∀ q : s, LinearMap.range (crossMap (g q))

private def extend (s : Finset Site) (g : Density Site) :
    Sources s g →ₗ[ℝ] Density Site where
  toFun f q := if h : q ∈ s then (f ⟨q, h⟩).val else 0
  map_add' f u := by
    funext q
    by_cases h : q ∈ s <;> simp [h]
  map_smul' r f := by
    funext q
    by_cases h : q ∈ s <;> simp [h]

private def spread (m : Grid Site) (s : Finset Site) (g : Density Site) :
    Sources s g →ₗ[ℝ] Density Site :=
  -((curl m).comp ((scatter m).comp (extend s g)))

private theorem spread_rank (m : Grid Site) (s : Finset Site) (g : Density Site) :
    finrank ℝ (LinearMap.range (spread m s g)) ≤ 2 * s.card := by
  refine (spread m s g).finrank_range_le.trans ?_
  unfold Sources
  rw [Module.finrank_pi_fintype]
  calc
    _ ≤ ∑ _q : s, 2 := Finset.sum_le_sum fun _ _ ↦ cross_rank _
    _ = _ := by simp [Nat.mul_comm]

private theorem cross_sub (a b : ℝ) (x g : Triple) :
    hallCross a x g - hallCross b x g = crossMap g ((a - b) • x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [crossMap, hallCross, smul_eq_mul] <;> ring

variable (m : Grid Site) {k k₀ : Site → ℝ} {s : Finset Site} (guide : Triple)

private theorem guide_defect_range (hs : ∀ q ∉ s, k q = k₀ q) :
    LinearMap.range (guideLinearRate m k guide - guideLinearRate m k₀ guide) ≤
      LinearMap.range (spread m s (gatherEdges m (pairing m (constant guide)))) := by
  rintro _ ⟨u, rfl⟩
  let g := gatherEdges m (pairing m (constant guide))
  let j := gatherEdges m (current m u)
  let f : Sources s g := fun q ↦
    ⟨_, (k q - k₀ q) • j q, rfl⟩
  refine ⟨f, ?_⟩
  change -(curl m (scatter m (extend s g f))) =
    -(curl m (scatter m (fun q ↦ hallCross (k q) (j q) (g q)))) -
    -(curl m (scatter m (fun q ↦ hallCross (k₀ q) (j q) (g q))))
  have hn (x y : Density Site) : -x - -y = -(x - y) := by abel
  rw [hn, ← map_sub, ← map_sub]
  congr 3
  funext q
  by_cases h : q ∈ s
  · simp [extend, h, f, cross_sub]
  · simp [extend, h, hs q h]

/-- The reference coefficient can be constant or any sampled array that
agrees with the actual coefficient outside the finite defect set. -/
theorem guideLinearRate_rank (hs : ∀ q ∉ s, k q = k₀ q) :
    finrank ℝ (LinearMap.range (guideLinearRate m k guide - guideLinearRate m k₀ guide))
      ≤ 2 * s.card :=
  (Submodule.finrank_mono (guide_defect_range m guide hs)).trans (spread_rank m s _)

section Krylov

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V) (b : V)

/-- The full Krylov space, including the starting vector. -/
def krylovSpan : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun n : ℕ ↦ (A ^ n) b)

/-- Every power applied to the starting vector differs from it by a vector
in the range of the perturbation of the identity. -/
theorem krylovSpan_le :
    krylovSpan A b ≤ LinearMap.range (A - LinearMap.id) ⊔ Submodule.span ℝ {b} := by
  let W := LinearMap.range (A - LinearMap.id)
  have hd (n : ℕ) : (A ^ n) b - b ∈ W := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have h : A ((A ^ n) b) - (A ^ n) b ∈ W := ⟨(A ^ n) b, rfl⟩
      rw [pow_succ', Module.End.mul_apply, ← sub_add_sub_cancel _ ((A ^ n) b)]
      exact W.add_mem h ih
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact Submodule.mem_sup.mpr
    ⟨_, hd n, b, Submodule.subset_span (Set.mem_singleton b), sub_add_cancel _ _⟩

/-- The first `n` Krylov vectors, from `b` through `A^(n-1) b`. -/
def krylovPrefix (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ (A ^ (i : ℕ)) b)

private theorem prefix_step (n : ℕ) :
    krylovPrefix A b n ≤ krylovPrefix A b (n+1) := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, rfl⟩

private theorem prefix_stable {n : ℕ}
    (he : krylovPrefix A b (n+1) ≤ krylovPrefix A b n) :
    krylovSpan A b ≤ krylovPrefix A b n := by
  have hs : krylovPrefix A b n ≤ (krylovPrefix A b n).comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply he
    apply Submodule.subset_span
    exact ⟨i.succ, by simp only [Fin.val_succ, pow_succ', Module.End.mul_apply]⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  induction i with
  | zero => exact he (Submodule.subset_span ⟨0, rfl⟩)
  | succ i ih =>
    change (A ^ (i+1)) b ∈ krylovPrefix A b n
    rw [pow_succ', Module.End.mul_apply]
    exact hs ih

variable [FiniteDimensional ℝ V]

theorem krylovSpan_finrank_le :
    finrank ℝ (krylovSpan A b) ≤ finrank ℝ (LinearMap.range (A - LinearMap.id)) + 1 := by
  have hb : finrank ℝ (Submodule.span ℝ {b}) ≤ 1 := by
    simpa using (finrank_span_le_card (R := ℝ) ({b} : Set V))
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (A - LinearMap.id)) (Submodule.span ℝ {b})
  exact (Submodule.finrank_mono (krylovSpan_le A b)).trans
    ((Nat.le_add_right _ _).trans (hs.le.trans (Nat.add_le_add_left hb _)))

/-- A plateau is final. Until the span stabilizes each new power contributes
a dimension, so the first `n` vectors suffice when the dimension is at most `n`. -/
theorem krylovPrefix_eq {n : ℕ} (hn : finrank ℝ (krylovSpan A b) ≤ n) :
    krylovPrefix A b n = krylovSpan A b := by
  have hle : krylovPrefix A b n ≤ krylovSpan A b := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  have lower (j : ℕ) (hj : ¬ krylovSpan A b ≤ krylovPrefix A b j) :
      j ≤ finrank ℝ (krylovPrefix A b j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hstep := prefix_step A b j
      have hlt : krylovPrefix A b j < krylovPrefix A b (j+1) :=
        ⟨hstep, fun h ↦ hj ((prefix_stable A b h).trans hstep)⟩
      exact Nat.succ_le_of_lt ((ih fun h ↦ hj (h.trans hstep)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt hlt))
  by_cases he : krylovSpan A b ≤ krylovPrefix A b n
  · exact le_antisymm hle he
  exact Submodule.eq_of_le_of_finrank_le hle (hn.trans (lower n he))

/-- Injectivity makes the restriction to the cyclic subspace onto. -/
theorem solve_in_krylovPrefix (hA : Function.Injective A) {n : ℕ}
    (hn : finrank ℝ (krylovSpan A b) ≤ n) :
    ∃ x ∈ krylovPrefix A b n, A x = b := by
  rw [krylovPrefix_eq A b hn]
  let W := krylovSpan A b
  have hs : W ≤ W.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change A ((A ^ i) b) ∈ W
    exact Submodule.subset_span ⟨i+1, by simp only [pow_succ', Module.End.mul_apply]⟩
  let T : Module.End ℝ W := A.restrict (fun _ hx ↦ hs hx)
  have hi : Function.Injective T := fun _ _ he ↦
    Subtype.ext (hA (congrArg Subtype.val he))
  have hb : b ∈ W := Submodule.subset_span ⟨0, by simp⟩
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨b, hb⟩
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

end Krylov

variable [Fintype Site]

private def guideEquiv (k₀ : Site → ℝ) (h : ℝ) : Density Site ≃ₗ[ℝ] Density Site :=
  LinearEquiv.ofBijective (guidePreconditioner m k₀ guide h)
    ⟨guidePreconditioner_injective m k₀ guide h,
      LinearMap.injective_iff_surjective.mp (guidePreconditioner_injective m k₀ guide h)⟩

/-- A fixed linear right inverse exists for every step size and guide strength.
No form of the inverse, such as a Fourier representation, is assumed. -/
def guideInverse (k₀ : Site → ℝ) (h : ℝ) : Module.End ℝ (Density Site) :=
  (guideEquiv m guide k₀ h).symm

theorem guideInverse_right (k₀ : Site → ℝ) (h : ℝ) :
    (guidePreconditioner m k₀ guide h).comp (guideInverse m guide k₀ h) = LinearMap.id := by
  apply LinearMap.ext
  intro u
  exact (guideEquiv m guide k₀ h).apply_symm_apply u

variable {h : ℝ} {R : Module.End ℝ (Density Site)}

/-- Right preconditioning preserves the rank bound because the perturbation
is `-(h/2) (L_k - L_ref) R`. -/
theorem preconditioned_rank (hs : ∀ q ∉ s, k q = k₀ q)
    (hR : (guidePreconditioner m k₀ guide h).comp R = LinearMap.id) :
    finrank ℝ (LinearMap.range ((guidePreconditioner m k guide h).comp R - LinearMap.id))
      ≤ 2 * s.card := by
  refine (Submodule.finrank_mono ?_).trans (guideLinearRate_rank m guide hs)
  rintro _ ⟨u, rfl⟩
  refine ⟨-(h / 2) • R u, ?_⟩
  rw [map_smul, neg_smul, ← hR]
  simp only [guidePreconditioner, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, LinearMap.smul_apply, smul_sub]
  abel

/-- An arbitrary starting vector costs at most one additional dimension. -/
theorem preconditioned_krylov (hs : ∀ q ∉ s, k q = k₀ q)
    (hR : (guidePreconditioner m k₀ guide h).comp R = LinearMap.id) (b : Density Site) :
    finrank ℝ (krylovSpan ((guidePreconditioner m k guide h).comp R) b) ≤ 2 * s.card + 1 :=
  (krylovSpan_finrank_le _ _).trans (Nat.add_le_add_right (preconditioned_rank m guide hs hR) _)

/-- Instantiation with the native, invertible reference preconditioner. -/
theorem guide_krylov (hs : ∀ q ∉ s, k q = k₀ q) (h : ℝ) (b : Density Site) :
    finrank ℝ (krylovSpan
      ((guidePreconditioner m k guide h).comp (guideInverse m guide k₀ h)) b) ≤ 2 * s.card + 1 :=
  preconditioned_krylov m guide hs (guideInverse_right m guide k₀ h) b

/-- In exact arithmetic the first `2s+1` right-preconditioned Krylov vectors
contain a solution before applying the final reference inverse. -/
theorem guide_solve_in_prefix (hs : ∀ q ∉ s, k q = k₀ q)
    (hR : (guidePreconditioner m k₀ guide h).comp R = LinearMap.id) (b : Density Site) :
    ∃ x ∈ krylovPrefix ((guidePreconditioner m k guide h).comp R) b (2 * s.card + 1),
      guidePreconditioner m k guide h (R x) = b := by
  have hi : Function.Injective R := by
    intro x y he
    have hxy := congrArg (guidePreconditioner m k₀ guide h) he
    change ((guidePreconditioner m k₀ guide h).comp R) x =
      ((guidePreconditioner m k₀ guide h).comp R) y at hxy
    rw [hR] at hxy
    exact hxy
  have hinj : Function.Injective ((guidePreconditioner m k guide h).comp R) :=
    fun _ _ he ↦ hi (guidePreconditioner_injective m k guide h he)
  exact solve_in_krylovPrefix ((guidePreconditioner m k guide h).comp R) b hinj
    (preconditioned_krylov m guide hs hR b)

end

/-- info: 'Mhd.HallDefectRank.guideLinearRate_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guideLinearRate_rank

/-- info: 'Mhd.HallDefectRank.krylovSpan_finrank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms krylovSpan_finrank_le

/-- info: 'Mhd.HallDefectRank.krylovPrefix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms krylovPrefix_eq

/-- info: 'Mhd.HallDefectRank.guideInverse_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guideInverse_right

/-- info: 'Mhd.HallDefectRank.preconditioned_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preconditioned_rank

/-- info: 'Mhd.HallDefectRank.preconditioned_krylov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preconditioned_krylov

/-- info: 'Mhd.HallDefectRank.guide_krylov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guide_krylov

/-- info: 'Mhd.HallDefectRank.guide_solve_in_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guide_solve_in_prefix

end Mhd.HallDefectRank
