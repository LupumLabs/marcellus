import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Inertia
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The ideal dictionary adds the base residuals of the reference modes below a threshold. For
reference-orthonormal modes with diagonal base Gram, the residual Gram is diagonal with the
deficits; at a threshold at most one the residuals restore the threshold fraction on the whole
reference span, and with a finite-dimensional base they add exactly the strict count while no
finite-dimensional added space of smaller rank does. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The part of `w` that the base space misses. -/
def residual (B : Submodule ℝ F) [B.HasOrthogonalProjection] (w : F) : F :=
  w - B.starProjection w

/-- The base space enlarged by the residuals of the modes with fraction below `c`. -/
def residualSpace (B : Submodule ℝ F) [B.HasOrthogonalProjection] (w : ι → F) (lam : ι → ℝ)
    (c : ℝ) : Submodule ℝ F :=
  B ⊔ Submodule.span ℝ ((fun i => residual B (w i)) '' {i | lam i < c})

variable {B : Submodule ℝ F} [B.HasOrthogonalProjection] {w : ι → F} {lam : ι → ℝ}

theorem residual_mem_orthogonal (v : F) : residual B v ∈ Bᗮ :=
  B.sub_starProjection_mem_orthogonal v

private theorem inner_residual_projection (u v : F) :
    inner ℝ (residual B u) (B.starProjection v) = 0 :=
  Submodule.inner_left_of_mem_orthogonal (B.starProjection_apply_mem v)
    (residual_mem_orthogonal u)

private theorem inner_projection_eq (u v : F) :
    inner ℝ u (B.starProjection v) = inner ℝ (B.starProjection u) (B.starProjection v) := by
  have h := inner_residual_projection (B := B) u v
  rw [residual, inner_sub_left, sub_eq_zero] at h
  exact h

omit [Fintype ι] in
/-- Residuals of reference-orthonormal modes with diagonal base Gram have the deficits as
their Gram. -/
theorem residualDictionary_gram (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) (i j : ι) :
    inner ℝ (residual B (w i)) (residual B (w j)) = if i = j then 1 - lam i else 0 := by
  have hz : inner ℝ (residual B (w i)) (residual B (w j)) =
      inner ℝ (w i) (w j) - inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) := by
    have hP : inner ℝ (B.starProjection (w i)) (w j) =
        inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) := by
      rw [real_inner_comm (w j), inner_projection_eq,
        real_inner_comm (B.starProjection (w i)) (B.starProjection (w j))]
    rw [show residual B (w j) = w j - B.starProjection (w j) from rfl, inner_sub_right,
      inner_residual_projection, sub_zero,
      show residual B (w i) = w i - B.starProjection (w i) from rfl, inner_sub_left, hP]
  rw [hz, orthonormal_iff_ite.mp hw, hB]
  split_ifs <;> ring

omit [Fintype ι] in
private theorem inner_mode_residual (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) (i j : ι) :
    inner ℝ (w i) (residual B (w j)) = if i = j then 1 - lam i else 0 := by
  rw [← residualDictionary_gram hw hB i j]
  have h := inner_residual_projection (B := B) (w j) (w i)
  rw [real_inner_comm] at h
  rw [show residual B (w i) = w i - B.starProjection (w i) from rfl, inner_sub_left, h, sub_zero]

omit [DecidableEq ι] in
private theorem inner_synthesis_left (a : ι → ℝ) (y : F) :
    inner ℝ (∑ i, a i • w i) y = ∑ i, a i * inner ℝ (w i) y := by
  simp only [sum_inner, real_inner_smul_left]

omit [DecidableEq ι] in
private theorem norm_sq_synthesis (hw : Orthonormal ℝ w) (a : ι → ℝ) :
    ‖∑ i, a i • w i‖ ^ 2 = ∑ i, a i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_synthesis_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp hw, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

private theorem projection_norm_sq_synthesis
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) (a : ι → ℝ) :
    ‖B.starProjection (∑ i, a i • w i)‖ ^ 2 = ∑ i, a i ^ 2 * lam i := by
  rw [← real_inner_self_eq_norm_sq, ← inner_projection_eq, map_sum, inner_synthesis_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, inner_sum, real_inner_smul_right, inner_projection_eq, hB, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The residual dictionary restores the fraction `c` on the whole reference span. -/
theorem residualDictionary_detects (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) {c : ℝ} (hc : c ≤ 1)
    [(residualSpace B w lam c).HasOrthogonalProjection] {u : F}
    (hu : u ∈ Submodule.span ℝ (Set.range w)) :
    c * ‖u‖ ^ 2 ≤ ‖(residualSpace B w lam c).starProjection u‖ ^ 2 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  set E := residualSpace B w lam c
  set S := Finset.univ.filter fun i => lam i < c
  set z := fun i => residual B (w i)
  set u := ∑ i, a i • w i
  set e := B.starProjection u + ∑ i ∈ S, a i • z i
  have hPu : B.starProjection u = ∑ i, a i • B.starProjection (w i) := by
    simp only [u, map_sum, map_smul]
  have he : e ∈ E := by
    refine E.add_mem (le_sup_left (a := B) (B.starProjection_apply_mem u)) ?_
    refine E.sum_mem fun i hi => E.smul_mem _ (le_sup_right (a := B) ?_)
    exact Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  have hr : u - e = ∑ i ∈ Finset.univ.filter (fun i => ¬ lam i < c), a i • z i := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => lam i < c)
      (fun i => a i • z i)
    have hall : u - B.starProjection u = ∑ i, a i • z i := by
      simp only [hPu, u, z, residual, smul_sub, Finset.sum_sub_distrib]
    rw [show u - e = (u - B.starProjection u) - ∑ i ∈ S, a i • z i by simp only [e]; abel,
      hall, ← hsplit]
    abel
  have hrB : u - e ∈ Bᗮ := by
    rw [hr]
    exact Bᗮ.sum_mem fun i _ => Bᗮ.smul_mem _ (residual_mem_orthogonal _)
  have hperp : u - e ∈ Eᗮ := by
    rw [show E = B ⊔ _ from rfl, ← Submodule.inf_orthogonal]
    refine Submodule.mem_inf.mpr ⟨hrB, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, hj, rfl⟩
      rw [hr, inner_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : j ≠ i := by
        rintro rfl
        exact (Finset.mem_filter.mp hi).2 hj
      rw [real_inner_smul_right, residualDictionary_gram hw hB, if_neg hij, mul_zero]
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro t x _ hx
      rw [real_inner_smul_left, hx, mul_zero]
  have hproj : E.starProjection u = e := Submodule.eq_starProjection_of_mem_orthogonal he hperp
  have hnorm_e : ‖e‖ ^ 2 = inner ℝ u e := by
    have h0 : inner ℝ (u - e) e = 0 := Submodule.inner_left_of_mem_orthogonal he hperp
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← real_inner_self_eq_norm_sq, h0]
  have hmode (j : ι) : inner ℝ u (z j) = a j * (1 - lam j) := by
    simp only [u, z, inner_synthesis_left, inner_mode_residual hw hB, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hbase : inner ℝ u (B.starProjection u) = ∑ i, a i ^ 2 * lam i := by
    rw [hPu, inner_synthesis_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_sum, real_inner_smul_right, inner_projection_eq, hB, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hu_norm : ‖u‖ ^ 2 = ∑ i, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_synthesis_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp hw, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have he_value : ‖e‖ ^ 2 = ∑ i, a i ^ 2 * lam i + ∑ i ∈ S, a i ^ 2 * (1 - lam i) := by
    rw [hnorm_e, inner_add_right, hbase, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, hmode]
    ring
  rw [hproj, he_value, hu_norm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => lam i < c)
    (fun i => a i ^ 2 * lam i), ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => lam i < c) (fun i => a i ^ 2), mul_add, Finset.mul_sum, Finset.mul_sum]
  have hlow : ∑ i ∈ S, c * a i ^ 2 ≤
      ∑ i ∈ S, a i ^ 2 * lam i + ∑ i ∈ S, a i ^ 2 * (1 - lam i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i)]
  have hhigh : ∑ i ∈ Finset.univ.filter (fun i => ¬ lam i < c), c * a i ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => ¬ lam i < c), a i ^ 2 * lam i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := not_lt.mp (Finset.mem_filter.mp hi).2
    nlinarith [sq_nonneg (a i)]
  linarith

/-- Minimality of the added rank: if every nonzero vector of `L` has base fraction below `c`,
an added space of smaller rank leaves a nonzero vector of `L` below `c`. -/
theorem addedRank_ge_modeCount {L Y : Submodule ℝ F} [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ Y] [(B ⊔ Y).HasOrthogonalProjection] {c : ℝ}
    (hL : ∀ x ∈ L, x ≠ 0 → ‖B.starProjection x‖ ^ 2 < c * ‖x‖ ^ 2)
    (hY : finrank ℝ Y < finrank ℝ L) :
    ∃ x ∈ L, x ≠ 0 ∧ ‖(B ⊔ Y).starProjection x‖ ^ 2 < c * ‖x‖ ^ 2 := by
  let Q : F →ₗ[ℝ] F := LinearMap.id - (B.starProjection : F →ₗ[ℝ] F)
  let Y' := Y.map Q
  have hY' : finrank ℝ Y' < finrank ℝ L := (Submodule.finrank_map_le Q Y).trans_lt hY
  let T : L →ₗ[ℝ] Y' := (Y'.orthogonalProjectionOnto : F →ₗ[ℝ] Y') ∘ₗ L.subtype
  have hT : LinearMap.ker T ≠ ⊥ := by
    intro h
    exact (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)).not_gt hY'
  obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff _).mp hT
  have hxY' : (x : F) ∈ Y'ᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hxT
  have hx0' : (x : F) ≠ 0 := by simpa using hx0
  refine ⟨x, x.2, hx0', ?_⟩
  have hproj : (B ⊔ Y).starProjection x = B.starProjection x := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (le_sup_left (a := B) (B.starProjection_apply_mem _)) ?_
    rw [← Submodule.inf_orthogonal]
    refine Submodule.mem_inf.mpr ⟨B.sub_starProjection_mem_orthogonal _, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hQy : inner ℝ (Q y) (x : F) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hy) hxY'
    have hQB : inner ℝ (Q y) (B.starProjection x) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (B.starProjection_apply_mem _)
        (B.sub_starProjection_mem_orthogonal y)
    have hBres : inner ℝ (B.starProjection y) ((x : F) - B.starProjection x) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (B.starProjection_apply_mem _)
        (B.sub_starProjection_mem_orthogonal _)
    have hy_split : y = Q y + B.starProjection y := by simp [Q]
    rw [hy_split, inner_add_left, hBres, inner_sub_right, hQy, hQB]
    simp
  rw [hproj]
  exact hL x x.2 hx0'

/-- Indices of the reference modes with base fraction below `c`. -/
def lowModes (lam : ι → ℝ) (c : ℝ) : Finset ι :=
  Finset.univ.filter fun i => lam i < c

/-- Span of the reference modes with base fraction below `c`. -/
def lowModeSpan (w : ι → F) (lam : ι → ℝ) (c : ℝ) : Submodule ℝ F :=
  Submodule.span ℝ (Set.range fun i : {i // lam i < c} => w i)

omit [DecidableEq ι] in
private theorem card_lowIndex (lam : ι → ℝ) (c : ℝ) :
    Fintype.card {i // lam i < c} = (lowModes lam c).card := by
  classical
  rw [Fintype.card_subtype, lowModes]

omit [Fintype ι] in
private theorem low_restrict (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) (c : ℝ) :
    Orthonormal ℝ (fun i : {i // lam i < c} => w i) ∧
      ∀ i j : {i // lam i < c}, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
        if i = j then lam i else 0 := by
  refine ⟨hw.comp Subtype.val Subtype.val_injective, fun i j => ?_⟩
  rw [hB]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg Subtype.val h)]
  · rw [if_neg h, if_neg fun h' => h (Subtype.ext h')]

omit [DecidableEq ι] in
/-- The below-threshold mode span has dimension equal to the number of such modes. -/
theorem finrank_lowModeSpan (hw : Orthonormal ℝ w) (c : ℝ) :
    finrank ℝ (lowModeSpan w lam c) = (lowModes lam c).card := by
  have hli : LinearIndependent ℝ fun i : {i // lam i < c} => w i :=
    (hw.comp Subtype.val Subtype.val_injective).linearIndependent
  rw [lowModeSpan, finrank_span_eq_card hli, card_lowIndex]

/-- Every nonzero vector of the below-threshold mode span has base fraction below `c`. -/
theorem lowModeSpan_fraction_lt (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) {c : ℝ} {x : F} (hx : x ∈ lowModeSpan w lam c) (h0 : x ≠ 0) :
    ‖B.starProjection x‖ ^ 2 < c * ‖x‖ ^ 2 := by
  obtain ⟨hw', hB'⟩ := low_restrict hw hB c
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [projection_norm_sq_synthesis hB', norm_sq_synthesis hw', Finset.mul_sum]
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by simp [h])
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · nlinarith [sq_nonneg (a j), j.2]
  · have := sq_pos_of_ne_zero hi
    nlinarith [i.2]

private theorem residual_low_linearIndependent (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) {c : ℝ} (hc : c ≤ 1) :
    LinearIndependent ℝ fun i : {i // lam i < c} => residual B (w i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun v => inner ℝ v (residual B (w j))) hg
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  rw [Finset.sum_eq_single j] at h
  · rw [residualDictionary_gram hw hB, if_pos rfl] at h
    have hj : 0 < 1 - lam j := by linarith [j.2]
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' hj.ne'
  · intro i _ hij
    rw [residualDictionary_gram hw hB, if_neg fun h' => hij (Subtype.ext h'), mul_zero]
  · simp

instance residualSpace_finiteDimensional [FiniteDimensional ℝ B] (w : ι → F) (lam : ι → ℝ)
    (c : ℝ) : FiniteDimensional ℝ (residualSpace B w lam c) := by
  unfold residualSpace
  haveI := FiniteDimensional.span_of_finite ℝ
    ((Set.toFinite {i | lam i < c}).image fun i => residual B (w i))
  infer_instance

/-- The residual dictionary adds exactly the number of below-threshold modes to the base. -/
theorem residualDictionary_addedRank_eq [FiniteDimensional ℝ B] (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) {c : ℝ} (hc : c ≤ 1) :
    finrank ℝ (residualSpace B w lam c) = finrank ℝ B + (lowModes lam c).card := by
  set Z := Submodule.span ℝ ((fun i => residual B (w i)) '' {i | lam i < c})
  have hZ : Z = Submodule.span ℝ (Set.range fun i : {i // lam i < c} => residual B (w i)) := by
    simp only [Z, Set.image_eq_range]
    rfl
  haveI : FiniteDimensional ℝ Z := FiniteDimensional.span_of_finite ℝ
    ((Set.toFinite {i | lam i < c}).image fun i => residual B (w i))
  have hrank : finrank ℝ Z = (lowModes lam c).card := by
    rw [hZ, finrank_span_eq_card (residual_low_linearIndependent hw hB hc), card_lowIndex]
  have hdisj : B ⊓ Z = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have hle : Z ≤ Bᗮ := Submodule.span_le.mpr (by
      rintro _ ⟨i, _, rfl⟩
      exact residual_mem_orthogonal _)
    have : x ∈ B ⊓ Bᗮ := ⟨hx.1, hle hx.2⟩
    rwa [Submodule.inf_orthogonal_eq_bot] at this
  have h := Submodule.finrank_sup_add_finrank_inf_eq B Z
  rw [hdisj, finrank_bot, add_zero, hrank] at h
  exact h

/-- The count of the coefficient pair `(‖P_B (Σ a w)‖², ‖Σ a w‖²)` on the finite-dimensional
coefficient space `ι → ℝ` below `c` is the number of below-threshold modes. -/
theorem residualDictionary_count (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) {QB QR : QuadraticForm ℝ (ι → ℝ)}
    (hQB : ∀ a, QB a = ‖B.starProjection (∑ i, a i • w i)‖ ^ 2)
    (hQR : ∀ a, QR a = ‖∑ i, a i • w i‖ ^ 2) (c : ℝ) :
    modeCount QB QR c = (lowModes lam c).card := by
  classical
  have hB' : ∀ a : ι → ℝ, QB a = ∑ i, lam i * (LinearEquiv.refl ℝ (ι → ℝ)) a i ^ 2 := by
    intro a
    rw [hQB, projection_norm_sq_synthesis hB]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hR' : ∀ a : ι → ℝ, QR a = ∑ i, (LinearEquiv.refl ℝ (ι → ℝ)) a i ^ 2 := by
    intro a
    rw [hQR, norm_sq_synthesis hw]
    rfl
  rw [modeCount_eq_ncard _ lam hB' hR', Set.ncard_eq_toFinset_card', Set.toFinset_setOf,
    lowModes]

/-- Optimality of the residual dictionary at level `c ≤ 1`: it detects the fraction `c` on the
reference span, it adds exactly `modeCount QB QR c` dimensions, and every enlargement of the
base by fewer dimensions leaves a nonzero reference vector below `c`. -/
theorem residualDictionary_optimal [FiniteDimensional ℝ B] (hw : Orthonormal ℝ w)
    (hB : ∀ i j, inner ℝ (B.starProjection (w i)) (B.starProjection (w j)) =
      if i = j then lam i else 0) {QB QR : QuadraticForm ℝ (ι → ℝ)}
    (hQB : ∀ a, QB a = ‖B.starProjection (∑ i, a i • w i)‖ ^ 2)
    (hQR : ∀ a, QR a = ‖∑ i, a i • w i‖ ^ 2) {c : ℝ} (hc : c ≤ 1) :
    (∀ u ∈ Submodule.span ℝ (Set.range w),
        c * ‖u‖ ^ 2 ≤ ‖(residualSpace B w lam c).starProjection u‖ ^ 2) ∧
      finrank ℝ (residualSpace B w lam c) = finrank ℝ B + modeCount QB QR c ∧
      ∀ (Y : Submodule ℝ F) [FiniteDimensional ℝ Y], finrank ℝ Y < modeCount QB QR c →
        ∃ u ∈ Submodule.span ℝ (Set.range w), u ≠ 0 ∧
          ‖(B ⊔ Y).starProjection u‖ ^ 2 < c * ‖u‖ ^ 2 := by
  rw [residualDictionary_count hw hB hQB hQR c]
  refine ⟨fun u hu => residualDictionary_detects hw hB hc hu,
    residualDictionary_addedRank_eq hw hB hc, fun Y _ hY => ?_⟩
  haveI : FiniteDimensional ℝ (lowModeSpan w lam c) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨x, hx, hx0, hlt⟩ := addedRank_ge_modeCount (L := lowModeSpan w lam c) (Y := Y)
    (fun x hx h0 => lowModeSpan_fraction_lt hw hB hx h0)
    (by rwa [finrank_lowModeSpan hw])
  refine ⟨x, ?_, hx0, hlt⟩
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i, rfl⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
