import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Refutation

/-! A lower frame bound `∑ aᵢ² ≤ C² ‖∑ aᵢ rᵢ‖²` gives
`‖P_{span r} q‖² ≤ C² ∑ (rᵢ, q)²`. Inside a space `Y ⊇ span r` the complement `Y ⊓ (span r)ᗮ`
has correction `q - P q = P_{span r} q` for `q ∈ Y`. For a represented space `X ⊇ V`, columns
`Sᵢ ∈ X` with `Z ⊔ V = span S ⊔ V` and `rᵢ = P_{Vᗮ} Sᵢ`, the tail `X ⊓ Vᗮ ⊓ Zᗮ` is that
complement and the raw pairings `(Sᵢ, q)` equal the projected ones for `q ⊥ V`. The lower
frame bound, the stream basis and the identification of `X`, `V`, `Z` with `V_k`, `V_8`, `Z_k`
stay premises. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : Type*} [Fintype n]

/-- Correction bound from a lower frame bound `∑ aᵢ² ≤ C² ‖synthesis r a‖²` for every
coefficient vector `a` gives `‖P_{span r} q‖² ≤ C² ∑ (rᵢ, q)²`. `Controls.Frame.frame_required`
shows the frame bound cannot be dropped. -/
theorem projection_sq_le_of_frame (r : n → E) [(span ℝ (Set.range r)).HasOrthogonalProjection]
    {C : ℝ} (hframe : ∀ a : n → ℝ, ∑ i, a i ^ 2 ≤ C ^ 2 * ‖synthesis r a‖ ^ 2) (q : E) :
    ‖(span ℝ (Set.range r)).starProjection q‖ ^ 2 ≤ C ^ 2 * ∑ i, inner ℝ (r i) q ^ 2 := by
  set K := span ℝ (Set.range r)
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp (K.starProjection_apply_mem q)
  have hpair : ‖K.starProjection q‖ ^ 2 = ∑ i, a i * inner ℝ (r i) q := by
    rw [← real_inner_self_eq_norm_sq, inner_projection_projection]
    nth_rw 1 [← ha]
    simp only [sum_inner, real_inner_smul_left]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a fun i => inner ℝ (r i) q
  have hf := hframe a
  rw [show synthesis r a = K.starProjection q from ha] at hf
  rw [← hpair] at hcs
  have hB : 0 ≤ ∑ i, inner ℝ (r i) q ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases (sq_nonneg ‖K.starProjection q‖).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith [mul_le_mul_of_nonneg_right hf hB]

/-- Inside `Y ⊇ K`, the complement `H = Y ⊓ Kᗮ` has `P_H q = q - P_K q` for `q ∈ Y`. -/
theorem starProjection_eq_sub_of_complement {Y K H : Submodule ℝ E} [K.HasOrthogonalProjection]
    [H.HasOrthogonalProjection] (hKY : K ≤ Y) (hH : H = Y ⊓ Kᗮ) {q : E} (hq : q ∈ Y) :
    H.starProjection q = q - K.starProjection q := by
  apply eq_starProjection_of_mem_orthogonal
  · rw [hH]
    exact mem_inf.mpr ⟨Y.sub_mem hq (hKY (K.starProjection_apply_mem q)),
      K.sub_starProjection_mem_orthogonal q⟩
  · rw [sub_sub_cancel, hH]
    exact orthogonal_le inf_le_right (K.le_orthogonal_orthogonal (K.starProjection_apply_mem q))

/-- Raw pairings equal projected pairings: for `q ∈ Vᗮ`, `(P_{Vᗮ} S, q) = (S, q)`. -/
theorem inner_projected_column (V : Submodule ℝ E) [V.HasOrthogonalProjection] (S : E) {q : E}
    (hq : q ∈ Vᗮ) : inner ℝ (Vᗮ.starProjection S) q = inner ℝ S q := by
  rw [starProjection_orthogonal_val, inner_sub_left,
    inner_right_of_mem_orthogonal (V.starProjection_apply_mem S) hq, sub_zero]

omit [Fintype n] in
private theorem mem_orthogonal_span_range (S : n → E) (y : E) :
    y ∈ (span ℝ (Set.range S))ᗮ ↔ ∀ i, inner ℝ (S i) y = 0 := by
  refine ⟨fun hy i => hy _ (subset_span ⟨i, rfl⟩), fun h => ?_⟩
  rw [mem_orthogonal]
  intro u hu
  induction hu using span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => exact inner_zero_left _
  | add x w _ _ hx hw => rw [inner_add_left, hx, hw, add_zero]
  | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]

omit [Fintype n] in
/-- The tail as a complement. For columns `S` with `Z ⊔ V = span S ⊔ V`, a field orthogonal to
`V` is orthogonal to `Z` iff it is orthogonal to every projected column `P_{Vᗮ} Sᵢ`. -/
theorem tail_eq_complement (X V Z : Submodule ℝ E) [V.HasOrthogonalProjection] (S : n → E)
    (hZ : Z ⊔ V = span ℝ (Set.range S) ⊔ V) :
    X ⊓ Vᗮ ⊓ Zᗮ = X ⊓ Vᗮ ⊓ (span ℝ (Set.range fun i => Vᗮ.starProjection (S i)))ᗮ := by
  ext y
  simp only [mem_inf]
  refine and_congr_right fun ⟨_, hyV⟩ => ?_
  have hZV : y ∈ Zᗮ ↔ y ∈ (span ℝ (Set.range S))ᗮ := by
    have h1 : y ∈ Zᗮ ↔ y ∈ (Z ⊔ V)ᗮ := by
      rw [← inf_orthogonal, mem_inf]
      exact ⟨fun hz => ⟨hz, hyV⟩, fun hz => hz.1⟩
    have h2 : y ∈ (span ℝ (Set.range S))ᗮ ↔ y ∈ (span ℝ (Set.range S) ⊔ V)ᗮ := by
      rw [← inf_orthogonal, mem_inf]
      exact ⟨fun hz => ⟨hz, hyV⟩, fun hz => hz.1⟩
    rw [h1, h2, hZ]
  rw [hZV, mem_orthogonal_span_range, mem_orthogonal_span_range]
  exact forall_congr' fun i => by rw [inner_projected_column V (S i) hyV]

omit [Fintype n] in
/-- The projected columns lie in `X ⊓ Vᗮ` when `V ≤ X` and every column lies in `X`. -/
theorem span_projected_le (X V : Submodule ℝ E) [V.HasOrthogonalProjection] (S : n → E)
    (hVX : V ≤ X) (hSX : ∀ i, S i ∈ X) :
    span ℝ (Set.range fun i => Vᗮ.starProjection (S i)) ≤ X ⊓ Vᗮ := by
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  refine mem_inf.mpr ⟨?_, Vᗮ.starProjection_apply_mem _⟩
  show Vᗮ.starProjection (S i) ∈ X
  rw [starProjection_orthogonal_val]
  exact X.sub_mem (hSX i) (hVX (V.starProjection_apply_mem _))

/-- Correction bound with `e = C ρ`. Let `X` contain `V` and the columns `Sᵢ`,
let `Z ⊔ V = span S ⊔ V`, let `C ≥ 0` be a lower frame constant of the projected columns
`rᵢ = P_{Vᗮ} Sᵢ`, and let `ρ ≥ 0` bound the raw pairings, `∑ (Sᵢ, q)² ≤ ρ²`. Then every
`q ∈ X ⊓ Vᗮ` has `P_H q = q - P_{span r} q` on the tail `H = X ⊓ Vᗮ ⊓ Zᗮ` and
`‖q - P_H q‖ ≤ C ρ`. -/
theorem tail_correction_le (X V Z : Submodule ℝ E) [V.HasOrthogonalProjection] (S : n → E)
    [(span ℝ (Set.range fun i => Vᗮ.starProjection (S i))).HasOrthogonalProjection]
    [(X ⊓ Vᗮ ⊓ Zᗮ).HasOrthogonalProjection] (hVX : V ≤ X) (hSX : ∀ i, S i ∈ X)
    (hZ : Z ⊔ V = span ℝ (Set.range S) ⊔ V) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hframe : ∀ a : n → ℝ,
      ∑ i, a i ^ 2 ≤ C ^ 2 * ‖synthesis (fun i => Vᗮ.starProjection (S i)) a‖ ^ 2)
    {q : E} (hqX : q ∈ X) (hqV : q ∈ Vᗮ) (hpair : ∑ i, inner ℝ (S i) q ^ 2 ≤ ρ ^ 2) :
    (X ⊓ Vᗮ ⊓ Zᗮ).starProjection q =
        q - (span ℝ (Set.range fun i => Vᗮ.starProjection (S i))).starProjection q ∧
      ‖q - (X ⊓ Vᗮ ⊓ Zᗮ).starProjection q‖ ≤ C * ρ := by
  have hproj := starProjection_eq_sub_of_complement (span_projected_le X V S hVX hSX)
    (tail_eq_complement X V Z S hZ) (mem_inf.mpr ⟨hqX, hqV⟩)
  refine ⟨hproj, ?_⟩
  rw [hproj, sub_sub_cancel]
  have hbound := projection_sq_le_of_frame _ hframe q
  simp only [inner_projected_column V _ hqV] at hbound
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC hρ) two_ne_zero).mp ?_
  rw [mul_pow]
  exact hbound.trans (mul_le_mul_of_nonneg_left hpair (sq_nonneg C))

/-- Under the hypotheses of `tail_correction_le`, a stream
`z ∈ Wᗮ` with `N ≤ ‖q‖²`, `‖q - z‖ ≤ s`, `(C ρ)² < N` and `(s + C ρ)² < β (N - (C ρ)²)` gives
the tail field `P_H q ≠ 0` with weak quotient below `β`. -/
theorem projection_quotient_lt_of_pairing_residual (W X V Z : Submodule ℝ E)
    [W.HasOrthogonalProjection] [V.HasOrthogonalProjection] (S : n → E)
    [(span ℝ (Set.range fun i => Vᗮ.starProjection (S i))).HasOrthogonalProjection]
    [(X ⊓ Vᗮ ⊓ Zᗮ).HasOrthogonalProjection] (hVX : V ≤ X) (hSX : ∀ i, S i ∈ X)
    (hZ : Z ⊔ V = span ℝ (Set.range S) ⊔ V) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hframe : ∀ a : n → ℝ,
      ∑ i, a i ^ 2 ≤ C ^ 2 * ‖synthesis (fun i => Vᗮ.starProjection (S i)) a‖ ^ 2)
    {q z : E} (hqX : q ∈ X) (hqV : q ∈ Vᗮ) (hpair : ∑ i, inner ℝ (S i) q ^ 2 ≤ ρ ^ 2)
    (hz : z ∈ Wᗮ) {N s β : ℝ} (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s) (hNe : (C * ρ) ^ 2 < N)
    (hβ : (s + C * ρ) ^ 2 < β * (N - (C * ρ) ^ 2)) :
    (X ⊓ Vᗮ ⊓ Zᗮ).starProjection q ≠ 0 ∧
      ‖W.starProjection ((X ⊓ Vᗮ ⊓ Zᗮ).starProjection q)‖ ^ 2 <
        β * ‖(X ⊓ Vᗮ ⊓ Zᗮ).starProjection q‖ ^ 2 :=
  projection_quotient_lt_of_witness W _ hz hN hs
    (tail_correction_le X V Z S hVX hSX hZ hC hρ hframe hqX hqV hpair).2 hNe hβ

namespace Controls.Frame

abbrev Space := EuclideanSpace ℝ (Fin 2)

/-- Two nearly parallel columns. -/
def column : Fin 2 → Space := ![!₂[1, 0], !₂[1, 1 / 100]]
def target : Space := !₂[0, 1]
abbrev K : Submodule ℝ Space := span ℝ (Set.range column)

private theorem target_eq : synthesis column ![-100, 100] = target := by
  ext i
  fin_cases i <;> norm_num [synthesis, column, target, Fin.sum_univ_two]

/-- The frame bound cannot be dropped from `projection_sq_le_of_frame`. For the columns
`(1, 0)`, `(1, 1/100)` and `q = (0, 1)` the projection has `‖P q‖² = 1` while
`∑ (rᵢ, q)² = 1/10⁴`, so the conclusion fails for every `C² < 10⁴`. The frame bound itself
fails for every `C² < 2 · 10⁴`, at `a = (-100, 100)`. -/
theorem frame_required :
    ‖K.starProjection target‖ ^ 2 = 1 ∧ ∑ i, inner ℝ (column i) target ^ 2 = 1 / 10000 ∧
      (∀ C : ℝ, C ^ 2 < 10000 →
        ¬ ‖K.starProjection target‖ ^ 2 ≤ C ^ 2 * ∑ i, inner ℝ (column i) target ^ 2) ∧
      ∀ C : ℝ, C ^ 2 < 20000 →
        ¬ ∀ a : Fin 2 → ℝ, ∑ i, a i ^ 2 ≤ C ^ 2 * ‖synthesis column a‖ ^ 2 := by
  have hmem : target ∈ K := target_eq ▸ synthesis_mem_span column _
  have htarget : ‖target‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [target, Fin.sum_univ_succ]
  have hproj : ‖K.starProjection target‖ ^ 2 = 1 := by
    rw [K.starProjection_eq_self_iff.mpr hmem, htarget]
  have hpair : ∑ i, inner ℝ (column i) target ^ 2 = 1 / 10000 := by
    norm_num [column, target, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_succ]
  refine ⟨hproj, hpair, fun C hC hle => ?_, fun C hC hframe => ?_⟩
  · rw [hproj, hpair] at hle
    linarith
  · have h := hframe ![-100, 100]
    rw [target_eq, htarget] at h
    norm_num [Fin.sum_univ_two] at h
    linarith

end Controls.Frame

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
