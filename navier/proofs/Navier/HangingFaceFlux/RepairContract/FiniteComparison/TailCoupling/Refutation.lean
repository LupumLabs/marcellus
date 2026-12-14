import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ShiftedTail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.FloorForms
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A tail-floor refutation starts with a center `q` and a stream `z ∈ Wᗮ`. Let `s` bound
`‖q - z‖`, let `e` bound `‖q - P_H q‖`, and let `N` bound `‖q‖²` from below.
If `(s + e)² < β (N - e²)`, then `h = P_H q` has weak quotient `‖P_W h‖² / ‖h‖² < β`
under the stated positivity conditions. The order-64 and order-96 applications take
the witness bounds for the physical order-eight tail as hypotheses. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (W H : Submodule ℝ E) [W.HasOrthogonalProjection] [H.HasOrthogonalProjection]

/-- The projection removes exactly the squared correction, so `N - e² ≤ ‖P_H q‖²`. -/
theorem norm_sq_projection_ge_of_correction {q : E} {N e : ℝ} (hN : N ≤ ‖q‖ ^ 2)
    (he : ‖q - H.starProjection q‖ ≤ e) : N - e ^ 2 ≤ ‖H.starProjection q‖ ^ 2 := by
  have hpyth := H.norm_sq_eq_add_norm_sq_starProjection q
  rw [Submodule.starProjection_orthogonal_val] at hpyth
  have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
  linarith

/-- The stream stays feasible for the projected field at cost `e`. -/
theorem norm_sub_stream_le {q z : E} {s e : ℝ} (hs : ‖q - z‖ ≤ s)
    (he : ‖q - H.starProjection q‖ ≤ e) : ‖H.starProjection q - z‖ ≤ s + e := by
  calc ‖H.starProjection q - z‖ = ‖(q - z) - (q - H.starProjection q)‖ := by
        congr 1
        abel
    _ ≤ ‖q - z‖ + ‖q - H.starProjection q‖ := norm_sub_le _ _
    _ ≤ s + e := add_le_add hs he

/-- Distance form of the witness. Under the hypotheses of `projection_quotient_lt_of_witness`
the stream `z` itself is at squared distance below `β ‖P_H q‖²` from `P_H q`. `0 ≤ s` and
`0 ≤ e` follow from the norm bounds; `0 < β` follows from `hNe` and `hβ`. -/
theorem stream_dist_lt_of_witness {q z : E} {N s e β : ℝ} (hN : N ≤ ‖q‖ ^ 2)
    (hs : ‖q - z‖ ≤ s) (he : ‖q - H.starProjection q‖ ≤ e) (hNe : e ^ 2 < N)
    (hβ : (s + e) ^ 2 < β * (N - e ^ 2)) :
    H.starProjection q ≠ 0 ∧ ‖H.starProjection q - z‖ ^ 2 < β * ‖H.starProjection q‖ ^ 2 := by
  have hh := norm_sq_projection_ge_of_correction H hN he
  have hd := norm_sub_stream_le H hs he
  have hdist := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hβpos : 0 < β := by
    by_contra hneg
    have hprod := mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) (sub_nonneg.mpr hNe.le)
    nlinarith [sq_nonneg (s + e)]
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero] at hh
    nlinarith
  · calc ‖H.starProjection q - z‖ ^ 2 ≤ (s + e) ^ 2 := hdist
      _ < β * (N - e ^ 2) := hβ
      _ ≤ β * ‖H.starProjection q‖ ^ 2 := mul_le_mul_of_nonneg_left hh hβpos.le

/-- For a stream `z ∈ Wᗮ`, `N ≤ ‖q‖²`, `‖q - z‖ ≤ s`, `‖q - P_H q‖ ≤ e`,
`e² < N` and `(s + e)² < β (N - e²)`, the field `P_H q` is nonzero with weak quotient below
`β`. `0 ≤ s` and `0 ≤ e` follow from the norm bounds. `e² < N` is needed:
`Controls.Uncharged.mass_hypothesis_needed`. The charge `e` is needed:
`Controls.Uncharged.uncharged_correction_control`. -/
theorem projection_quotient_lt_of_witness {q z : E} (hz : z ∈ Wᗮ) {N s e β : ℝ}
    (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s) (he : ‖q - H.starProjection q‖ ≤ e)
    (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2)) :
    H.starProjection q ≠ 0 ∧
      ‖W.starProjection (H.starProjection q)‖ ^ 2 < β * ‖H.starProjection q‖ ^ 2 := by
  obtain ⟨hne, hlt⟩ := stream_dist_lt_of_witness H hN hs he hNe hβ
  exact ⟨hne, (projection_sq_le_dist_sq W _ hz).trans_lt hlt⟩

/-- A witness in `H` refutes the floor `β` on `H`, through `floor_iff_dist` at the field
`P_H q` with the stream `z`. -/
theorem not_floor_of_witness {q z : E} (hz : z ∈ Wᗮ) {N s e β : ℝ}
    (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s) (he : ‖q - H.starProjection q‖ ≤ e)
    (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2)) :
    ¬ ∀ y ∈ H, β * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2 := by
  intro hfloor
  have hdist := (floor_iff_dist W (H.starProjection q) β).mp
    (hfloor _ (H.starProjection_apply_mem q)) z hz
  exact absurd hdist (not_le.mpr (stream_dist_lt_of_witness H hN hs he hNe hβ).2)

/-- Any floor `b` that holds on `H` lies below `β`. -/
theorem tail_floor_lt_of_witness {q z : E} (hz : z ∈ Wᗮ) {N s e β b : ℝ}
    (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s) (he : ‖q - H.starProjection q‖ ≤ e)
    (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2))
    (htail : ∀ y ∈ H, b * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2) : b < β := by
  obtain ⟨hne, hlt⟩ := projection_quotient_lt_of_witness W H hz hN hs he hNe hβ
  have hpos : 0 < ‖H.starProjection q‖ ^ 2 := by positivity
  have hb := htail _ (H.starProjection_apply_mem q)
  by_contra hge
  nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hge) hpos.le]

/-- A witness in `H` refutes the floor `β` on every span `L ⊔ H`, through `floor_tail_of_sup`. -/
theorem not_floor_sup_of_witness (L : Submodule ℝ E) {q z : E} (hz : z ∈ Wᗮ) {N s e β : ℝ}
    (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s) (he : ‖q - H.starProjection q‖ ≤ e)
    (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2)) :
    ¬ ∀ u ∈ L ⊔ H, β * ‖u‖ ^ 2 ≤ ‖W.starProjection u‖ ^ 2 :=
  fun hsup => not_floor_of_witness W H hz hN hs he hNe hβ (floor_tail_of_sup W L H hsup)

/-- The diagonal route: the floor `a + b - 1` of `diagonal_floor_transfer` and
`floor_sup_of_core_defect` reaches a level `α` from a floor `b` on `H` only with core floor
`a > 1 + α - β`. -/
theorem diagonal_core_floor_gt_of_witness {q z : E} (hz : z ∈ Wᗮ) {N s e β a b α : ℝ}
    (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s) (he : ‖q - H.starProjection q‖ ≤ e)
    (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2))
    (htail : ∀ y ∈ H, b * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2) (hα : α ≤ a + b - 1) :
    1 + α - β < a := by
  have := tail_floor_lt_of_witness W H hz hN hs he hNe hβ htail
  linarith

/-- The native distance of a field orthogonal to the native kernel `Z` is its norm. -/
theorem minimumError_of_mem_orthogonal (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] {h : E}
    (hh : h ∈ Zᗮ) : minimumError Z 0 h = ‖h‖ := by
  simp [minimumError, affineMinimizer, Z.starProjection_apply_eq_zero_iff.mpr hh]

/-- For `H ≤ Zᗮ` and `C² β ≤ 1` the witness field `h = P_H q` has
`C · minimumError Wᗮ 0 h < minimumError Z 0 h`, through `floor_iff_comparison` for `0 < C`.
No sign condition on `C` is needed. -/
theorem comparison_lt_of_witness (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (hHZ : H ≤ Zᗮ)
    {q z : E} (hz : z ∈ Wᗮ) {N s e β C : ℝ} (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s)
    (he : ‖q - H.starProjection q‖ ≤ e) (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2))
    (hC : C ^ 2 * β ≤ 1) :
    C * minimumError Wᗮ 0 (H.starProjection q) < minimumError Z 0 (H.starProjection q) := by
  obtain ⟨hne, hlt⟩ := projection_quotient_lt_of_witness W H hz hN hs he hNe hβ
  rw [minimumError_streams, minimumError_of_mem_orthogonal Z (hHZ (H.starProjection_apply_mem q))]
  have hpos : 0 < ‖H.starProjection q‖ := norm_pos_iff.mpr hne
  rcases le_or_gt C 0 with hC0 | hC0
  · nlinarith [norm_nonneg (W.starProjection (H.starProjection q))]
  · have hC2 : 0 < C ^ 2 := by positivity
    refine not_le.mp fun hcomp => ?_
    have hfloor := (floor_iff_comparison W (H.starProjection q) hC0).mpr hcomp
    have hinv : β ≤ (C ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ hC2]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖H.starProjection q‖)]

/-- Every comparison constant `C` valid on `H` exceeds each `c` with `c² β ≤ 1`. -/
theorem factor_gt_of_witness (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (hHZ : H ≤ Zᗮ)
    {q z : E} (hz : z ∈ Wᗮ) {N s e β c C : ℝ} (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s)
    (he : ‖q - H.starProjection q‖ ≤ e) (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2))
    (hcβ : c ^ 2 * β ≤ 1)
    (hcomp : ∀ u ∈ H, minimumError Z 0 u ≤ C * minimumError Wᗮ 0 u) : c < C := by
  have hβpos : 0 < β := by
    by_contra hneg
    have hprod := mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) (sub_nonneg.mpr hNe.le)
    nlinarith [sq_nonneg (s + e)]
  by_contra hle
  have hC : C ^ 2 * β ≤ 1 := by
    rcases le_or_gt C 0 with hC0 | hC0
    · have hmem := H.starProjection_apply_mem q
      obtain ⟨hne, -⟩ := projection_quotient_lt_of_witness W H hz hN hs he hNe hβ
      have hcq := hcomp _ hmem
      rw [minimumError_streams, minimumError_of_mem_orthogonal Z (hHZ hmem)] at hcq
      have hpos : 0 < ‖H.starProjection q‖ := norm_pos_iff.mpr hne
      nlinarith [norm_nonneg (W.starProjection (H.starProjection q))]
    · have hCc : C ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hC0.le (not_lt.mp hle) 2
      nlinarith
  exact absurd (hcomp _ (H.starProjection_apply_mem q))
    (not_le.mpr (comparison_lt_of_witness W H Z hHZ hz hN hs he hNe hβ hC))

/-- The order-64 closing numbers `s = 4931253/10⁷`, `e = 3/10⁷`,
`N = 1 - 10⁻¹⁴`, `β = 243173/10⁶` meet `e² < N` and `(s + e)² < β (N - e²)`, and
`c = 202788/10⁵` has `c² β ≤ 1`. -/
theorem order64_closing_arithmetic :
    ((3 : ℝ) / 10 ^ 7) ^ 2 < 1 - 1 / 10 ^ 14 ∧
      ((4931253 : ℝ) / 10 ^ 7 + 3 / 10 ^ 7) ^ 2 <
        243173 / 10 ^ 6 * (1 - 1 / 10 ^ 14 - (3 / 10 ^ 7) ^ 2) ∧
      ((202788 : ℝ) / 10 ^ 5) ^ 2 * (243173 / 10 ^ 6) ≤ 1 := by
  norm_num

/-- Arithmetic only. The order-96 review numbers `s = 4875557/10⁷`, `e = 8/10⁷`, `N = 1`,
`β = 237712/10⁶` meet `e² < N` and `(s + e)² < β (N - e²)`, and `c = 205104/10⁵` has
`c² β ≤ 1`. -/
theorem order96_closing_arithmetic :
    ((8 : ℝ) / 10 ^ 7) ^ 2 < 1 ∧
      ((4875557 : ℝ) / 10 ^ 7 + 8 / 10 ^ 7) ^ 2 < 237712 / 10 ^ 6 * (1 - (8 / 10 ^ 7) ^ 2) ∧
      ((205104 : ℝ) / 10 ^ 5) ^ 2 * (237712 / 10 ^ 6) ≤ 1 := by
  norm_num

/-- Conditional order-64 instance. If `z ∈ Wᗮ`, `1 - 10⁻¹⁴ ≤ ‖q‖²`, `‖q - z‖ ≤ 4931253/10⁷` and
`‖q - P_H q‖ ≤ 3/10⁷`, then `P_H q ≠ 0` has weak quotient below `243173/10⁶` and the floor
`243173/10⁶` fails on `H`. The three bounds are supplied by the caller. -/
theorem refutes_floor_order64 {q z : E} (hz : z ∈ Wᗮ) (hN : 1 - 1 / 10 ^ 14 ≤ ‖q‖ ^ 2)
    (hs : ‖q - z‖ ≤ 4931253 / 10 ^ 7) (he : ‖q - H.starProjection q‖ ≤ 3 / 10 ^ 7) :
    H.starProjection q ≠ 0 ∧
      ‖W.starProjection (H.starProjection q)‖ ^ 2 < 243173 / 10 ^ 6 * ‖H.starProjection q‖ ^ 2 ∧
      ¬ ∀ y ∈ H, 243173 / 10 ^ 6 * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2 := by
  obtain ⟨hNe, hβ, -⟩ := order64_closing_arithmetic
  exact ⟨(projection_quotient_lt_of_witness W H hz hN hs he hNe hβ).1,
    (projection_quotient_lt_of_witness W H hz hN hs he hNe hβ).2,
    not_floor_of_witness W H hz hN hs he hNe hβ⟩

/-- Conditional order-64 factor. Under the bounds of `refutes_floor_order64` and `H ≤ Zᗮ`,
`202788/10⁵ · minimumError Wᗮ 0 h < minimumError Z 0 h` at `h = P_H q`, and every comparison
constant valid on `H` exceeds `202788/10⁵`. -/
theorem factor_gt_order64 (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (hHZ : H ≤ Zᗮ)
    {q z : E} (hz : z ∈ Wᗮ) (hN : 1 - 1 / 10 ^ 14 ≤ ‖q‖ ^ 2)
    (hs : ‖q - z‖ ≤ 4931253 / 10 ^ 7) (he : ‖q - H.starProjection q‖ ≤ 3 / 10 ^ 7) :
    202788 / 10 ^ 5 * minimumError Wᗮ 0 (H.starProjection q) <
        minimumError Z 0 (H.starProjection q) ∧
      ∀ C : ℝ, (∀ u ∈ H, minimumError Z 0 u ≤ C * minimumError Wᗮ 0 u) → 202788 / 10 ^ 5 < C := by
  obtain ⟨hNe, hβ, hc⟩ := order64_closing_arithmetic
  exact ⟨comparison_lt_of_witness W H Z hHZ hz hN hs he hNe hβ hc,
    fun _ hcomp => factor_gt_of_witness W H Z hHZ hz hN hs he hNe hβ hc hcomp⟩

/-- Conditional order-64 margins. Under the bounds of `refutes_floor_order64`, a tail floor
`100/441 + σ` on `H`, as in `core_tail_floor`, needs `σ < 7239293/441000000`, and the diagonal
route to `100/441` with a floor `b` on `H` needs core floor `a > 433760707/441000000`. -/
theorem margins_order64 {q z : E} (hz : z ∈ Wᗮ) (hN : 1 - 1 / 10 ^ 14 ≤ ‖q‖ ^ 2)
    (hs : ‖q - z‖ ≤ 4931253 / 10 ^ 7) (he : ‖q - H.starProjection q‖ ≤ 3 / 10 ^ 7) :
    (∀ σ : ℝ, (∀ y ∈ H, (100 / 441 + σ) * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2) →
      σ < 7239293 / 441000000) ∧
    ∀ a b : ℝ, (∀ y ∈ H, b * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2) → 100 / 441 ≤ a + b - 1 →
      433760707 / 441000000 < a := by
  obtain ⟨hNe, hβ, -⟩ := order64_closing_arithmetic
  refine ⟨fun σ htail => ?_, fun a b htail hα => ?_⟩
  · have := tail_floor_lt_of_witness W H hz hN hs he hNe hβ htail
    linarith
  · have := diagonal_core_floor_gt_of_witness W H hz hN hs he hNe hβ htail hα
    linarith

/-- Conditional order-64 instance for `budgetW_floor`. Under the bounds of `refutes_floor_order64`
and a detector `T ≤ W`, its tail hypothesis, the detector floor `2441/8820`, fails at
`y = P_H q`, since `243173/10⁶ < 2441/8820`. -/
theorem budgetW_tail_fails_order64 {T : Submodule ℝ E} [T.HasOrthogonalProjection] (hT : T ≤ W)
    {q z : E} (hz : z ∈ Wᗮ) (hN : 1 - 1 / 10 ^ 14 ≤ ‖q‖ ^ 2)
    (hs : ‖q - z‖ ≤ 4931253 / 10 ^ 7) (he : ‖q - H.starProjection q‖ ≤ 3 / 10 ^ 7) :
    ¬ ‖H.starProjection q‖ ^ 2 ≤ 20 * (‖T.starProjection (H.starProjection q)‖ ^ 2 -
      100 / 441 * ‖H.starProjection q‖ ^ 2) := by
  obtain ⟨hne, hlt, -⟩ := refutes_floor_order64 W H hz hN hs he
  have hpos : 0 < ‖H.starProjection q‖ ^ 2 := by positivity
  have hdet := detector_error_sq hT (H.starProjection q)
  have hTW : ‖T.starProjection (H.starProjection q)‖ ^ 2 ≤
      ‖W.starProjection (H.starProjection q)‖ ^ 2 := by
    nlinarith [sq_nonneg ‖W.starProjection (H.starProjection q) -
      T.starProjection (H.starProjection q)‖]
  intro htail
  nlinarith

/-- Conditional order-96 instance, from the review witness. If `z ∈ Wᗮ`, `1 ≤ ‖q‖²`,
`‖q - z‖ ≤ 4875557/10⁷` and `‖q - P_H q‖ ≤ 8/10⁷`, then the floor `237712/10⁶` fails on `H`, and
for `H ≤ Zᗮ` every comparison constant valid on `H` exceeds `205104/10⁵`. The order-96 review
ledger reports numbers that imply these bounds for `H = H_96`; it is external evidence outside
the packet. -/
theorem refutes_floor_order96 (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (hHZ : H ≤ Zᗮ)
    {q z : E} (hz : z ∈ Wᗮ) (hN : 1 ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ 4875557 / 10 ^ 7)
    (he : ‖q - H.starProjection q‖ ≤ 8 / 10 ^ 7) :
    (¬ ∀ y ∈ H, 237712 / 10 ^ 6 * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2) ∧
      ∀ C : ℝ, (∀ u ∈ H, minimumError Z 0 u ≤ C * minimumError Wᗮ 0 u) → 205104 / 10 ^ 5 < C := by
  obtain ⟨hNe, hβ, hc⟩ := order96_closing_arithmetic
  exact ⟨not_floor_of_witness W H hz hN hs he hNe hβ,
    fun _ hcomp => factor_gt_of_witness W H Z hHZ hz hN hs he hNe hβ hc hcomp⟩

namespace Controls.Uncharged

open Submodule

abbrev Space := EuclideanSpace ℝ (Fin 2)

def gradient : Space := !₂[1, 0]
def tailDirection : Space := !₂[1, 1]
def center : Space := !₂[1 / 10, 1]
def stream : Space := !₂[0, 1]
abbrev weak : Submodule ℝ Space := ℝ ∙ gradient
abbrev tail : Submodule ℝ Space := ℝ ∙ tailDirection

private theorem gradient_sq : ‖gradient‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [gradient, Fin.sum_univ_succ]

private theorem tailDirection_sq : ‖tailDirection‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [tailDirection, Fin.sum_univ_succ]

private theorem tail_center : tail.starProjection center = (11 / 20 : ℝ) • tailDirection := by
  rw [starProjection_singleton, RCLike.ofReal_real_eq_id, id, tailDirection_sq]
  norm_num [tailDirection, center, PiLp.inner_apply, Fin.sum_univ_succ]

/-- Dropping the correction charge certifies a false refutation. With `e = 0` the center and
stream pass `(s + 0)² < β (N - 0²)` at `s = 1/10`, `N = 101/100`, `β = 1/4`, yet the floor `1/4`
holds on the tail line. The true correction has `‖q - P_H q‖² = 81/200`, and no admissible `e`
passes the charged test. -/
theorem uncharged_correction_control :
    stream ∈ weakᗮ ∧ ‖center‖ ^ 2 = 101 / 100 ∧ ‖center - stream‖ = 1 / 10 ∧
      ((1 : ℝ) / 10 + 0) ^ 2 < 1 / 4 * (101 / 100 - 0 ^ 2) ∧
      ‖center - tail.starProjection center‖ ^ 2 = 81 / 200 ∧
      (∀ e : ℝ, ‖center - tail.starProjection center‖ ≤ e →
        ¬ ((1 : ℝ) / 10 + e) ^ 2 < 1 / 4 * (101 / 100 - e ^ 2)) ∧
      ∀ y ∈ tail, 1 / 4 * ‖y‖ ^ 2 ≤ ‖weak.starProjection y‖ ^ 2 := by
  have hcorr : ‖center - tail.starProjection center‖ ^ 2 = 81 / 200 := by
    rw [tail_center, EuclideanSpace.real_norm_sq_eq]
    norm_num [tailDirection, center, Fin.sum_univ_succ]
  have hdiff : ‖center - stream‖ ^ 2 = 1 / 100 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [center, stream, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_, by norm_num, hcorr, ?_, ?_⟩
  · rw [mem_orthogonal_singleton_iff_inner_right]
    norm_num [gradient, stream, PiLp.inner_apply, Fin.sum_univ_succ]
  · rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [center, Fin.sum_univ_succ]
  · exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hdiff]; norm_num)
  · intro e he hpass
    have he0 : 0 ≤ e := (norm_nonneg _).trans he
    have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [hcorr] at he2
    nlinarith
  · intro y hy
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hy
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, id, gradient_sq, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      tailDirection_sq, gradient_sq, real_inner_smul_right]
    norm_num [gradient, tailDirection, PiLp.inner_apply, Fin.sum_univ_succ]
    nlinarith [sq_nonneg t]

/-- `e² < N` cannot be dropped from `projection_quotient_lt_of_witness`. At `q = z = 0`,
`N = -1`, `s = e = 0`, `β = -1` the other hypotheses hold and `P_H q = 0`. -/
theorem mass_hypothesis_needed :
    (0 : Space) ∈ weakᗮ ∧ (-1 : ℝ) ≤ ‖(0 : Space)‖ ^ 2 ∧ ‖(0 : Space) - 0‖ ≤ 0 ∧
      ‖(0 : Space) - tail.starProjection 0‖ ≤ 0 ∧ ((0 : ℝ) + 0) ^ 2 < -1 * (-1 - 0 ^ 2) ∧
      tail.starProjection (0 : Space) = 0 := by
  refine ⟨zero_mem _, ?_, ?_, ?_, by norm_num, map_zero _⟩ <;> simp

end Controls.Uncharged

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
