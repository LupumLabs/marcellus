import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Local projections against the global norm. For a finite family of subspaces `V i` with
orthogonal projections `P_i` in a real inner product space:

* a decomposition `w = ∑ part i`, `part i ∈ V i`, `∑ ‖part i‖² ≤ K ‖w‖²` gives
  `‖w‖² ≤ K ∑ ‖P_i w‖²`;
* the repair along `V i` gains `‖P_i (q - u)‖²`. Against a minimizer `u*` over `u* + W` with
  `V i ≤ W` the gain is `‖P_i (u - u*)‖²`, so a decomposition of `u - u*` with constant `K`
  bounds the excess `‖u - q‖² - ‖u* - q‖²` by `K` times the sum of the gains;
* a nonzero field with every local projection zero has no decomposition, and a field whose
  residual is such a field of `W` is optimal along every `V i` but not over `u + W`;
* if every colour used lies in a set of `N` colours and `V i ⟂ V j` for any two different
  indices `i ≠ j` of `s` with one colour, then `∑ ‖P_i w‖² ≤ N ‖w‖²`; against a minimizer `u*`
  over `u* + W` with `V i ≤ W` and `u - u* ∈ W` the gains then sum to at most `N` times the
  excess. The condition is on index pairs, not on distinct subspaces. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.LocalGlobal

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} (V : ι → Submodule ℝ E) [∀ i, (V i).HasOrthogonalProjection]

theorem inner_eq_inner_projection (i : ι) (w : E) {p : E} (hp : p ∈ V i) :
    inner ℝ w p = inner ℝ ((V i).starProjection w) p := by
  rw [(V i).inner_starProjection_left_eq_right, (V i).starProjection_eq_self_iff.mpr hp]

/-! ## Decompositions -/

/-- The squared norm of a decomposed field is its pairing with the parts, seen locally. -/
theorem norm_sq_eq_sum_inner (s : Finset ι) {w : E} {part : ι → E}
    (hmem : ∀ i ∈ s, part i ∈ V i) (hsum : ∑ i ∈ s, part i = w) :
    ‖w‖ ^ 2 = ∑ i ∈ s, inner ℝ ((V i).starProjection w) (part i) := by
  calc ‖w‖ ^ 2 = inner ℝ w (∑ i ∈ s, part i) := by rw [hsum, real_inner_self_eq_norm_sq]
    _ = ∑ i ∈ s, inner ℝ w (part i) := inner_sum _ _ _
    _ = _ := sum_congr rfl fun i hi => inner_eq_inner_projection V i w (hmem i hi)

/-- Cauchy–Schwarz form of a decomposition, with no constant. -/
theorem norm_sq_sq_le_of_decomposition (s : Finset ι) {w : E} {part : ι → E}
    (hmem : ∀ i ∈ s, part i ∈ V i) (hsum : ∑ i ∈ s, part i = w) :
    (‖w‖ ^ 2) ^ 2 ≤ (∑ i ∈ s, ‖(V i).starProjection w‖ ^ 2) * ∑ i ∈ s, ‖part i‖ ^ 2 := by
  have hpair : ‖w‖ ^ 2 ≤ ∑ i ∈ s, ‖(V i).starProjection w‖ * ‖part i‖ := by
    rw [norm_sq_eq_sum_inner V s hmem hsum]
    exact sum_le_sum fun i _ => real_inner_le_norm _ _
  exact (pow_le_pow_left₀ (sq_nonneg _) hpair 2).trans (sum_mul_sq_le_sq_mul_sq s _ _)

/-- Stable decomposition gives the lower bound: local projections control the field. No sign
condition on `K` is assumed. -/
theorem norm_sq_le_of_stable_decomposition (s : Finset ι) {w : E} {part : ι → E}
    (hmem : ∀ i ∈ s, part i ∈ V i) (hsum : ∑ i ∈ s, part i = w) {K : ℝ}
    (hK : ∑ i ∈ s, ‖part i‖ ^ 2 ≤ K * ‖w‖ ^ 2) :
    ‖w‖ ^ 2 ≤ K * ∑ i ∈ s, ‖(V i).starProjection w‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have hA : 0 ≤ ∑ i ∈ s, ‖(V i).starProjection w‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h := norm_sq_sq_le_of_decomposition V s hmem hsum
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_le_mul_of_nonneg_left hK hA]

/-- A field invisible to every local projection has no decomposition into the local spaces,
unless it is zero. -/
theorem eq_zero_of_decomposition_of_projections_zero (s : Finset ι) {w : E} {part : ι → E}
    (hmem : ∀ i ∈ s, part i ∈ V i) (hsum : ∑ i ∈ s, part i = w)
    (hzero : ∀ i ∈ s, (V i).starProjection w = 0) : w = 0 := by
  have h := norm_sq_eq_sum_inner V s hmem hsum
  rw [sum_eq_zero fun i hi => by rw [hzero i hi, inner_zero_left]] at h
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

/-- `K` is a stable decomposition constant of `V i`, `i ∈ s`, for `W`: every `w ∈ W` splits as
`∑ part i` with `part i ∈ V i` and `∑ ‖part i‖² ≤ K ‖w‖²`. -/
def StableDecomposition (s : Finset ι) (W : Submodule ℝ E) (K : ℝ) : Prop :=
  ∀ w ∈ W, ∃ part : ι → E, (∀ i ∈ s, part i ∈ V i) ∧ ∑ i ∈ s, part i = w ∧
    ∑ i ∈ s, ‖part i‖ ^ 2 ≤ K * ‖w‖ ^ 2

/-! ## Local repair -/

/-- The repair along `V i`: the field moved by the projection of the residual `q - u`. -/
noncomputable def localRepair (i : ι) (q u : E) : E := u + (V i).starProjection (q - u)

/-- The gain of the repair along `V i`, the squared norm of the projected residual. -/
noncomputable def localGain (i : ι) (q u : E) : ℝ := ‖(V i).starProjection (q - u)‖ ^ 2

theorem localRepair_sub (i : ι) (q u : E) :
    localRepair V i q u - q = -((q - u) - (V i).starProjection (q - u)) := by
  unfold localRepair; abel

/-- The local repair is the best move along `V i`. -/
theorem localRepair_le (i : ι) (q u : E) {v : E} (hv : v ∈ V i) :
    ‖localRepair V i q u - q‖ ≤ ‖u + v - q‖ := by
  set r := q - u
  have horth : inner ℝ (r - (V i).starProjection r) ((V i).starProjection r - v) = 0 :=
    (V i).starProjection_inner_eq_zero r _ (sub_mem ((V i).starProjection_apply_mem r) hv)
  have hsplit : u + v - q = -((r - (V i).starProjection r) + ((V i).starProjection r - v)) := by
    simp only [r]; abel
  rw [localRepair_sub, hsplit, norm_neg, norm_neg]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [mul_self_nonneg ‖(V i).starProjection r - v‖]

/-- The local repair lowers the squared mismatch by exactly the local gain. -/
theorem norm_sq_sub_localRepair (i : ι) (q u : E) :
    ‖u - q‖ ^ 2 - ‖localRepair V i q u - q‖ ^ 2 = localGain V i q u := by
  set r := q - u
  have horth : inner ℝ (r - (V i).starProjection r) ((V i).starProjection r) = 0 :=
    (V i).starProjection_inner_eq_zero r _ ((V i).starProjection_apply_mem r)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [sub_add_cancel] at h
  rw [localRepair_sub, norm_neg, norm_sub_rev, localGain]
  nlinarith

/-- The local gain vanishes exactly when `u` is optimal along `V i`. -/
theorem localGain_eq_zero_iff (i : ι) (q u : E) :
    localGain V i q u = 0 ↔ ∀ v ∈ V i, ‖u - q‖ ≤ ‖u + v - q‖ := by
  constructor
  · intro h v hv
    have h1 := norm_sq_sub_localRepair V i q u
    have h2 := localRepair_le V i q u hv
    rw [h, sub_eq_zero] at h1
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  · intro h
    have h1 := norm_sq_sub_localRepair V i q u
    have h2 := h _ ((V i).starProjection_apply_mem (q - u))
    have h3 : ‖localRepair V i q u - q‖ ^ 2 ≥ ‖u - q‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : 0 ≤ localGain V i q u := sq_nonneg _
    linarith

/-! ## The affine form -/

/-- First variation: a minimizer of `‖· - q‖` over `ustar + W` leaves a residual orthogonal to
`W`. -/
theorem inner_residual_eq_zero {W : Submodule ℝ E} {q ustar : E}
    (hmin : ∀ w ∈ W, ‖ustar - q‖ ≤ ‖ustar + w - q‖) {w : E} (hw : w ∈ W) :
    inner ℝ (q - ustar) w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact inner_zero_right _
  have key : ∀ t : ℝ, 0 ≤ 2 * (t * inner ℝ (ustar - q) w) + t ^ 2 * ‖w‖ ^ 2 := fun t => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hmin (t • w) (W.smul_mem t hw)) 2
    rw [show ustar + t • w - q = (ustar - q) + t • w by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    linarith
  have hb : 0 < ‖w‖ ^ 2 := by positivity
  rw [← neg_sub, inner_neg_left, neg_eq_zero]
  generalize inner ℝ (ustar - q) w = a at key ⊢
  generalize ‖w‖ ^ 2 = b at key hb
  have htb : -a / b * b = -a := div_mul_cancel₀ _ hb.ne'
  generalize -a / b = t at htb
  have e1 : t ^ 2 * b = -(t * a) := by rw [sq, mul_assoc, htb]; ring
  have e2 : t * a * b = -a ^ 2 := by rw [mul_right_comm, htb]; ring
  have h1 : 0 ≤ t * a := by linarith [key t]
  have h2 : a ^ 2 ≤ 0 := by linarith [mul_nonneg h1 hb.le]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg a))

/-- Against a minimizer over `ustar + W` with `V i ≤ W`, the local gain is the squared local
projection of the error `u - ustar`. -/
theorem localGain_eq {W : Submodule ℝ E} {i : ι} (hVW : V i ≤ W) {q u ustar : E}
    (hmin : ∀ w ∈ W, ‖ustar - q‖ ≤ ‖ustar + w - q‖) :
    localGain V i q u = ‖(V i).starProjection (u - ustar)‖ ^ 2 := by
  have h0 : (V i).starProjection (q - ustar) = 0 :=
    (V i).starProjection_apply_eq_zero_iff.2 fun x hx => by
      rw [real_inner_comm]; exact inner_residual_eq_zero hmin (hVW hx)
  rw [localGain, show q - u = (q - ustar) - (u - ustar) by abel, map_sub, h0, zero_sub, norm_neg]

/-- Pythagoras against a minimizer over `ustar + W`, for `u - ustar ∈ W`: the excess is the
squared error. -/
theorem excess_eq {W : Submodule ℝ E} {q u ustar : E} (hu : u - ustar ∈ W)
    (hmin : ∀ w ∈ W, ‖ustar - q‖ ≤ ‖ustar + w - q‖) :
    ‖u - q‖ ^ 2 - ‖ustar - q‖ ^ 2 = ‖u - ustar‖ ^ 2 := by
  have h : inner ℝ (u - ustar) (ustar - q) = 0 := by
    rw [real_inner_comm, ← neg_sub q ustar, inner_neg_left, inner_residual_eq_zero hmin hu,
      neg_zero]
  rw [show u - q = (u - ustar) + (ustar - q) by abel, norm_add_sq_real, h]
  ring

/-- Affine form. Let `ustar` minimize `‖· - q‖` over `ustar + W`, let `V i ≤ W` for `i ∈ s`, and
let `u - ustar = ∑ part i` with `part i ∈ V i` and `∑ ‖part i‖² ≤ K ‖u - ustar‖²`. Then the
excess of `u` is its squared error, and that is at most `K` times the sum of its local gains. -/
theorem excess_le_of_stable_decomposition (s : Finset ι) {W : Submodule ℝ E} {q u ustar : E}
    (hVW : ∀ i ∈ s, V i ≤ W) (hmin : ∀ w ∈ W, ‖ustar - q‖ ≤ ‖ustar + w - q‖)
    {part : ι → E} (hmem : ∀ i ∈ s, part i ∈ V i) (hsum : ∑ i ∈ s, part i = u - ustar) {K : ℝ}
    (hK : ∑ i ∈ s, ‖part i‖ ^ 2 ≤ K * ‖u - ustar‖ ^ 2) :
    ‖u - q‖ ^ 2 - ‖ustar - q‖ ^ 2 = ‖u - ustar‖ ^ 2 ∧
      ‖u - ustar‖ ^ 2 ≤ K * ∑ i ∈ s, localGain V i q u := by
  have hu : u - ustar ∈ W := hsum ▸ W.sum_mem fun i hi => hVW i hi (hmem i hi)
  refine ⟨excess_eq hu hmin, ?_⟩
  rw [sum_congr rfl fun i hi => localGain_eq V (hVW i hi) hmin]
  exact norm_sq_le_of_stable_decomposition V s hmem hsum hK

/-- The affine form from a stable decomposition constant `K` of `W`, for a minimizer `ustar`
over `ustar + W`, `V i ≤ W` and `u - ustar ∈ W`. -/
theorem excess_le_of_stableDecomposition (s : Finset ι) {W : Submodule ℝ E} {K : ℝ}
    (hstab : StableDecomposition V s W K) (hVW : ∀ i ∈ s, V i ≤ W) {q u ustar : E}
    (hmin : ∀ w ∈ W, ‖ustar - q‖ ≤ ‖ustar + w - q‖) (hu : u - ustar ∈ W) :
    ‖u - q‖ ^ 2 - ‖ustar - q‖ ^ 2 ≤ K * ∑ i ∈ s, localGain V i q u := by
  obtain ⟨part, hmem, hsum, hK⟩ := hstab _ hu
  obtain ⟨h1, h2⟩ := excess_le_of_stable_decomposition V s hVW hmin hmem hsum hK
  exact h1 ▸ h2

/-- With a stable decomposition constant of `W`, `V i ≤ W` and a minimizer `ustar` over
`ustar + W`, a field of `ustar + W` optimal along every `V i` has the least mismatch. -/
theorem global_of_local (s : Finset ι) {W : Submodule ℝ E} {K : ℝ}
    (hstab : StableDecomposition V s W K) (hVW : ∀ i ∈ s, V i ≤ W) {q u ustar : E}
    (hmin : ∀ w ∈ W, ‖ustar - q‖ ≤ ‖ustar + w - q‖) (hu : u - ustar ∈ W)
    (hloc : ∀ i ∈ s, ∀ v ∈ V i, ‖u - q‖ ≤ ‖u + v - q‖) : ‖u - q‖ = ‖ustar - q‖ := by
  have h := excess_le_of_stableDecomposition V s hstab hVW hmin hu
  rw [sum_eq_zero fun i hi => (localGain_eq_zero_iff V i q u).2 (hloc i hi), mul_zero] at h
  have h1 := excess_eq hu hmin
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖u - ustar‖])

/-! ## The obstruction -/

/-- A nonzero field with every local projection zero is not in `⨆ i ∈ s, V i`. -/
theorem not_mem_iSup_of_projections_zero (s : Finset ι) {w : E} (hw : w ≠ 0)
    (hzero : ∀ i ∈ s, (V i).starProjection w = 0) : w ∉ ⨆ i ∈ s, V i := by
  intro hmem
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum V w).1 hmem
  exact hw (eq_zero_of_decomposition_of_projections_zero V s (part := fun i => (μ i : E))
    (fun i _ => (μ i).2) hμ hzero)

/-- A nonzero `w ∈ W` with every local projection zero rules out every stable decomposition
constant for `W`. -/
theorem not_stableDecomposition (s : Finset ι) {W : Submodule ℝ E} {w : E} (hwW : w ∈ W)
    (hw : w ≠ 0) (hzero : ∀ i ∈ s, (V i).starProjection w = 0) (K : ℝ) :
    ¬ StableDecomposition V s W K := by
  intro h
  obtain ⟨part, hmem, hsum, -⟩ := h w hwW
  exact hw (eq_zero_of_decomposition_of_projections_zero V s hmem hsum hzero)

/-- Local optimality without global optimality. If the residual `q - u` is a nonzero field of `W`
with every local projection zero, `u` is optimal along every `V i` and `u + (q - u)` beats it
strictly over `u + W`. -/
theorem locally_optimal_not_global (s : Finset ι) {W : Submodule ℝ E} {q u : E}
    (hW : q - u ∈ W) (hne : q ≠ u) (hzero : ∀ i ∈ s, (V i).starProjection (q - u) = 0) :
    (∀ i ∈ s, ∀ v ∈ V i, ‖u - q‖ ≤ ‖u + v - q‖) ∧ ∃ w ∈ W, ‖u + w - q‖ < ‖u - q‖ := by
  refine ⟨fun i hi => (localGain_eq_zero_iff V i q u).1 (by rw [localGain, hzero i hi,
    norm_zero, zero_pow two_ne_zero]), q - u, hW, ?_⟩
  rw [show u + (q - u) - q = 0 by abel, norm_zero]
  exact norm_pos_iff.2 (sub_ne_zero.2 hne.symm)

/-! ## The overlap count -/

/-- Bessel. If `V i ⟂ V j` for any two different indices `i ≠ j` of `s`, the local squared
norms sum to at most the global one. The condition is on index pairs, not on distinct subspaces;
see `repeatedLine_one_colour`. -/
theorem sum_projection_sq_le_of_orthogonal (s : Finset ι)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j, inner ℝ x y = 0) (w : E) :
    ∑ i ∈ s, ‖(V i).starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  classical
  set S := ∑ i ∈ s, (V i).starProjection w
  set T := ∑ i ∈ s, ‖(V i).starProjection w‖ ^ 2
  have hwS : inner ℝ w S = T := by
    rw [inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_eq_inner_projection V i w ((V i).starProjection_apply_mem w),
      real_inner_self_eq_norm_sq]
  have hSS : ‖S‖ ^ 2 = T := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i hi => ?_
    rw [inner_sum, sum_eq_single i (fun j hj hji => horth i hi j hj (Ne.symm hji) _
      ((V i).starProjection_apply_mem w) _ ((V j).starProjection_apply_mem w))
      (fun h => absurd hi h), real_inner_self_eq_norm_sq]
  have hcs : T ≤ ‖w‖ * ‖S‖ := hwS ▸ real_inner_le_norm w S
  nlinarith [sq_nonneg (‖w‖ - ‖S‖), mul_nonneg (norm_nonneg w) (norm_nonneg S)]

/-- Overlap count. If every colour used on `s` lies in `colours` and `V i ⟂ V j` for any two
different indices `i ≠ j` of `s` with the same colour, the local squared norms add up to at most
`#colours` times the global one. The condition is on index pairs, not on distinct subspaces; see
`repeatedLine_one_colour`. -/
theorem sum_projection_sq_le_card_colours {κ : Type*} [DecidableEq κ] (s : Finset ι)
    (colour : ι → κ) (colours : Finset κ) (hcol : ∀ i ∈ s, colour i ∈ colours)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → colour i = colour j →
      ∀ x ∈ V i, ∀ y ∈ V j, inner ℝ x y = 0) (w : E) :
    ∑ i ∈ s, ‖(V i).starProjection w‖ ^ 2 ≤ #colours * ‖w‖ ^ 2 := by
  rw [← sum_fiberwise_of_maps_to hcol]
  calc ∑ c ∈ colours, ∑ i ∈ s with colour i = c, ‖(V i).starProjection w‖ ^ 2
      ≤ ∑ _c ∈ colours, ‖w‖ ^ 2 := by
        refine sum_le_sum fun c _ => sum_projection_sq_le_of_orthogonal V _ ?_ w
        intro i hi j hj hij
        rw [mem_filter] at hi hj
        exact horth i hi.1 j hj.1 hij (hi.2.trans hj.2.symm)
    _ = #colours * ‖w‖ ^ 2 := by rw [sum_const, nsmul_eq_mul]

/-- Dual estimate. With `ustar` a minimizer over `ustar + W`, `u - ustar ∈ W`, every `V i ≤ W`,
every colour used on `s` in `colours`, and `V i ⟂ V j` for any two different indices `i ≠ j` of
`s` with the same colour, the local gains sum to at most `#colours` times the excess. -/
theorem sum_localGain_le_card_colours {κ : Type*} [DecidableEq κ] (s : Finset ι)
    {W : Submodule ℝ E} (hVW : ∀ i ∈ s, V i ≤ W) {q u ustar : E}
    (hmin : ∀ w ∈ W, ‖ustar - q‖ ≤ ‖ustar + w - q‖) (hu : u - ustar ∈ W)
    (colour : ι → κ) (colours : Finset κ) (hcol : ∀ i ∈ s, colour i ∈ colours)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → colour i = colour j →
      ∀ x ∈ V i, ∀ y ∈ V j, inner ℝ x y = 0) :
    ∑ i ∈ s, localGain V i q u ≤ #colours * (‖u - q‖ ^ 2 - ‖ustar - q‖ ^ 2) := by
  rw [excess_eq hu hmin, sum_congr rfl fun i hi => localGain_eq V (hVW i hi) hmin]
  exact sum_projection_sq_le_card_colours V s colour colours hcol horth _

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.LocalGlobal
