import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.Matrix

/-! At shift `27/100`, two compressions of the same orthogonal projection agree
eventually on every fixed finite window. The quotient has fifteen fixed orthonormal columns.
Both eliminated blocks equal `(23/100) I`. Coupling the first retained column to the last
eliminated column changes its Schur entry by `9/23` at every order. In eliminated coefficient
coordinates the image of that fixed quotient vector is `(3/10) eₙ`. Both complete
unshifted finite sections have a uniform positive floor of `1/5`.

The families below are Hilbert space controls for the proposed comparison of normalized
Schur complements. The five-cell projector and its trace moments are separate physical inputs. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingSchur

open Filter Topology
open scoped Matrix

noncomputable section

/-- The left summand indexes the retained quotient, the right summand the eliminated modes. -/
abbrev Mode := Fin 15 ⊕ ℕ

/-- Two copies of each mode in a common real Hilbert space. -/
abbrev Ambient := lp (fun _ : Mode × Bool => ℝ) 2

private def axis (a : Mode) (s : Bool) : Ambient := lp.single 2 (a, s) 1

private theorem axis_inner (a b : Mode) (s t : Bool) :
    inner ℝ (axis a s) (axis b t) = if a = b ∧ s = t then 1 else 0 := by
  by_cases h : a = b <;> by_cases k : s = t <;>
    simp [axis, lp.inner_single_left, Prod.ext_iff, h, k]

private def difference (a : Mode) : Ambient := axis a false - axis a true

private abbrev differences := Submodule.span ℝ (Set.range difference)

/-- The fixed detector projects each pair of coordinates onto their common mean. -/
def detector : Submodule ℝ Ambient := differencesᗮ

instance : detector.HasOrthogonalProjection := by
  unfold detector
  infer_instance

private theorem sum_mem_detector (a : Mode) : axis a false + axis a true ∈ detector := by
  apply (Submodule.orthogonal_gc ℝ Ambient _ _).mp ?_ (Submodule.mem_span_singleton_self _)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, rfl⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  simp only [difference, inner_sub_left, inner_add_right, axis_inner]
  by_cases h : b = a <;> simp [h]

private theorem projection_axis (a : Mode) (s : Bool) :
    detector.starProjection (axis a s) = (1 / 2 : ℝ) • (axis a false + axis a true) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (detector.smul_mem _ (sum_mem_detector a))
  have hd : difference a ∈ detectorᗮ :=
    differences.le_orthogonal_orthogonal (Submodule.subset_span ⟨a, rfl⟩)
  cases s
  · convert detectorᗮ.smul_mem (1 / 2 : ℝ) hd using 1
    unfold difference
    module
  · convert detectorᗮ.smul_mem (-1 / 2 : ℝ) hd using 1
    unfold difference
    module

private theorem projected_axis_inner (a b : Mode) (s t : Bool) :
    inner ℝ (detector.starProjection (axis a s)) (axis b t) =
      if a = b then 1 / 2 else 0 := by
  rw [projection_axis, real_inner_smul_left, inner_add_left]
  simp only [axis_inner]
  cases t <;> by_cases h : a = b <;> simp [h]

private def eliminatedColumn (moving : Bool) (n j : ℕ) : Ambient :=
  if moving = true ∧ j = n then
    (3 / 5 : ℝ) • axis (.inl 0) true + (4 / 5 : ℝ) • axis (.inr j) true
  else axis (.inr j) true

private theorem eliminated_pairs (moving : Bool) (n j k : ℕ) :
    inner ℝ (eliminatedColumn moving n j) (eliminatedColumn moving n k) =
      (if j = k then 1 else 0) ∧
    inner ℝ (detector.starProjection (eliminatedColumn moving n j)) (eliminatedColumn moving n k) =
      (if j = k then 1 / 2 else 0) := by
  unfold eliminatedColumn
  split_ifs <;> simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, axis_inner, projected_axis_inner] <;> grind

private theorem cross_mass_entry (moving : Bool) (n j : ℕ) (i : Fin 15) :
    inner ℝ (eliminatedColumn moving n j) (axis (.inl i) false) = 0 := by
  unfold eliminatedColumn
  split_ifs <;> simp [inner_add_left, real_inner_smul_left, axis_inner]

private theorem cross_projection_entry (moving : Bool) (n j : ℕ) (i : Fin 15) :
    inner ℝ (detector.starProjection (eliminatedColumn moving n j)) (axis (.inl i) false) =
      if moving = true ∧ j = n ∧ 0 = i then 3 / 10 else 0 := by
  unfold eliminatedColumn
  split_ifs <;> simp only [map_add, map_smul, inner_add_left, real_inner_smul_left,
    projected_axis_inner] <;> grind

/-- The moving family changes only the last eliminated column in the section `0,…,n`. -/
def column (moving : Bool) (n : ℕ) : Mode → Ambient
  | .inl i => axis (.inl i) false
  | .inr j => eliminatedColumn moving n j

def mass (moving : Bool) (n : ℕ) : Matrix Mode Mode ℝ :=
  fun i j => inner ℝ (column moving n i) (column moving n j)

/-- Compression of the fixed orthogonal projection, shifted in the actual Hilbert mass. -/
def shifted (moving : Bool) (n : ℕ) : Matrix Mode Mode ℝ :=
  fun i j => inner ℝ (detector.starProjection (column moving n i)) (column moving n j) -
    (27 / 100 : ℝ) * mass moving n i j

/-- The full mass Gram is the identity, including the mixed block. -/
theorem mass_entry (moving : Bool) (n : ℕ) (i j : Mode) :
    mass moving n i j = if i = j then 1 else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [mass, column, axis_inner]
    | inr j => simpa [mass, column, real_inner_comm (axis _ _)] using cross_mass_entry moving n j i
  | inr i =>
    cases j with
    | inl j => simpa [mass, column] using cross_mass_entry moving n i j
    | inr j => simpa [mass, column] using (eliminated_pairs moving n i j).1

private theorem column_eventually_eq (moving : ℕ → Bool) (i : Mode) :
    ∀ᶠ n : ℕ in atTop, column (moving n) n i = column false 0 i := by
  cases i with
  | inl i => exact Eventually.of_forall fun _ => rfl
  | inr j =>
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [column, eliminatedColumn, hn.ne]

/-- Every fixed finite window is eventually inside the finite section, and all its pairings
agree exactly with the reference compression. The window can include any quotient coordinates. -/
theorem fixed_window_eventually_exact (moving : ℕ → Bool) (s : Finset Mode) :
    ∀ᶠ n : ℕ in atTop, (∀ j : ℕ, Sum.inr j ∈ s → j ≤ n) ∧
      ∀ i ∈ s, ∀ j ∈ s, shifted (moving n) n i j = shifted false 0 i j := by
  have hcols := (s.eventually_all).2 fun i _ => column_eventually_eq moving i
  have hcut := (s.eventually_all).2 fun i _ => eventually_ge_atTop (i.elim (fun _ => 0) id)
  filter_upwards [hcols, hcut] with n hn hsection
  refine ⟨fun j hj => hsection (.inr j) hj, ?_⟩
  intro i hi j hj
  simp only [shifted, mass, hn i hi, hn j hj]

def retained (G : Matrix Mode Mode ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  G.submatrix Sum.inl Sum.inl

def eliminated (G : Matrix Mode Mode ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  G.submatrix (fun i => .inr i.val) (fun j => .inr j.val)

def cross (G : Matrix Mode Mode ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin 15) ℝ :=
  G.submatrix (fun i => .inr i.val) Sum.inl

/-- The mixed block with retained row indices and eliminated column indices. -/
def upperCross (G : Matrix Mode Mode ℝ) (n : ℕ) : Matrix (Fin 15) (Fin (n + 1)) ℝ :=
  G.submatrix Sum.inl (fun j => .inr j.val)

/-- Exact finite Schur complement using both mixed blocks and a certified invertible
eliminated block. -/
def schur (G : Matrix Mode Mode ℝ) (n : ℕ) (h : IsUnit (eliminated G n).det) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  letI := (eliminated G n).invertibleOfIsUnitDet h
  retained G - upperCross G n * ⅟(eliminated G n) * cross G n

theorem schur_eq (G : Matrix Mode Mode ℝ) (n : ℕ) (h : IsUnit (eliminated G n).det) :
    schur G n h = retained G - upperCross G n * (eliminated G n)⁻¹ * cross G n := rfl

theorem mass_eliminated_isUnit (moving : Bool) (n : ℕ) :
    IsUnit (eliminated (mass moving n) n).det := by
  have he : eliminated (mass moving n) n = 1 := by
    ext i j
    simp [eliminated, mass_entry, Matrix.one_apply, Fin.ext_iff]
  simp [he]

/-- Orthogonal removal of the eliminated modes leaves precisely Euclidean quotient mass. -/
theorem quotient_mass (moving : Bool) (n : ℕ) :
    schur (mass moving n) n (mass_eliminated_isUnit moving n) = 1 := by
  have hc : cross (mass moving n) n = 0 := by
    ext i j
    simp [cross, mass_entry]
  rw [schur_eq, hc, Matrix.mul_zero, sub_zero]
  ext i j
  simp [retained, mass_entry, Matrix.one_apply]

theorem retained_block (moving : Bool) (n : ℕ) :
    retained (shifted moving n) = (23 / 100 : ℝ) • 1 := by
  ext i j
  by_cases h : i = j <;>
    norm_num [retained, shifted, column, projected_axis_inner, mass_entry, Matrix.one_apply, h]

/-- The eliminated inverse even acts by the same scalar at all orders in both families. -/
theorem eliminated_block (moving : Bool) (n : ℕ) :
    eliminated (shifted moving n) n = (23 / 100 : ℝ) • 1 := by
  ext i j
  by_cases h : i.val = j.val <;>
    norm_num [eliminated, shifted, column, (eliminated_pairs moving n _ _).2, mass_entry,
      Matrix.one_apply, Fin.ext_iff, h]

theorem eliminated_inverse (moving : Bool) (n : ℕ) :
    (eliminated (shifted moving n) n)⁻¹ = (100 / 23 : ℝ) • 1 := by
  rw [eliminated_block]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  norm_num

theorem shifted_eliminated_isUnit (moving : Bool) (n : ℕ) :
    IsUnit (eliminated (shifted moving n) n).det := by
  rw [eliminated_block, Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
  positivity

/-- The control families have an invertible eliminated block at every order. -/
abbrev shiftedSchur (moving : Bool) (n : ℕ) : Matrix (Fin 15) (Fin 15) ℝ :=
  schur (shifted moving n) n (shifted_eliminated_isUnit moving n)

private theorem upperCross_shifted (moving : Bool) (n : ℕ) :
    upperCross (shifted moving n) n = (cross (shifted moving n) n)ᵀ := by
  ext i j
  simp only [upperCross, cross, Matrix.submatrix_apply, Matrix.transpose_apply, shifted, mass]
  apply congrArg₂ (· - ·)
  · exact (detector.inner_starProjection_left_eq_right _ _).trans (real_inner_comm _ _)
  · exact congrArg (fun x : ℝ => 27 / 100 * x) (real_inner_comm _ _)

/-- The asymmetric pair has identity diagonal blocks, upper entry three and lower entry
one half at the first retained and eliminated coordinates. -/
def asymmetricExample : Matrix Mode Mode ℝ :=
  1 + Matrix.single (.inl 0) (.inr 0) 3 + Matrix.single (.inr 0) (.inl 0) (1 / 2)

/-- The exact Schur entry is negative. Substituting the transpose of the lower block
would give a positive entry on these same data. -/
theorem asymmetric_schur_control :
    ∃ h : IsUnit (eliminated asymmetricExample 0).det,
      schur asymmetricExample 0 h 0 0 = -1 / 2 ∧
      (retained asymmetricExample - (cross asymmetricExample 0)ᵀ *
        (eliminated asymmetricExample 0)⁻¹ * cross asymmetricExample 0) 0 0 = 3 / 4 := by
  have he : eliminated asymmetricExample 0 = 1 := by
    ext i j
    simp [eliminated, asymmetricExample, Matrix.one_apply, Fin.ext_iff]
  have hne : (Sum.inl 0 : Mode) ≠ Sum.inr 0 := by decide
  refine ⟨by simp [he], ?_⟩
  simp only [schur_eq, he, inv_one, Matrix.mul_one]
  norm_num [retained, upperCross, cross, asymmetricExample, Matrix.mul_apply,
    Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_one, hne, Ne.symm hne]

/-- A zero eliminated block supplies no invertibility witness for an exact Schur call. -/
theorem zero_eliminated_singular (n : ℕ) :
    ¬ IsUnit (eliminated (0 : Matrix Mode Mode ℝ) n).det := by
  change ¬ IsUnit (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det
  rw [Matrix.det_zero inferInstance]
  exact not_isUnit_zero

theorem reference_cross (n : ℕ) : cross (shifted false n) n = 0 := by
  ext j i
  simp [cross, shifted, column, cross_projection_entry, mass_entry]

/-- In the moving family the cross block has one entry of size three tenths. -/
theorem moving_cross (n : ℕ) :
    cross (shifted true n) n = Matrix.single (Fin.last n) 0 (3 / 10 : ℝ) := by
  ext j i
  by_cases hj : j = Fin.last n
  · subst j
    simp [cross, shifted, column, cross_projection_entry, mass_entry, Matrix.single_apply]
  · have hjn : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
    simp [cross, shifted, column, cross_projection_entry, mass_entry, hjn, Ne.symm hj]

/-- The first cross column carries the same nonzero squared Euclidean norm at every order. -/
theorem moving_cross_column_norm_sq (n : ℕ) :
    ∑ j, (cross (shifted true n) n j 0) ^ 2 = 9 / 100 := by
  rw [moving_cross]
  norm_num [Matrix.single_apply, apply_ite]

/-- All retained and eliminated coordinates present at order `n`. -/
abbrev SectionIndex (n : ℕ) := Fin 15 ⊕ Fin (n + 1)

private def sectionMode {n : ℕ} : SectionIndex n → Mode :=
  Sum.elim Sum.inl (fun j => .inr j.val)

/-- The unshifted projection Gram on the complete finite section. -/
def sectionGram (moving : Bool) (n : ℕ) : Matrix (SectionIndex n) (SectionIndex n) ℝ :=
  fun i j => inner ℝ (detector.starProjection (column moving n (sectionMode i)))
    (column moving n (sectionMode j))

private theorem sectionGram_eq (moving : Bool) (n : ℕ) :
    sectionGram moving n = (1 / 2 : ℝ) • 1 +
      Matrix.single (.inl 0) (.inr (Fin.last n)) (if moving then 3 / 10 else 0) +
      Matrix.single (.inr (Fin.last n)) (.inl 0) (if moving then 3 / 10 else 0) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · change inner ℝ (detector.starProjection (axis (.inl i) false)) (axis (.inl j) false) = _
    rw [projected_axis_inner]
    by_cases h : i = j <;> simp [h]
  · change inner ℝ (detector.starProjection (axis (.inl i) false)) (eliminatedColumn moving n j) = _
    rw [detector.inner_starProjection_left_eq_right, real_inner_comm, cross_projection_entry]
    simp [Matrix.single_apply, Fin.ext_iff]
    grind
  · change inner ℝ (detector.starProjection (eliminatedColumn moving n i)) (axis (.inl j) false) = _
    rw [cross_projection_entry]
    simp [Matrix.single_apply, Fin.ext_iff]
    grind
  · change inner ℝ (detector.starProjection (eliminatedColumn moving n i)) (eliminatedColumn moving n j) = _
    rw [(eliminated_pairs moving n _ _).2]
    by_cases h : i.val = j.val <;> simp [Matrix.one_apply, Fin.ext_iff, h]

/-- The projection controls every coefficient vector on the entire finite section. The
normalized mass is Euclidean, and the two active coordinates contribute a nonnegative square. -/
theorem full_section_floor (moving : Bool) (n : ℕ) (w : SectionIndex n → ℝ) :
    (1 / 5 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (sectionGram moving n *ᵥ w) := by
  have hs : w (.inl 0) ^ 2 + w (.inr (Fin.last n)) ^ 2 ≤ w ⬝ᵥ w := by
    simpa only [dotProduct, ← sq] using
      (Finset.add_le_sum (s := Finset.univ) (f := fun i => w i ^ 2) (fun i _ => sq_nonneg (w i))
        (show Sum.inl 0 ∈ Finset.univ by simp)
        (show Sum.inr (Fin.last n) ∈ Finset.univ by simp) (by simp))
  rw [sectionGram_eq]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq,
    dotProduct_add, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
  cases moving <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    nlinarith [sq_nonneg (w (.inl 0) + w (.inr (Fin.last n))),
      sq_nonneg (w (.inl 0)), sq_nonneg (w (.inr (Fin.last n)))]

theorem reference_schur (n : ℕ) : shiftedSchur false n = (23 / 100 : ℝ) • 1 := by
  simp [shiftedSchur, schur_eq, reference_cross, retained_block]

theorem moving_schur (n : ℕ) :
    shiftedSchur true n =
      (23 / 100 : ℝ) • 1 - Matrix.single 0 0 (9 / 23 : ℝ) := by
  rw [shiftedSchur, schur_eq, retained_block, upperCross_shifted, moving_cross,
    Matrix.transpose_single, eliminated_inverse, Matrix.single_mul_mul_single]
  norm_num

/-- The normalized reference Schur is positive definite. The traveling correction puts the
first diagonal entry of the moving Schur strictly below zero at every order. -/
theorem opposite_verdicts (n : ℕ) :
    (shiftedSchur false n).PosDef ∧
      shiftedSchur true n 0 0 = -371 / 2300 ∧
      ¬ (shiftedSchur true n).PosSemidef := by
  have he : shiftedSchur true n 0 0 = -371 / 2300 := by
    rw [moving_schur]
    norm_num
  refine ⟨reference_schur n ▸ Matrix.PosDef.one.smul (by norm_num), he, ?_⟩
  intro h
  have hd := h.diag_nonneg (i := 0)
  rw [he] at hd
  norm_num at hd

/-- Alternating the two compressions retains eventual exactness on every fixed window and
produces a single family whose normalized Schur matrices have no limit. -/
theorem alternating_schur_no_limit :
    ¬ ∃ S : Matrix (Fin 15) (Fin 15) ℝ,
      Tendsto (fun n => shiftedSchur (decide (n % 2 = 1)) n) atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have hentry := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hS 0) 0
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  have he : S 0 0 = (23 / 100 : ℝ) :=
    tendsto_nhds_unique_of_eventuallyEq (hentry.comp heven) tendsto_const_nhds <|
      Eventually.of_forall fun n => by simp [Function.comp_apply, reference_schur]
  have ho : S 0 0 = (-371 / 2300 : ℝ) :=
    tendsto_nhds_unique_of_eventuallyEq (hentry.comp ((tendsto_add_atTop_nat 1).comp heven))
      tendsto_const_nhds <| Eventually.of_forall fun n => by
        simpa [Function.comp_apply, Nat.add_mod] using (opposite_verdicts (2 * n + 1)).2.1
  linarith

section Recovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform coercivity converts the equation residual of a trial inverse image into a
norm error on the eliminated space. Both output norms use the same ambient Hilbert space. -/
theorem inverse_image_error {U : Submodule ℝ E} (A : U →ₗ[ℝ] E) {a : ℝ} (ha : 0 < a)
    (hA : ∀ u : U, a * ‖(u : E)‖ ^ 2 ≤ inner ℝ (A u) (u : E)) (x z : U) :
    ‖(x : E) - (z : E)‖ ≤ ‖A x - A z‖ / a := by
  have h := hA (x - z)
  change a * ‖(x : E) - (z : E)‖ ^ 2 ≤ inner ℝ (A (x - z)) ((x : E) - (z : E)) at h
  rw [map_sub] at h
  have hbound := h.trans (real_inner_le_norm _ _)
  by_cases hz : (x : E) - (z : E) = 0
  · rw [hz, norm_zero]
    exact div_nonneg (norm_nonneg _) ha.le
  · apply (le_div_iff₀ ha).2
    exact le_of_mul_le_mul_right (by linarith only [hbound]) (norm_pos_iff.mpr hz)

/-- Pair each upper mixed-block row representer with a supplied response column in the
common mass inner product. The lower mixed block supplies the right-hand sides of the
response equations in `schur_eq_responseSchur_of_solve`. -/
def responseSchur {ι : Type*} (D : Matrix ι ι ℝ) (upperRows responseColumns : ι → E) :
    Matrix ι ι ℝ :=
  fun i j => D i j - inner ℝ (upperRows i) (responseColumns j)

/-- In standard Euclidean coordinates the pairing contracts the eliminated index of
an upper row with the same index of a response column. -/
theorem responseSchur_matrix {ι κ : Type*} [Fintype κ] (D : Matrix ι ι ℝ)
    (upper : Matrix ι κ ℝ) (X : Matrix κ ι ℝ) :
    responseSchur D (fun i => WithLp.toLp 2 (upper.row i)) (fun j => WithLp.toLp 2 (X.col j)) =
      D - upper * X := by
  ext i j
  simp [responseSchur, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, dotProduct, mul_comm]

/-- A solve against every lower mixed-block column certifies the Euclidean response formula
for the exact Schur complement. The upper mixed-block rows enter the pairing independently. -/
theorem schur_eq_responseSchur_of_solve (G : Matrix Mode Mode ℝ) (n : ℕ)
    (h : IsUnit (eliminated G n).det) (X : Matrix (Fin (n + 1)) (Fin 15) ℝ)
    (hsolve : eliminated G n * X = cross G n) :
    schur G n h = responseSchur (retained G)
      (fun i => WithLp.toLp 2 ((upperCross G n).row i)) (fun j => WithLp.toLp 2 (X.col j)) := by
  rw [schur_eq, responseSchur_matrix, Matrix.mul_assoc, ← hsolve,
    (eliminated G n).nonsing_inv_mul_cancel_left X h]

/-- The exact inverse responses are the Euclidean columns of the eliminated inverse times
the lower mixed block. -/
theorem schur_eq_responseSchur (G : Matrix Mode Mode ℝ) (n : ℕ)
    (h : IsUnit (eliminated G n).det) :
    schur G n h = responseSchur (retained G) (fun i => WithLp.toLp 2 ((upperCross G n).row i))
      (fun j => WithLp.toLp 2 (((eliminated G n)⁻¹ * cross G n).col j)) :=
  schur_eq_responseSchur_of_solve G n h _ ((eliminated G n).mul_nonsing_inv_cancel_left _ h)

/-- Self-adjointness of the shifted projection Gram identifies its upper row representers
with the corresponding lower columns in the Euclidean mass coordinates. -/
theorem shifted_upper_row_eq_lower_column (moving : Bool) (n : ℕ) (i : Fin 15) :
    WithLp.toLp 2 ((upperCross (shifted moving n) n).row i) =
      WithLp.toLp 2 ((cross (shifted moving n) n).col i) := by
  rw [upperCross_shifted]
  rfl

/-- On the asymmetric example the upper row yields the exact negative response entry.
Pairing the lower column with the same inverse response gives the positive surrogate. -/
theorem asymmetric_response_control :
    let D := retained asymmetricExample
    let upper := upperCross asymmetricExample 0
    let lower := cross asymmetricExample 0
    let X := (eliminated asymmetricExample 0)⁻¹ * lower
    responseSchur D (fun i => WithLp.toLp 2 (upper.row i)) (fun j => WithLp.toLp 2 (X.col j))
        0 0 = -1 / 2 ∧
      responseSchur D (fun i => WithLp.toLp 2 (lower.col i)) (fun j => WithLp.toLp 2 (X.col j))
        0 0 = 3 / 4 := by
  dsimp only
  obtain ⟨h, hexact, hsurrogate⟩ := asymmetric_schur_control
  constructor
  · rwa [← schur_eq_responseSchur asymmetricExample 0 h]
  · have hrow (i : Fin 15) : (cross asymmetricExample 0).col i =
        (cross asymmetricExample 0)ᵀ.row i := rfl
    rw [show (fun i => WithLp.toLp 2 ((cross asymmetricExample 0).col i)) =
      (fun i => WithLp.toLp 2 ((cross asymmetricExample 0)ᵀ.row i)) from funext fun i =>
        congrArg (WithLp.toLp 2) (hrow i), responseSchur_matrix]
    simpa only [Matrix.mul_assoc] using hsurrogate

/-- If the upper row representers converge in norm and candidate inverse images for the
lower columns converge with vanishing equation residuals, the solved response matrices
converge. The eliminated subspaces may vary. On a fixed fifteen-dimensional quotient the
matrix topology is the usual finite-dimensional topology. -/
theorem schur_tendsto_of_inverse_image_recovery {ι : Type*}
    (U : ℕ → Submodule ℝ E) (A : ∀ n, U n →ₗ[ℝ] E)
    (upperRows lowerColumns : ℕ → ι → E) (x z : ∀ n, ι → U n) (upperLim zLim : ι → E)
    (D : ℕ → Matrix ι ι ℝ) (dLim : Matrix ι ι ℝ) {a : ℝ} (ha : 0 < a)
    (hA : ∀ n (u : U n), a * ‖(u : E)‖ ^ 2 ≤ inner ℝ (A n u) (u : E))
    (hsolve : ∀ n j, A n (x n j) = lowerColumns n j)
    (hD : ∀ i j, Tendsto (fun n => D n i j) atTop (𝓝 (dLim i j)))
    (hrows : ∀ i, Tendsto (fun n => upperRows n i) atTop (𝓝 (upperLim i)))
    (hz : ∀ j, Tendsto (fun n => (z n j : E)) atTop (𝓝 (zLim j)))
    (hr : ∀ j, Tendsto (fun n => lowerColumns n j - A n (z n j)) atTop (𝓝 0)) :
    Tendsto (fun n => responseSchur (D n) (upperRows n) (fun j => (x n j : E))) atTop
      (𝓝 (responseSchur dLim upperLim zLim)) := by
  have hx (i : ι) : Tendsto (fun n => (x n i : E)) atTop (𝓝 (zLim i)) := by
    have herr : Tendsto (fun n => (x n i : E) - (z n i : E)) atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun n => ‖lowerColumns n i - A n (z n i)‖ / a) (fun n => ?_) ?_
      · simpa only [hsolve] using inverse_image_error (A n) ha (hA n) (x n i) (z n i)
      · simpa only [norm_zero, zero_div] using (hr i).norm.div_const a
    simpa only [sub_add_cancel, zero_add] using herr.add (hz i)
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hD i j).sub ((hrows i).inner (hx j))

end Recovery

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingSchur
