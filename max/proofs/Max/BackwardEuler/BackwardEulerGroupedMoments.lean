import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact correction of grouped moment laws

The true moment vectors of the submitted groups are close, coordinate by
coordinate, to the vertices of a specified simplex. Its perturbed difference
matrix gives the unique exact barycentric weights. The estimates are algebraic
over an ordered field, so rational input also gives a rational inverse formula.
-/

namespace Max.BackwardEulerGroupedMoments

open Matrix

set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}

/-- Group zero is translated by minus the all-ones vector times `r`.
Each successor group is translated along its own coordinate. -/
def nominalVertex (a : Fin m → K) (r : K) : Fin (m + 1) → Fin m → K :=
  Fin.cons (fun i => a i - r) (fun j i => a i + if j = i then r else 0)

/-- A box contains every coordinate of the true moment vectors `z`. -/
structure GroupBox (a : Fin m → K) (z : Fin (m + 1) → Fin m → K) (r ε : K) : Prop where
  dim_pos : 0 < m
  radius_pos : 0 < r
  error_nonneg : 0 ≤ ε
  precision : ε ≤ r / (32 * (m : K) * ((m : K) + 1))
  coordinates : ∀ k i, |z k i - nominalVertex a r k i| ≤ ε

/-- True differences with the anchor group, divided by the nominal radius. -/
def differenceMatrix (z : Fin (m + 1) → Fin m → K) (r : K) : Matrix (Fin m) (Fin m) K :=
  fun i j => (z j.succ i - z 0 i) / r

/-- The inverse formula for the weights of groups indexed by successors. -/
def columnWeights (z : Fin (m + 1) → Fin m → K) (r : K) (y : Fin m → K) : Fin m → K :=
  (differenceMatrix z r)⁻¹ *ᵥ (fun i => (y i - z 0 i) / r)

/-- The anchor receives the remaining mass after the inverse correction. -/
def correctedWeight (z : Fin (m + 1) → Fin m → K) (r : K) (y : Fin m → K) : Fin (m + 1) → K :=
  Fin.cons (1 - ∑ j, columnWeights z r y j) (columnWeights z r y)

private theorem abs_sub_bound (u v : K) : |u - v| ≤ |u| + |v| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)

private theorem abs_sum_bound {N : Type*} [Fintype N] (x : N → K) {d : K}
    (hx : ∀ i, |x i| ≤ d) : |∑ i, x i| ≤ (Fintype.card N : K) * d := by
  calc
    _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : N, d := Finset.sum_le_sum fun i _ => hx i
    _ = _ := by simp [nsmul_eq_mul]

private def nominalEntry (i j : Fin m) : K := (if j = i then 1 else 0) + 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem nominal_action (x : Fin m → K) (i : Fin m) :
    ∑ j, nominalEntry (K := K) i j * x j = x i + ∑ j, x j := by
  simp [nominalEntry, add_mul, Finset.sum_add_distrib, ite_mul]

/-- Inverting the nominal map `x ↦ x + (∑ j, x j) 1` costs at most two
in the coordinate maximum norm. -/
private theorem nominal_bound (x : Fin m → K) {d : K} (hd : 0 ≤ d)
    (hx : ∀ i, |x i + ∑ j, x j| ≤ d) (i : Fin m) : |x i| ≤ 2 * d := by
  let s := ∑ j, x j
  have total : ∑ j, (x j + s) = ((m : K) + 1) * s := by
    rw [Finset.sum_add_distrib]
    change s + ∑ _ : Fin m, s = _
    simp [nsmul_eq_mul]
    ring
  have hs := abs_sum_bound (fun j => x j + s) hx
  rw [total, abs_mul, abs_of_pos (by positivity : 0 < (m : K) + 1), Fintype.card_fin] at hs
  have sum_bound : |s| ≤ d := (mul_le_mul_iff_of_pos_left (by positivity : 0 < (m : K) + 1)).1
    (hs.trans (by nlinarith only [hd]))
  calc
    |x i| = |(x i + s) - s| := by rw [add_sub_cancel_right]
    _ ≤ |x i + s| + |s| := abs_sub_bound _ _
    _ ≤ 2 * d := by linarith only [hx i, sum_bound]

variable {a : Fin m → K} {z : Fin (m + 1) → Fin m → K} {r ε : K}

private theorem GroupBox.entry_bound (B : GroupBox a z r ε) (i j : Fin m) :
    |differenceMatrix z r i j - nominalEntry (K := K) i j| ≤ 2 * ε / r := by
  have diff : differenceMatrix z r i j - nominalEntry (K := K) i j =
      ((z j.succ i - nominalVertex a r j.succ i) - (z 0 i - nominalVertex a r 0 i)) / r := by
    simp only [differenceMatrix, nominalVertex, Fin.cons_succ, Fin.cons_zero, nominalEntry]
    split <;> field_simp [B.radius_pos.ne'] <;> ring
  rw [diff, abs_div, abs_of_pos B.radius_pos]
  apply (div_le_div_iff_of_pos_right B.radius_pos).2
  exact (abs_sub_bound _ _).trans (by linarith only [B.coordinates j.succ i, B.coordinates 0 i])

private theorem GroupBox.row_error_small (B : GroupBox a z r ε) :
    (m : K) * (2 * ε / r) ≤ 1 / 4 := by
  have hm : (0 : K) < m := Nat.cast_pos.mpr B.dim_pos
  have h := (le_div_iff₀ (by positivity : 0 < 32 * (m : K) * ((m : K) + 1))).1 B.precision
  rw [← mul_div_assoc, div_le_iff₀ B.radius_pos]
  nlinarith only [h, mul_nonneg (mul_nonneg hm.le B.error_nonneg)
    (by linarith only [hm] : 0 ≤ 32 * ((m : K) + 1) - 8)]

/-- A residual enclosed coordinatewise by `d` bounds each solution coordinate
by `4d`. The argument applies before invertibility is known. -/
theorem GroupBox.solution_bound (B : GroupBox a z r ε) (x : Fin m → K) {d : K}
    (hd : 0 ≤ d) (hAx : ∀ i, |((differenceMatrix z r) *ᵥ x) i| ≤ d) (i : Fin m) :
    |x i| ≤ 4 * d := by
  letI : Nonempty (Fin m) := ⟨⟨0, B.dim_pos⟩⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  let M := |x p|
  have hM (j : Fin m) : |x j| ≤ M := hp j (Finset.mem_univ _)
  let e := 2 * ε / r
  have he : 0 ≤ e := div_nonneg (by linarith only [B.error_nonneg]) B.radius_pos.le
  have hd' : 0 ≤ d + (m : K) * e * M :=
    add_nonneg hd (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he) (abs_nonneg _))
  have action (u : Fin m) : |x u + ∑ j, x j| ≤ d + (m : K) * e * M := by
    let err (j : Fin m) := (nominalEntry (K := K) u j - differenceMatrix z r u j) * x j
    have decomp : x u + ∑ j, x j = ((differenceMatrix z r) *ᵥ x) u + ∑ j, err j := by
      rw [← nominal_action, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [err]
      ring
    have hsum := abs_sum_bound err (d := e * M) (fun j => by
      rw [show err j = _ from rfl, abs_mul, abs_sub_comm]
      exact mul_le_mul (B.entry_bound u j) (hM j) (abs_nonneg _) he)
    rw [decomp]
    exact (abs_add_le _ _).trans (add_le_add (hAx u) (by
      simpa only [Fintype.card_fin, mul_assoc] using hsum))
  have max_bound := nominal_bound x hd' action p
  have small := mul_le_mul_of_nonneg_right B.row_error_small (abs_nonneg (x p))
  change (m : K) * e * M ≤ (1 / 4) * M at small
  change M ≤ 2 * (d + (m : K) * e * M) at max_bound
  exact (hM i).trans (by linarith only [max_bound, small])

theorem GroupBox.det_ne_zero (B : GroupBox a z r ε) : (differenceMatrix z r).det ≠ 0 := by
  intro hs
  obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  apply hx
  funext i
  apply abs_nonpos_iff.mp
  simpa only [mul_zero] using B.solution_bound x (d := 0) le_rfl (by simp [hzero]) i

private theorem GroupBox.column_equations (B : GroupBox a z r ε) (y : Fin m → K) :
    differenceMatrix z r *ᵥ columnWeights z r y = (fun i => (y i - z 0 i) / r) := by
  rw [columnWeights, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 B.det_ne_zero),
    Matrix.one_mulVec]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem barycentric_expansion (hr : r ≠ 0) (p : Fin m → K) (i : Fin m) :
    (∑ k, Fin.cons (α := fun _ : Fin (m + 1) => K) (1 - ∑ j, p j) p k * z k i) =
      z 0 i + r * ((differenceMatrix z r) *ᵥ p) i := by
  have diff : r * ((differenceMatrix z r) *ᵥ p) i =
      (∑ j, p j * z j.succ i) - (∑ j, p j) * z 0 i := by
    simp only [Matrix.mulVec, dotProduct, differenceMatrix, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hr]
  rw [Fin.sum_univ_succ, Fin.cons_zero, diff]
  simp only [Fin.cons_succ]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem extend_of_mass (w : Fin (m + 1) → K) (mass : ∑ k, w k = 1) :
    Fin.cons (1 - ∑ j : Fin m, w j.succ) (fun j : Fin m => w j.succ) = w := by
  funext k
  refine Fin.cases ?_ (fun _ => rfl) k
  rw [Fin.cons_zero, eq_comm, eq_sub_iff_add_eq]
  simpa only [Fin.sum_univ_succ] using mass

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem correctedWeight_sum (z : Fin (m + 1) → Fin m → K) (r : K) (y : Fin m → K) :
    ∑ k, correctedWeight z r y k = 1 := by
  simp only [correctedWeight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]

theorem GroupBox.corrected_moments (B : GroupBox a z r ε) (y : Fin m → K) (i : Fin m) :
    ∑ k, correctedWeight z r y k * z k i = y i := by
  rw [correctedWeight, barycentric_expansion B.radius_pos.ne', B.column_equations]
  field_simp [B.radius_pos.ne']
  ring

/-- Among all normalized weight vectors the inverse formula is the unique one
that gives the requested target. This equality also holds outside the positive box. -/
theorem GroupBox.corrected_unique (B : GroupBox a z r ε) (y : Fin m → K) (w : Fin (m + 1) → K)
    (mass : ∑ k, w k = 1) (moments : ∀ i, ∑ k, w k * z k i = y i) :
    w = correctedWeight z r y := by
  let p := fun j : Fin m => w j.succ
  have rhs : differenceMatrix z r *ᵥ p = (fun i => (y i - z 0 i) / r) := by
    funext i
    have eq := barycentric_expansion (z := z) B.radius_pos.ne' p i
    change (∑ k, Fin.cons (α := fun _ : Fin (m + 1) => K) (1 - ∑ j : Fin m, w j.succ)
      (fun j : Fin m => w j.succ) k * z k i) = _ at eq
    rw [extend_of_mass w mass, moments i] at eq
    apply (eq_div_iff B.radius_pos.ne').2
    linarith only [eq]
  have tail : p = columnWeights z r y := by
    rw [columnWeights, ← rhs, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 B.det_ne_zero), Matrix.one_mulVec]
  calc
    w = Fin.cons (1 - ∑ j, p j) p := (extend_of_mass w mass).symm
    _ = correctedWeight z r y := by rw [tail]; rfl

/-- Trial barycentric mass of each nominal group. -/
def uniformWeight (K : Type*) [Field K] (m : ℕ) : K := 1 / ((m : K) + 1)

private theorem uniform_anchor : 1 - ∑ _ : Fin m, uniformWeight K m = uniformWeight K m := by
  have hm : 0 < (m : K) + 1 := by positivity
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm.ne']
  ring

private theorem uniform_extend (k : Fin (m + 1)) :
    Fin.cons (α := fun _ : Fin (m + 1) => K) (1 - ∑ _ : Fin m, uniformWeight K m)
      (fun _ => uniformWeight K m) k =
      uniformWeight K m :=
  Fin.cases uniform_anchor (fun _ => rfl) k

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem nominal_sum (a : Fin m → K) (r : K) (i : Fin m) :
    ∑ k, nominalVertex a r k i = ((m : K) + 1) * a i := by
  rw [Fin.sum_univ_succ]
  simp [nominalVertex, Finset.sum_add_distrib, nsmul_eq_mul]
  ring

private def centroid (z : Fin (m + 1) → Fin m → K) (i : Fin m) : K :=
  uniformWeight K m * ∑ k, z k i

private theorem GroupBox.centroid_bound (B : GroupBox a z r ε) (i : Fin m) :
    |centroid z i - a i| ≤ ε := by
  have hp : 0 < (m : K) + 1 := by positivity
  have hu : 0 ≤ uniformWeight K m := div_nonneg zero_le_one hp.le
  have cancel : uniformWeight K m * ((m : K) + 1) = 1 := div_mul_cancel₀ _ hp.ne'
  have eq : centroid z i - a i =
      uniformWeight K m * ∑ k, (z k i - nominalVertex a r k i) := by
    rw [centroid, Finset.sum_sub_distrib, nominal_sum, mul_sub, ← mul_assoc, cancel, one_mul]
  rw [eq, abs_mul, abs_of_nonneg hu]
  have sum := abs_sum_bound (fun k => z k i - nominalVertex a r k i) (fun k => B.coordinates k i)
  rw [Fintype.card_fin, Nat.cast_add_one] at sum
  calc
    _ ≤ uniformWeight K m * (((m : K) + 1) * ε) := mul_le_mul_of_nonneg_left sum hu
    _ = _ := by rw [← mul_assoc, cancel, one_mul]

/-- At distance `δ` from the nominal centroid each successor weight changes by
at most `4(δ+ε)/r`. The anchor changes by at most `m` times that amount. -/
theorem GroupBox.correction_bounds (B : GroupBox a z r ε) (y : Fin m → K)
    {δ : K} (hδ : 0 ≤ δ) (hy : ∀ i, |y i - a i| ≤ δ) :
    (∀ j : Fin m, |correctedWeight z r y j.succ - uniformWeight K m| ≤ 4 * ((δ + ε) / r)) ∧
      |correctedWeight z r y 0 - uniformWeight K m| ≤ (m : K) * (4 * ((δ + ε) / r)) := by
  let trial : Fin m → K := fun _ => uniformWeight K m
  have diff (i : Fin m) : ((differenceMatrix z r) *ᵥ (columnWeights z r y - trial)) i =
      (y i - centroid z i) / r := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, B.column_equations]
    have bary := barycentric_expansion (z := z) B.radius_pos.ne' trial i
    simp only [trial, uniform_extend, ← Finset.mul_sum] at bary
    change centroid z i = z 0 i + r * ((differenceMatrix z r) *ᵥ trial) i at bary
    field_simp [B.radius_pos.ne']
    linarith only [bary]
  have residual (i : Fin m) :
      |((differenceMatrix z r) *ᵥ (columnWeights z r y - trial)) i| ≤ (δ + ε) / r := by
    rw [diff, abs_div, abs_of_pos B.radius_pos]
    apply (div_le_div_iff_of_pos_right B.radius_pos).2
    calc
      |y i - centroid z i| = |(y i - a i) - (centroid z i - a i)| := by congr 1; ring
      _ ≤ _ := (abs_sub_bound _ _).trans (add_le_add (hy i) (B.centroid_bound i))
  have col (j : Fin m) : |columnWeights z r y j - uniformWeight K m| ≤ 4 * ((δ + ε) / r) :=
    B.solution_bound _ (div_nonneg (add_nonneg hδ B.error_nonneg) B.radius_pos.le) residual j
  refine ⟨col, ?_⟩
  have anchor : correctedWeight z r y 0 - uniformWeight K m =
      -∑ j, (columnWeights z r y j - uniformWeight K m) := by
    rw [correctedWeight, Fin.cons_zero, Finset.sum_sub_distrib]
    linarith only [uniform_anchor (K := K) (m := m)]
  rw [anchor, abs_neg]
  simpa only [Fintype.card_fin] using abs_sum_bound _ col

private theorem weights_pos_of_anchor_distance {w : Fin (m + 1) → K} {d : K}
    (hm : (1 : K) ≤ m) (hd : 0 ≤ d) (mass : ∑ k, w k = 1)
    (near : ∀ i : Fin m, |w i.succ - w 0| ≤ d) (small : (2 * (m : K) - 1) * d < 1) :
    ∀ k, 0 < w k := by
  rw [Fin.sum_univ_succ] at mass
  have sum_le {cap : K} (h : ∀ i : Fin m, w i.succ ≤ cap) :
      ∑ i : Fin m, w i.succ ≤ (m : K) * cap := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · by_contra! anchor
    have upper := sum_le (cap := d) fun i => by linarith [(abs_le.mp (near i)).2]
    have scale := mul_le_mul_of_nonneg_right (show (m : K) ≤ 2 * (m : K) - 1 by linarith) hd
    linarith only [upper, scale, small, anchor, mass]
  · by_contra! successor
    have anchor : w 0 ≤ d := by linarith [(abs_le.mp (near j)).1]
    have upper : ∑ i : Fin m, w i.succ ≤ (m : K) * (2 * d) - 2 * d := by
      calc
        _ ≤ ∑ i : Fin m, (2 * d - if i = j then 2 * d else 0) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hij : i = j
          · simpa [hij] using successor
          · simp only [hij, if_false, sub_zero]
            linarith [(abs_le.mp (near i)).2]
        _ = _ := by simp [Finset.sum_sub_distrib, nsmul_eq_mul]
    linarith only [upper, small, anchor, mass]

/-- The pilot tolerance also certifies the larger closed coordinate box of
radius r/(2m). Its exact inverse weights are strictly positive. -/
theorem GroupBox.exact_correction_of_margin (B : GroupBox a z r ε) (y : Fin m → K)
    (hy : ∀ i, |y i - a i| ≤ r / (2 * (m : K))) :
    (∀ k, 0 < correctedWeight z r y k) ∧ (∑ k, correctedWeight z r y k = 1) ∧
      ∀ i, ∑ k, correctedWeight z r y k * z k i = y i := by
  let δ := r / (2 * (m : K))
  let w := correctedWeight z r y
  have hm : (1 : K) ≤ m := by exact_mod_cast B.dim_pos
  have hm' : 0 < 2 * (m : K) := by linarith
  have hδ : 0 ≤ δ := div_nonneg B.radius_pos.le hm'.le
  have hδscale : δ * (2 * (m : K)) = r := div_mul_cancel₀ _ hm'.ne'
  have hε := (le_div_iff₀ (by positivity : 0 < 32 * (m : K) * ((m : K) + 1))).mp B.precision
  have mass : ∑ k, w k = 1 := correctedWeight_sum z r y
  have moments (i : Fin m) : ∑ k, w k * z k i = y i := B.corrected_moments y i
  obtain ⟨col, anchor⟩ := B.correction_bounds y hδ hy
  let d := 4 * ((δ + ε) / r)
  have norm_le : ∑ k, |w k| ≤ 6 := by
    have abs_le_of_dev {v d' : K} (h : |v - uniformWeight K m| ≤ d') :
        |v| ≤ uniformWeight K m + d' := by
      have hu : 0 ≤ uniformWeight K m := by unfold uniformWeight; positivity
      rcases abs_le.mp h with ⟨lo, hi⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have uniform : ((m : K) + 1) * uniformWeight K m = 1 := by
      rw [uniformWeight, mul_one_div_cancel (by positivity : (m : K) + 1 ≠ 0)]
    have budget : 8 * (m : K) * (δ + ε) ≤ 5 * r := by
      nlinarith only [hε, hδscale, B.radius_pos, mul_nonneg (sq_nonneg (m : K)) B.error_nonneg]
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ (uniformWeight K m + (m : K) * d) + ∑ _ : Fin m, (uniformWeight K m + d) :=
        add_le_add (abs_le_of_dev anchor) (Finset.sum_le_sum fun i _ => abs_le_of_dev (col i))
      _ = 1 + 8 * (m : K) * (δ + ε) / r := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
        linear_combination uniform
      _ ≤ 6 := by linarith [(div_le_iff₀ B.radius_pos).mpr budget]
  have nominal (i : Fin m) :
      ∑ k, w k * nominalVertex a r k i = a i + r * (w i.succ - w 0) := by
    have mass' := mass
    rw [Fin.sum_univ_succ] at mass' ⊢
    simp only [nominalVertex, Fin.cons_zero, Fin.cons_succ, mul_add, mul_sub,
      Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination a i * mass'
  let t := (δ + 6 * ε) / r
  have ht : 0 ≤ t :=
    div_nonneg (add_nonneg hδ (mul_nonneg (by norm_num) B.error_nonneg)) B.radius_pos.le
  have near (i : Fin m) : |w i.succ - w 0| ≤ t := by
    let e := ∑ k, w k * (z k i - nominalVertex a r k i)
    have eq : r * (w i.succ - w 0) = (y i - a i) - e := by
      simp only [e, mul_sub, Finset.sum_sub_distrib, moments i, nominal i]
      ring
    have err : |e| ≤ 6 * ε := by
      calc
        _ ≤ ∑ k, |w k| * |z k i - nominalVertex a r k i| := by
          simpa only [e, abs_mul] using Finset.abs_sum_le_sum_abs
            (fun k => w k * (z k i - nominalVertex a r k i)) Finset.univ
        _ ≤ ∑ k, |w k| * ε := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (B.coordinates k i) (abs_nonneg _)
        _ ≤ 6 * ε := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right norm_le B.error_nonneg
    apply (le_div_iff₀ B.radius_pos).2
    rw [mul_comm, ← abs_of_pos B.radius_pos, ← abs_mul, eq]
    exact (abs_sub_bound _ _).trans (add_le_add (hy i) err)
  have small : (2 * (m : K) - 1) * t < 1 := by
    dsimp only [t]
    rw [← mul_div_assoc, div_lt_one B.radius_pos]
    apply (mul_lt_mul_iff_of_pos_right hm').mp
    have cap : ((2 * (m : K) - 1) * 6 * (2 * (m : K))) * ε ≤ (3 / 4) * r := by
      calc
        _ ≤ ((3 / 4) * (32 * (m : K) * ((m : K) + 1))) * ε := by
          apply mul_le_mul_of_nonneg_right _ B.error_nonneg
          nlinarith only [hm]
        _ ≤ (3 / 4) * r := by
          rw [mul_assoc, mul_comm (32 * (m : K) * ((m : K) + 1)) ε]
          exact mul_le_mul_of_nonneg_left hε (by norm_num)
    calc
      _ = (2 * (m : K) - 1) * r + ((2 * (m : K) - 1) * 6 * (2 * (m : K))) * ε := by
        rw [← hδscale]
        ring
      _ ≤ (2 * (m : K) - 1) * r + (3 / 4) * r := add_le_add le_rfl cap
      _ < r * (2 * (m : K)) := by nlinarith only [B.radius_pos]
  exact ⟨weights_pos_of_anchor_distance hm ht mass near small, mass, moments⟩

/-- The same checked pilot box certifies membership throughout the larger box. -/
theorem GroupBox.mem_convexHull_of_margin (B : GroupBox a z r ε) (y : Fin m → K)
    (hy : ∀ i, |y i - a i| ≤ r / (2 * (m : K))) : y ∈ convexHull K (Set.range z) := by
  obtain ⟨pos, mass, row⟩ := B.exact_correction_of_margin y hy
  apply mem_convexHull_of_exists_fintype (correctedWeight z r y) z (fun k => (pos k).le) mass
    (fun k => Set.mem_range_self k)
  funext i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using row i

private theorem GroupBox.error_le_margin (B : GroupBox a z r ε) :
    ε ≤ r / (2 * (m : K)) := by
  have hm : (0 : K) < m := Nat.cast_pos.mpr B.dim_pos
  have hε := (le_div_iff₀ (by positivity : 0 < 32 * (m : K) * ((m : K) + 1))).mp B.precision
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hε, mul_nonneg hm.le B.error_nonneg,
    mul_nonneg (sq_nonneg (m : K)) B.error_nonneg]

/-- Every target in the closed coordinatewise `ε`-box, including its boundary,
has strictly positive, normalized exact inverse weights. -/
theorem GroupBox.exact_correction (B : GroupBox a z r ε) (y : Fin m → K)
    (hy : ∀ i, |y i - a i| ≤ ε) :
    (∀ k, 0 < correctedWeight z r y k) ∧ (∑ k, correctedWeight z r y k = 1) ∧
      ∀ i, ∑ k, correctedWeight z r y k * z k i = y i :=
  B.exact_correction_of_margin y fun i => (hy i).trans B.error_le_margin

/-- The whole coordinate box about the submitted target lies in the convex
hull of the true group moment vectors. -/
theorem GroupBox.mem_convexHull (B : GroupBox a z r ε) (y : Fin m → K)
    (hy : ∀ i, |y i - a i| ≤ ε) : y ∈ convexHull K (Set.range z) :=
  B.mem_convexHull_of_margin y fun i => (hy i).trans B.error_le_margin

/-- The weight on one distinct atom after adding its contributions from all
groups. A missing atom in a group has local mass zero. -/
def coalescedWeight {G N : Type*} [Fintype G] (w : G → K) (μ : G → N → K) (n : N) : K :=
  ∑ g, w g * μ g n

/-- Throughout the certified margin, the inverse weights on a finite union of
atoms give a positive exact law. Each atom must occur in a local law and
`groupMoment` ties the checked boxes to the actual local sums. -/
theorem GroupBox.coalesced_exact_of_margin {N : Type*} [Fintype N] (B : GroupBox a z r ε)
    (y : Fin m → K) (hy : ∀ i, |y i - a i| ≤ r / (2 * (m : K))) (μ : Fin (m + 1) → N → K)
    (φ : N → Fin m → K) (nonneg : ∀ k n, 0 ≤ μ k n) (normalized : ∀ k, ∑ n, μ k n = 1)
    (covered : ∀ n, ∃ k, 0 < μ k n) (groupMoment : ∀ k i, ∑ n, μ k n * φ n i = z k i) :
    (∀ n, 0 < coalescedWeight (correctedWeight z r y) μ n) ∧
      (∑ n, coalescedWeight (correctedWeight z r y) μ n = 1) ∧
      ∀ i, ∑ n, coalescedWeight (correctedWeight z r y) μ n * φ n i = y i := by
  obtain ⟨pos, mass, rows⟩ := B.exact_correction_of_margin y hy
  refine ⟨?_, ?_, ?_⟩
  · intro n
    obtain ⟨k, hk⟩ := covered n
    exact Finset.sum_pos' (fun g _ => mul_nonneg (pos g).le (nonneg g n))
      ⟨k, Finset.mem_univ _, mul_pos (pos k) hk⟩
  · unfold coalescedWeight
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, normalized, mul_one] using mass
  · intro i
    calc
      _ = ∑ k, correctedWeight z r y k * ∑ n, μ k n * φ n i := by
        simp only [coalescedWeight, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by simpa only [groupMoment] using rows i

/-- Coalesce the local laws for any target in the closed `ε`-box. -/
theorem GroupBox.coalesced_exact {N : Type*} [Fintype N] (B : GroupBox a z r ε)
    (y : Fin m → K) (hy : ∀ i, |y i - a i| ≤ ε) (μ : Fin (m + 1) → N → K)
    (φ : N → Fin m → K) (nonneg : ∀ k n, 0 ≤ μ k n) (normalized : ∀ k, ∑ n, μ k n = 1)
    (covered : ∀ n, ∃ k, 0 < μ k n) (groupMoment : ∀ k i, ∑ n, μ k n * φ n i = z k i) :
    (∀ n, 0 < coalescedWeight (correctedWeight z r y) μ n) ∧
      (∑ n, coalescedWeight (correctedWeight z r y) μ n = 1) ∧
      ∀ i, ∑ n, coalescedWeight (correctedWeight z r y) μ n * φ n i = y i :=
  B.coalesced_exact_of_margin y (fun i => (hy i).trans B.error_le_margin)
    μ φ nonneg normalized covered groupMoment

/-- info: 'Max.BackwardEulerGroupedMoments.GroupBox.det_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupBox.det_ne_zero

/-- info: 'Max.BackwardEulerGroupedMoments.GroupBox.corrected_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupBox.corrected_unique

/-- info: 'Max.BackwardEulerGroupedMoments.GroupBox.correction_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupBox.correction_bounds

/-- info: 'Max.BackwardEulerGroupedMoments.GroupBox.exact_correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupBox.exact_correction

/-- info: 'Max.BackwardEulerGroupedMoments.GroupBox.mem_convexHull_of_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupBox.mem_convexHull_of_margin

/-- info: 'Max.BackwardEulerGroupedMoments.GroupBox.coalesced_exact_of_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupBox.coalesced_exact_of_margin

/-- info: 'Max.BackwardEulerGroupedMoments.GroupBox.coalesced_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupBox.coalesced_exact

end

end Max.BackwardEulerGroupedMoments
