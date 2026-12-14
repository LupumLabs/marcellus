import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic relative entropy on a finite interval

There are `n` interior faces, `n + 1` cells and `n + 2` faces including both
endpoints. At interior face `i`, cell `i.castSucc` is on the left and cell
`i.succ` is on the right. Fluxes enter the conservative update with their
right-minus-left difference divided by the actual cell width.
-/

namespace Navier.FrozenTraceReplay.Entropy

noncomputable section

abbrev Cells (n : ℕ) := Fin (n + 1) → ℝ
abbrev Faces (n : ℕ) := Fin (n + 2) → ℝ

variable {n : ℕ}

def interiorFace (i : Fin n) : Fin (n + 2) := i.succ.castSucc

def cellJump (z : Cells n) (i : Fin n) : ℝ := z i.succ - z i.castSucc

def faceJump (f : Faces n) (i : Fin (n + 1)) : ℝ := f i.succ - f i.castSucc

def withEnds (left right : ℝ) (f : Fin n → ℝ) : Faces n :=
  Fin.snoc (Fin.cons left f) right

@[simp] theorem withEnds_left (left right : ℝ) (f : Fin n → ℝ) :
    withEnds left right f 0 = left := by simp [withEnds]

@[simp] theorem withEnds_right (left right : ℝ) (f : Fin n → ℝ) :
    withEnds left right f (Fin.last (n + 1)) = right := by simp [withEnds]

@[simp] theorem withEnds_interior (left right : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    withEnds left right f (interiorFace i) = f i := by
  simp only [withEnds, interiorFace, Fin.snoc_castSucc, Fin.cons_succ]

/-- Summation by parts, including the two signed physical boundary terms. -/
theorem summationByParts (f : Faces n) (z : Cells n) :
    ∑ i, f (interiorFace i) * cellJump z i =
      f (Fin.last (n + 1)) * z (Fin.last n) - f 0 * z 0 -
        ∑ i, faceJump f i * z i := by
  simp only [cellJump, faceJump, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => f i.succ * z i),
    Fin.sum_univ_succ (fun i : Fin (n + 1) => f i.castSucc * z i)]
  unfold interiorFace
  simp only [Fin.succ_last, Fin.castSucc_zero, Fin.castSucc_succ]
  ring

theorem summationByParts_zero (f : Faces n) (z : Cells n)
    (hl : f 0 = 0) (hr : f (Fin.last (n + 1)) = 0) :
    ∑ i, f (interiorFace i) * cellJump z i = -∑ i, faceJump f i * z i := by
  simp [summationByParts, hl, hr]

def energy (d e : Cells n) : ℝ := ∑ i, d i * (e i) ^ 2

def dissipation (e : Cells n) : ℝ := ∑ i, (cellJump e i) ^ 2

def update (h : ℝ) (d e : Cells n) (f : Faces n) : Cells n :=
  fun i => e i - h / d i * faceJump f i

/-- E6. Subtracting the two conservative balances retains the same cell widths. -/
theorem update_sub (h : ℝ) (d v w : Cells n) (g f : Faces n) :
    update h d v g - update h d w f = update h d (v - w) (g - f) := by
  funext i
  simp only [update, faceJump, Pi.sub_apply]
  ring

/-- E8. The explicit update contributes a nonnegative second-order square. -/
theorem weightedSquareBalance (h : ℝ) (d e : Cells n) (f : Faces n)
    (hd : ∀ i, 0 < d i) (hl : f 0 = 0) (hr : f (Fin.last (n + 1)) = 0) :
    energy d (update h d e f) - energy d e =
      2 * h * (∑ i, f (interiorFace i) * cellJump e i) +
        h ^ 2 * ∑ i, (faceJump f i) ^ 2 / d i := by
  have point (i : Fin (n + 1)) :
      d i * (update h d e f i) ^ 2 - d i * (e i) ^ 2 =
        -(2 * h) * (faceJump f i * e i) + h ^ 2 * ((faceJump f i) ^ 2 / d i) := by
    unfold update
    field_simp [(hd i).ne']
    ring
  rw [summationByParts_zero f e hl hr]
  simp only [energy, ← Finset.sum_sub_distrib, point, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Benchmark spatial factor and unrounded flux evaluated on densities. -/
def shape (x : ℝ) : ℝ := x * (1 - x) / 2

def numericalFlux (x κ left right : ℝ) : ℝ :=
  shape x * (1 + κ * ((left - 1) ^ 2 + (right - 1) ^ 2) / 2) -
    κ * (right - left) / 4

/-- Zero boundary fluxes and the actual quadratic numerical flux on each interior face. -/
def flux (κ : ℝ) (x : Faces n) (v : Cells n) : Faces n :=
  withEnds 0 0 fun i => numericalFlux (x (interiorFace i)) κ (1 + v i.castSucc) (1 + v i.succ)

def comparisonFlux (κ : ℝ) (x : Faces n) (w e : Cells n) : Faces n :=
  flux κ x (w + e) - flux κ x w

def relativeSquare (w e : ℝ) : ℝ := w * e + e ^ 2 / 2

theorem comparisonFlux_interior (κ : ℝ) (x : Faces n) (w e : Cells n) (i : Fin n) :
    comparisonFlux κ x w e (interiorFace i) =
      κ * shape (x (interiorFace i)) *
          (relativeSquare (w i.castSucc) (e i.castSucc) + relativeSquare (w i.succ) (e i.succ)) -
        κ / 4 * cellJump e i := by
  simp only [comparisonFlux, flux, Pi.sub_apply, withEnds_interior, Pi.add_apply,
    numericalFlux, relativeSquare, cellJump]
  ring

@[simp] theorem comparisonFlux_left (κ : ℝ) (x : Faces n) (w e : Cells n) :
    comparisonFlux κ x w e 0 = 0 := by simp [comparisonFlux, flux]

@[simp] theorem comparisonFlux_right (κ : ℝ) (x : Faces n) (w e : Cells n) :
    comparisonFlux κ x w e (Fin.last (n + 1)) = 0 := by simp [comparisonFlux, flux]

def faceMean (w : Cells n) : Faces n :=
  withEnds (w 0) (w (Fin.last n)) fun i => (w i.castSucc + w i.succ) / 2

def shapeFaces (x : Faces n) : Faces n := fun j => shape (x j)

def referenceCoefficient (x : Faces n) (w : Cells n) : Faces n :=
  fun j => shape (x j) * faceMean w j

theorem referenceLinear_identity (u v a b : ℝ) :
    (b - a) * (u * a + v * b) =
      (u + v) / 2 * (b ^ 2 - a ^ 2) + (v - u) / 2 * (b - a) ^ 2 := by ring

theorem cubic_identity (a b : ℝ) :
    (b - a) * (a ^ 2 + b ^ 2) =
      2 / 3 * (b ^ 3 - a ^ 3) + 1 / 3 * (b - a) ^ 3 := by ring

private theorem work_at_face (κ : ℝ) (x : Faces n) (w e : Cells n) (i : Fin n) :
    2 * (comparisonFlux κ x w e (interiorFace i) * cellJump e i) =
      κ * (2 * (referenceCoefficient x w (interiorFace i) * cellJump (fun j => (e j)^2) i) +
        2 / 3 * (shapeFaces x (interiorFace i) * cellJump (fun j => (e j)^3) i) +
        (shapeFaces x (interiorFace i) * cellJump w i * (cellJump e i)^2 +
          1 / 3 * shapeFaces x (interiorFace i) * (cellJump e i)^3 - (cellJump e i)^2 / 2)) := by
  rw [comparisonFlux_interior]
  simp only [referenceCoefficient, faceMean, withEnds_interior, shapeFaces, relativeSquare, cellJump]
  ring

/-- The square difference and cubic difference telescope against separate, smooth face arrays. -/
theorem entropyFluxBalance (κ : ℝ) (x : Faces n) (w e : Cells n)
    (xl : x 0 = 0) (xr : x (Fin.last (n + 1)) = 1) :
    2 * (∑ i, comparisonFlux κ x w e (interiorFace i) * cellJump e i) =
      κ * ((∑ i, (-(2 * faceJump (referenceCoefficient x w) i) * (e i)^2 -
          2 / 3 * faceJump (shapeFaces x) i * (e i)^3)) +
        ∑ i, (shapeFaces x (interiorFace i) * cellJump w i * (cellJump e i)^2 +
          1 / 3 * shapeFaces x (interiorFace i) * (cellJump e i)^3 - (cellJump e i)^2 / 2)) := by
  have linTel := summationByParts_zero (referenceCoefficient x w) (fun j => (e j)^2)
    (by simp [referenceCoefficient, xl, shape]) (by simp [referenceCoefficient, xr, shape])
  have cubTel := summationByParts_zero (shapeFaces x) (fun j => (e j)^3)
    (by simp [shapeFaces, xl, shape]) (by simp [shapeFaces, xr, shape])
  simp only [Finset.mul_sum, work_at_face]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mul_assoc, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, linTel, cubTel]
  ring

/-- Geometric data used on both meshes. The adjacent-width bound expresses the
upper bound `7h/6` on adjacent center separation. -/
structure Geometry (h : ℝ) (x : Faces n) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1 / 8
  left : x 0 = 0
  right : x (Fin.last (n + 1)) = 1
  width_lower : ∀ i, 2 * h / 3 ≤ faceJump x i
  width_upper : ∀ i, faceJump x i ≤ 4 * h / 3
  interior_width : ∀ i, i ≠ 0 → i ≠ Fin.last n → faceJump x i = h
  adjacent_width : ∀ i : Fin n, faceJump x i.castSucc + faceJump x i.succ ≤ 7 * h / 3

/-- Deviation bounds for the nominal and physical cell arrays. The last
inequality follows from the physical Lipschitz bound `4/3` for cell means. -/
structure Tube (x : Faces n) (w e : Cells n) : Prop where
  nominal : ∀ i, |w i + e i| ≤ 1
  reference : ∀ i, |w i| ≤ 3 / 5
  mean_jump : ∀ i : Fin n, |cellJump w i| ≤
    2 / 3 * (faceJump x i.castSucc + faceJump x i.succ)

variable {h : ℝ} {x : Faces n} {w e : Cells n}

theorem Geometry.width_pos (g : Geometry h x) (i : Fin (n + 1)) : 0 < faceJump x i := by
  linarith [g.h_pos, g.width_lower i]

theorem Geometry.position_bounds (g : Geometry h x) (j : Fin (n + 2)) : 0 ≤ x j ∧ x j ≤ 1 := by
  have mono : Monotone x := Fin.monotone_iff_le_succ.2 fun i =>
    sub_nonneg.mp (g.width_pos i).le
  exact ⟨g.left ▸ mono (Fin.zero_le j), g.right ▸ mono (Fin.le_last j)⟩

theorem Geometry.shape_bound (g : Geometry h x) (j : Fin (n + 2)) :
    |shapeFaces x j| ≤ 1 / 8 := by
  obtain ⟨lo, hi⟩ := g.position_bounds j
  have hp : 0 ≤ x j * (1 - x j) / 2 := by positivity
  rw [shapeFaces, shape, abs_of_nonneg hp]
  nlinarith [sq_nonneg (x j - 1 / 2)]

theorem Geometry.shape_jump (g : Geometry h x) (i : Fin (n + 1)) :
    |faceJump (shapeFaces x) i| ≤ faceJump x i / 2 := by
  have l := g.position_bounds i.castSucc
  have r := g.position_bounds i.succ
  have t : |1 - x i.castSucc - x i.succ| ≤ 1 := abs_le.mpr ⟨by linarith [l.2, r.2],
    by linarith [l.1, r.1]⟩
  have eqn : faceJump (shapeFaces x) i =
      faceJump x i / 2 * (1 - x i.castSucc - x i.succ) := by
    unfold faceJump shapeFaces shape
    ring
  have hd := g.width_pos i
  rw [eqn, abs_mul, abs_of_pos (by positivity : 0 < faceJump x i / 2)]
  simpa using mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ faceJump x i / 2)

theorem Tube.error_bound (t : Tube x w e) (i : Fin (n + 1)) : |e i| ≤ 8 / 5 := by
  obtain ⟨nlo, nhi⟩ := abs_le.mp (t.nominal i)
  obtain ⟨rlo, rhi⟩ := abs_le.mp (t.reference i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Tube.reference_jump (t : Tube x w e) (g : Geometry h x) (i : Fin n) :
    |cellJump w i| ≤ 14 * h / 9 := by
  linarith [t.mean_jump i, g.adjacent_width i]

theorem Tube.error_jump (t : Tube x w e) (g : Geometry h x) (i : Fin n) :
    |cellJump e i| ≤ 9 / 4 := by
  obtain ⟨l₁,l₂⟩ := abs_le.mp (t.nominal i.castSucc)
  obtain ⟨r₁,r₂⟩ := abs_le.mp (t.nominal i.succ)
  obtain ⟨b₁,b₂⟩ := abs_le.mp (t.reference_jump g i)
  unfold cellJump at *
  exact abs_le.mpr ⟨by linarith [g.h_le], by linarith [g.h_le]⟩

theorem Tube.faceMean_bound (t : Tube x w e) (j : Fin (n + 2)) :
    |faceMean w j| ≤ 3 / 5 := by
  refine Fin.lastCases (by simpa [faceMean] using t.reference (Fin.last n)) (fun k => ?_) j
  refine Fin.cases (by simpa [faceMean] using t.reference 0) (fun i => ?_) k
  change |faceMean w (interiorFace i)| ≤ 3 / 5
  rw [faceMean, withEnds_interior]
  obtain ⟨lo₁,hi₁⟩ := abs_le.mp (t.reference i.castSucc)
  obtain ⟨lo₂,hi₂⟩ := abs_le.mp (t.reference i.succ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem faceMean_left_distance (t : Tube x w e) (g : Geometry h x) (i : Fin (n + 1)) :
    |faceMean w i.castSucc - w i| ≤ 7 * h / 9 := by
  refine Fin.cases (by simpa [faceMean] using (by linarith [g.h_pos] : 0 ≤ 7 * h / 9))
    (fun j => ?_) i
  change |faceMean w (interiorFace j) - w j.succ| ≤ _
  rw [faceMean, withEnds_interior]
  obtain ⟨lo,hi⟩ := abs_le.mp (t.reference_jump g j)
  unfold cellJump at lo hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem faceMean_right_distance (t : Tube x w e) (g : Geometry h x) (i : Fin (n + 1)) :
    |faceMean w i.succ - w i| ≤ 7 * h / 9 := by
  refine Fin.lastCases (by simpa [faceMean] using (by linarith [g.h_pos] : 0 ≤ 7 * h / 9))
    (fun j => ?_) i
  change |faceMean w (interiorFace j) - w j.castSucc| ≤ _
  rw [faceMean, withEnds_interior]
  obtain ⟨lo,hi⟩ := abs_le.mp (t.reference_jump g j)
  unfold cellJump at lo hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem faceMean_jump (t : Tube x w e) (g : Geometry h x) (i : Fin (n + 1)) :
    |faceJump (faceMean w) i| ≤ 14 * faceJump x i / 9 := by
  have ld := faceMean_left_distance t g i
  have rd := faceMean_right_distance t g i
  have width := g.width_lower i
  unfold faceJump
  by_cases il : i = 0
  · have eq : faceMean w i.castSucc = w i := by simp [il, faceMean]
    rw [eq]
    change _ ≤ 14 * faceJump x i / 9
    linarith [g.h_pos]
  by_cases ir : i = Fin.last n
  · have eq : faceMean w i.succ = w i := by simp [ir, faceMean]
    rw [eq, abs_sub_comm]
    change _ ≤ 14 * faceJump x i / 9
    linarith [g.h_pos]
  change _ ≤ 14 * faceJump x i / 9
  rw [g.interior_width i il ir]
  obtain ⟨l₁,l₂⟩ := abs_le.mp ld
  obtain ⟨r₁,r₂⟩ := abs_le.mp rd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- E9, including both unequal endpoint cells. -/
theorem referenceCoefficient_jump (g : Geometry h x) (t : Tube x w e) (i : Fin (n + 1)) :
    |faceJump (referenceCoefficient x w) i| ≤ faceJump x i / 2 := by
  have eq : faceJump (referenceCoefficient x w) i =
      faceJump (shapeFaces x) i * faceMean w i.succ +
        shapeFaces x i.castSucc * faceJump (faceMean w) i := by
    unfold faceJump shapeFaces referenceCoefficient
    ring
  rw [eq]
  have hd := g.width_pos i
  calc
    _ ≤ |faceJump (shapeFaces x) i * faceMean w i.succ| +
        |shapeFaces x i.castSucc * faceJump (faceMean w) i| := abs_add_le ..
    _ ≤ faceJump x i / 2 * (3 / 5) + 1 / 8 * (14 * faceJump x i / 9) := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul (g.shape_jump i) (t.faceMean_bound i.succ) (abs_nonneg _) (by positivity))
        (mul_le_mul (g.shape_bound i.castSucc) (faceMean_jump t g i) (abs_nonneg _) (by norm_num))
    _ ≤ _ := by linarith

private theorem cell_work_le (g : Geometry h x) (t : Tube x w e) (i : Fin (n + 1)) :
    -(2 * faceJump (referenceCoefficient x w) i) * (e i)^2 -
        2 / 3 * faceJump (shapeFaces x) i * (e i)^3 ≤
      23 / 15 * (faceJump x i * (e i)^2) := by
  have hd := g.width_pos i
  have ha := (abs_le.mp (referenceCoefficient_jump g t i)).1
  have hprod : |faceJump (shapeFaces x) i * e i| ≤ faceJump x i / 2 * (8 / 5) := by
    rw [abs_mul]
    exact mul_le_mul (g.shape_jump i) (t.error_bound i) (abs_nonneg _) (by positivity)
  have hc := (abs_le.mp hprod).1
  have coef : -(2 * faceJump (referenceCoefficient x w) i) -
      2 / 3 * (faceJump (shapeFaces x) i * e i) ≤ 23 / 15 * faceJump x i := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right coef (sq_nonneg (e i))]

private theorem interior_work_le (g : Geometry h x) (t : Tube x w e) (i : Fin n) :
    shapeFaces x (interiorFace i) * cellJump w i * (cellJump e i)^2 +
        1 / 3 * shapeFaces x (interiorFace i) * (cellJump e i)^3 - (cellJump e i)^2 / 2 ≤
      -(3 / 8) * (cellJump e i)^2 := by
  have hq := g.shape_bound (interiorFace i)
  have hw : |cellJump w i| ≤ 1 / 4 := by linarith [t.reference_jump g i, g.h_le]
  have prod {a b : ℝ} (hab : |a| ≤ b) :
      shapeFaces x (interiorFace i) * a ≤ 1 / 8 * b := calc
    _ ≤ |shapeFaces x (interiorFace i) * a| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul hq hab (abs_nonneg _) (by norm_num)
  have coef : shapeFaces x (interiorFace i) * cellJump w i +
      1 / 3 * (shapeFaces x (interiorFace i) * cellJump e i) - 1 / 2 ≤ -(3 / 8) := by
    linarith only [prod hw, prod (t.error_jump g i)]
  nlinarith only [mul_le_mul_of_nonneg_right coef (sq_nonneg (cellJump e i))]

/-- E10 for the difference of the two actual quadratic flux arrays. -/
theorem spatialEntropy (g : Geometry h x) (t : Tube x w e) {κ : ℝ} (hk : 0 ≤ κ) :
    2 * h * (∑ i, comparisonFlux κ x w e (interiorFace i) * cellJump e i) ≤
      2 * κ * h * energy (faceJump x) e - 3 / 8 * κ * h * dissipation e := by
  have cells := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell_work_le g t i
  have faces := Finset.sum_le_sum (s := Finset.univ) fun i _ => interior_work_le g t i
  simp only [← Finset.mul_sum] at cells faces
  have estimate := mul_le_mul_of_nonneg_left (add_le_add cells faces) hk
  rw [← entropyFluxBalance κ x w e g.left g.right] at estimate
  have hn : 0 ≤ energy (faceJump x) e :=
    Finset.sum_nonneg fun i _ => mul_nonneg (g.width_pos i).le (sq_nonneg _)
  change _ ≤ κ * (23 / 15 * energy (faceJump x) e + -(3 / 8) * dissipation e) at estimate
  have step := mul_le_mul_of_nonneg_left estimate g.h_pos.le
  nlinarith only [step, mul_nonneg (mul_nonneg hk g.h_pos.le) hn]

/-! ## The two-sided difference of the comparison flux -/

private def relativeCells (w e : Cells n) : Cells n := fun i => relativeSquare (w i) (e i)

private def paddedJump (e : Cells n) : Faces n := withEnds 0 0 (cellJump e)

private def neighborMagnitude (e : Cells n) : Faces n :=
  withEnds 0 0 fun i => |e i.castSucc| + |e i.succ|

private theorem neighborMagnitude_nonneg (e : Cells n) (j : Fin (n + 2)) :
    0 ≤ neighborMagnitude e j := by
  refine Fin.lastCases (by simp [neighborMagnitude]) (fun k => ?_) j
  refine Fin.cases (by simp [neighborMagnitude]) (fun i => ?_) k
  change 0 ≤ neighborMagnitude e (interiorFace i)
  rw [neighborMagnitude, withEnds_interior]
  positivity

private theorem relativeCells_bound (t : Tube x w e) (i : Fin (n + 1)) :
    |relativeCells w e i| ≤ 4 / 5 * |e i| := by
  have um := t.nominal i
  have wm := t.reference i
  have eq : relativeCells w e i = ((w i + e i) + w i) / 2 * e i := by
    unfold relativeCells relativeSquare
    ring
  rw [eq, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [abs_add_le (w i + e i) (w i), um, wm]

private theorem relativeJump_bound (g : Geometry h x) (t : Tube x w e) (j : Fin (n + 2)) :
    |paddedJump (relativeCells w e) j| ≤ |paddedJump e j| + h * neighborMagnitude e j := by
  refine Fin.lastCases (by simp [paddedJump, neighborMagnitude]) (fun k => ?_) j
  refine Fin.cases (by simp [paddedJump, neighborMagnitude]) (fun i => ?_) k
  change |paddedJump (relativeCells w e) (interiorFace i)| ≤
    |paddedJump e (interiorFace i)| + h * neighborMagnitude e (interiorFace i)
  simp only [paddedJump, neighborMagnitude, withEnds_interior]
  let vbar := ((w i.castSucc + e i.castSucc) + (w i.succ + e i.succ)) / 2
  let ebar := (e i.castSucc + e i.succ) / 2
  have eq : cellJump (relativeCells w e) i = vbar * cellJump e i + ebar * cellJump w i := by
    unfold relativeCells relativeSquare cellJump vbar ebar
    ring
  have hv : |vbar| ≤ 1 := by
    rw [show vbar = _ from rfl, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le (w i.castSucc + e i.castSucc) (w i.succ + e i.succ),
      t.nominal i.castSucc, t.nominal i.succ]
  have he : |ebar| ≤ (|e i.castSucc| + |e i.succ|) / 2 := by
    unfold ebar
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le (e i.castSucc) (e i.succ)]
  have hw : |cellJump w i| ≤ 2 * h := by linarith [t.reference_jump g i, g.h_pos]
  rw [eq]
  calc
    _ ≤ |vbar * cellJump e i| + |ebar * cellJump w i| := abs_add_le ..
    _ ≤ 1 * |cellJump e i| + ((|e i.castSucc| + |e i.succ|) / 2) * (2 * h) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
        (mul_le_mul he hw (abs_nonneg _) (by positivity))
    _ = _ := by ring

private theorem comparisonFlux_left_of_cell (g : Geometry h x) (κ : ℝ) (w e : Cells n)
    (i : Fin (n + 1)) :
    comparisonFlux κ x w e i.castSucc = κ * shapeFaces x i.castSucc *
      (2 * relativeCells w e i - paddedJump (relativeCells w e) i.castSucc) -
      κ / 4 * paddedJump e i.castSucc := by
  refine Fin.cases (by simp [shapeFaces, g.left, shape, paddedJump]) (fun j => ?_) i
  change comparisonFlux κ x w e (interiorFace j) = κ * shapeFaces x (interiorFace j) *
      (2 * relativeCells w e j.succ - paddedJump (relativeCells w e) (interiorFace j)) -
      κ / 4 * paddedJump e (interiorFace j)
  rw [comparisonFlux_interior]
  simp only [paddedJump, withEnds_interior, cellJump, relativeCells, shapeFaces]
  ring

private theorem comparisonFlux_right_of_cell (g : Geometry h x) (κ : ℝ) (w e : Cells n)
    (i : Fin (n + 1)) :
    comparisonFlux κ x w e i.succ = κ * shapeFaces x i.succ *
      (2 * relativeCells w e i + paddedJump (relativeCells w e) i.succ) -
      κ / 4 * paddedJump e i.succ := by
  refine Fin.lastCases (by simp [shapeFaces, g.right, shape, paddedJump]) (fun j => ?_) i
  change comparisonFlux κ x w e (interiorFace j) = κ * shapeFaces x (interiorFace j) *
      (2 * relativeCells w e j.castSucc + paddedJump (relativeCells w e) (interiorFace j)) -
      κ / 4 * paddedJump e (interiorFace j)
  rw [comparisonFlux_interior]
  simp only [paddedJump, withEnds_interior, cellJump, relativeCells, shapeFaces]
  ring

private def jumpStencil (e : Cells n) (i : Fin (n + 1)) : ℝ :=
  |paddedJump e i.succ| + |paddedJump e i.castSucc|

private def magnitudeStencil (e : Cells n) (i : Fin (n + 1)) : ℝ :=
  (neighborMagnitude e i.succ + neighborMagnitude e i.castSucc) / 2 + 2 * |e i|

private theorem comparisonFlux_jump_bound (g : Geometry h x) (t : Tube x w e)
    {κ : ℝ} (hk : 0 ≤ κ) (i : Fin (n + 1)) :
    |faceJump (comparisonFlux κ x w e) i| ≤
      3 * κ / 8 * jumpStencil e i + κ * h * magnitudeStencil e i := by
  let s := relativeCells w e
  let centered := shapeFaces x i.succ * paddedJump s i.succ +
    shapeFaces x i.castSucc * paddedJump s i.castSucc + 2 * faceJump (shapeFaces x) i * s i
  have eq : faceJump (comparisonFlux κ x w e) i = κ * centered -
      κ / 4 * (paddedJump e i.succ - paddedJump e i.castSucc) := by
    rw [faceJump, comparisonFlux_right_of_cell g, comparisonFlux_left_of_cell g]
    unfold centered s faceJump
    ring
  have edge (j : Fin (n + 2)) : |shapeFaces x j * paddedJump s j| ≤
      1 / 8 * (|paddedJump e j| + h * neighborMagnitude e j) := by
    rw [abs_mul]
    exact mul_le_mul (g.shape_bound j) (relativeJump_bound g t j) (abs_nonneg _) (by norm_num)
  have qd : |faceJump (shapeFaces x) i| ≤ 2 * h / 3 := by
    linarith only [g.shape_jump i, g.width_upper i]
  have hr := g.h_pos
  have mid : |2 * faceJump (shapeFaces x) i * s i| ≤ 2 * (2 * h / 3) * (4 / 5 * |e i|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left qd (by norm_num)) (relativeCells_bound t i)
      (abs_nonneg _) (by positivity)
  have cent : |centered| ≤
      1 / 8 * (|paddedJump e i.succ| + h * neighborMagnitude e i.succ) +
      1 / 8 * (|paddedJump e i.castSucc| + h * neighborMagnitude e i.castSucc) +
      2 * (2 * h / 3) * (4 / 5 * |e i|) := by
    unfold centered
    exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add (edge _) (edge _))) mid)
  rw [eq]
  calc
    _ ≤ |κ * centered| + |κ / 4 * (paddedJump e i.succ - paddedJump e i.castSucc)| :=
      abs_sub ..
    _ ≤ κ * (1 / 8 * (|paddedJump e i.succ| + h * neighborMagnitude e i.succ) +
          1 / 8 * (|paddedJump e i.castSucc| + h * neighborMagnitude e i.castSucc) +
          2 * (2 * h / 3) * (4 / 5 * |e i|)) + κ / 4 * jumpStencil e i := by
      rw [abs_mul, abs_of_nonneg hk, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ / 4)]
      exact add_le_add (mul_le_mul_of_nonneg_left cent hk)
        (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity))
    _ ≤ _ := by
      unfold jumpStencil magnitudeStencil
      nlinarith only [mul_nonneg (mul_nonneg hk hr.le) (neighborMagnitude_nonneg e i.succ),
        mul_nonneg (mul_nonneg hk hr.le) (neighborMagnitude_nonneg e i.castSucc),
        mul_nonneg (mul_nonneg hk hr.le) (abs_nonneg (e i))]

private theorem sum_left_faces (f : Faces n) :
    (∑ i : Fin (n + 1), f i.castSucc) = f 0 + ∑ j, f (interiorFace j) := by
  rw [Fin.sum_univ_succ]
  rfl

private theorem sum_right_faces (f : Faces n) :
    (∑ i : Fin (n + 1), f i.succ) = (∑ j, f (interiorFace j)) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem pair_square (a b : ℝ) : (a + b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  nlinarith only [sq_nonneg (a - b)]

private theorem sum_face_pair_square (f : Faces n) (hl : f 0 = 0)
    (hr : f (Fin.last (n + 1)) = 0) :
    (∑ i : Fin (n + 1), (f i.succ + f i.castSucc)^2) ≤ 4 * ∑ j, (f (interiorFace j))^2 := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (n + 1)) _ =>
    pair_square (f i.succ) (f i.castSucc)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  rw [sum_left_faces (fun j => (f j)^2), sum_right_faces (fun j => (f j)^2)] at b
  simp only [hl, hr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, add_zero] at b
  linarith only [b]

private theorem sum_cell_pair_square (e : Cells n) :
    (∑ i : Fin n, (|e i.castSucc| + |e i.succ|)^2) ≤ 4 * ∑ i, (e i)^2 := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    pair_square (|e i.castSucc|) (|e i.succ|)
  simp only [sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum] at b
  linarith only [b, Fin.sum_univ_castSucc (fun j : Fin (n + 1) => (e j)^2),
    Fin.sum_univ_succ (fun j : Fin (n + 1) => (e j)^2),
    sq_nonneg (e 0), sq_nonneg (e (Fin.last n))]

private theorem jumpStencil_square_sum (e : Cells n) :
    (∑ i, (jumpStencil e i)^2) ≤ 4 * dissipation e := by
  have b := sum_face_pair_square (fun j => |paddedJump e j|)
    (by simp [paddedJump]) (by simp [paddedJump])
  simpa only [jumpStencil, paddedJump, withEnds_interior, dissipation, sq_abs] using b

private theorem magnitudeStencil_square_sum (e : Cells n) :
    (∑ i, (magnitudeStencil e i)^2) ≤ 16 * ∑ i, (e i)^2 := by
  have single (i : Fin (n + 1)) : (magnitudeStencil e i)^2 ≤
      1 / 2 * (neighborMagnitude e i.succ + neighborMagnitude e i.castSucc)^2 + 8 * (e i)^2 := by
    unfold magnitudeStencil
    nlinarith only [pair_square ((neighborMagnitude e i.succ + neighborMagnitude e i.castSucc) / 2)
      (2 * |e i|), sq_abs (e i)]
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => single i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  have sides := sum_face_pair_square (neighborMagnitude e)
    (by simp [neighborMagnitude]) (by simp [neighborMagnitude])
  have mid : (∑ j, (neighborMagnitude e (interiorFace j))^2) ≤ 4 * ∑ i, (e i)^2 := by
    simpa only [neighborMagnitude, withEnds_interior] using sum_cell_pair_square e
  linarith only [b, sides, mid]

private theorem square_of_abs_le {a b : ℝ} (bound : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) ((abs_nonneg a).trans bound)).2 bound

private theorem flux_jump_square_sum (g : Geometry h x) (t : Tube x w e) {κ : ℝ} (hk : 0 ≤ κ) :
    (∑ i, (faceJump (comparisonFlux κ x w e) i)^2) ≤
      45 / 64 * κ^2 * dissipation e + 80 * κ^2 * h^2 * ∑ i, (e i)^2 := by
  have point (i : Fin (n + 1)) : (faceJump (comparisonFlux κ x w e) i)^2 ≤
      (5 / 4 * (3 * κ / 8)^2) * (jumpStencil e i)^2 +
      (5 * (κ * h)^2) * (magnitudeStencil e i)^2 := by
    have b := square_of_abs_le (comparisonFlux_jump_bound g t hk i)
    nlinarith only [b, sq_nonneg (3 * κ / 8 * jumpStencil e i - 4 * κ * h * magnitudeStencil e i)]
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  nlinarith only [b, mul_le_mul_of_nonneg_left (jumpStencil_square_sum e)
      (by positivity : 0 ≤ 5 / 4 * (3 * κ / 8)^2),
    mul_le_mul_of_nonneg_left (magnitudeStencil_square_sum e) (by positivity : 0 ≤ 5 * (κ * h)^2)]

def stepSquare (h : ℝ) (d : Cells n) (f : Faces n) : ℝ :=
  h^2 * ∑ i, (faceJump f i)^2 / d i

private theorem stepSquare_le (g : Geometry h x) (f : Faces n) :
    stepSquare h (faceJump x) f ≤ 3 * h / 2 * ∑ i, (faceJump f i)^2 := by
  simp only [stepSquare, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc, div_le_iff₀ (g.width_pos i)]
  have coef : h^2 ≤ 3 * h / 2 * faceJump x i := by
    nlinarith only [mul_le_mul_of_nonneg_left (g.width_lower i) g.h_pos.le]
  nlinarith only [mul_le_mul_of_nonneg_right coef (sq_nonneg (faceJump f i))]

/-- E11. Unequal widths enter the explicit-time square through reciprocal cell widths. -/
theorem comparisonFlux_stepSquare (g : Geometry h x) (t : Tube x w e) {κ : ℝ} (hk : 0 ≤ κ) :
    stepSquare h (faceJump x) (comparisonFlux κ x w e) ≤
      135 / 128 * κ^2 * h * dissipation e + 180 * κ^2 * h^2 * energy (faceJump x) e := by
  have en : 2 * h / 3 * (∑ i, (e i)^2) ≤ energy (faceJump x) e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (g.width_lower i) (sq_nonneg _)
  have hr := g.h_pos
  have b := mul_le_mul_of_nonneg_left (flux_jump_square_sum g t hk) (by positivity : 0 ≤ 3 * h / 2)
  nlinarith only [stepSquare_le g (comparisonFlux κ x w e), b,
    mul_le_mul_of_nonneg_left en (by positivity : 0 ≤ 180 * κ^2 * h^2)]

/-! ## Face forcing and a full evolution window -/

structure BoundedFaces (cap : ℝ) (ζ : Faces n) : Prop where
  left : ζ 0 = 0
  right : ζ (Fin.last (n + 1)) = 0
  bound : ∀ j, |ζ j| ≤ cap

abbrev Forcing (h : ℝ) (ζ : Faces n) := BoundedFaces (h / 6) ζ

theorem Geometry.interior_face_count (g : Geometry h x) : (n : ℝ) * h ≤ 1 := by
  have total : (∑ i, faceJump x i) = 1 := by
    have eq := summationByParts x fun _ => 1
    simp only [cellJump, sub_self, mul_zero, Finset.sum_const_zero, g.right, g.left,
      mul_one, sub_zero] at eq
    linarith
  cases n with
  | zero => simp
  | succ m =>
    have mid (j : Fin m) : faceJump x (interiorFace j) = h :=
      g.interior_width _ (by simp [interiorFace]) (Fin.castSucc_ne_last _)
    rw [Fin.sum_univ_castSucc (fun i : Fin (m + 2) => faceJump x i),
      Fin.sum_univ_succ (fun i : Fin (m + 1) => faceJump x i.castSucc)] at total
    change faceJump x 0 + (∑ j : Fin m, faceJump x (interiorFace j)) +
      faceJump x (Fin.last (m + 1)) = 1 at total
    simp only [mid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
    push_cast
    nlinarith only [total, g.width_lower 0, g.width_lower (Fin.last (m + 1)), g.h_pos]

variable {ζ : Faces n}

private theorem forcing_square_sum (g : Geometry h x) (f : Forcing h ζ) :
    (∑ j, (ζ (interiorFace j))^2) ≤ h / 36 := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    square_of_abs_le (f.bound (interiorFace j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  nlinarith only [b, mul_le_mul_of_nonneg_right g.interior_face_count g.h_pos.le]

private theorem forcing_stepSquare (g : Geometry h x) (f : Forcing h ζ) :
    stepSquare h (faceJump x) ζ ≤ h^2 / 6 := by
  have pair := sum_face_pair_square (fun j => |ζ j|)
    (by simp [f.left]) (by simp [f.right])
  simp only [sq_abs] at pair
  have jump := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (n + 1)) _ =>
    square_of_abs_le (abs_sub (ζ i.succ) (ζ i.castSucc))
  have b : (∑ i, (faceJump ζ i)^2) ≤ h / 9 := by
    unfold faceJump
    linarith only [jump, pair, forcing_square_sum g f]
  have hr := g.h_pos
  nlinarith only [stepSquare_le g ζ, mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 3 * h / 2)]

private theorem stepSquare_add_le (g : Geometry h x) (p q : Faces n) :
    stepSquare h (faceJump x) (p + q) ≤ 2 * stepSquare h (faceJump x) p +
      2 * stepSquare h (faceJump x) q := by
  have point (i : Fin (n + 1)) :
      (faceJump (p + q) i)^2 / faceJump x i ≤
        2 * ((faceJump p i)^2 / faceJump x i) + 2 * ((faceJump q i)^2 / faceJump x i) := by
    have eq : faceJump (p + q) i = faceJump p i + faceJump q i := by
      simp only [faceJump, Pi.add_apply]
      ring
    rw [eq]
    exact (div_le_div_of_nonneg_right (pair_square ..) (g.width_pos i).le).trans_eq (by ring)
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  unfold stepSquare
  nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg h)]

/-- E12. Alternation of interior face forcing values is permitted. -/
theorem forced_stepSquare (g : Geometry h x) (t : Tube x w e) (f : Forcing h ζ)
    {κ : ℝ} (hk : 0 ≤ κ) :
    stepSquare h (faceJump x) (comparisonFlux κ x w e + ζ) ≤
      135 / 64 * κ^2 * h * dissipation e + 360 * κ^2 * h^2 * energy (faceJump x) e + h^2 / 3 := by
  linarith only [stepSquare_add_le g (comparisonFlux κ x w e) ζ,
    comparisonFlux_stepSquare g t hk, forcing_stepSquare g f]

/-- E13. The forcing acts against one error jump and costs a fraction of the dissipation. -/
theorem forcing_work (g : Geometry h x) (f : Forcing h ζ) (e : Cells n) {κ : ℝ} (hk : 0 < κ) :
    2 * h * (∑ j, ζ (interiorFace j) * cellJump e j) ≤
      κ * h / 8 * dissipation e + 2 / (9 * κ) * h^2 := by
  have point (j : Fin n) :
      2 * (ζ (interiorFace j) * cellJump e j) ≤ κ / 8 * (cellJump e j)^2 +
        8 / κ * (ζ (interiorFace j))^2 := by
    calc
      _ ≤ (κ^2 * (cellJump e j)^2 + 64 * (ζ (interiorFace j))^2) / (8 * κ) :=
        (le_div_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg (κ * cellJump e j -
          8 * ζ (interiorFace j))])
      _ = _ := by field_simp [hk.ne']; ring
  have b := Finset.sum_le_sum (s := Finset.univ) fun j _ => point j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  change _ ≤ κ / 8 * dissipation e + 8 / κ * _ at b
  have z := mul_le_mul_of_nonneg_left (forcing_square_sum g f) (by positivity : 0 ≤ 8 / κ)
  have total := mul_le_mul_of_nonneg_left (b.trans (add_le_add (le_refl _) z)) g.h_pos.le
  calc
    _ = h * (2 * ∑ j, ζ (interiorFace j) * cellJump e j) := by ring
    _ ≤ h * (κ / 8 * dissipation e + 8 / κ * (h / 36)) := total
    _ = _ := by field_simp [hk.ne']; ring

/-- E1 for the explicit evolution on one mesh with the E7 face-discrepancy bound. -/
theorem fullEvolution (g : Geometry h x) (t : Tube x w e) (f : Forcing h ζ)
    {κ : ℝ} (klo : 1 / 40 ≤ κ) (khi : κ ≤ 1 / 20) :
    energy (faceJump x) (update h (faceJump x) e (comparisonFlux κ x w e + ζ)) ≤
      (1 + h / 4) * energy (faceJump x) e - κ * h / 8 * dissipation e + 10 * h^2 := by
  have hk : 0 < κ := by linarith
  have hr := g.h_pos
  have en : 0 ≤ energy (faceJump x) e :=
    Finset.sum_nonneg fun i _ => mul_nonneg (g.width_pos i).le (sq_nonneg _)
  have dis : 0 ≤ dissipation e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have grow : 2 * κ + 360 * κ^2 * h ≤ 1 / 4 := by
    have ksq := (sq_le_sq₀ hk.le (by norm_num : 0 ≤ (1 / 20 : ℝ))).2 khi
    nlinarith only [khi, mul_le_mul ksq g.h_le hr.le (sq_nonneg (1 / 20 : ℝ))]
  have damp : -(3 / 8 : ℝ) + 135 / 64 * κ + 1 / 8 ≤ -(1 / 8) := by linarith
  have cost : 1 / 3 + 2 / (9 * κ) ≤ 10 := by
    have coeff : 2 / (9 * κ) ≤ 10 - 1 / 3 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  have bal := weightedSquareBalance h (faceJump x) e (comparisonFlux κ x w e + ζ) g.width_pos
    (by simp [f.left]) (by simp [f.right])
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add] at bal
  have sq := forced_stepSquare g t f hk.le
  unfold stepSquare at sq
  nlinarith only [bal, spatialEntropy g t hk.le, forcing_work g f e hk, sq,
    mul_le_mul_of_nonneg_right grow (mul_nonneg hr.le en),
    mul_le_mul_of_nonneg_right damp (mul_nonneg (mul_nonneg hk.le hr.le) dis),
    mul_le_mul_of_nonneg_right cost (sq_nonneg h)]

/-! ## Physical face values, time averaging, and the nominal update -/

/-- The reference cell means and the physical deviations at the shared faces.
The two one-sided estimates are the cell-mean consequences of the `4/3`
spatial Lipschitz bound. -/
structure ReferenceTraces (x : Faces n) (w : Cells n) (u : Faces n) : Prop where
  mean_bound : ∀ i, |w i| ≤ 3 / 5
  face_bound : ∀ j : Fin n, |u (interiorFace j)| ≤ 3 / 5
  left_mean : ∀ j : Fin n, |w j.castSucc - u (interiorFace j)| ≤ 2 / 3 * faceJump x j.castSucc
  right_mean : ∀ j : Fin n, |w j.succ - u (interiorFace j)| ≤ 2 / 3 * faceJump x j.succ

variable {u : Faces n}

theorem ReferenceTraces.mean_jump (r : ReferenceTraces x w u) (j : Fin n) :
    |cellJump w j| ≤ 2 / 3 * (faceJump x j.castSucc + faceJump x j.succ) := by
  have h := abs_sub_le (w j.succ) (u (interiorFace j)) (w j.castSucc)
  rw [abs_sub_comm (u (interiorFace j)) (w j.castSucc)] at h
  unfold cellJump
  linarith only [h, r.left_mean j, r.right_mean j]

theorem ReferenceTraces.tube (r : ReferenceTraces x w u) (nominal : ∀ i, |w i + e i| ≤ 1) :
    Tube x w e := ⟨nominal, r.mean_bound, r.mean_jump⟩

private theorem BoundedFaces.of_interior {f : Faces n} {cap : ℝ} (hcap : 0 ≤ cap)
    (hl : f 0 = 0) (hr : f (Fin.last (n + 1)) = 0)
    (hi : ∀ j : Fin n, |f (interiorFace j)| ≤ cap) : BoundedFaces cap f := by
  refine ⟨hl, hr, fun j => ?_⟩
  refine Fin.lastCases (by simpa [hr] using hcap) (fun k => ?_) j
  exact Fin.cases (by simpa [hl] using hcap) hi k

private theorem BoundedFaces.add {a b : ℝ} {p q : Faces n}
    (hp : BoundedFaces a p) (hq : BoundedFaces b q) : BoundedFaces (a + b) (p + q) :=
  ⟨by simp [hp.left, hq.left], by simp [hp.right, hq.right],
    fun j => (abs_add_le (p j) (q j)).trans (add_le_add (hp.bound j) (hq.bound j))⟩

private theorem BoundedFaces.mono {a b : ℝ} {p : Faces n} (hp : BoundedFaces a p) (h : a ≤ b) :
    BoundedFaces b p := ⟨hp.left, hp.right, fun j => (hp.bound j).trans h⟩

def physicalFlux (κ : ℝ) (x u : Faces n) : Faces n := fun j => shapeFaces x j * (1 + κ * (u j)^2)

private theorem squared_trace_error {a b d : ℝ} (hd : 0 ≤ d)
    (ha : |a| ≤ 3 / 5) (hb : |b| ≤ 3 / 5) (hab : |a - b| ≤ 2 / 3 * d) :
    |a^2 - b^2| ≤ 4 / 5 * d := by
  have plus : |a + b| ≤ 6 / 5 := by linarith only [abs_add_le a b, ha, hb]
  rw [show a^2 - b^2 = (a - b) * (a + b) by ring, abs_mul]
  have bnd := mul_le_mul hab plus (abs_nonneg _) (by positivity : 0 ≤ 2 / 3 * d)
  linarith only [bnd]

/-- Frozen numerical reference flux versus instantaneous physical face flux,
with distinct central-flux and viscosity constants. -/
theorem referenceFlux_error (g : Geometry h x) (r : ReferenceTraces x w u) {κ : ℝ} (hk : 0 ≤ κ) :
    BoundedFaces (κ * (7 * h / 60 + 7 * h / 18)) (flux κ x w - physicalFlux κ x u) := by
  have hr := g.h_pos
  apply BoundedFaces.of_interior (by positivity)
    (by simp [flux, physicalFlux, shapeFaces, shape, g.left])
    (by simp [flux, physicalFlux, shapeFaces, shape, g.right])
  intro j
  let z := (w j.castSucc)^2 - (u (interiorFace j))^2 + ((w j.succ)^2 - (u (interiorFace j))^2)
  have eq : (flux κ x w - physicalFlux κ x u) (interiorFace j) =
      κ * (shapeFaces x (interiorFace j) * z / 2 - cellJump w j / 4) := by
    simp only [Pi.sub_apply, flux, withEnds_interior, numericalFlux, physicalFlux, shapeFaces,
      z, cellJump]
    ring
  have sqL := squared_trace_error (g.width_pos j.castSucc).le (r.mean_bound _) (r.face_bound j)
    (r.left_mean j)
  have sqR := squared_trace_error (g.width_pos j.succ).le (r.mean_bound _) (r.face_bound j)
    (r.right_mean j)
  have both : |z| ≤ 4 / 5 * (faceJump x j.castSucc + faceJump x j.succ) := by
    exact ((abs_add_le ..).trans (add_le_add sqL sqR)).trans_eq (by ring)
  have central : |shapeFaces x (interiorFace j) * z / 2| ≤ 7 * h / 60 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [mul_le_mul (g.shape_bound (interiorFace j)) both (abs_nonneg _) (by norm_num),
      g.adjacent_width j]
  have visc : |cellJump w j / 4| ≤ 7 * h / 18 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [r.mean_jump j, g.adjacent_width j]
  rw [eq, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add central visc)) hk

def discrepancy (κ : ℝ) (x : Faces n) (w : Cells n) (average rounding : Faces n) : Faces n :=
  flux κ x w - average + rounding

/-- E7 uses time averaging at the same physical face and the actual rounding
residual there. Both supplied errors have zero endpoint entries. -/
theorem discrepancy_bound (g : Geometry h x) (r : ReferenceTraces x w u)
    {κ : ℝ} (hk : 0 ≤ κ) (khi : κ ≤ 1 / 20) {average rounding : Faces n}
    (time : BoundedFaces (κ * h / 25) (physicalFlux κ x u - average))
    (rounded : BoundedFaces (h / 8) rounding) :
    BoundedFaces (2741 / 18000 * h) (discrepancy κ x w average rounding) := by
  have b := ((referenceFlux_error g r hk).add time).add rounded
  have eq : (flux κ x w - physicalFlux κ x u) + (physicalFlux κ x u - average) + rounding =
      discrepancy κ x w average rounding := by
    funext j
    simp only [discrepancy, Pi.add_apply, Pi.sub_apply]
    ring
  rw [eq] at b
  apply b.mono
  nlinarith only [mul_le_mul_of_nonneg_right khi g.h_pos.le]

/-- E6 in the numerical and physical variables. Setting the rounding array to
zero covers an ideal window. -/
theorem windowComparison (h κ : ℝ) (d : Cells n) (x : Faces n) (w e : Cells n)
    (average rounding : Faces n) :
    update h d (w + e) (flux κ x (w + e) + rounding) - update h d w average =
      update h d e (comparisonFlux κ x w e + discrepancy κ x w average rounding) := by
  rw [update_sub]
  funext i
  simp only [update, faceJump, Pi.add_apply, Pi.sub_apply, comparisonFlux, discrepancy]
  ring

/-- E1 with both endpoint updates written directly in terms of their input
fluxes. The reference traces, time-average bound, and rounding bound are the
finite physical data needed at one incoming window. -/
theorem nominalWindow (g : Geometry h x) (r : ReferenceTraces x w u)
    (nominal : ∀ i, |w i + e i| ≤ 1) {κ : ℝ} (klo : 1 / 40 ≤ κ) (khi : κ ≤ 1 / 20)
    {average rounding : Faces n}
    (time : BoundedFaces (κ * h / 25) (physicalFlux κ x u - average))
    (rounded : BoundedFaces (h / 8) rounding) :
    energy (faceJump x)
        (update h (faceJump x) (w + e) (flux κ x (w + e) + rounding) -
          update h (faceJump x) w average) ≤
      (1 + h / 4) * energy (faceJump x) e - κ * h / 8 * dissipation e + 10 * h^2 := by
  rw [windowComparison]
  have f := discrepancy_bound g r (by linarith : 0 ≤ κ) khi time rounded
  exact fullEvolution g (r.tube nominal) (f.mono (by linarith [g.h_pos])) klo khi

end

end Navier.FrozenTraceReplay.Entropy
