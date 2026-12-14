import Navier.Endpoint.Probe
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Reflection

/-! Directional support of signed endpoint observations on amount fields. Each column
of a rectangular transfer distributes one old cell's amount over the new mesh. An
injection on the new mesh has zero total amount and a finite `ℓ¹` budget. The exact
projection ranges over independent local injections. `History.Paired` checks the
defects along a supplied actual and reference path at each transfer. -/

namespace Navier.Endpoint.JointProbeBudget

open Matrix
open scoped NNReal BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A budget counts both the amount removed and the amount added. -/
def Admissible (B : ℝ) (e : ι → ℝ) : Prop := (∑ i, e i) = 0 ∧ (∑ i, |e i|) ≤ B

private theorem Admissible.smul {B s : ℝ} {e : ι → ℝ} (he : Admissible B e) (hs : |s| ≤ 1) :
    Admissible B (s • e) := by
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, he.1, mul_zero]
  · calc
      (∑ i, |(s • e) i|) = |s| * ∑ i, |e i| := by simp [abs_mul, Finset.mul_sum]
      _ ≤ 1 * ∑ i, |e i| := mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ B := by simpa only [one_mul] using he.2

def width [Nonempty ι] (w : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty w - Finset.univ.inf' Finset.univ_nonempty w

/-- Centering a row at its midrange preserves its pairing with a balanced residual. -/
theorem abs_pairing_le [Nonempty ι] {B : ℝ} {e : ι → ℝ} (he : Admissible B e) (w : ι → ℝ) :
    |w ⬝ᵥ e| ≤ B * width w / 2 := by
  let hi := Finset.univ.sup' Finset.univ_nonempty w
  let lo := Finset.univ.inf' Finset.univ_nonempty w
  let center := (hi + lo) / 2
  have bounds (i : ι) : lo ≤ w i ∧ w i ≤ hi :=
    ⟨Finset.inf'_le w (Finset.mem_univ i), Finset.le_sup' w (Finset.mem_univ i)⟩
  have order := (bounds (Classical.arbitrary ι)).1.trans (bounds _).2
  have bounded (i : ι) : |w i - center| ≤ (hi - lo) / 2 := by
    dsimp only [center]
    exact abs_le.mpr ⟨by linarith [(bounds i).1], by linarith [(bounds i).2]⟩
  have centered : (∑ i, (w i - center) * e i) = w ⬝ᵥ e := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, he.1, mul_zero, sub_zero,
      dotProduct]
  calc
    |w ⬝ᵥ e| = |∑ i, (w i - center) * e i| := by rw [centered]
    _ ≤ ∑ i, |(w i - center) * e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (hi - lo) / 2 * |e i| := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (bounded i) (abs_nonneg _)
    _ ≤ (hi - lo) / 2 * B := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left he.2 (by linarith)
    _ = B * width w / 2 := by change _ = B * (hi - lo) / 2; ring

/-- Transfer `t` units from `low` to `high`. The transfer vanishes on a singleton mesh. -/
def twoSite (high low : ι) (t : ℝ) : ι → ℝ := by
  classical exact fun i => (if i = high then t else 0) - (if i = low then t else 0)

theorem twoSite_admissible (high low : ι) {t : ℝ} (ht : 0 ≤ t) :
    Admissible (2 * t) (twoSite high low t) := by
  classical
  constructor
  · simp [twoSite, Finset.sum_sub_distrib]
  · calc
      (∑ i, |twoSite high low t i|) ≤
          ∑ i, ((if i = high then t else 0) + (if i = low then t else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [twoSite]
        split_ifs <;> simp [abs_of_nonneg ht, ht]
      _ = 2 * t := by simp [Finset.sum_add_distrib, two_mul]

theorem twoSite_pairing (w : ι → ℝ) (high low : ι) (t : ℝ) :
    w ⬝ᵥ twoSite high low t = t * (w high - w low) := by
  classical
  simp [dotProduct, twoSite, mul_sub, mul_ite, Finset.sum_sub_distrib]
  ring

/-- The maximizing residual is a transfer from a minimum to a maximum of this row. -/
theorem twoSite_extremizer [Nonempty ι] (w : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ high low, (∀ i, w low ≤ w i ∧ w i ≤ w high) ∧ Admissible B (twoSite high low (B / 2)) ∧
      w ⬝ᵥ twoSite high low (B / 2) = B * width w / 2 := by
  obtain ⟨high, _, hh⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  obtain ⟨low, _, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  refine ⟨high, low, ?_, ?_, ?_⟩
  · intro i
    rw [← hl, ← hh]
    exact ⟨Finset.inf'_le w (Finset.mem_univ i), Finset.le_sup' w (Finset.mem_univ i)⟩
  · convert twoSite_admissible high low (div_nonneg hB (by norm_num : (0 : ℝ) ≤ 2)) using 1
    ring
  · rw [twoSite_pairing, width, hh, hl]
    ring

theorem single_support [Nonempty ι] (w : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    IsGreatest ((fun e => w ⬝ᵥ e) '' {e | Admissible B e}) (B * width w / 2) := by
  obtain ⟨high, low, _, valid, attained⟩ := twoSite_extremizer w hB
  refine ⟨⟨twoSite high low (B / 2), valid, attained⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  exact (le_abs_self _).trans (abs_pairing_le he w)

/-- `Amount n` has `n + 1` cells, allowing every nonempty finite mesh size. -/
abbrev Amount (n : ℕ) := Fin (n + 1) → ℝ

/-- The column indexed by an old cell distributes its amount among the new cells. -/
structure Transfer (old new : ℕ) where
  matrix : Matrix (Fin (new + 1)) (Fin (old + 1)) ℝ
  nonneg : ∀ i j, 0 ≤ matrix i j
  columnSum : ∀ j, ∑ i, matrix i j = 1

variable {n k m : ℕ}

theorem Transfer.preserves_mass (T : Transfer n k) (x : Amount n) :
    (∑ i, (T.matrix *ᵥ x) i) = ∑ j, x j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, T.columnSum, one_mul]

/-- A conservative positive transfer pulls a terminal row into its previous range. -/
theorem Transfer.width_pull_le (T : Transfer n k) (w : Amount k) :
    width (w ᵥ* T.matrix) ≤ width w := by
  let hi := Finset.univ.sup' Finset.univ_nonempty w
  let lo := Finset.univ.inf' Finset.univ_nonempty w
  have lower (j) : lo ≤ (w ᵥ* T.matrix) j := calc
    lo = ∑ i, lo * T.matrix i j := by rw [← Finset.mul_sum, T.columnSum, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Finset.inf'_le w (Finset.mem_univ i)) (T.nonneg i j)
  have upper (j) : (w ᵥ* T.matrix) j ≤ hi := calc
    _ ≤ ∑ i, hi * T.matrix i j := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Finset.le_sup' w (Finset.mem_univ i)) (T.nonneg i j)
    _ = hi := by rw [← Finset.mul_sum, T.columnSum, mul_one]
  exact sub_le_sub (Finset.sup'_le _ _ fun j _ => upper j)
    (Finset.le_inf' _ _ fun j _ => lower j)

/-- Each budget belongs to an injection *after* its transfer, on the new mesh. -/
inductive History : ℕ → ℕ → Type where
  | done (size : ℕ) : History size size
  | step {old new last : ℕ} (T : Transfer old new) (budget : ℝ≥0)
      (later : History new last) : History old last

namespace History

/-- The common signed error evolves through the recorded maps and local budgets. -/
def Reaches : {n m : ℕ} → History n m → Amount n → Amount m → Prop
  | _, _, .done _, x, y => y = x
  | _, _, .step T B later, x, y => ∃ e, Admissible B e ∧ later.Reaches (T.matrix *ᵥ x + e) y

def pull : {n m : ℕ} → History n m → Amount m → Amount n
  | _, _, .done _, w => w
  | _, _, .step T _ later, w => later.pull w ᵥ* T.matrix

def allowance : {n m : ℕ} → History n m → Amount m → ℝ
  | _, _, .done _, _ => 0
  | _, _, .step _ B later, w => B * width (later.pull w) / 2 + later.allowance w

def totalBudget : {n m : ℕ} → History n m → ℝ
  | _, _, .done _ => 0
  | _, _, .step _ B later => B + later.totalBudget

theorem pull_width_le (h : History n m) (w : Amount m) : width (h.pull w) ≤ width w := by
  induction h with
  | done => exact le_rfl
  | step T _ later ih => exact (T.width_pull_le (later.pull w)).trans (ih w)

/-- Discarding the individual injection times gives this coarser bound. -/
theorem allowance_le_total (h : History n m) (w : Amount m) :
    h.allowance w ≤ h.totalBudget * width w / 2 := by
  induction h with
  | done => simp [allowance, totalBudget]
  | step T B later ih =>
    have localBound := mul_le_mul_of_nonneg_left (later.pull_width_le w) B.property
    dsimp only [allowance, totalBudget]
    rw [add_mul, add_div]
    exact add_le_add (div_le_div_of_nonneg_right localBound (by norm_num)) (ih w)

theorem reaches_mass (h : History n m) {x : Amount n} {y : Amount m} (reached : h.Reaches x y) :
    (∑ i, y i) = ∑ i, x i := by
  induction h with
  | done => rw [show y = x from reached]
  | step T B later ih =>
    obtain ⟨e, he, tail⟩ := reached
    rw [ih tail]
    simp only [Pi.add_apply, Finset.sum_add_distrib, T.preserves_mass, he.1, add_zero]

/-- The same chronology without residual injections. -/
def forward : {n m : ℕ} → History n m → Amount n → Amount m
  | _, _, .done _, x => x
  | _, _, .step T _ later, x => later.forward (T.matrix *ᵥ x)

theorem forward_pairing (h : History n m) (w : Amount m) (x : Amount n) :
    w ⬝ᵥ h.forward x = h.pull w ⬝ᵥ x := by
  induction h with
  | done => rfl
  | step T _ later ih => rw [forward, ih, Matrix.dotProduct_mulVec, pull]

private theorem reaches_affine (h : History n m) {x : Amount n} {y : Amount m}
    (hy : h.Reaches x y) (z : Amount n) {s : ℝ} (hs : |s| ≤ 1) :
    h.Reaches (z + s • x) (h.forward z + s • y) := by
  induction h with
  | done => rw [show y = x from hy]; rfl
  | step T B later ih =>
    obtain ⟨e, he, reached⟩ := hy
    refine ⟨s • e, he.smul hs, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc, ← smul_add]
    exact ih reached (T.matrix *ᵥ z)

/-- The local rows use the suffix strictly following the injection. Each maximizing
source may be selected independently in the class described by `Reaches`. -/
theorem directional_support (h : History n m) (w : Amount m) (x : Amount n) :
    IsGreatest ((fun y => w ⬝ᵥ y) '' {y | h.Reaches x y})
      (h.pull w ⬝ᵥ x + h.allowance w) := by
  induction h with
  | done size =>
    refine ⟨⟨x, rfl, by simp [pull, allowance]⟩, ?_⟩
    rintro _ ⟨y, (rfl : y = x), rfl⟩
    simp [pull, allowance]
  | step T B later ih =>
    obtain ⟨hi, lo, _, he, best⟩ := twoSite_extremizer (later.pull w) B.property
    let e := twoSite hi lo ((B : ℝ) / 2)
    have localValue : later.pull w ⬝ᵥ e = B * width (later.pull w) / 2 := best
    obtain ⟨y, reaches, value⟩ := (ih w (T.matrix *ᵥ x + e)).1
    refine ⟨⟨y, ⟨e, he, reaches⟩, ?_⟩, ?_⟩
    · rw [value, dotProduct_add, Matrix.dotProduct_mulVec, localValue]
      simp only [pull, allowance, add_assoc]
    · rintro _ ⟨z, ⟨d, hd, hz⟩, rfl⟩
      have tail := (ih w (T.matrix *ᵥ x + d)).2 ⟨z, hz, rfl⟩
      rw [dotProduct_add, Matrix.dotProduct_mulVec] at tail
      have localBound := (le_abs_self _).trans (abs_pairing_le hd (later.pull w))
      dsimp only [pull, allowance]
      linarith

/-- Every value in the projected interval occurs in the independent local-budget class. -/
theorem directional_range (h : History n m) (w : Amount m) (x : Amount n) :
    (fun y => w ⬝ᵥ y) '' {y | h.Reaches x y} =
      Set.Icc (h.pull w ⬝ᵥ x - h.allowance w) (h.pull w ⬝ᵥ x + h.allowance w) := by
  let c := h.pull w ⬝ᵥ x
  let A := h.allowance w
  let values := (fun y => w ⬝ᵥ y) '' {y | h.Reaches x y}
  have best : IsGreatest values (c + A) := h.directional_support w x
  have interpolate {v : ℝ} (hv : v ∈ values) {s : ℝ} (hs : |s| ≤ 1) :
      c + s * (v - c) ∈ values := by
    obtain ⟨y, hy, rfl⟩ := hv
    let z := (1 - s) • x
    have start : z + s • x = x := by simp [z, ← add_smul]
    have reached := h.reaches_affine hy z hs
    rw [start] at reached
    refine ⟨_, reached, ?_⟩
    change w ⬝ᵥ (h.forward z + s • y) = _
    rw [dotProduct_add, forward_pairing, dotProduct_smul]
    simp only [dotProduct_smul, smul_eq_mul, c]
    ring
  ext v
  change v ∈ values ↔ v ∈ Set.Icc (c - A) (c + A)
  constructor
  · intro hv
    have opposite := best.2 (interpolate hv (s := -1) (by norm_num))
    exact ⟨by linarith, best.2 hv⟩
  · rintro ⟨low, high⟩
    by_cases hA : A = 0
    · have eq : v = c + A := by linarith
      exact eq ▸ best.1
    · have pos : 0 < A := lt_of_le_of_ne (by linarith) (Ne.symm hA)
      have ratio : |(v - c) / A| ≤ 1 := abs_le.mpr
        ⟨(le_div_iff₀ pos).mpr (by linarith), (div_le_iff₀ pos).mpr (by linarith)⟩
      have hit := interpolate best.1 ratio
      rwa [show c + ((v - c) / A) * ((c + A) - c) = v by field_simp; ring] at hit

/-- Two terminal probe observations of the same evolving amount error. -/
def joint (h : History n m) (p q : Probe (m + 1)) (x : Amount n) : Set (ℝ × ℝ) :=
  (fun y => (p.observe y, q.observe y)) '' {y | h.Reaches x y}

def probeRow (p q : Probe (m + 1)) (a b : ℝ) : Amount m :=
  a • (fun i => (p.weight i : ℝ)) + b • (fun i => (q.weight i : ℝ))

theorem probeRow_pairing (p q : Probe (m + 1)) (a b : ℝ) (y : Amount m) :
    probeRow p q a b ⬝ᵥ y = a * p.observe y + b * q.observe y := by
  rw [probeRow, add_dotProduct, smul_dotProduct, smul_dotProduct]
  rfl

theorem joint_direction_range (h : History n m) (p q : Probe (m + 1)) (x : Amount n) (a b : ℝ) :
    let w := probeRow p q a b
    (fun z : ℝ × ℝ => a * z.1 + b * z.2) '' h.joint p q x =
      Set.Icc (h.pull w ⬝ᵥ x - h.allowance w) (h.pull w ⬝ᵥ x + h.allowance w) := by
  dsimp only
  rw [joint, Set.image_image, ← h.directional_range]
  exact congrArg (fun f => f '' {y | h.Reaches x y}) (funext fun y => (probeRow_pairing p q a b y).symm)

/-- A caller can select any directions, including one-sided inequalities with different limits. -/
theorem selected_halfspaces_iff {D : Type*} (directions : Set D) (a b limit : D → ℝ)
    (h : History n m) (p q : Probe (m + 1)) (x : Amount n) :
    (∀ z ∈ h.joint p q x, ∀ d ∈ directions, a d * z.1 + b d * z.2 ≤ limit d) ↔
      ∀ d ∈ directions, let w := probeRow p q (a d) (b d)
        h.pull w ⬝ᵥ x + h.allowance w ≤ limit d := by
  constructor
  · intro safe d hd
    obtain ⟨y, hy, value⟩ := (h.directional_support (probeRow p q (a d) (b d)) x).1
    dsimp only at value ⊢
    rw [← value, probeRow_pairing]
    exact safe _ ⟨y, hy, rfl⟩ d hd
  · rintro caps _ ⟨y, hy, rfl⟩ d hd
    have bound := (h.directional_support (probeRow p q (a d) (b d)) x).2 ⟨y, hy, rfl⟩
    exact (probeRow_pairing p q (a d) (b d) y) ▸ bound.trans (caps d hd)

/-- The local budget is checked against the actual amount defect minus the reference
amount defect on that same step. The two paths retain their own states across the mesh change. -/
inductive Paired : {n m : ℕ} → History n m → Amount n → Amount n → Amount m → Amount m → Prop where
  | done {n : ℕ} (actual reference : Amount n) : Paired (.done n) actual reference actual reference
  | step {n k m : ℕ} {T : Transfer n k} {B : ℝ≥0} {later : History k m}
      {actual reference : Amount n} {nextActual nextReference : Amount k}
      {finalActual finalReference : Amount m}
      (defects : Admissible B ((nextActual - T.matrix *ᵥ actual) - (nextReference - T.matrix *ᵥ reference)))
      (tail : Paired later nextActual nextReference finalActual finalReference) :
      Paired (.step T B later) actual reference finalActual finalReference

theorem Paired.reaches {h : History n m} {x r : Amount n} {y s : Amount m}
    (trace : Paired h x r y s) : h.Reaches (x - r) (y - s) := by
  induction trace with
  | done => rfl
  | @step n k m T B later x r u v y s defects tail ih =>
    refine ⟨_, defects, ?_⟩
    have eq : T.matrix *ᵥ (x - r) + ((u - T.matrix *ᵥ x) - (v - T.matrix *ᵥ r)) = u - v := by
      rw [Matrix.mulVec_sub]
      abel
    rwa [eq]

theorem Paired.terminal_joint {h : History n m} {x r : Amount n} {y s : Amount m}
    (trace : Paired h x r y s) (p q : Probe (m + 1)) :
    (p.observe y - p.observe s, q.observe y - q.observe s) ∈ h.joint p q (x - r) := by
  refine ⟨y - s, trace.reaches, ?_⟩
  simp [Probe.observe, mul_sub, Finset.sum_sub_distrib]

theorem Paired.directional_enclosure {h : History n m} {x r : Amount n} {y s : Amount m}
    (trace : Paired h x r y s) (p q : Probe (m + 1)) (a b : ℝ) :
    let w := probeRow p q a b
    a * (p.observe y - p.observe s) + b * (q.observe y - q.observe s) ∈
      Set.Icc (h.pull w ⬝ᵥ (x - r) - h.allowance w) (h.pull w ⬝ᵥ (x - r) + h.allowance w) := by
  dsimp only
  rw [← h.joint_direction_range p q (x - r) a b]
  exact ⟨_, trace.terminal_joint p q, rfl⟩

/-- A retained nonnegative pair on the new mesh whose reference follows the map exactly. -/
structure NonnegativeStep (T : Transfer n k) (B : ℝ≥0) (x r : Amount n) (y s : Amount k) : Prop where
  reference : T.matrix *ᵥ r = s
  residual : Admissible B (y - T.matrix *ᵥ x)
  targets : ∀ i, 0 ≤ y i ∧ 0 ≤ s i

theorem NonnegativeStep.cons {T : Transfer n k} {B : ℝ≥0} {h : History k m}
    {x r : Amount n} {u v : Amount k} {y s : Amount m}
    (edge : NonnegativeStep T B x r u v) (tail : Paired h u v y s) :
    Paired (.step T B h) x r y s := by
  apply Paired.step _ tail
  simpa only [edge.reference, sub_self, sub_zero] using edge.residual

end History

namespace Controls

open History

def identityTransfer (n : ℕ) : Transfer n n where
  matrix := 1
  nonneg := Matrix.zero_le_one_elem
  columnSum j := by simp [Matrix.one_apply]

def repeated (B : ℝ≥0) : ℕ → History 1 1
  | 0 => .done 1
  | k + 1 => .step (identityTransfer 1) B (repeated B k)

private theorem aligned_reaches (B : ℝ≥0) (k : ℕ) (x : Amount 1) :
    let e : Amount 1 := twoSite 0 1 ((B : ℝ) / 2)
    (repeated B k).Reaches x (x + (k : ℝ) • e) := by
  dsimp only
  let e : Amount 1 := twoSite 0 1 ((B : ℝ) / 2)
  have valid : Admissible B e := by
    have ht : 0 ≤ (B : ℝ) / 2 := by positivity
    have moved := twoSite_admissible (0 : Fin 2) 1 ht
    exact ⟨moved.1, moved.2.trans (le_of_eq (by ring))⟩
  induction k generalizing x with
  | zero => simp [repeated, Reaches]
  | succ k ih =>
    refine ⟨e, valid, ?_⟩
    change (repeated B k).Reaches ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x + e) (x + _ • e)
    rw [Matrix.one_mulVec, Nat.cast_succ, add_smul, one_smul, add_comm ((k : ℝ) • e), ← add_assoc]
    exact ih (x + e)

/-- Repeating the same balanced transfer gives the full unsigned total in the signed
contrast. Taking the per-step budget inversely proportional to the step count preserves the signal. -/
theorem aligned_residuals_accumulate (B : ℝ≥0) (k : ℕ) :
    let e : Amount 1 := twoSite 0 1 ((B : ℝ) / 2)
    let w : Amount 1 := ![1, -1]
    (repeated B k).Reaches 0 ((k : ℝ) • e) ∧ w ⬝ᵥ ((k : ℝ) • e) = (k : ℝ) * B := by
  dsimp only
  refine ⟨by simpa using aligned_reaches B k 0, ?_⟩
  rw [dotProduct_smul, twoSite_pairing]
  norm_num

private theorem width_two (w : Amount 1) : width w = |w 0 - w 1| := by
  simp [width, Finset.univ_fin2, max_sub_min_eq_abs]
  exact abs_sub_comm _ _

def oneStep : History 1 1 := .step (identityTransfer 1) 2 (.done 1)

def firstProbe := Probe.single (0 : Fin 2) 1
def lastProbe := Probe.single (1 : Fin 2) 1

private theorem projected_control (p q : Probe 2) (a b : ℝ) :
    let w := probeRow p q a b
    (fun z : ℝ × ℝ => a * z.1 + b * z.2) '' oneStep.joint p q 0 =
      Set.Icc (-|w 0 - w 1|) |w 0 - w 1| := by
  dsimp only
  rw [oneStep.joint_direction_range]
  simp [oneStep, allowance, pull, width_two]

/-- Both probes use the same residual. Aligning the second row with the first or with the
opposite cell leaves both marginal intervals fixed and changes the sum direction. -/
theorem equal_marginals_opposed_joint :
    let aligned := oneStep.joint firstProbe firstProbe 0
    let opposed := oneStep.joint firstProbe lastProbe 0
    let I := Set.Icc (-1 : ℝ) 1
    Prod.fst '' aligned = I ∧ Prod.snd '' aligned = I ∧
      Prod.fst '' opposed = I ∧ Prod.snd '' opposed = I ∧
      (fun z : ℝ × ℝ => z.1 + z.2) '' aligned = Set.Icc (-2 : ℝ) 2 ∧
      (fun z : ℝ × ℝ => z.1 + z.2) '' opposed = {0} := by
  have along (a b : ℝ) := projected_control firstProbe firstProbe a b
  have against (a b : ℝ) := projected_control firstProbe lastProbe a b
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [probeRow, firstProbe, Probe.single] using along 1 0
  · simpa [probeRow, firstProbe, Probe.single] using along 0 1
  · simpa [probeRow, firstProbe, lastProbe, Probe.single] using against 1 0
  · simpa [probeRow, firstProbe, lastProbe, Probe.single] using against 0 1
  · convert along 1 1 using 1
    · simp
    · norm_num [probeRow, firstProbe, Probe.single]
  · simpa [probeRow, firstProbe, lastProbe, Probe.single] using against 1 1

/-- Coarsen two amounts to their sum, then split the single amount equally. -/
def coarsen : Transfer 1 0 where
  matrix := fun _ _ => 1
  nonneg _ _ := zero_le_one
  columnSum _ := by simp

def splitEvenly : Transfer 0 1 where
  matrix := fun _ _ => 1 / 2
  nonneg _ _ := by norm_num
  columnSum _ := by norm_num [Fin.sum_univ_two]

def remesh (early late : ℝ≥0) : History 1 1 :=
  .step (identityTransfer 1) early (.step coarsen 0 (.step splitEvenly late (.done 1)))

/-- The same rectangular maps, total budget and homogeneous endpoint transition yield
different exact contrast intervals when the injection moves from before coarsening to after splitting. -/
theorem same_total_different_chronology (B : ℝ≥0) :
    let early := remesh B 0
    let late := remesh 0 B
    let w : Amount 1 := ![1, -1]
    early.totalBudget = late.totalBudget ∧ (∀ x, early.forward x = late.forward x) ∧
      (fun y => w ⬝ᵥ y) '' {y | early.Reaches 0 y} = {0} ∧
      (fun y => w ⬝ᵥ y) '' {y | late.Reaches 0 y} = Set.Icc (-(B : ℝ)) B := by
  dsimp only
  refine ⟨by simp [remesh, totalBudget], fun _ => rfl, ?_, ?_⟩
  · rw [directional_range]
    norm_num [remesh, allowance, pull, width_two, coarsen, splitEvenly, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]
    exact Or.inr (sub_self _)
  · rw [directional_range]
    norm_num [remesh, allowance, pull, width_two]

/-- On a common positive baseline, both paths use the same two-cell injection. The six
local records show all intermediate actual and reference amounts. Coarsening absorbs the
early injection. The late injection yields the two signed observations `t` and `-t`. -/
theorem nonnegative_control_paths (B : ℝ≥0) (t : ℝ) (ht : |t| ≤ (B : ℝ) / 2) :
    let c : ℝ := (B : ℝ) + 1
    let r : Amount 1 := fun _ => c
    let u : Amount 1 := r + ![t, -t]
    let middle : Amount 0 := fun _ => 2 * c
    (∀ i, 0 ≤ r i) ∧
      NonnegativeStep (identityTransfer 1) B r r u r ∧
      NonnegativeStep coarsen 0 u r middle middle ∧ NonnegativeStep splitEvenly 0 middle middle r r ∧
      NonnegativeStep (identityTransfer 1) 0 r r r r ∧
      NonnegativeStep coarsen 0 r r middle middle ∧ NonnegativeStep splitEvenly B middle middle u r ∧
      (remesh B 0).Paired r r r r ∧ (remesh 0 B).Paired r r u r ∧
      firstProbe.observe u - firstProbe.observe r = t ∧ lastProbe.observe u - lastProbe.observe r = -t := by
  intro c r u middle
  have hr (i) : 0 ≤ r i := by dsimp [r, c]; positivity
  have hm (i) : 0 ≤ middle i := by dsimp [middle, c]; positivity
  obtain ⟨tl, tu⟩ := abs_le.mp ht
  have hu (i) : 0 ≤ u i := by
    fin_cases i
    · change 0 ≤ ((B : ℝ) + 1) + t
      linarith [B.property]
    · change 0 ≤ ((B : ℝ) + 1) + -t
      linarith [B.property]
  have budget : Admissible B (u - r) := by
    rw [show u - r = ![t, -t] by dsimp only [u]; abel]
    constructor
    · simp [Fin.sum_univ_two]
    · change (∑ i : Fin 2, |![t, -t] i|) ≤ (B : ℝ)
      rw [Fin.sum_univ_two]
      change |t| + |-t| ≤ _
      rw [abs_neg]
      linarith
  have idr : (identityTransfer 1).matrix *ᵥ r = r := Matrix.one_mulVec _
  have cr : coarsen.matrix *ᵥ r = middle := by
    funext i
    change (∑ j : Fin 2, 1 * r j) = 2 * c
    rw [Fin.sum_univ_two]
    change 1 * c + 1 * c = 2 * c
    ring
  have cu : coarsen.matrix *ᵥ u = middle := by
    funext i
    change (∑ j : Fin 2, 1 * u j) = 2 * c
    rw [Fin.sum_univ_two]
    change 1 * (c + t) + 1 * (c + -t) = 2 * c
    ring
  have sr : splitEvenly.matrix *ᵥ middle = r := by
    funext i
    norm_num [splitEvenly, Matrix.mulVec, dotProduct, middle, r]
    ring
  have noError {d : ℕ} (v : Amount d) : Admissible (0 : ℝ) (v - v) := by simp [Admissible]
  have inject : NonnegativeStep (identityTransfer 1) B r r u r :=
    ⟨idr, by rwa [idr], fun i => ⟨hu i, hr i⟩⟩
  have erase : NonnegativeStep coarsen 0 u r middle middle :=
    ⟨cr, by rw [cu]; exact noError middle, fun i => ⟨hm i, hm i⟩⟩
  have redistribute : NonnegativeStep splitEvenly 0 middle middle r r :=
    ⟨sr, by rw [sr]; exact noError r, fun i => ⟨hr i, hr i⟩⟩
  have hold : NonnegativeStep (identityTransfer 1) 0 r r r r :=
    ⟨idr, by rw [idr]; exact noError r, fun i => ⟨hr i, hr i⟩⟩
  have collect : NonnegativeStep coarsen 0 r r middle middle :=
    ⟨cr, by rw [cr]; exact noError middle, fun i => ⟨hm i, hm i⟩⟩
  have deliver : NonnegativeStep splitEvenly B middle middle u r :=
    ⟨sr, by rwa [sr], fun i => ⟨hu i, hr i⟩⟩
  refine ⟨hr, inject, erase, redistribute, hold, collect, deliver,
    inject.cons (erase.cons (redistribute.cons (.done r r))),
    hold.cons (collect.cons (deliver.cons (.done u r))), ?_, ?_⟩
  · rw [firstProbe, Probe.single_observe, Probe.single_observe]
    simp only [Rat.cast_one, one_mul]
    change c + t - c = t
    ring
  · rw [lastProbe, Probe.single_observe, Probe.single_observe]
    simp only [Rat.cast_one, one_mul]
    change c + -t - c = -t
    ring

end Controls

end
end Navier.Endpoint.JointProbeBudget

/-- info: 'Navier.Endpoint.JointProbeBudget.abs_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.abs_pairing_le

/-- info: 'Navier.Endpoint.JointProbeBudget.twoSite_extremizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.twoSite_extremizer

/-- info: 'Navier.Endpoint.JointProbeBudget.single_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.single_support

/-- info: 'Navier.Endpoint.JointProbeBudget.Transfer.preserves_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.Transfer.preserves_mass

/-- info: 'Navier.Endpoint.JointProbeBudget.Transfer.width_pull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.Transfer.width_pull_le

/-- info: 'Navier.Endpoint.JointProbeBudget.History.directional_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.History.directional_support

/-- info: 'Navier.Endpoint.JointProbeBudget.History.directional_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.History.directional_range

/-- info: 'Navier.Endpoint.JointProbeBudget.History.allowance_le_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.History.allowance_le_total

/-- info: 'Navier.Endpoint.JointProbeBudget.History.joint_direction_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.History.joint_direction_range

/-- info: 'Navier.Endpoint.JointProbeBudget.History.selected_halfspaces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.History.selected_halfspaces_iff

/-- info: 'Navier.Endpoint.JointProbeBudget.History.Paired.directional_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.History.Paired.directional_enclosure

/-- info: 'Navier.Endpoint.JointProbeBudget.Controls.aligned_residuals_accumulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.Controls.aligned_residuals_accumulate

/-- info: 'Navier.Endpoint.JointProbeBudget.Controls.equal_marginals_opposed_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.Controls.equal_marginals_opposed_joint

/-- info: 'Navier.Endpoint.JointProbeBudget.Controls.same_total_different_chronology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.Controls.same_total_different_chronology

/-- info: 'Navier.Endpoint.JointProbeBudget.Controls.nonnegative_control_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.JointProbeBudget.Controls.nonnegative_control_paths
