import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform read at small quadratic loss

Each word supplies its own finite mass-orthonormal eigenbasis. The quadratic loss and
the signed read below use that same basis. A uniform criterion on full balls follows
from a threshold estimate in one direction and an explicit, norm-saturating vector
in the other. Realization of these diagonal data by a word is a separate hypothesis.
-/

namespace Max.UniformLowLossRead

noncomputable section

open scoped BigOperators
open Filter
open scoped Topology

set_option autoImplicit false

/-- Mass-normalized diagonal data on one declared linear starting domain. -/
structure Diagonal where
  dim : ℕ
  eigen : Fin dim → ℝ
  row : Fin dim → ℝ
  eigen_nonneg : ∀ i, 0 ≤ eigen i
  eigen_le_one : ∀ i, eigen i ≤ 1
  kernel : ∀ i, eigen i = 0 → row i = 0

abbrev Input (D : Diagonal) := Fin D.dim → ℝ

/-- Squared starting norm. -/
def mass {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2

def pair {n : ℕ} (a v : Fin n → ℝ) : ℝ := ∑ i, a i * v i

def Diagonal.loss (D : Diagonal) (v : Input D) : ℝ := ∑ i, D.eigen i * v i ^ 2

def Diagonal.read (D : Diagonal) (v : Input D) : ℝ := pair D.row v

/-- Orthogonal projection onto the coordinates with eigenvalues in `(0,t]`. -/
def Diagonal.low (D : Diagonal) (t : ℝ) (v : Input D) : Input D :=
  fun i => if 0 < D.eigen i ∧ D.eigen i ≤ t then v i else 0

def Diagonal.lowWeight (D : Diagonal) (t : ℝ) : ℝ := mass (D.low t D.row)

private def Diagonal.high (D : Diagonal) (t : ℝ) (v : Input D) : Input D :=
  fun i => if t < D.eigen i then v i else 0

theorem mass_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem Diagonal.loss_nonneg (D : Diagonal) (v : Input D) : 0 ≤ D.loss v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.eigen_nonneg i) (sq_nonneg (v i))

theorem Diagonal.loss_le_mass (D : Diagonal) (v : Input D) : D.loss v ≤ mass v := by
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg (v i)) (D.eigen_le_one i)

theorem Diagonal.read_eq_zero_of_loss_eq_zero (D : Diagonal) (v : Input D)
    (hz : D.loss v = 0) : D.read v = 0 := by
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (D.eigen_nonneg i) (sq_nonneg (v i)))).mp hz
  unfold Diagonal.read pair
  apply Finset.sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp (hz' i hi) with h | h
  · simp [D.kernel i h]
  · simp [pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h]

theorem Diagonal.lowWeight_nonneg (D : Diagonal) (t : ℝ) : 0 ≤ D.lowWeight t :=
  mass_nonneg _

theorem Diagonal.lowWeight_mono (D : Diagonal) : Monotone D.lowWeight := by
  intro s t hst
  unfold Diagonal.lowWeight mass
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : 0 < D.eigen i ∧ D.eigen i ≤ s
  · simp [Diagonal.low, hs, hs.2.trans hst]
  · simp only [Diagonal.low, if_neg hs, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

private theorem abs_pair_le {n : ℕ} (a v : Fin n → ℝ) :
    |pair a v| ≤ Real.sqrt (mass a) * Real.sqrt (mass v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (mass_nonneg a)]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a v)

private theorem Diagonal.split_read (D : Diagonal) (t : ℝ) (v : Input D) :
    D.read v = pair (D.low t D.row) v + pair D.row (D.high t v) := by
  unfold Diagonal.read pair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : D.eigen i = 0
  · simp [D.kernel i hz, Diagonal.low]
  · have hp := lt_of_le_of_ne (D.eigen_nonneg i) (Ne.symm hz)
    by_cases h : D.eigen i ≤ t
    · simp [Diagonal.low, Diagonal.high, hp, h, not_lt.mpr h]
    · simp [Diagonal.low, Diagonal.high, hp, h, lt_of_not_ge h]

private theorem Diagonal.high_mass_le (D : Diagonal) {t : ℝ} (ht : 0 < t) (v : Input D) :
    mass (D.high t v) ≤ D.loss v / t := by
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : t < D.eigen i
  · simp only [Diagonal.high, if_pos h]
    exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
  · simp [Diagonal.high, h, mul_nonneg (D.eigen_nonneg i) (sq_nonneg (v i))]

/-- The low spectral read uses the norm radius. The high read uses the actual loss. -/
theorem Diagonal.two_scale (D : Diagonal) {R G t : ℝ} (hR : 0 ≤ R) (hG : 0 ≤ G)
    (ht : 0 < t) (rowBound : mass D.row ≤ G ^ 2) (v : Input D) (cap : mass v ≤ R ^ 2) :
    |D.read v| ≤ R * Real.sqrt (D.lowWeight t) + G * Real.sqrt (D.loss v / t) := by
  have hv : Real.sqrt (mass v) ≤ R := (Real.sqrt_le_iff).mpr ⟨hR, cap⟩
  have hg : Real.sqrt (mass D.row) ≤ G := (Real.sqrt_le_iff).mpr ⟨hG, rowBound⟩
  rw [D.split_read t v]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm R]
    exact (abs_pair_le _ _).trans
      (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
  · exact (abs_pair_le _ _).trans (mul_le_mul hg (Real.sqrt_le_sqrt (D.high_mass_le ht v))
      (Real.sqrt_nonneg _) hG)

private theorem mass_scale {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    mass (fun i => c * v i) = c ^ 2 * mass v := by
  simp [mass, mul_pow, Finset.mul_sum]

private theorem pair_scale {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) :
    pair a (fun i => c * v i) = c * pair a v := by
  simp only [pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem Diagonal.pair_low (D : Diagonal) (t : ℝ) :
    pair D.row (D.low t D.row) = D.lowWeight t := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 < D.eigen i ∧ D.eigen i ≤ t <;> simp [Diagonal.low, h, pow_two]

/-- A specific vector attaining the low read weight at the requested radius. -/
def Diagonal.lowWitness (D : Diagonal) (t R : ℝ) : Input D :=
  fun i => R / Real.sqrt (D.lowWeight t) * D.low t D.row i

theorem Diagonal.lowWitness_spec (D : Diagonal) {t R : ℝ} (hR : 0 < R)
    (hw : 0 < D.lowWeight t) :
    mass (D.lowWitness t R) = R ^ 2 ∧
    D.read (D.lowWitness t R) = R * Real.sqrt (D.lowWeight t) ∧
    0 < D.loss (D.lowWitness t R) ∧ D.loss (D.lowWitness t R) ≤ t * R ^ 2 := by
  have hs := Real.sqrt_pos.mpr hw
  have hs2 := Real.sq_sqrt hw.le
  have hm : mass (D.lowWitness t R) = R ^ 2 := by
    unfold Diagonal.lowWitness
    rw [mass_scale]
    change (R / Real.sqrt (D.lowWeight t)) ^ 2 * D.lowWeight t = R ^ 2
    rw [div_pow, hs2]
    field_simp
  have hr : D.read (D.lowWitness t R) = R * Real.sqrt (D.lowWeight t) := by
    unfold Diagonal.read Diagonal.lowWitness
    rw [pair_scale, D.pair_low]
    field_simp
    nlinarith only [hs2]
  have hl : D.loss (D.lowWitness t R) ≤ t * mass (D.lowWitness t R) := by
    rw [mass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : 0 < D.eigen i ∧ D.eigen i ≤ t
    · exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
    · simp [Diagonal.lowWitness, Diagonal.low, h]
  refine ⟨hm, hr, lt_of_le_of_ne (D.loss_nonneg _) ?_, hm ▸ hl⟩
  intro heq
  exact (mul_pos hR hs).ne' (hr ▸ D.read_eq_zero_of_loss_eq_zero _ heq.symm)

/-- The exact finite sum for the squared multiplier. Division at a zero eigenvalue
contributes zero because the row vanishes there. -/
def Diagonal.sharpSq (D : Diagonal) : ℝ := ∑ i, D.row i ^ 2 / D.eigen i

/-- The inverse-weighted read vector attains the least squared multiplier. -/
theorem Diagonal.sharpSq_iff (D : Diagonal) {C : ℝ} (hC : 0 ≤ C) :
    (∀ v, D.read v ^ 2 ≤ C * D.loss v) ↔ D.sharpSq ≤ C := by
  let z : Input D := fun i => D.row i / D.eigen i
  have hr : D.read z = D.sharpSq := by
    unfold Diagonal.read pair Diagonal.sharpSq
    exact Finset.sum_congr rfl fun i _ => by dsimp [z]; ring
  have hl : D.loss z = D.sharpSq := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : D.eigen i = 0
    · simp [z, he]
    · dsimp [z]
      field_simp
  constructor
  · intro H
    have b := H z
    rw [hl, hr] at b
    by_contra! h
    exact (mul_pos (sub_pos.mpr h) (hC.trans_lt h)).not_ge (by nlinarith only [b])
  · intro H v
    have weighted : D.read v ^ 2 ≤ D.sharpSq * D.loss v := by
      unfold Diagonal.read pair Diagonal.sharpSq Diagonal.loss
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun i _ => div_nonneg (sq_nonneg _) (D.eigen_nonneg i))
        (fun i _ => mul_nonneg (D.eigen_nonneg i) (sq_nonneg _)) (fun i _ => ?_)
      by_cases he : D.eigen i = 0
      · simp [D.kernel i he]
      · apply le_of_eq
        field_simp
    exact weighted.trans (mul_le_mul_of_nonneg_right H (D.loss_nonneg v))

/-- Uniform disappearance of positive low-eigenvalue weight. Monotonicity extends the
bound at the given threshold to every smaller positive threshold. -/
def UniformLowWeight {W : Type*} (family : W → Diagonal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ w, (family w).lowWeight t < ε

/-- A single loss tolerance works for all words and all inputs in their radius-`R` balls. -/
def UniformRead {W : Type*} (family : W → Diagonal) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ w (v : Input (family w)),
    mass v ≤ R ^ 2 → (family w).loss v < η → |(family w).read v| < ε

/-- Sequential formulation allowing the word and its starting dimension to vary. -/
def SequentialRead {W : Type*} (family : W → Diagonal) (R : ℝ) : Prop :=
  ∀ (w : ℕ → W) (v : (k : ℕ) → Input (family (w k))), (∀ k, mass (v k) ≤ R ^ 2) →
    Tendsto (fun k => (family (w k)).loss (v k)) atTop (𝓝 0) →
    Tendsto (fun k => |(family (w k)).read (v k)|) atTop (𝓝 0)

theorem UniformLowWeight.uniformRead {W : Type*} {family : W → Diagonal} {R G : ℝ}
    (h : UniformLowWeight family) (hR : 0 < R) (hG : 0 ≤ G)
    (rowBound : ∀ w, mass (family w).row ≤ G ^ 2) : UniformRead family R := by
  intro ε hε
  let a := ε / (2 * R)
  let b := ε / (2 * (G + 1))
  have ha : 0 < a := div_pos hε (by positivity)
  have hG' : 0 < G + 1 := by linarith
  have hb : 0 < b := div_pos hε (by positivity)
  obtain ⟨t, ht, _, htail⟩ := h (a ^ 2) (sq_pos_of_pos ha)
  refine ⟨t * b ^ 2, mul_pos ht (sq_pos_of_pos hb), ?_⟩
  intro w v hv hδ
  have low := (Real.sqrt_lt' ha).mpr (htail w)
  have high : Real.sqrt ((family w).loss v / t) < b := (Real.sqrt_lt' hb).mpr
    ((div_lt_iff₀ ht).mpr (by simpa [mul_comm] using hδ))
  have first := mul_lt_mul_of_pos_left low hR
  have second := (mul_le_mul_of_nonneg_right (show G ≤ G + 1 by linarith)
    (Real.sqrt_nonneg ((family w).loss v / t))).trans_lt (mul_lt_mul_of_pos_left high hG')
  have split := (family w).two_scale hR.le hG ht (rowBound w) v hv
  refine split.trans_lt ((add_lt_add first second).trans_eq ?_)
  dsimp [a, b]
  field_simp
  ring

theorem UniformRead.sequential {W : Type*} {family : W → Diagonal} {R : ℝ}
    (h : UniformRead family R) : SequentialRead family R := by
  intro w v cap small
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, bound⟩ := h ε hε
  filter_upwards [Metric.tendsto_nhds.mp small η hη] with k hk
  simp only [Real.dist_eq, sub_zero, abs_abs] at hk ⊢
  exact bound (w k) (v k) (cap k) ((le_abs_self _).trans_lt hk)

/-- Failure of the uniform spectral limit produces positive actual losses tending to zero
and positive signed reads bounded away from zero, with every input on the norm sphere. -/
theorem adverse_sequence {W : Type*} {family : W → Diagonal} {R : ℝ} (hR : 0 < R)
    (bad : ¬ UniformLowWeight family) :
    ∃ (a : ℝ) (w : ℕ → W) (v : (k : ℕ) → Input (family (w k))), 0 < a ∧
      (∀ k, mass (v k) = R ^ 2 ∧ 0 < (family (w k)).loss (v k) ∧
        (family (w k)).loss (v k) ≤ (1 / ((k : ℝ) + 1)) * R ^ 2 ∧
        a ≤ (family (w k)).read (v k)) ∧
      Tendsto (fun k => (family (w k)).loss (v k)) atTop (𝓝 0) := by
  unfold UniformLowWeight at bad
  push Not at bad
  obtain ⟨ε, hε, bad⟩ := bad
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have h1 (k : ℕ) : t k ≤ 1 := by
    dsimp [t]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  choose w hw using fun k => bad (t k) (ht k) (h1 k)
  let v (k : ℕ) := (family (w k)).lowWitness (t k) R
  have spec (k : ℕ) := (family (w k)).lowWitness_spec hR (hε.trans_le (hw k))
  refine ⟨R * Real.sqrt ε, w, v, mul_pos hR (Real.sqrt_pos.mpr hε), ?_, ?_⟩
  · intro k
    obtain ⟨hm, hr, hp, hl⟩ := spec k
    refine ⟨hm, hp, hl, ?_⟩
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hw k)) hR.le).trans_eq hr.symm
  · refine squeeze_zero (fun k => (spec k).2.2.1.le) (fun k => (spec k).2.2.2) ?_
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (R ^ 2)

theorem SequentialRead.uniformLowWeight {W : Type*} {family : W → Diagonal} {R : ℝ}
    (h : SequentialRead family R) (hR : 0 < R) : UniformLowWeight family := by
  by_contra bad
  obtain ⟨a, w, v, ha, spec, small⟩ := adverse_sequence hR bad
  have lim := h w v (fun k => (spec k).1.le) small
  have : a ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds lim
    (fun k => (spec k).2.2.2.trans (le_abs_self _))
  exact ha.not_ge this

/-- On full linear-domain balls the aggregate spectral condition is necessary and sufficient. -/
theorem uniformRead_iff_lowWeight {W : Type*} {family : W → Diagonal} {R G : ℝ}
    (hR : 0 < R) (hG : 0 ≤ G) (rowBound : ∀ w, mass (family w).row ≤ G ^ 2) :
    UniformRead family R ↔ UniformLowWeight family :=
  ⟨fun h => h.sequential.uniformLowWeight hR, fun h => h.uniformRead hR hG rowBound⟩

theorem sequentialRead_iff_lowWeight {W : Type*} {family : W → Diagonal} {R G : ℝ}
    (hR : 0 < R) (hG : 0 ≤ G) (rowBound : ∀ w, mass (family w).row ≤ G ^ 2) :
    SequentialRead family R ↔ UniformLowWeight family :=
  ⟨fun h => h.uniformLowWeight hR, fun h => (h.uniformRead hR hG rowBound).sequential⟩

/-- A linear envelope bounds the total visible weight in each positive spectral interval. -/
def Diagonal.LinearEnvelope (D : Diagonal) (K : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → D.lowWeight t ≤ K * t

theorem Diagonal.lowWeight_zero (D : Diagonal) : D.lowWeight 0 = 0 := by
  have h (i : Fin D.dim) : ¬ (0 < D.eigen i ∧ D.eigen i ≤ 0) := fun h => h.1.not_ge h.2
  simp [Diagonal.lowWeight, mass, Diagonal.low, h]

private theorem Diagonal.partial_mass_le_lowWeight (D : Diagonal) (S : Finset (Fin D.dim))
    {t : ℝ} (ht : ∀ i ∈ S, D.eigen i ≤ t) : ∑ i ∈ S, D.row i ^ 2 ≤ D.lowWeight t := by
  calc
    _ = ∑ i ∈ S, D.low t D.row i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hz : D.eigen i = 0
      · simp [Diagonal.low, D.kernel i hz]
      · rw [show D.low t D.row i = D.row i from
          if_pos ⟨lt_of_le_of_ne (D.eigen_nonneg i) (Ne.symm hz), ht i hi⟩]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

private theorem Diagonal.row_mass_le (D : Diagonal) {K : ℝ} (env : D.LinearEnvelope K) :
    mass D.row ≤ K := by
  have h := (D.partial_mass_le_lowWeight Finset.univ (fun i _ => D.eigen_le_one i)).trans
    (env 1 (by norm_num) le_rfl)
  simpa [mass] using h

/-- The finite regularized inverse quadratic form of the read row. -/
def Diagonal.resolvent (D : Diagonal) (s : ℝ) : ℝ := ∑ i, D.row i ^ 2 / (s + D.eigen i)

private theorem Diagonal.resolvent_nonneg (D : Diagonal) {s : ℝ} (hs : 0 < s) :
    0 ≤ D.resolvent s := Finset.sum_nonneg fun i _ =>
  div_nonneg (sq_nonneg _) (add_nonneg hs.le (D.eigen_nonneg i))

theorem Diagonal.read_regularized (D : Diagonal) {s : ℝ} (hs : 0 < s) (v : Input D) :
    D.read v ^ 2 ≤ (D.loss v + s * mass v) * D.resolvent s := by
  have hsum : ∑ i, (s + D.eigen i) * v i ^ 2 = D.loss v + s * mass v := by
    simp only [Diagonal.loss, mass, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
  rw [← hsum]
  unfold Diagonal.read pair Diagonal.resolvent
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (add_nonneg hs.le (D.eigen_nonneg i)) (sq_nonneg _))
    (fun i _ => div_nonneg (sq_nonneg _) (add_nonneg hs.le (D.eigen_nonneg i))) (fun i _ => ?_)
  apply le_of_eq
  field_simp [(add_pos_of_pos_of_nonneg hs (D.eigen_nonneg i)).ne']

/-- Adding one atom of weight `a` after all smaller eigenvalues is paid for by a
logarithm increment at the cumulative weight `u + a`. -/
private theorem resolvent_step {K s e u a : ℝ} (hK : 0 < K) (hs : 0 < s)
    (he : 0 ≤ e) (hu : 0 ≤ u) (ha : 0 ≤ a) (hcap : u + a ≤ K * e) :
    a / (s + e) ≤ K * (Real.log (K * s + (u + a)) - Real.log (K * s + u)) := by
  have hold := add_pos_of_pos_of_nonneg (mul_pos hK hs) hu
  have hnew := add_pos_of_pos_of_nonneg (mul_pos hK hs) (add_nonneg hu ha)
  calc
    _ ≤ K * (a / (K * s + (u + a))) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hs he) hnew).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hcap ha]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      have hlog := Real.log_le_sub_one_of_pos (div_pos hold hnew)
      rw [Real.log_div hold.ne' hnew.ne'] at hlog
      have heq : a / (K * s + (u + a)) = 1 - (K * s + u) / (K * s + (u + a)) := by
        field_simp
        ring
      linarith only [hlog, heq]

private theorem Diagonal.partial_resolvent (D : Diagonal) {K s : ℝ} (hK : 0 < K)
    (hs : 0 < s) (env : D.LinearEnvelope K) (S : Finset (Fin D.dim)) :
    ∑ i ∈ S, D.row i ^ 2 / (s + D.eigen i) ≤
      K * (Real.log (K * s + ∑ i ∈ S, D.row i ^ 2) - Real.log (K * s)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨i, hi, hmax⟩ := S.exists_max_image D.eigen hne
      let u := ∑ j ∈ S.erase i, D.row j ^ 2
      have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have htotal : u + D.row i ^ 2 = ∑ j ∈ S, D.row j ^ 2 :=
        S.sum_erase_add (fun j => D.row j ^ 2) hi
      have he : D.lowWeight (D.eigen i) ≤ K * D.eigen i := by
        rcases (D.eigen_nonneg i).eq_or_lt with hz | hp
        · simp [← hz, D.lowWeight_zero]
        · exact env _ hp (D.eigen_le_one i)
      have hcap := (D.partial_mass_le_lowWeight S hmax).trans he
      rw [← htotal] at hcap
      have step := resolvent_step hK hs (D.eigen_nonneg i) hu (sq_nonneg (D.row i)) hcap
      have prev := ih (S.erase i) (Finset.erase_ssubset hi)
      rw [← S.sum_erase_add (fun j => D.row j ^ 2 / (s + D.eigen j)) hi, ← htotal]
      change _ ≤ K * (Real.log (K * s + (u + D.row i ^ 2)) - Real.log (K * s))
      calc
        _ ≤ K * (Real.log (K * s + u) - Real.log (K * s)) +
            K * (Real.log (K * s + (u + D.row i ^ 2)) - Real.log (K * s + u)) :=
          add_le_add prev step
        _ = _ := by ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- A finite summation over cumulative spectral weights proves the critical resolvent
estimate with its endpoint included. No smoothness of the atomic distribution is required. -/
theorem Diagonal.resolvent_le_log (D : Diagonal) {K s : ℝ} (hs : 0 < s)
    (env : D.LinearEnvelope K) : D.resolvent s ≤ K * Real.log (1 + 1 / s) := by
  have hm := D.row_mass_le env
  rcases ((mass_nonneg D.row).trans hm).eq_or_lt with hK | hK
  · subst K
    have hz : mass D.row = 0 := le_antisymm hm (mass_nonneg _)
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (D.row i))).mp hz
    simp [Diagonal.resolvent, fun i => hz' i (Finset.mem_univ i)]
  · calc
      _ ≤ K * (Real.log (K * s + mass D.row) - Real.log (K * s)) :=
        D.partial_resolvent hK hs env Finset.univ
      _ ≤ K * (Real.log (K * s + K) - Real.log (K * s)) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        apply sub_le_sub_right
        exact Real.log_le_log (add_pos_of_pos_of_nonneg (mul_pos hK hs) (mass_nonneg _))
          (add_le_add_right hm _)
      _ = _ := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hdiv : (K * s + K) / (K * s) = 1 + 1 / s := by field_simp
        rw [hdiv]

/-- The critical linear envelope yields a squared read bounded by
`2 K δ log(1 + R²/δ)` on the entire radius-`R` ball, including zero loss. -/
theorem Diagonal.log_modulus (D : Diagonal) {K R : ℝ} (hR : 0 < R)
    (env : D.LinearEnvelope K) (v : Input D) (cap : mass v ≤ R ^ 2) :
    D.read v ^ 2 ≤ 2 * K * D.loss v * Real.log (1 + R ^ 2 / D.loss v) := by
  rcases (D.loss_nonneg v).eq_or_lt with hδ | hδ
  · rw [D.read_eq_zero_of_loss_eq_zero v hδ.symm, ← hδ]
    simp
  · let s := D.loss v / R ^ 2
    have hs : 0 < s := div_pos hδ (sq_pos_of_pos hR)
    have hmul : s * R ^ 2 = D.loss v := div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne')
    have hcap : D.loss v + s * mass v ≤ 2 * D.loss v := by
      linarith only [mul_le_mul_of_nonneg_left cap hs.le, hmul]
    have hi : 1 / s = R ^ 2 / D.loss v := by simp [s]
    calc
      _ ≤ _ := D.read_regularized hs v
      _ ≤ (2 * D.loss v) * D.resolvent s :=
        mul_le_mul_of_nonneg_right hcap (D.resolvent_nonneg hs)
      _ ≤ (2 * D.loss v) * (K * Real.log (1 + 1 / s)) :=
        mul_le_mul_of_nonneg_left (D.resolvent_le_log hs env) (by positivity)
      _ = _ := by rw [hi]; ring


end

end Max.UniformLowLossRead

/-- info: 'Max.UniformLowLossRead.Diagonal.two_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.Diagonal.two_scale

/-- info: 'Max.UniformLowLossRead.Diagonal.lowWitness_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.Diagonal.lowWitness_spec

/-- info: 'Max.UniformLowLossRead.Diagonal.sharpSq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.Diagonal.sharpSq_iff

/-- info: 'Max.UniformLowLossRead.adverse_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.adverse_sequence

/-- info: 'Max.UniformLowLossRead.uniformRead_iff_lowWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.uniformRead_iff_lowWeight

/-- info: 'Max.UniformLowLossRead.sequentialRead_iff_lowWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.sequentialRead_iff_lowWeight

/-- info: 'Max.UniformLowLossRead.Diagonal.resolvent_le_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.Diagonal.resolvent_le_log

/-- info: 'Max.UniformLowLossRead.Diagonal.log_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossRead.Diagonal.log_modulus
