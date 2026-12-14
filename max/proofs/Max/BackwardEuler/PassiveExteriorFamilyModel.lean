import Max.Contact.LocalResidualTarget
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The six original coordinates, child scattering, path return, and covered exterior root rows. -/

namespace Max.PassiveExteriorFamily

set_option autoImplicit false
noncomputable section

inductive Port | a | b | c | d | l | r
  deriving DecidableEq, Fintype

abbrev Coord (n : ℕ) := Fin n × Port
abbrev State (n : ℕ) := Coord n → ℝ

variable {n : ℕ}

def basis (i : Coord n) : State n := fun j => if j = i then 1 else 0

def energy {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

def euclidean {ι : Type*} [Fintype ι] : LinearMap.BilinForm ℝ (ι → ℝ) :=
  dotProductBilin ℝ ℝ

def scalarMetric : LinearMap.BilinForm ℝ ℝ := LinearMap.mul ℝ ℝ

@[simp] theorem scalarMetric_apply (x y : ℝ) : scalarMetric x y = x * y := rfl

theorem euclidean_self {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidean x x = energy x := by simp [euclidean, energy, dotProduct, pow_two]

theorem energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem euclidean_metric {ι : Type*} [Fintype ι] :
    PassiveFeedback.IsMetric (euclidean (ι := ι)) := by
  refine ⟨⟨fun x y => dotProduct_comm x y⟩, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  rw [euclidean_self]
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

theorem scalar_metric : PassiveFeedback.IsMetric scalarMetric :=
  ⟨⟨mul_comm⟩, fun _ hx => mul_self_pos.mpr hx⟩

def reindex {ι : Type*} (f : ι → ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (f i)

theorem energy_reindex {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (x : ι → ℝ) :
    energy (reindex e x) = energy x := Equiv.sum_comp e (fun j => x j ^ 2)

def seamIndex : Coord n → Coord n
  | (v, .l) => if h : 0 < v.val then (⟨v.val - 1, by omega⟩, .r) else (v, .l)
  | (v, .r) => if h : v.val + 1 < n then (⟨v.val + 1, h⟩, .l) else (v, .r)
  | i => i

theorem seam_involution : Function.Involutive (seamIndex (n := n)) := by
  rintro ⟨⟨v, hv⟩, p⟩
  cases p <;> try rfl
  · cases v with
    | zero => simp [seamIndex]
    | succ v => simp [seamIndex, hv]
  · by_cases h : v + 1 < n <;> simp [seamIndex, h]

def seamPerm : Equiv.Perm (Coord n) := seam_involution.toPerm seamIndex

def seamMap : State n →ₗ[ℝ] State n := reindex seamIndex

theorem seam_isometry (x : State n) : energy (seamMap x) = energy x :=
  energy_reindex seamPerm x

/-- Both row endpoints must be in the closed root ball. Self-returns have one owner. -/
def retained (radius : ℕ) (i : Coord n) : Prop :=
  i.1.val ≤ radius ∧ (seamIndex i).1.val ≤ radius

instance (radius : ℕ) (i : Coord n) : Decidable (retained radius i) :=
  inferInstanceAs (Decidable (_ ∧ _))

def mask (radius : ℕ) : State n →ₗ[ℝ] State n :=
  LinearMap.pi fun i => if retained radius i then LinearMap.proj i else 0

@[simp] theorem mask_apply (radius : ℕ) (x : State n) (i : Coord n) :
    mask radius x i = if retained radius i then x i else 0 := by
  simp only [mask, LinearMap.pi_apply]
  split <;> rfl

/-- The fixed five-coordinate template and the independent local scalar return. -/
def child {K : Type*} [Field K] (h : K) (x : Port → K) : Port → K
  | .a => x .a / 4 + x .b / 4 + x .c / 8
  | .b => x .a / 4 + 3 * x .b / 4 - x .c / 8
  | .c => x .a / 8 - x .b / 8 + x .l / 16 + x .r / 16
  | .d => h * x .d
  | .l | .r => x .c / 16

theorem child_rat_cast (h : ℚ) (x : Port → ℚ) (p : Port) :
    (child (K := ℚ) h x p : ℝ) = child (h : ℝ) (fun i => (x i : ℝ)) p := by
  cases p <;> simp [child, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div]

def hiddenReturn (δ : ℝ) (v : Fin n) : ℝ := if v.val = 0 then 1 / 2 else 1 - δ

def block (x : State n) (v : Fin n) (p : Port) := x (v, p)

def childMap (δ : ℝ) : State n →ₗ[ℝ] State n where
  toFun x i := child (hiddenReturn δ i.1) (block x i.1) i.2
  map_add' x y := by
    funext ⟨v, p⟩
    cases p <;> simp [child, block] <;> ring
  map_smul' s x := by
    funext ⟨v, p⟩
    cases p <;> simp [child, block, smul_eq_mul] <;> ring

def baseReturn (δ : ℝ) : State n →ₗ[ℝ] State n := seamMap.comp (childMap δ)

theorem base_apply (δ : ℝ) (x : State n) (i : Coord n) :
    baseReturn δ x i = child (hiddenReturn δ (seamIndex i).1) (block x (seamIndex i).1)
      (seamIndex i).2 := rfl

def exchange : Port → Port
  | .c => .d
  | .d => .c
  | p => p

variable [NeZero n]

/-- A completion chooses its physical c/d exchange only at exterior vertices. -/
structure Gauge (n : ℕ) [NeZero n] where
  swapped : Fin n → Bool
  root : swapped 0 = false

def base : Gauge n := ⟨fun _ => false, rfl⟩

def singleSwap (v : Fin n) (hv : v ≠ 0) : Gauge n :=
  ⟨fun u => decide (u = v), by simp [Ne.symm hv]⟩

def gaugeIndex (σ : Gauge n) (i : Coord n) : Coord n :=
  (i.1, if σ.swapped i.1 then exchange i.2 else i.2)

theorem gauge_involution (σ : Gauge n) : Function.Involutive (gaugeIndex σ) := by
  rintro ⟨v, p⟩
  cases h : σ.swapped v <;> cases p <;> simp [gaugeIndex, h, exchange]

def gaugePerm (σ : Gauge n) : Equiv.Perm (Coord n) :=
  (gauge_involution σ).toPerm (gaugeIndex σ)

def gaugeMap (σ : Gauge n) : State n →ₗ[ℝ] State n := reindex (gaugeIndex σ)

@[simp] theorem gauge_twice (σ : Gauge n) (x : State n) : gaugeMap σ (gaugeMap σ x) = x :=
  funext fun i => congrArg x (gauge_involution σ i)

theorem gauge_isometry (σ : Gauge n) (x : State n) : energy (gaugeMap σ x) = energy x :=
  energy_reindex (gaugePerm σ) x

@[simp] theorem gauge_base (x : State n) : gaugeMap base x = x := by
  funext i
  rfl

@[simp] theorem gauge_root (σ : Gauge n) (x : State n) (p : Port) :
    gaugeMap σ x (0, p) = x (0, p) := by
  change x (0, if σ.swapped 0 then exchange p else p) = _
  rw [σ.root]
  rfl

theorem seam_gauge (σ : Gauge n) (x : State n) :
    seamMap (gaugeMap σ x) = gaugeMap σ (seamMap x) := by
  funext ⟨v, p⟩
  change x (gaugeIndex σ (seamIndex (v, p))) = x (seamIndex (gaugeIndex σ (v, p)))
  cases p <;> cases h : σ.swapped v <;> simp [seamIndex, gaugeIndex, h, exchange]
  all_goals split <;> simp [h]

def returnMap (σ : Gauge n) (δ : ℝ) : State n →ₗ[ℝ] State n :=
  (gaugeMap σ).comp ((baseReturn δ).comp (gaugeMap σ))

/-- The physical seam is applied after the conjugated child block. -/
theorem return_assembly (σ : Gauge n) (δ : ℝ) (x : State n) :
    returnMap σ δ x = seamMap (gaugeMap σ (childMap δ (gaugeMap σ x))) :=
  (seam_gauge σ (childMap δ (gaugeMap σ x))).symm

@[simp] theorem return_base (δ : ℝ) (x : State n) : returnMap base δ x = baseReturn δ x := by
  simp [returnMap]

@[simp] theorem return_in_gauge (σ : Gauge n) (δ : ℝ) (x : State n) :
    gaugeMap σ (returnMap σ δ x) = baseReturn δ (gaugeMap σ x) := gauge_twice σ (baseReturn δ (gaugeMap σ x))

def defect (σ : Gauge n) (δ : ℝ) : State n →ₗ[ℝ] State n := LinearMap.id - returnMap σ δ

def target : State n →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.proj (0, Port.a)

def factor : State n →ₗ[ℝ] ℝ :=
  (LinearMap.proj (0, Port.a) : State n →ₗ[ℝ] ℝ) + LinearMap.proj (0, Port.b)

@[simp] theorem target_apply (x : State n) : target x = x (0, .a) / 2 := by
  simp [target, smul_eq_mul, div_eq_inv_mul]

@[simp] theorem factor_apply (x : State n) : factor x = x (0, .a) + x (0, .b) := rfl

/-- These equalities cover every original column. Both rows read only the three root entries. -/
theorem root_rows (σ : Gauge n) (δ : ℝ) (x : State n) :
    defect σ δ x (0, .a) = 3 * x (0, .a) / 4 - x (0, .b) / 4 - x (0, .c) / 8 ∧
    defect σ δ x (0, .b) = -x (0, .a) / 4 + x (0, .b) / 4 + x (0, .c) / 8 := by
  constructor
  all_goals simp only [defect, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, returnMap,
    LinearMap.comp_apply, gauge_root]
  all_goals simp only [base_apply, seamIndex, child, block, gauge_root]; ring

theorem root_replay (σ τ : Gauge n) (δ η : ℝ) {x y : State n}
    (ha : x (0, .a) = y (0, .a)) (hb : x (0, .b) = y (0, .b))
    (hc : x (0, .c) = y (0, .c)) :
    defect σ δ x (0, .a) = defect τ η y (0, .a) ∧
    defect σ δ x (0, .b) = defect τ η y (0, .b) := by
  rw [(root_rows σ δ x).1, (root_rows σ δ x).2, (root_rows τ η y).1, (root_rows τ η y).2,
    ha, hb, hc]
  exact ⟨rfl, rfl⟩

theorem factor_supported : (factor (n := n)).comp (mask 0) = factor := by
  apply LinearMap.ext
  intro x
  simp [retained, seamIndex]

theorem factor_defect (σ : Gauge n) (δ : ℝ) : factor.comp (defect σ δ) = target := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, factor_apply, target_apply, (root_rows σ δ x).1, (root_rows σ δ x).2]
  ring

theorem common_zero_tail (σ : Gauge n) (δ : ℝ) :
    LocalResidualTarget.HasTail euclidean scalarMetric (defect σ δ) target (mask 0) factor 0 := by
  refine ⟨euclidean_metric, scalar_metric, factor_supported, le_rfl, fun x => ?_⟩
  have eq := LinearMap.congr_fun (factor_defect σ δ) x
  change factor (defect σ δ x) = target x at eq
  simp [LocalResidualTarget.remainder_apply, eq]

theorem compatible_correction (σ : Gauge n) (δ : ℝ) {b : State n} {y : State n}
    (solution : defect σ δ y = b) (estimate : State n) (direct : ℝ) :
    LocalResidualTarget.corrected (defect σ δ) target factor b estimate direct = direct + target y := by
  have h := (common_zero_tail σ δ).corrected_error_le solution estimate direct
  rw [scalarMetric_apply, zero_mul] at h
  exact sub_eq_zero.mp (by nlinarith only [h, sq_nonneg (LocalResidualTarget.corrected (defect σ δ) target factor b estimate direct - (direct + target y))])

end
end Max.PassiveExteriorFamily
