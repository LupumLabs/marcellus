import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exact elimination for a cyclic chain of reflected transfers

The transfer data are given at one spectral parameter. A single slope at
each node records continuity of flux in the common resistance coordinate.
All indices use cyclic rotation, including the last cell.
-/

namespace Mhd.HallLayer.ReflectedTransfer

noncomputable section

structure Cell where
  t : ℂ
  δ : ℂ
  b : ℂ
  c : ℂ

def DetOne (T : Cell) (s : ℂ) : Prop :=
  (T.t + s * T.δ) * (T.t - s * T.δ) - T.b * T.c = 1

def Step (T : Cell) (s x p y q : ℂ) : Prop :=
  y = (T.t + s * T.δ) * x + T.b * p ∧ q = T.c * x + (T.t - s * T.δ) * p

variable {T : Cell} {s x p y q : ℂ}

theorem det_of_sign (hd : DetOne T 1) (hs : s ^ 2 = 1) : DetOne T s := by
  unfold DetOne at *
  linear_combination hd - T.δ ^ 2 * hs

theorem reflect (hd : DetOne T s) (h : Step T s x p y q) :
    Step T (-s) y (-q) x (-p) := by
  obtain ⟨rfl, rfl⟩ := h
  unfold DetOne at hd
  constructor
  · linear_combination -x * hd
  · linear_combination p * hd

def leftSlope (T : Cell) (s x y : ℂ) : ℂ := (y - (T.t + s * T.δ) * x) / T.b

def rightSlope (T : Cell) (s x y : ℂ) : ℂ := ((T.t - s * T.δ) * y - x) / T.b

theorem step_iff (hd : DetOne T s) (hb : T.b ≠ 0) :
    Step T s x p y q ↔ p = leftSlope T s x y ∧ q = rightSlope T s x y := by
  have first : y = (T.t + s * T.δ) * x + T.b * p ↔ p = leftSlope T s x y := by
    rw [leftSlope, eq_div_iff hb]
    constructor <;> intro h <;> linear_combination -h
  unfold Step
  rw [first]
  apply and_congr_right
  intro hp
  rw [hp]
  unfold leftSlope rightSlope
  apply iff_of_eq
  congr 1
  unfold DetOne at hd
  field_simp
  linear_combination -x * hd

/-- Outward fluxes are `(-p,q)`. Pair the constant trace with the trace
`(-1/2,1/2)` of the centered linear test. -/
theorem mixed_entry (hd : DetOne T s) (hb : T.b ≠ 0) (h : Step T s 1 p 1 q) :
    (-1 / 2) * (-p) + (1 / 2) * q = -s * T.δ / T.b := by
  obtain ⟨rfl, rfl⟩ := (step_iff hd hb).mp h
  unfold leftSlope rightSlope
  ring

variable {N : ℕ} {σ v f : Fin N → ℂ}

def recover (T : Cell) (σ v : Fin N → ℂ) (i : Fin N) : ℂ :=
  leftSlope T (σ i) (v i) (v (finRotate N i))

def jump (σ : Fin N → ℂ) (i : Fin N) : ℂ := σ i - σ ((finRotate N).symm i)

def Row (T : Cell) (σ v : Fin N → ℂ) (i : Fin N) : Prop :=
  2 * v i - v ((finRotate N).symm i) - v (finRotate N i) + T.δ * jump σ i * v i =
    2 * (1 - T.t) * v i

/-- The jump at node i is current orientation minus preceding orientation. -/
theorem match_iff (hb : T.b ≠ 0) (σ v : Fin N → ℂ) (i : Fin N) :
    rightSlope T (σ ((finRotate N).symm i)) (v ((finRotate N).symm i)) (v i) =
      recover T σ v i ↔ Row T σ v i := by
  unfold rightSlope recover leftSlope Row jump
  rw [div_left_inj' hb]
  constructor <;> intro h <;> linear_combination h

/-- Periodic states store values and slopes at the left ends of the cells. -/
def states (T : Cell) (σ : Fin N → ℂ) : Submodule ℂ ((Fin N → ℂ) × (Fin N → ℂ)) where
  carrier := {z | ∀ i, Step T (σ i) (z.1 i) (z.2 i) (z.1 (finRotate N i)) (z.2 (finRotate N i))}
  zero_mem' := by intro i; simp [Step]
  add_mem' := by
    intro z w hz hw i
    simp only [Step, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [(hz i).1, (hz i).2, (hw i).1, (hw i).2]
    constructor <;> ring
  smul_mem' := by
    intro a z hz i
    simp only [Step, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    rw [(hz i).1, (hz i).2]
    constructor <;> ring

def endpoints (T : Cell) (σ : Fin N → ℂ) : Submodule ℂ (Fin N → ℂ) where
  carrier := {v | ∀ i, Row T σ v i}
  zero_mem' := by intro i; simp [Row]
  add_mem' := by
    intro v w hv hw i
    simp only [Row, Pi.add_apply]
    have h := hv i
    have k := hw i
    unfold Row at h k
    linear_combination h + k
  smul_mem' := by
    intro a v hv i
    simp only [Row, Pi.smul_apply, smul_eq_mul]
    have h := hv i
    unfold Row at h
    linear_combination a * h

theorem seam {τ u g : Fin (N + 1) → ℂ} (h : (u, g) ∈ states T τ) :
    Step T (τ (Fin.last N)) (u (Fin.last N)) (g (Fin.last N)) (u 0) (g 0) := by
  simpa only [finRotate_last] using h (Fin.last N)

theorem states_iff (hd : ∀ i, DetOne T (σ i)) (hb : T.b ≠ 0) :
    (v, f) ∈ states T σ ↔ v ∈ endpoints T σ ∧ f = recover T σ v := by
  constructor
  · intro h
    have he : f = recover T σ v := funext fun i ↦ ((step_iff (hd i) hb).mp (h i)).1
    refine ⟨fun i ↦ (match_iff hb σ v i).mp ?_, he⟩
    have hr := ((step_iff (hd _) hb).mp (h ((finRotate N).symm i))).2
    simpa only [Equiv.apply_symm_apply, he] using hr.symm
  · rintro ⟨h, rfl⟩ i
    refine (step_iff (hd i) hb).mpr ⟨rfl, ?_⟩
    have hr := (match_iff hb σ v (finRotate N i)).mpr (h _)
    simpa only [Equiv.symm_apply_apply] using hr.symm

/-- Projection to nodal values preserves the complex solution space.
The inverse gives every cell its unique left slope. -/
def solutionEquiv (hd : ∀ i, DetOne T (σ i)) (hb : T.b ≠ 0) :
    states T σ ≃ₗ[ℂ] endpoints T σ where
  toFun z := ⟨z.val.1, ((states_iff hd hb).mp z.property).1⟩
  invFun v := ⟨(v.val, recover T σ v.val), (states_iff hd hb).mpr ⟨v.property, rfl⟩⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl ((states_iff hd hb).mp z.property).2.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem no_lost_modes (hd : ∀ i, DetOne T (σ i)) (hb : T.b ≠ 0)
    (h : (v, f) ∈ states T σ) (hv : v = 0) : f = 0 := by
  rw [((states_iff hd hb).mp h).2, hv]
  funext i
  simp [recover, leftSlope]

/-- With b zero, even a determinant-one transfer can hide a nonzero
periodic slope behind identically zero endpoint values. -/
theorem zero_b_counterexample :
    ∃ (T : Cell) (σ f : Fin 1 → ℂ), T.b = 0 ∧ (∀ i, DetOne T (σ i)) ∧
      (0, f) ∈ states T σ ∧ f ≠ 0 := by
  refine ⟨⟨1, 0, 0, 0⟩, fun _ ↦ 1, fun _ ↦ 1, rfl, ?_, ?_, ?_⟩
  · intro i
    simp [DetOne]
  · intro i
    simp [Step]
  · intro he
    exact one_ne_zero (congrFun he 0)

end

end Mhd.HallLayer.ReflectedTransfer
