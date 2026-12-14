import Max.BackwardEuler.PassiveExteriorFamilyModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-! Local rational energy certificates and the completion-dependent active transport. -/

namespace Max.PassiveExteriorFamily

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def length {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖

theorem length_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) : length x ^ 2 = energy x :=
  EuclideanSpace.real_norm_sq_eq _

theorem length_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ length x := norm_nonneg _

theorem energy_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} : energy x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have pos := euclidean_metric.pos x hx
    rw [euclidean_self, h] at pos
    exact lt_irrefl _ pos
  · rintro rfl
    simp [energy]

def activeSquares (x : Port → ℝ) : ℝ := x .a^2 + x .b^2 + x .c^2 + x .l^2 + x .r^2

private theorem sum_ports (f : Port → ℝ) :
    ∑ p, f p = f .a + f .b + f .c + f .l + f .r + f .d := by
  have h : (Finset.univ : Finset Port) = {.a, .b, .c, .d, .l, .r} := by decide
  rw [h]
  simp
  ring

theorem energy_blocks (x : State n) :
    energy x = ∑ v, (activeSquares (block x v) + x (v, .d)^2) := by
  simp only [energy, Fintype.sum_prod_type, sum_ports, activeSquares, block]

/-- Exact LDL squares of the five-coordinate joint passivity slack. -/
theorem template_passive (h : ℝ) (x : Port → ℝ) :
    activeSquares (child h x) + (x .a / 2)^2 ≤ activeSquares x := by
  have cert : 0 ≤
      39/64 * (x .a - 5/13*x .b - x .l/78 - x .r/78)^2 +
      7/26 * (x .b + 13/56*x .c + x .l/56 + x .r/56)^2 +
      53/56 * (x .c - x .l/848 - x .r/848)^2 +
      324299/325632 * (x .l - 1333/324299*x .r)^2 +
      322966/324299 * (x .r)^2 := by positivity
  simp only [activeSquares, child]
  linarith only [cert]

/-- Exact LDL squares of the active norm slack (49/64)I - FᵀF. -/
theorem template_contractive (h : ℝ) (x : Port → ℝ) :
    activeSquares (child h x) ≤ 49/64 * activeSquares x := by
  have cert : 0 ≤
      5/8 * (x .a - 3/8*x .b - x .l/80 - x .r/80)^2 +
      19/512 * (x .b + 32/19*x .c + 5/38*x .l + 5/38*x .r)^2 +
      1511/2432 * (x .c - 20/1511*x .l - 20/1511*x .r)^2 +
      1471583/1934080 * (x .l - 9197/1471583*x .r)^2 +
      35828457/47090656 * (x .r)^2 := by positivity
  simp only [activeSquares, child]
  linarith only [cert]

def exterior (x : State n) (v : Fin n) : ℝ := x (v, .a) / 2

theorem child_passive (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1/8 : ℝ)) (x : State n) :
    energy (childMap δ x) + energy (exterior x) ≤ energy x := by
  rw [energy_blocks, energy_blocks, energy, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  change activeSquares (child (hiddenReturn δ v) (block x v)) +
    (hiddenReturn δ v * x (v, .d))^2 + (x (v, .a)/2)^2 ≤ activeSquares (block x v) + x (v, .d)^2
  have hh : (hiddenReturn δ v)^2 ≤ 1 := by
    unfold hiddenReturn
    split <;> nlinarith [hδ.1, hδ.2, mul_nonneg hδ.1 (sub_nonneg.mpr hδ.2)]
  have hidden := mul_le_mul_of_nonneg_right hh (sq_nonneg (x (v, .d)))
  have active := template_passive (hiddenReturn δ v) (block x v)
  simp only [block] at active
  rw [mul_pow]
  linarith only [active, hidden]

variable [NeZero n]

@[simp] theorem gauge_a (σ : Gauge n) (x : State n) (v : Fin n) :
    gaugeMap σ x (v, .a) = x (v, .a) := by
  change x (gaugeIndex σ (v, .a)) = _
  cases h : σ.swapped v <;> simp [gaugeIndex, h, exchange]

@[simp] theorem exterior_gauge (σ : Gauge n) (x : State n) :
    exterior (gaugeMap σ x) = exterior x := funext fun v => congrArg (· / 2) (gauge_a σ x v)

/-- All exterior outputs and every physical return port are charged in the same inequality. -/
theorem joint_passive (σ : Gauge n) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1/8 : ℝ)) (x : State n) :
    energy (returnMap σ δ x) + energy (exterior x) ≤ energy x := by
  simp only [returnMap, LinearMap.comp_apply, gauge_isometry, baseReturn, seam_isometry]
  simpa only [exterior_gauge, gauge_isometry] using child_passive δ hδ (gaugeMap σ x)

inductive ActivePort | a | b | c | l | r
  deriving Fintype, DecidableEq

def ActivePort.physical : ActivePort → Port
  | .a => .a | .b => .b | .c => .c | .l => .l | .r => .r

abbrev ActiveState (n : ℕ) := Fin n × ActivePort → ℝ

def extract : State n →ₗ[ℝ] ActiveState n :=
  LinearMap.pi fun i => LinearMap.proj (i.1, i.2.physical)

def extend : ActiveState n →ₗ[ℝ] State n :=
  LinearMap.pi fun i => match i.2 with
    | .a => LinearMap.proj (i.1, .a)
    | .b => LinearMap.proj (i.1, .b)
    | .c => LinearMap.proj (i.1, .c)
    | .l => LinearMap.proj (i.1, .l)
    | .r => LinearMap.proj (i.1, .r)
    | .d => 0

omit [NeZero n] in
@[simp] theorem extract_extend (z : ActiveState n) : extract (extend z) = z := by
  funext ⟨v, p⟩
  cases p <;> rfl

def hiddenPart (x : State n) (v : Fin n) : ℝ := x (v, .d)

private theorem sum_active (f : ActivePort → ℝ) :
    ∑ p, f p = f .a + f .b + f .c + f .l + f .r := by
  have h : (Finset.univ : Finset ActivePort) = {.a, .b, .c, .l, .r} := by decide
  rw [h]
  simp
  ring

omit [NeZero n] in
theorem energy_split_base (x : State n) : energy x = energy (extract x) + energy (hiddenPart x) := by
  rw [energy_blocks]
  simp only [energy, Fintype.sum_prod_type, sum_active, ← Finset.sum_add_distrib]
  rfl

omit [NeZero n] in
theorem energy_extend (z : ActiveState n) : energy (extend z) = energy z := by
  rw [energy_split_base, extract_extend]
  have h : hiddenPart (extend z) = 0 := rfl
  simp [h, energy]

def active (σ : Gauge n) : State n →ₗ[ℝ] ActiveState n := extract.comp (gaugeMap σ)

def hidden (σ : Gauge n) (x : State n) : Fin n → ℝ := hiddenPart (gaugeMap σ x)

def restore (σ : Gauge n) : ActiveState n →ₗ[ℝ] State n := (gaugeMap σ).comp extend

theorem active_restore (σ : Gauge n) (z : ActiveState n) : active σ (restore σ z) = z := by
  simp [active, restore]

theorem restore_isometry (σ : Gauge n) (z : ActiveState n) : energy (restore σ z) = energy z := by
  simp [restore, gauge_isometry, energy_extend]

theorem energy_split (σ : Gauge n) (x : State n) : energy x = energy (active σ x) + energy (hidden σ x) :=
  (gauge_isometry σ x).symm.trans (energy_split_base (gaugeMap σ x))

def activeReturn : ActiveState n →ₗ[ℝ] ActiveState n :=
  extract.comp ((baseReturn 0).comp extend)

omit [NeZero n] in
theorem active_base (δ : ℝ) (x : State n) : extract (baseReturn δ x) = activeReturn (extract x) := by
  funext ⟨v, p⟩
  change baseReturn δ x (v, p.physical) = baseReturn 0 (extend (extract x)) (v, p.physical)
  cases p <;> simp only [base_apply, ActivePort.physical, seamIndex]
  all_goals try split
  all_goals rfl

theorem active_step (σ : Gauge n) (δ : ℝ) (x : State n) :
    active σ (returnMap σ δ x) = activeReturn (active σ x) := by
  simp only [active, LinearMap.comp_apply, return_in_gauge, active_base]

theorem hidden_step (σ : Gauge n) (δ : ℝ) (x : State n) (v : Fin n) :
    hidden σ (returnMap σ δ x) v = hiddenReturn δ v * hidden σ x v := by
  rw [hidden, return_in_gauge]
  rfl

theorem active_defect (σ : Gauge n) (δ : ℝ) (x : State n) :
    active σ (defect σ δ x) = active σ x - activeReturn (active σ x) := by
  rw [defect, LinearMap.sub_apply, LinearMap.id_apply, map_sub, active_step]

theorem hidden_defect (σ : Gauge n) (δ : ℝ) (x : State n) (v : Fin n) :
    hidden σ (defect σ δ x) v = (1 - hiddenReturn δ v) * hidden σ x v := by
  have h : hidden σ (defect σ δ x) v = hidden σ x v - hidden σ (returnMap σ δ x) v := rfl
  rw [h, hidden_step]
  ring

omit [NeZero n] in
theorem active_return_energy (z : ActiveState n) : energy (activeReturn z) ≤ 49/64 * energy z := by
  have proj := energy_split_base (baseReturn 0 (extend z))
  have le : energy (activeReturn z) ≤ energy (baseReturn 0 (extend z)) :=
    proj ▸ le_add_of_nonneg_right (energy_nonneg _)
  refine le.trans ?_
  rw [baseReturn, LinearMap.comp_apply, seam_isometry, ← energy_extend z]
  rw [energy_blocks, energy_blocks, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  change activeSquares (child (hiddenReturn 0 v) (block (extend z) v)) + (hiddenReturn 0 v * 0)^2 ≤
    49/64 * (activeSquares (block (extend z) v) + 0^2)
  simpa using template_contractive (hiddenReturn 0 v) (block (extend z) v)

omit [NeZero n] in
theorem active_return_contractive (z : ActiveState n) : length (activeReturn z) ≤ 7/8 * length z := by
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num) (length_nonneg _))).mp
  rw [mul_pow, length_sq, length_sq]
  rw [show (7/8 : ℝ)^2 = 49/64 by norm_num]
  exact active_return_energy z

omit [NeZero n] in
theorem active_gap (z : ActiveState n) : 1/8 * length z ≤ length (z - activeReturn z) := by
  have tri : length z - length (activeReturn z) ≤ length (z - activeReturn z) :=
    norm_sub_norm_le (WithLp.toLp 2 z : EuclideanSpace ℝ _) (WithLp.toLp 2 (activeReturn z))
  linarith only [tri, active_return_contractive z]

omit [NeZero n] in
theorem active_gap_energy (z : ActiveState n) :
    1/64 * energy z ≤ energy (z - activeReturn z) := by
  have h := (sq_le_sq₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (length_nonneg z))
    (length_nonneg _)).mpr (active_gap z)
  rwa [mul_pow, length_sq, length_sq, show (1/8 : ℝ)^2 = 1/64 by norm_num] at h

end
end Max.PassiveExteriorFamily
