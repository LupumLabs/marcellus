import Mhd.Joule.JouleCertificate
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Regional Joule heat from feasible current and potential witnesses

Use the resistance-weighted real inner product on the ambient current space. The load
and potential field are represented in this space by the inverse resistance applied to
the motional source and potential gradient, respectively. The comparison space `S`
contains all admissible charge-free currents, including any allowed harmonic currents.
The model must justify the orthogonality of the represented potential fields to `S`.
A region supplies a linear restriction with its own resistance-weighted norm.

The bounds consume exact memberships and enclosing real endpoints. Trace conformity,
material and region representation, and outward evaluation of integrals and arithmetic
are obligations of the model supplying that evidence.
-/

namespace Mhd.RegionalJouleBounds

open scoped InnerProductSpace

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The exact current and the represented exact potential field satisfy the two
orthogonal parts of the constitutive equation. -/
structure Equilibrium (S : Submodule ℝ E) (load current : E) : Prop where
  chargeFree : current ∈ S
  potentialOrthogonal : load - current ∈ Sᗮ

/-- The trial current is globally admissible. The represented potential field has
zero work against every current in the comparison space. -/
structure Witness (S : Submodule ℝ E) where
  current : E
  potentialField : E
  chargeFree : current ∈ S
  potentialOrthogonal : potentialField ∈ Sᗮ

variable {S : Submodule ℝ E} {load j : E}

def Witness.residual (w : Witness S) (load : E) : E :=
  load - w.potentialField - w.current

def Witness.gapSq (w : Witness S) (load : E) : ℝ :=
  ‖w.residual load‖ ^ 2

/-- The global gap is the sum of the squared current error and squared potential field
error. Both terms use the current-space metric after representing the voltage fields. -/
theorem Witness.gap_identity (w : Witness S) (state : Equilibrium S load j) :
    w.gapSq load = ‖j - w.current‖ ^ 2 + ‖load - j - w.potentialField‖ ^ 2 := by
  have split : w.residual load = (j - w.current) + (load - j - w.potentialField) := by
    unfold residual
    abel
  have orthogonal : ⟪j - w.current, load - j - w.potentialField⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (S.sub_mem state.chargeFree w.chargeFree)
      (Sᗮ.sub_mem state.potentialOrthogonal w.potentialOrthogonal)
  rw [gapSq, split, norm_add_sq_real, orthogonal, mul_zero, add_zero]

/-- Any upper enclosure of the squared gap gives a current error radius with constant one. -/
theorem Witness.error_le_of_gapSq_le (w : Witness S) (state : Equilibrium S load j)
    {upper : ℝ} (gap : w.gapSq load ≤ upper) : ‖j - w.current‖ ≤ Real.sqrt upper := by
  have currentSq : ‖j - w.current‖ ^ 2 ≤ w.gapSq load := by
    rw [w.gap_identity state]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt ((sq_nonneg _).trans gap)]
  exact currentSq.trans gap

theorem Witness.gapSq_eq_zero_iff (w : Witness S) (state : Equilibrium S load j) :
    w.gapSq load = 0 ↔ j = w.current ∧ load - j = w.potentialField := by
  rw [w.gap_identity state, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), norm_eq_zero, sub_eq_zero]

/-- Half the power of the current represented by the trial potential. -/
noncomputable def Witness.potentialValue (w : Witness S) (load : E) : ℝ :=
  ‖load - w.potentialField‖ ^ 2 / 2

/-- Source work of the trial current minus half its dissipated power. -/
noncomputable def Witness.complementaryValue (w : Witness S) (load : E) : ℝ :=
  ⟪load, w.current⟫_ℝ - ‖w.current‖ ^ 2 / 2

theorem Witness.potential_gap (w : Witness S) (state : Equilibrium S load j) :
    2 * w.potentialValue load - ‖j‖ ^ 2 = ‖load - j - w.potentialField‖ ^ 2 := by
  have split : load - w.potentialField = j + (load - j - w.potentialField) := by abel
  have orthogonal : ⟪j, load - j - w.potentialField⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal state.chargeFree
      (Sᗮ.sub_mem state.potentialOrthogonal w.potentialOrthogonal)
  rw [potentialValue, split, norm_add_sq_real, orthogonal]
  ring

/-- Residual work on a charge-free test uses the same source as the equilibrium. -/
def Witness.residualWork (w : Witness S) (load v : E) : ℝ :=
  ⟪load - w.current, v⟫_ℝ

theorem Equilibrium.source_work_eq (state : Equilibrium S load j) {v : E} (test : v ∈ S) :
    ⟪load, v⟫_ℝ = ⟪j, v⟫_ℝ := by
  have orth := Submodule.inner_left_of_mem_orthogonal test state.potentialOrthogonal
  exact sub_eq_zero.mp (by simpa only [inner_sub_left] using orth)

theorem Witness.residualWork_eq (w : Witness S) (state : Equilibrium S load j)
    {v : E} (test : v ∈ S) : w.residualWork load v = ⟪j - w.current, v⟫_ℝ := by
  rw [residualWork, inner_sub_left, state.source_work_eq test, inner_sub_left]

theorem Witness.complementary_gap (w : Witness S) (state : Equilibrium S load j) :
    ‖j‖ ^ 2 - 2 * w.complementaryValue load = ‖j - w.current‖ ^ 2 := by
  rw [complementaryValue, state.source_work_eq w.chargeFree, norm_sub_sq_real]
  ring

theorem Witness.gapSq_eq_energy_gap (w : Witness S) (state : Equilibrium S load j) :
    w.gapSq load = 2 * (w.potentialValue load - w.complementaryValue load) := by
  rw [w.gap_identity state, ← w.complementary_gap state, ← w.potential_gap state]
  ring

/-- Keep separate enclosures on the complementary and potential values to bound total power. -/
theorem Witness.total_power_interval (w : Witness S) (state : Equilibrium S load j)
    {lower upper : ℝ} (complementary : lower ≤ w.complementaryValue load)
    (potential : w.potentialValue load ≤ upper) :
    ‖j‖ ^ 2 ∈ Set.Icc (max 0 (2 * lower)) (2 * upper) := by
  refine ⟨max_le (sq_nonneg _) ?_, ?_⟩
  · linarith only [w.complementary_gap state, complementary, sq_nonneg ‖j - w.current‖]
  · linarith only [w.potential_gap state, potential, sq_nonneg ‖load - j - w.potentialField‖]

/-- Restriction to a declared region is contractive in the corresponding energy norms. -/
structure Region (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  restrict : E →ₗ[ℝ] F
  contractive : ∀ x, ‖restrict x‖ ≤ ‖x‖

def Region.power (A : Region E F) (x : E) : ℝ :=
  ‖A.restrict x‖ ^ 2

/-- Multiplying frozen regional power in watts by the duration in seconds gives joules. -/
def Region.energy (A : Region E F) (duration : ℝ) (x : E) : ℝ :=
  duration * A.power x

theorem Region.error_le_of_gapSq_le (A : Region E F) (w : Witness S)
    (state : Equilibrium S load j) {upper : ℝ} (gap : w.gapSq load ≤ upper) :
    ‖A.restrict (j - w.current)‖ ≤ Real.sqrt upper :=
  (A.contractive _).trans (w.error_le_of_gapSq_le state gap)

/-- An enclosing power interval and a certified regional radius give an absolute energy
interval. The lower endpoint is clipped at zero before squaring. -/
theorem Region.energy_interval (A : Region E F) {candidate : E} {duration lower upper η : ℝ}
    (time : 0 ≤ duration) (power : A.power candidate ∈ Set.Icc lower upper)
    (error : ‖A.restrict (j - candidate)‖ ≤ η) :
    A.energy duration j ∈ Set.Icc
      (duration * max 0 (Real.sqrt lower - η) ^ 2)
      (duration * (Real.sqrt upper + η) ^ 2) := by
  have lo : Real.sqrt lower ≤ ‖A.restrict candidate‖ := by
    simpa only [Region.power, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt power.1
  have hi : ‖A.restrict candidate‖ ≤ Real.sqrt upper := by
    simpa only [Region.power, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt power.2
  have forward : ‖A.restrict j‖ - ‖A.restrict candidate‖ ≤ η :=
    (norm_sub_norm_le _ _).trans (by simpa only [map_sub] using error)
  have backward : ‖A.restrict candidate‖ - ‖A.restrict j‖ ≤ η :=
    (norm_sub_norm_le _ _).trans (by simpa only [map_sub, norm_sub_rev] using error)
  have lowerNorm : max 0 (Real.sqrt lower - η) ≤ ‖A.restrict j‖ :=
    max_le (norm_nonneg _) (by linarith only [lo, backward])
  have upperNorm : ‖A.restrict j‖ ≤ Real.sqrt upper + η := by
    linarith only [hi, forward]
  exact ⟨mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr lowerNorm) time,
    mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans upperNorm)).mpr upperNorm) time⟩

theorem Region.energy_interval_of_gapSq_le (A : Region E F) (w : Witness S)
    (state : Equilibrium S load j) {duration lower upper gapUpper : ℝ} (time : 0 ≤ duration)
    (power : A.power w.current ∈ Set.Icc lower upper) (gap : w.gapSq load ≤ gapUpper) :
    A.energy duration j ∈ Set.Icc
      (duration * max 0 (Real.sqrt lower - Real.sqrt gapUpper) ^ 2)
      (duration * (Real.sqrt upper + Real.sqrt gapUpper) ^ 2) :=
  A.energy_interval time power (A.error_le_of_gapSq_le w state gap)

theorem Region.energy_interval_of_zero_candidate (A : Region E F) {candidate : E}
    {duration η : ℝ} (time : 0 ≤ duration) (zeroPower : A.power candidate = 0)
    (error : ‖A.restrict (j - candidate)‖ ≤ η) :
    A.energy duration j ∈ Set.Icc 0 (duration * η ^ 2) := by
  have radius : 0 ≤ η := (norm_nonneg _).trans error
  have bound := A.energy_interval time (lower := 0) (upper := 0)
    (by simp [zeroPower]) error
  simpa [max_eq_left (neg_nonpos.mpr radius)] using bound

@[simp] theorem Region.energy_zero_duration (A : Region E F) (x : E) : A.energy 0 x = 0 := by
  simp [Region.energy]

/-- If the regional and complementary powers add to the total, subtract independently
enclosed complementary energy from independently enclosed total energy. -/
theorem Region.energy_interval_of_total_complement (A : Region E F) (B : Region E G)
    {duration totalLower totalUpper compLower compUpper : ℝ} (time : 0 ≤ duration)
    (partition : A.power j + B.power j = ‖j‖ ^ 2)
    (total : duration * ‖j‖ ^ 2 ∈ Set.Icc totalLower totalUpper)
    (complement : B.energy duration j ∈ Set.Icc compLower compUpper) :
    A.energy duration j ∈ Set.Icc (max 0 (totalLower - compUpper)) (totalUpper - compLower) := by
  have sum : A.energy duration j + B.energy duration j = duration * ‖j‖ ^ 2 := by
    rw [Region.energy, Region.energy, ← mul_add, partition]
  exact ⟨max_le (mul_nonneg time (sq_nonneg _)) (by linarith only [sum, total.1, complement.2]),
    by linarith only [sum, total.2, complement.1]⟩

/-- For a supported, globally charge-free test, its pairing with any current can be computed
in the region. The complementary value for this test bounds regional power from below. -/
theorem Region.supported_lower_bound (A : Region E F) (state : Equilibrium S load j)
    {test : E} (chargeFree : test ∈ S)
    (supported : ∀ v, ⟪A.restrict v, A.restrict test⟫_ℝ = ⟪v, test⟫_ℝ) :
    2 * ⟪load, test⟫_ℝ - A.power test ≤ A.power j := by
  have gap := norm_sub_sq_real (A.restrict j) (A.restrict test)
  rw [supported j, ← state.source_work_eq chargeFree] at gap
  unfold Region.power
  linarith only [gap, sq_nonneg ‖A.restrict j - A.restrict test‖]

/-- The linear part of the regional power difference about the trial current. -/
def Region.linearLoad (A : Region E F) (candidate v : E) : ℝ :=
  2 * ⟪A.restrict candidate, A.restrict v⟫_ℝ

theorem Region.power_sub (A : Region E F) (j candidate : E) :
    A.power j - A.power candidate = A.linearLoad candidate (j - candidate) +
      A.power (j - candidate) := by
  have split : A.restrict candidate + A.restrict (j - candidate) = A.restrict j := by
    rw [← map_add]
    congr 1
    abel
  have expanded := norm_add_sq_real (A.restrict candidate) (A.restrict (j - candidate))
  rw [split] at expanded
  unfold Region.power Region.linearLoad
  linarith only [expanded]

/-- The adjoint replaces the linear part by computable primal residual work and a
bilinear error. The squared regional current error remains. -/
theorem Region.adjoint_identity (A : Region E F) (w : Witness S)
    (state : Equilibrium S load j) {z zh : E} (chargeFree : zh ∈ S)
    (represents : ∀ v ∈ S, ⟪z, v⟫_ℝ = A.linearLoad w.current v) :
    A.power j - A.power w.current = w.residualWork load zh +
      ⟪j - w.current, z - zh⟫_ℝ + A.power (j - w.current) := by
  rw [A.power_sub, ← represents _ (S.sub_mem state.chargeFree w.chargeFree),
    w.residualWork_eq state chargeFree, real_inner_comm (j - w.current) z, inner_sub_right]
  ring

/-- Enclose the signed adjoint correction with the product of two independent radii.
The nonnegative quadratic remainder is bounded above by the squared regional radius. -/
theorem Region.adjoint_energy_interval (A : Region E F) (w : Witness S)
    (state : Equilibrium S load j) {z zh : E} (chargeFree : zh ∈ S)
    (represents : ∀ v ∈ S, ⟪z, v⟫_ℝ = A.linearLoad w.current v)
    {duration pLower pUpper cLower cUpper η ηA ε : ℝ} (time : 0 ≤ duration)
    (power : A.power w.current ∈ Set.Icc pLower pUpper)
    (work : w.residualWork load zh ∈ Set.Icc cLower cUpper)
    (primal : ‖j - w.current‖ ≤ η) (dual : ‖z - zh‖ ≤ ε)
    (regional : ‖A.restrict (j - w.current)‖ ≤ ηA) :
    A.energy duration j ∈ Set.Icc
      (duration * max 0 (pLower + cLower - η * ε))
      (duration * (pUpper + cUpper + η * ε + ηA ^ 2)) := by
  have error : |⟪j - w.current, z - zh⟫_ℝ| ≤ η * ε :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul primal dual (norm_nonneg _) ((norm_nonneg _).trans primal))
  have remainder : A.power (j - w.current) ≤ ηA ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans regional)).mpr regional
  have identity := A.adjoint_identity w state chargeFree represents
  have nonneg : 0 ≤ A.power (j - w.current) := sq_nonneg _
  exact ⟨mul_le_mul_of_nonneg_left (max_le (sq_nonneg _) (by
      linarith only [identity, power.1, work.1, (abs_le.mp error).1, nonneg])) time,
    mul_le_mul_of_nonneg_left (by
      linarith only [identity, power.2, work.2, (abs_le.mp error).2, remainder]) time⟩

/-- Independently checked constitutive gaps for the primal and regional adjoint
problems supply the two radii in the adjoint interval. -/
theorem Region.adjoint_energy_interval_of_gapSq_le (A : Region E F) (w dual : Witness S)
    (state : Equilibrium S load j) {dualLoad z : E}
    (dualState : Equilibrium S dualLoad z)
    (loadPairing : ∀ v ∈ S, ⟪dualLoad, v⟫_ℝ = A.linearLoad w.current v)
    {duration pLower pUpper cLower cUpper d e ηA : ℝ} (time : 0 ≤ duration)
    (power : A.power w.current ∈ Set.Icc pLower pUpper)
    (work : w.residualWork load dual.current ∈ Set.Icc cLower cUpper)
    (primalGap : w.gapSq load ≤ d) (dualGap : dual.gapSq dualLoad ≤ e)
    (regional : ‖A.restrict (j - w.current)‖ ≤ ηA) :
    A.energy duration j ∈ Set.Icc
      (duration * max 0 (pLower + cLower - Real.sqrt d * Real.sqrt e))
      (duration * (pUpper + cUpper + Real.sqrt d * Real.sqrt e + ηA ^ 2)) := by
  apply A.adjoint_energy_interval w state dual.chargeFree ?_ time power work
    (w.error_le_of_gapSq_le state primalGap) (dual.error_le_of_gapSq_le dualState dualGap) regional
  intro v hv
  rw [← dualState.source_work_eq hv, loadPairing v hv]

namespace FigureEight

open Matrix JouleCertificate
open scoped BigOperators

abbrev Vertex := Fin 7
abbrev Edge := Fin 8

/-- Two unit squares meet at vertex `0`. Each is oriented counterclockwise and
has its own three other vertices. -/
def position : Vertex → Fin 2 → ℚ :=
  ![![0, 0], ![1, 0], ![1, 1], ![0, 1], ![-1, 0], ![-1, -1], ![0, -1]]

def tail : Edge → Vertex := ![0, 1, 2, 3, 0, 4, 5, 6]

def head : Edge → Vertex := ![1, 2, 3, 0, 4, 5, 6, 0]

def incidence : Matrix Vertex Edge ℚ := fun v f =>
  (if v = tail f then 1 else 0) - (if v = head f then 1 else 0)

/-- Horizontal edges of the first square. -/
def region : Finset Edge := {0, 2}

/-- The sources on the vertical edges can be set independently on each loop. -/
def source (a b : ℚ) : Edge → ℚ := ![0, 2 * a, 0, 2 * a, 0, 2 * b, 0, 2 * b]

def current (a b : ℚ) : Edge → ℚ := ![a, a, a, a, b, b, b, b]

def potential (a b : ℚ) : Vertex → ℚ := ![0, -a, 0, -a, -b, 0, -b]

private theorem incidence_potential_drop (p : Vertex → ℚ) (f : Edge) :
    (incidenceᵀ *ᵥ p) f = p (tail f) - p (head f) := by
  simp [mulVec, dotProduct, incidence, sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- The exact circuit state follows from conservation and the constitutive potential
drop with unit edge resistance. -/
theorem equilibrium (a b : ℚ) :
    IsEquilibrium incidence (1 : Matrix Edge Edge ℚ) (source a b) (current a b) (potential a b) := by
  constructor
  · rw [one_mulVec]
    funext f
    rw [Pi.add_apply, incidence_potential_drop]
    fin_cases f <;>
      first
      | change a = 0 - -a + 0
      | change a = -a - 0 + 2 * a
      | change b = 0 - -b + 0
      | change b = -b - 0 + 2 * b
    all_goals ring
  · funext v
    fin_cases v <;> norm_num [incidence, tail, head, mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.ext_iff, Fin.isValue, cons_val, current]

/-- Charge balance forces one circulation on each square despite the common vertex. -/
theorem charge_free_iff (x : Edge → ℚ) : incidence *ᵥ x = 0 ↔ ∃ a b, x = current a b := by
  constructor
  · intro charge
    have v1 := congrFun charge (1 : Vertex)
    have v2 := congrFun charge (2 : Vertex)
    have v3 := congrFun charge (3 : Vertex)
    have v4 := congrFun charge (4 : Vertex)
    have v5 := congrFun charge (5 : Vertex)
    have v6 := congrFun charge (6 : Vertex)
    norm_num [incidence, tail, head, mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.ext_iff, Fin.isValue, cons_val] at v1 v2 v3 v4 v5 v6
    change -x 2 + x 3 = 0 at v3
    change -x 4 + x 5 = 0 at v4
    change -x 5 + x 6 = 0 at v5
    change -x 6 + x 7 = 0 at v6
    refine ⟨x 0, x 4, ?_⟩
    funext f
    fin_cases f <;>
      first
      | rfl
      | change x 1 = x 0; linarith only [v1]
      | change x 2 = x 0; linarith only [v1, v2]
      | change x 3 = x 0; linarith only [v1, v2, v3]
      | change x 5 = x 4; linarith only [v4]
      | change x 6 = x 4; linarith only [v4, v5]
      | change x 7 = x 4; linarith only [v4, v5, v6]
  · rintro ⟨a, b, rfl⟩
    exact (equilibrium a b).charge

theorem current_unique (a b : ℚ) {x : Edge → ℚ} {φ : Vertex → ℚ}
    (law : IsEquilibrium incidence (1 : Matrix Edge Edge ℚ) (source a b) x φ) :
    x = current a b := by
  apply JouleCertificate.current_unique law (equilibrium a b)
  intro y nonzero
  rw [heat, one_mulVec]
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun f _ => mul_self_nonneg (y f)))
    (fun h => nonzero (dotProduct_self_eq_zero.mp h.symm))

def signedVectorSum (x : Edge → ℚ) (axis : Fin 2) : ℚ :=
  ∑ f, (position (head f) axis - position (tail f) axis) * x f

private theorem direction_x :
    (fun f => position (head f) 0 - position (tail f) 0) =
      (![1, 0, -1, 0, -1, 0, 1, 0] : Edge → ℚ) := by
  funext f
  fin_cases f <;> decide +kernel

private theorem direction_y :
    (fun f => position (head f) 1 - position (tail f) 1) =
      (![0, 1, 0, -1, 0, -1, 0, 1] : Edge → ℚ) := by
  funext f
  fin_cases f <;> decide +kernel

theorem signed_source_zero (a b : ℚ) : signedVectorSum (source a b) = 0 := by
  funext axis
  fin_cases axis
  · change (fun f => position (head f) 0 - position (tail f) 0) ⬝ᵥ source a b = 0
    rw [direction_x]
    norm_num [source, dotProduct, Fin.sum_univ_succ]
  · change (fun f => position (head f) 1 - position (tail f) 1) ⬝ᵥ source a b = 0
    rw [direction_y]
    norm_num [source, dotProduct, Fin.sum_univ_succ]

theorem signed_current_zero (a b : ℚ) : signedVectorSum (current a b) = 0 := by
  funext axis
  fin_cases axis
  · change (fun f => position (head f) 0 - position (tail f) 0) ⬝ᵥ current a b = 0
    rw [direction_x]
    norm_num [current, dotProduct, Fin.sum_univ_succ]
  · change (fun f => position (head f) 1 - position (tail f) 1) ⬝ᵥ current a b = 0
    rw [direction_y]
    norm_num [current, dotProduct, Fin.sum_univ_succ]

def regionalPower (x : Edge → ℚ) : ℚ :=
  ∑ f ∈ region, x f ^ 2

theorem regional_power_eq (a b : ℚ) : regionalPower (current a b) = 2 * a ^ 2 := by
  rw [regionalPower, region, Finset.sum_pair (by decide : (0 : Edge) ≠ 2)]
  change a ^ 2 + a ^ 2 = 2 * a ^ 2
  ring

theorem total_power_eq (a b : ℚ) :
    heat (1 : Matrix Edge Edge ℚ) (current a b) = 4 * (a ^ 2 + b ^ 2) := by
  rw [heat, one_mulVec]
  norm_num [dotProduct, current, Fin.sum_univ_succ]
  ring

/-- The constitutive residual for the fixed, feasible zero current and zero potential. -/
def zeroTrialResidual (g : Edge → ℚ) : Edge → ℚ :=
  g + incidenceᵀ *ᵥ 0 - (1 : Matrix Edge Edge ℚ) *ᵥ 0

def zeroTrialGapSq (g : Edge → ℚ) : ℚ :=
  zeroTrialResidual g ⬝ᵥ zeroTrialResidual g

theorem zero_trial_gap_sq_eq (a b : ℚ) : zeroTrialGapSq (source a b) = 8 * (a ^ 2 + b ^ 2) := by
  norm_num [zeroTrialGapSq, zeroTrialResidual, dotProduct, source, Fin.sum_univ_succ]
  ring

theorem local_source_zero (a b : ℚ) : (fun f : {f : Edge // f ∈ region} => source a b f) = 0 := by
  funext f
  have belongs := f.property
  simp only [region, Finset.mem_insert, Finset.mem_singleton] at belongs
  rcases belongs with eq | eq <;> simp [eq, source]

/-- These observations include local source and residual, the two signed vector sums,
the exact total power, and the global squared gap. Division by the edge count gives
the corresponding signed means. The graph, resistance, and zero witnesses are fixed. -/
structure Evidence where
  localSource : {f : Edge // f ∈ region} → ℚ
  localResidual : {f : Edge // f ∈ region} → ℚ
  sourceVectorSum : Fin 2 → ℚ
  currentVectorSum : Fin 2 → ℚ
  totalPower : ℚ
  gapSq : ℚ

def evidence (a b : ℚ) : Evidence where
  localSource f := source a b f
  localResidual f := zeroTrialResidual (source a b) f
  sourceVectorSum := signedVectorSum (source a b)
  currentVectorSum := signedVectorSum (current a b)
  totalPower := heat (1 : Matrix Edge Edge ℚ) (current a b)
  gapSq := zeroTrialGapSq (source a b)

theorem evidence_eq (a b : ℚ) :
    evidence a b = ⟨0, 0, 0, 0, 4 * (a ^ 2 + b ^ 2), 8 * (a ^ 2 + b ^ 2)⟩ := by
  simp only [evidence, zeroTrialResidual, mulVec_zero, add_zero, sub_zero, local_source_zero,
    signed_source_zero, signed_current_zero, total_power_eq, zero_trial_gap_sq_eq]

/-- Switching the driven square leaves all the listed evidence equal and changes
regional energy from `0` to `2` at unit duration. -/
theorem same_evidence_different_heat :
    evidence 0 1 = ⟨0, 0, 0, 0, 4, 8⟩ ∧ evidence 1 0 = evidence 0 1 ∧
    regionalPower (current 0 1) = 0 ∧ regionalPower (current 1 0) = 2 := by
  norm_num [evidence_eq, regional_power_eq]

/-- Any interval based only on these observations and valid for the two drives has
width at least two at the shared observation and unit duration. -/
theorem width_of_evidence_interval (lower upper : Evidence → ℚ)
    (covers : ∀ a b, regionalPower (current a b) ∈ Set.Icc (lower (evidence a b)) (upper (evidence a b))) :
    2 ≤ upper (evidence 0 1) - lower (evidence 0 1) := by
  obtain ⟨_, shared, cold, hot⟩ := same_evidence_different_heat
  have first := covers 0 1
  have second := covers 1 0
  rw [cold] at first
  rw [hot, shared] at second
  linarith only [first.1, second.2]

end FigureEight

namespace Controls

private theorem full_equilibrium (x : ℝ) : Equilibrium (⊤ : Submodule ℝ ℝ) x x :=
  ⟨Submodule.mem_top, by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- A raw zero residual can mask unit error when the trial potential field does work
on an admissible current. -/
theorem nonorthogonal_potential_zero_residual :
    Equilibrium (⊤ : Submodule ℝ ℝ) 1 1 ∧
    (0 : ℝ) ∈ (⊤ : Submodule ℝ ℝ) ∧ (1 : ℝ) ∉ (⊤ : Submodule ℝ ℝ)ᗮ ∧
    ‖(1 : ℝ) - 1 - 0‖ ^ 2 = 0 ∧ ‖(1 : ℝ) - 0‖ ^ 2 = 1 := by
  refine ⟨full_equilibrium 1, ?_⟩
  norm_num [Submodule.top_orthogonal_eq_bot, Real.norm_eq_abs]

/-- A raw zero residual can mask unit error when the trial current violates charge balance. -/
theorem infeasible_current_zero_residual :
    Equilibrium (⊥ : Submodule ℝ ℝ) 1 0 ∧
    (1 : ℝ) ∉ (⊥ : Submodule ℝ ℝ) ∧ (0 : ℝ) ∈ (⊥ : Submodule ℝ ℝ)ᗮ ∧
    ‖(1 : ℝ) - 0 - 1‖ ^ 2 = 0 ∧ ‖(0 : ℝ) - 1‖ ^ 2 = 1 := by
  refine ⟨⟨Submodule.zero_mem _, by rw [Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top⟩, ?_⟩
  norm_num [Submodule.bot_orthogonal_eq_top, Real.norm_eq_abs]

/-- A zero regional candidate gives a zero adjoint load. Both the adjoint gap and
its residual correction can be exactly zero while the missing heat is positive. -/
theorem zero_adjoint_correction_positive_remainder :
    ∃ (A : Region ℝ ℝ) (w : Witness (⊤ : Submodule ℝ ℝ)),
      Equilibrium (⊤ : Submodule ℝ ℝ) 1 1 ∧ Equilibrium (⊤ : Submodule ℝ ℝ) 0 0 ∧
      (∀ v : ℝ, A.linearLoad w.current v = 0) ∧ w.gapSq 0 = 0 ∧ w.gapSq 1 = 1 ∧
      w.residualWork 1 w.current = 0 ∧ A.energy 1 1 - A.energy 1 w.current = 1 := by
  refine ⟨⟨LinearMap.id, fun _ => le_rfl⟩,
    ⟨0, 0, Submodule.mem_top, Submodule.zero_mem _⟩, full_equilibrium 1, full_equilibrium 0, ?_⟩
  norm_num [Region.linearLoad, Region.energy, Region.power, Witness.gapSq, Witness.residual,
    Witness.residualWork, Real.inner_apply, Real.norm_eq_abs]

end Controls

/-- info: 'Mhd.RegionalJouleBounds.Witness.gap_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.gap_identity

/-- info: 'Mhd.RegionalJouleBounds.Region.energy_interval_of_gapSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Region.energy_interval_of_gapSq_le

/-- info: 'Mhd.RegionalJouleBounds.Region.adjoint_energy_interval_of_gapSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Region.adjoint_energy_interval_of_gapSq_le

/-- info: 'Mhd.RegionalJouleBounds.FigureEight.equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FigureEight.equilibrium

/-- info: 'Mhd.RegionalJouleBounds.FigureEight.width_of_evidence_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FigureEight.width_of_evidence_interval

end Mhd.RegionalJouleBounds
