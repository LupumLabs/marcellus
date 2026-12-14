import Max.Remeshing.RemeshingNeutralPhase
import Max.Remeshing.RemeshingWhitneyControls
import Max.BackwardEuler.VariableStepStability

/-! # A combined fixed state under primal-commuting physical contractions

This is an algebraic control on one coefficient space. Each of two rank-one block transfers
commutes with primal curl and contracts both physical masses. The stable synchronized step
followed by either transfer fixes a common state. That state lies in the sum of the two
outgoing kernels, while every product stabilizes after at most two edges.
-/

namespace Max.RemeshingPrimalNeutralControl

set_option autoImplicit false

open Matrix
open LinearMap (BilinForm)
open RemeshingNeutralPhase (PhysicalMenu)
open RemeshingWhitneyControls (Mat realMat realMat_one realVec)
open VariableStepLeapfrog (Step energy magneticHalf physicalEnergy)

attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

def electricMass : Mat 3 3 := 1

def magneticDiagonal : Fin 3 → ℚ := ![1, 7 / 2, 2]

def magneticMass : Mat 3 3 := diagonal magneticDiagonal

def curlMatrix : Mat 3 3 := 1

def adjointMatrix : Mat 3 3 := magneticMass

def retainedDirection : Fin 3 → ℚ := ![1, 1, 0]

def transferRow (b : Bool) : Fin 3 → ℚ := ![2 / 5, -(2 / 5), if b then 1 / 10 else -(1 / 10)]

def transferBlock (b : Bool) : Mat 3 3 := vecMulVec retainedDirection (transferRow b)

theorem mass_adjoint_matrix : electricMass * adjointMatrix = curlMatrixᵀ * magneticMass := by
  simp [electricMass, adjointMatrix, curlMatrix]

noncomputable section

abbrev Vector := Fin 3 → ℝ
abbrev State := Vector × Vector

def mass : BilinForm ℝ Vector := (realMat electricMass).toBilin'

def magnetic : BilinForm ℝ Vector := (realMat magneticMass).toBilin'

def curl : Vector →ₗ[ℝ] Vector := (realMat curlMatrix).toLin'

def adjoint : Vector →ₗ[ℝ] Vector := (realMat adjointMatrix).toLin'

/-- Physical magnetic weights in the retained three-mode coordinates. -/
def weights : Vector := realVec magneticDiagonal

private def u : Vector := realVec retainedDirection

private theorem magnetic_real_matrix : realMat magneticMass = diagonal weights := by
  ext i j
  by_cases h : i = j <;> simp [magneticMass, realMat, weights, realVec, h]

@[simp] theorem curl_apply (x : Vector) : curl x = x := by
  simp [curl, curlMatrix, realMat_one]

private theorem adjoint_apply (x : Vector) (i : Fin 3) : adjoint x i = weights i * x i := by
  simp [adjoint, adjointMatrix, magnetic_real_matrix, Matrix.toLin'_apply, mulVec_diagonal]

theorem mass_apply (x y : Vector) : mass x y = ∑ i, x i * y i := by
  simp [mass, electricMass, realMat_one, Matrix.toBilin'_apply', dotProduct]

theorem magnetic_apply (x y : Vector) : magnetic x y = ∑ i, x i * (weights i * y i) := by
  simp [magnetic, magnetic_real_matrix, Matrix.toBilin'_apply', dotProduct, mulVec_diagonal]

theorem mass_adjoint : LinearMap.IsAdjointPair magnetic mass adjoint curl := by
  intro b e
  simp only [curl_apply, mass_apply, magnetic_apply, adjoint_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mass_symm : mass.IsSymm := ⟨fun x y => by
  simp [mass_apply, mul_comm]⟩

private theorem magnetic_symm : magnetic.IsSymm := ⟨fun x y => by
  simp only [magnetic_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring⟩

private theorem weights_pos (i : Fin 3) : 0 < weights i := by
  fin_cases i <;> norm_num [weights, realVec, magneticDiagonal]

theorem mass_positive (x : Vector) (hx : x ≠ 0) : 0 < mass x x := by
  simpa [mass, electricMass, realMat_one, Matrix.toBilin'_apply'] using
    (Matrix.PosDef.one (R := ℝ) (n := Fin 3)).dotProduct_mulVec_pos hx

theorem magnetic_positive (x : Vector) (hx : x ≠ 0) : 0 < magnetic x x := by
  simpa [magnetic, magnetic_real_matrix, Matrix.toBilin'_apply'] using
    (Matrix.PosDef.diagonal weights_pos).dotProduct_mulVec_pos hx

private theorem mass_nonneg (x : Vector) : 0 ≤ mass x x := by
  rw [mass_apply]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem magnetic_psd : magnetic.IsPosSemidef := ⟨magnetic_symm, ⟨fun x => by
  by_cases hx : x = 0
  · simp [hx]
  · exact (magnetic_positive x hx).le⟩⟩

private theorem mass_self (x : Vector) : mass x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [mass_apply, Fin.sum_univ_three, pow_two]

private theorem magnetic_self (x : Vector) :
    magnetic x x = x 0 ^ 2 + (7 / 2 : ℝ) * x 1 ^ 2 + 2 * x 2 ^ 2 := by
  norm_num [magnetic_apply, Fin.sum_univ_three, weights, realVec, magneticDiagonal]
  ring

theorem cfl : VariableStepStability.CFL mass magnetic curl 1 (1 / 8 : ℝ) := by
  intro x
  rw [StaggeredLeapfrog.stiffness_apply, curl_apply, mass_self, magnetic_self]
  nlinarith only [sq_nonneg (x 0), sq_nonneg (x 2)]

private def kick : State →ₗ[ℝ] State :=
  let E := LinearMap.fst ℝ Vector Vector
  let B := LinearMap.snd ℝ Vector Vector
  E.prod (B - (1 / 2 : ℝ) • (curl ∘ₗ E))

private def drift : State →ₗ[ℝ] State :=
  let E := LinearMap.fst ℝ Vector Vector
  let B := LinearMap.snd ℝ Vector Vector
  (E + adjoint ∘ₗ B).prod B

/-- The unit-time synchronized magnetic half kick, electric drift, and magnetic half kick. -/
def step : State →ₗ[ℝ] State := kick ∘ₗ drift ∘ₗ kick

theorem step_apply (x : State) :
    let half := magneticHalf curl 1 x
    let electric := x.1 + adjoint half
    step x = (electric, half - (1 / 2 : ℝ) • curl electric) := rfl

theorem step_is_synchronized (x : State) : Step mass magnetic curl 1 x (step x) 0 := by
  rw [step_apply]
  constructor
  · intro w
    change mass (x.1 + adjoint (magneticHalf curl 1 x) - x.1) w = _
    rw [add_sub_cancel_left, mass_adjoint]
    simp
  · rfl

def fieldTransfer (b : Bool) : Vector →ₗ[ℝ] Vector := (realMat (transferBlock b)).toLin'

def transfer (b : Bool) : State →ₗ[ℝ] State := (fieldTransfer b).prodMap (fieldTransfer b)

def edge (b : Bool) : State →ₗ[ℝ] State := transfer b ∘ₗ step

theorem primal_commutes (b : Bool) : curl ∘ₗ fieldTransfer b = fieldTransfer b ∘ₗ curl := by
  ext x i
  simp

private def read (b : Bool) (x : Vector) : ℝ := realVec (transferRow b) ⬝ᵥ x

private theorem fieldTransfer_apply (b : Bool) (x : Vector) : fieldTransfer b x = read b x • u := by
  have cast : realMat (transferBlock b) = vecMulVec u (realVec (transferRow b)) := by
    ext i j
    exact map_mul (Rat.castHom ℝ) (retainedDirection i) (transferRow b j)
  rw [fieldTransfer, Matrix.toLin'_apply, cast, vecMulVec_mulVec, op_smul_eq_smul]
  rfl

private theorem read_apply (b : Bool) (x : Vector) :
    read b x = (2 / 5 : ℝ) * x 0 - (2 / 5 : ℝ) * x 1 +
      (if b then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) * x 2 := by
  cases b <;> norm_num [read, realVec, transferRow, dotProduct, Fin.sum_univ_three] <;> ring

private theorem weighted_cauchy (w l x : Vector) (pos : ∀ i, 0 < w i) :
    (l ⬝ᵥ x) ^ 2 ≤ (∑ i, l i ^ 2 / w i) * ∑ i, w i * x i ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (pos i).le)
    (fun i _ => mul_nonneg (pos i).le (sq_nonneg _)) (fun i _ => ?_)
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pos i).ne']

theorem electric_contraction (b : Bool) (x : Vector) :
    mass (fieldTransfer b x) (fieldTransfer b x) ≤ (33 / 50 : ℝ) * mass x x := by
  have cs := weighted_cauchy 1 (realVec (transferRow b)) x (fun _ => zero_lt_one)
  change read b x ^ 2 ≤ _ at cs
  cases b <;> norm_num [Fin.sum_univ_three, realVec, transferRow] at cs
  all_goals
    rw [fieldTransfer_apply, mass_self, mass_self]
    norm_num [u, realVec, retainedDirection]
    nlinarith only [cs]

theorem magnetic_contraction (b : Bool) (x : Vector) :
    magnetic (fieldTransfer b x) (fieldTransfer b x) ≤ (531 / 560 : ℝ) * magnetic x x := by
  have cs := weighted_cauchy weights (realVec (transferRow b)) x weights_pos
  change read b x ^ 2 ≤ _ at cs
  cases b <;> norm_num [Fin.sum_univ_three, realVec, transferRow, weights, magneticDiagonal] at cs
  all_goals
    rw [fieldTransfer_apply, magnetic_self, magnetic_self]
    norm_num [u, realVec, retainedDirection]
    nlinarith only [cs]

/-- Both squared contraction factors are attained on nonzero vectors with first coordinate one. -/
theorem contraction_factors_attained (b : Bool) :
    let electricProbe : Vector := ![1, -1, if b then 1 / 4 else -(1 / 4)]
    let magneticProbe : Vector := ![1, -(2 / 7), if b then 1 / 8 else -(1 / 8)]
    mass (fieldTransfer b electricProbe) (fieldTransfer b electricProbe) =
        (33 / 50 : ℝ) * mass electricProbe electricProbe ∧
      magnetic (fieldTransfer b magneticProbe) (fieldTransfer b magneticProbe) =
        (531 / 560 : ℝ) * magnetic magneticProbe magneticProbe := by
  dsimp only
  cases b <;> constructor <;> norm_num [fieldTransfer_apply, read_apply, mass_self, magnetic_self,
    u, realVec, retainedDirection]

def physical (x : State) : ℝ := physicalEnergy mass magnetic x

private theorem physical_nonneg (x : State) : 0 ≤ physical x :=
  add_nonneg (mass_nonneg x.1) (magnetic_psd.isNonneg.nonneg x.2)

theorem physical_contraction (b : Bool) (x : State) :
    physical (transfer b x) ≤ (531 / 560 : ℝ) * physical x := by
  have h := electric_contraction b x.1
  have h' := magnetic_contraction b x.2
  have weaker := mul_le_mul_of_nonneg_right
    (show (33 / 50 : ℝ) ≤ 531 / 560 by norm_num) (mass_nonneg x.1)
  change mass (fieldTransfer b x.1) (fieldTransfer b x.1) +
    magnetic (fieldTransfer b x.2) (fieldTransfer b x.2) ≤ _
  unfold physical physicalEnergy
  linarith only [h, h', weaker]

/-- The missing dual commutation is detected by the second coordinate on input `(1, 0, 0)`. -/
theorem adjoint_commutation_fails (b : Bool) :
    adjoint ∘ₗ fieldTransfer b ≠ fieldTransfer b ∘ₗ adjoint := by
  intro h
  have bad := congrArg (fun z : Vector => z 1)
    (LinearMap.congr_fun h (![1, 0, 0] : Vector))
  cases b <;> norm_num [LinearMap.comp_apply, fieldTransfer_apply, read_apply, adjoint_apply,
    u, weights, realVec, retainedDirection, magneticDiagonal] at bad

theorem electric_after_step (x : State) (i : Fin 3) :
    (step x).1 i = x.1 i + weights i * (x.2 i - (1 / 2 : ℝ) * x.1 i) := by
  rw [step_apply]
  simp [adjoint_apply, magneticHalf]
  ring

theorem magnetic_after_step (x : State) (i : Fin 3) :
    (step x).2 i = x.2 i - (1 / 2 : ℝ) * x.1 i - (1 / 2 : ℝ) * (step x).1 i := by
  rw [step_apply]
  simp [magneticHalf]
  ring

private theorem edge_apply (b : Bool) (x : State) :
    edge b x = (read b (step x).1 • u, read b (step x).2 • u) := by
  simp only [edge, transfer, LinearMap.comp_apply, LinearMap.prodMap_apply, fieldTransfer_apply]

/-- Fixed by each combined edge. The unit-time step itself moves the state. -/
def q : State := (u, -(1 / 2 : ℝ) • u)

theorem q_ne_zero : q ≠ 0 := by
  intro h
  have bad := congrArg (fun z : State => z.1 0) h
  norm_num [q, u, realVec, retainedDirection] at bad

theorem step_moves_q : step q ≠ q := by
  intro h
  have bad := congrArg (fun z : State => z.1 0) h
  norm_num [electric_after_step, q, u, weights, realVec, retainedDirection, magneticDiagonal] at bad

theorem edge_fixes_q (b : Bool) : edge b q = q := by
  have electric : read b (step q).1 = 1 := by
    cases b <;> norm_num [read_apply, electric_after_step, q, u, weights, realVec,
      retainedDirection, magneticDiagonal]
  have magneticRead : read b (step q).2 = -(1 / 2 : ℝ) := by
    cases b <;> norm_num [read_apply, magnetic_after_step, electric_after_step, q, u, weights,
      realVec, retainedDirection, magneticDiagonal]
  rw [edge_apply, electric, magneticRead, one_smul, q]

/-- A signed perturbation in the third mode places each summand in its selected edge kernel. -/
def kernelPart (b : Bool) : State :=
  if b then (![1 / 2, 1 / 2, -5], ![-1 / 4, -1 / 4, -(5 / 2)])
  else (![1 / 2, 1 / 2, 5], ![-1 / 4, -1 / 4, 5 / 2])

theorem kernel_split : q = kernelPart false + kernelPart true := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [q, kernelPart, u, realVec, retainedDirection]

theorem edge_kills_kernelPart (b : Bool) : edge b (kernelPart b) = 0 := by
  have electric : read b (step (kernelPart b)).1 = 0 := by
    cases b <;> norm_num [read_apply, electric_after_step, kernelPart, weights, realVec,
      magneticDiagonal]
  have magneticRead : read b (step (kernelPart b)).2 = 0 := by
    cases b <;> norm_num [read_apply, magnetic_after_step, electric_after_step, kernelPart, weights,
      realVec, magneticDiagonal]
  simp [edge_apply, electric, magneticRead]

/-- A kernel summand of one edge reaches the common fixed field under the other edge. -/
theorem opposite_edge_of_kernelPart (b : Bool) : edge (!b) (kernelPart b) = q := by
  have electric : read (!b) (step (kernelPart b)).1 = 1 := by
    cases b <;> norm_num [read_apply, electric_after_step, magnetic_after_step, kernelPart,
      weights, realVec, magneticDiagonal]
  have magneticRead : read (!b) (step (kernelPart b)).2 = -(1 / 2 : ℝ) := by
    cases b <;> norm_num [read_apply, electric_after_step, magnetic_after_step, kernelPart,
      weights, realVec, magneticDiagonal]
  rw [edge_apply, electric, magneticRead, one_smul, q]

private theorem edge_range (b : Bool) (x : State) : ∃ a c : ℝ, edge b x = (a • u, c • u) :=
  ⟨_, _, edge_apply b x⟩

private theorem edge_on_range (b : Bool) (a c : ℝ) :
    edge b (a • u, c • u) = ((a / 2 - c) • u, (-a / 4 + c / 2) • u) := by
  have electric : read b (step (a • u, c • u)).1 = a / 2 - c := by
    cases b <;> norm_num [read_apply, electric_after_step, u, weights, realVec, retainedDirection,
      magneticDiagonal] <;> ring
  have magneticRead : read b (step (a • u, c • u)).2 = -a / 4 + c / 2 := by
    cases b <;> norm_num [read_apply, magnetic_after_step, electric_after_step, u, weights, realVec,
      retainedDirection, magneticDiagonal] <;> ring
  rw [edge_apply, electric, magneticRead]

/-- The first combined edge determines the eventual neutral coefficient from its
retained electric and magnetic amplitudes on component zero. -/
def edgeCharge (b : Bool) : State →ₗ[ℝ] ℝ :=
  let component : Vector →ₗ[ℝ] ℝ := LinearMap.proj 0
  ((1 / 2 : ℝ) • (component ∘ₗ LinearMap.fst ℝ Vector Vector) -
    (component ∘ₗ LinearMap.snd ℝ Vector Vector)) ∘ₗ edge b

theorem edgeCharge_apply (b : Bool) (x : State) :
    edgeCharge b x = (edge b x).1 0 / 2 - (edge b x).2 0 := by
  change (1 / 2 : ℝ) * (edge b x).1 0 - (edge b x).2 0 = _
  ring

theorem two_edges_eq_charge (first second : Bool) (x : State) :
    edge second (edge first x) = edgeCharge first x • q := by
  obtain ⟨a, c, h⟩ := edge_range first x
  rw [edgeCharge_apply, h, edge_on_range]
  have hu : u 0 = 1 := by norm_num [u, realVec, retainedDirection]
  simp only [Pi.smul_apply, smul_eq_mul, hu, mul_one]
  refine Prod.ext rfl ?_
  change (-a / 4 + c / 2) • u = (a / 2 - c) • ((-(1 / 2 : ℝ)) • u)
  rw [smul_smul]
  congr 1
  ring

theorem two_edges_land_on_q (first second : Bool) (x : State) :
    ∃ t : ℝ, edge second (edge first x) = t • q :=
  ⟨edgeCharge first x, two_edges_eq_charge first second x⟩

/-- Execute the labels in chronological order. -/
def applyWord (word : List Bool) (x : State) : State :=
  word.foldl (fun state label => edge label state) x

private theorem word_fixes_line (word : List Bool) (t : ℝ) : applyWord word (t • q) = t • q := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    change applyWord rest (edge b (t • q)) = t • q
    rw [map_smul, edge_fixes_q, ih]

theorem word_after_two (first second : Bool) (rest : List Bool) (x : State) :
    applyWord (first :: second :: rest) x = edge second (edge first x) := by
  change applyWord rest (edge second (edge first x)) = _
  obtain ⟨t, h⟩ := two_edges_land_on_q first second x
  rw [h, word_fixes_line]

private theorem first_edge_gain (b : Bool) (x : State) :
    physical (edge b x) ≤ (531 / 70 : ℝ) * physical x := by
  have conservation : energy mass magnetic curl 1 (step x) = energy mass magnetic curl 1 x :=
    sub_eq_zero.mp (by simpa using
      VariableStepLeapfrog.energy_step mass_symm magnetic_symm (step_is_synchronized x))
  have bounds := VariableStepStability.energy_bounds magnetic_psd (by norm_num : (1 / 8 : ℝ) ≤ 1) cfl
  have stepBound : physical (step x) ≤ 8 * physical x := by
    have lower := (bounds (step x)).1
    have upper := (bounds x).2
    unfold physical
    linarith only [lower, upper, conservation]
  calc
    physical (edge b x) ≤ (531 / 560 : ℝ) * physical (step x) := physical_contraction b (step x)
    _ ≤ (531 / 560 : ℝ) * (8 * physical x) := mul_le_mul_of_nonneg_left stepBound (by norm_num)
    _ = (531 / 70 : ℝ) * physical x := by ring

private theorem physical_on_range (a c : ℝ) :
    physical (a • u, c • u) = 2 * a ^ 2 + (9 / 2 : ℝ) * c ^ 2 := by
  norm_num [physical, physicalEnergy, mass_self, magnetic_self, u, realVec, retainedDirection]
  ring

theorem q_energy : physical q = 25 / 8 := by
  calc
    physical q = physical ((1 : ℝ) • u, -(1 / 2 : ℝ) • u) := by simp [q]
    _ = 25 / 8 := by rw [physical_on_range]; norm_num

private theorem edge_gain_on_range (b : Bool) (a c : ℝ) :
    physical (edge b (a • u, c • u)) ≤ (625 / 576 : ℝ) * physical (a • u, c • u) := by
  rw [edge_on_range, physical_on_range, physical_on_range]
  nlinarith only [sq_nonneg (8 * a + 9 * c)]

/-- An exact rational upper bound for every word in the physical squared norm. -/
theorem all_word_gain (word : List Bool) (x : State) :
    physical (applyWord word x) ≤ (7375 / 896 : ℝ) * physical x := by
  cases word with
  | nil =>
    change physical x ≤ (7375 / 896 : ℝ) * physical x
    linarith only [physical_nonneg x]
  | cons first rest =>
    cases rest with
    | nil =>
      change physical (edge first x) ≤ (7375 / 896 : ℝ) * physical x
      linarith only [first_edge_gain first x, physical_nonneg x]
    | cons second tail =>
      rw [word_after_two]
      calc
        physical (edge second (edge first x)) ≤ (625 / 576 : ℝ) * physical (edge first x) := by
          obtain ⟨a, c, h⟩ := edge_range first x
          rw [h]
          exact edge_gain_on_range second a c
        _ ≤ (625 / 576 : ℝ) * ((531 / 70 : ℝ) * physical x) :=
          mul_le_mul_of_nonneg_left (first_edge_gain first x) (by norm_num)
        _ = (7375 / 896 : ℝ) * physical x := by ring

open NeutralPhaseObstruction (outgoingKernels)
open NeutralPhaseObstruction.Copy (PastEdge word)
open RecurrentStepCertificate (Path)
open RemeshingNeutralPhase (futureKernels)
open RemeshingPhaseCertificate (propagate propagate_snoc)

/-- Both transfers meet the physical budget at every history of the two-label menu. -/
def menu {V : Type*} (update : V → Bool → V) :
    PhysicalMenu (fun _ : V => Vector) (fun _ : V => Vector) (PastEdge update) where
  mass _ := mass
  magnetic _ := magnetic
  massMetric _ := ⟨mass_symm, mass_positive⟩
  magneticMetric _ := ⟨magnetic_symm, magnetic_positive⟩
  curl _ := curl
  tau _ _ _ := 1
  advance _ _ _ := step
  homogeneous _ _ _ := step_is_synchronized
  transfer _ _ e := transfer e.1
  contractive _ _ e x := by
    change physical (transfer e.1 x) ≤ physical x
    exact (physical_contraction e.1 x).trans (by linarith only [physical_nonneg x])

theorem menu_fixed {V : Type*} (update : V → Bool → V) : (menu update).FixedSection (fun _ => q) :=
  fun _ _ e => edge_fixes_q e.1

theorem menu_no_dwell {V : Type*} [Nonempty V] (update : V → Bool → V) : ¬ (menu update).HasDwell := by
  intro dwell
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨e, _, identityTransfer⟩ := dwell v
  have identityAtStep : edge e.1 q = step q := LinearMap.congr_fun identityTransfer (step q)
  exact step_moves_q (identityAtStep.symm.trans (edge_fixes_q e.1))

theorem q_mem_outgoing_kernel_span {V : Type*} (update : V → Bool → V) (v : V) :
    q ∈ Submodule.span ℝ (outgoingKernels (menu update).action v) := by
  rw [kernel_split]
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨update v false, ⟨false, rfl⟩, edge_kills_kernelPart false⟩
  · exact Submodule.subset_span ⟨update v true, ⟨true, rfl⟩, edge_kills_kernelPart true⟩

theorem path_gain {V : Type*} (update : V → Bool → V) {v w : V}
    (p : Path (PastEdge update) v w) (x : State) :
    physical (propagate (menu update).action p x) ≤ (7375 / 896 : ℝ) * physical x := by
  have states : propagate (menu update).action p x = applyWord (word (fun _ _ e => e.1) p) x := by
    induction p with
    | nil => rfl
    | snoc p e ih =>
      simp only [propagate_snoc, ih, word, applyWord, List.foldl_append]
      rfl
  rw [states]
  exact all_word_gain _ x

/-- The common fixed state prevents certificates positive on it for any finite causal memory. -/
theorem no_finite_causal_quadratic {V : Type*} [Fintype V] [Nonempty V]
    (update : V → Bool → V) (P : V → BilinForm ℝ State)
    (symm : ∀ v, (P v).IsSymm) (positive : ∀ v, 0 < P v q q) :
    ¬ ∀ v w (e : PastEdge update v w) (x : State),
      P w ((menu update).action v w e x) ((menu update).action v w e x) ≤ P v x x :=
  NeutralPhaseObstruction.kernels_obstruct_quadratics (menu update).action (fun _ => q) P
    (menu_fixed update) (q_mem_outgoing_kernel_span update) symm positive

inductive OneWayEdge : Bool → Bool → Type
  | dwell (v : Bool) : OneWayEdge v v
  | erase : OneWayEdge false true

private def oneWayMenu :
    PhysicalMenu (fun _ : Bool => Vector) (fun _ : Bool => Vector) OneWayEdge where
  mass _ := mass
  magnetic _ := magnetic
  massMetric _ := ⟨mass_symm, mass_positive⟩
  magneticMetric _ := ⟨magnetic_symm, magnetic_positive⟩
  curl _ := 0
  tau _ _ _ := 1
  advance _ _ _ := LinearMap.id
  homogeneous _ _ _ x := by
    constructor <;> simp [magneticHalf]
  transfer _ _ e := match e with
    | .dwell _ => LinearMap.id
    | .erase => 0
  contractive _ _ e x := by
    cases e with
    | dwell => exact le_rfl
    | erase => simpa [physical, physicalEnergy] using physical_nonneg x

private def oneWaySection : Bool → State
  | false => q
  | true => 0

/-- A section which vanishes at one phase can belong to the future kernel span everywhere,
even if both vertices have identity dwells. -/
theorem one_way_erasure :
    oneWayMenu.HasDwell ∧ oneWayMenu.FixedSection oneWaySection ∧
      oneWaySection false ≠ 0 ∧
      ∀ v, oneWaySection v ∈ Submodule.span ℝ (futureKernels oneWayMenu.action v) := by
  refine ⟨fun v => ⟨.dwell v, one_ne_zero, rfl⟩, ?_, q_ne_zero, ?_⟩
  · intro v w e
    cases e <;> rfl
  · intro v
    cases v
    · exact Submodule.subset_span ⟨true, Path.nil.snoc .erase, rfl⟩
    · exact Submodule.zero_mem _

end

end Max.RemeshingPrimalNeutralControl

/-- info: 'Max.RemeshingPrimalNeutralControl.step_is_synchronized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPrimalNeutralControl.step_is_synchronized

/-- info: 'Max.RemeshingPrimalNeutralControl.two_edges_eq_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPrimalNeutralControl.two_edges_eq_charge

/-- info: 'Max.RemeshingPrimalNeutralControl.all_word_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPrimalNeutralControl.all_word_gain

/-- info: 'Max.RemeshingPrimalNeutralControl.no_finite_causal_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPrimalNeutralControl.no_finite_causal_quadratic

/-- info: 'Max.RemeshingPrimalNeutralControl.one_way_erasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPrimalNeutralControl.one_way_erasure
