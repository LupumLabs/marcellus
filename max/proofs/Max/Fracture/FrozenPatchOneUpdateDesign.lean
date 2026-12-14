import Max.Arithmetic.FiniteCausalProbeRecovery
import Max.Fracture.FrozenPatchOneUpdateModel
import Max.Fracture.FrozenPatchOneUpdatePhases

/-! # Exact causal and fixed minimax design at one update

The lower certificate lifts to two admitted physical patches. Their common
run works for every finite budget. The upper certificate uses up to two
fixed raw reads with their original allowances.
-/

namespace Max.FrozenPatchOneUpdateDesign

open FiniteCausalProbeRecovery FrozenPatchNoiselessProbeWidth
open FrozenPatchOneUpdateModel FrozenPatchOneUpdatePhases
open scoped BigOperators

set_option autoImplicit false

noncomputable section

structure Query (cap : ℝ) where
  epoch : Fin 2
  voltage : ℝ
  withinCap : |voltage| ≤ cap

def Query.time {cap : ℝ} (query : Query cap) : ℕ := query.epoch.val

abbrev State (floor mass : ℝ) := {p : Patch // p.Admitted floor mass}

def predict {floor mass cap : ℝ} (query : Query cap) (patch : State floor mass) : ℝ :=
  patch.val.heat query.time query.voltage

def lifetime {floor mass : ℝ} (patch : State floor mass) : ℝ := patch.val.lifetime

inductive FixedSchedule (cap : ℝ)
  | constant (estimate : ℝ)
  | one (read : Query cap) (estimate : ℝ → ℝ)
  | two (first second : Query cap) (ordered : first.time ≤ second.time) (estimate : ℝ → ℝ → ℝ)

def FixedSchedule.policy {cap : ℝ} (schedule : FixedSchedule cap) (extra : ℕ) :
    Policy (@Query.time cap) (extra + 2) 0 :=
  match schedule with
  | .constant estimate => .stop estimate
  | .one read estimate => Policy.fixedOne read (Nat.zero_le _) estimate
  | .two first second ordered estimate => Policy.fixedTwo first second (Nat.zero_le _) ordered estimate

abbrev RiskLe {floor mass cap : ℝ} {budget : ℕ} (ε : ℝ)
    (policy : Policy (@Query.time cap) budget 0) (r : ℝ) : Prop :=
  riskLe (predict (floor := floor) (mass := mass)) lifetime ε policy r

/-- The stated radius is attainable with at most two fixed reads and bounds
every finite causal policy from below. -/
def OptimalRadius (d M V ε r : ℝ) : Prop :=
  ∃ schedule : FixedSchedule V,
    (∀ extra, RiskLe (floor := d) (mass := M) ε (schedule.policy extra) r) ∧
    ∀ (budget : ℕ) (policy : Policy (@Query.time V) budget 0) (candidate : ℝ),
      RiskLe (floor := d) (mass := M) ε policy candidate → r ≤ candidate

/-- In a two-node radial patch, the fractional weight belongs to the first location. -/
def twoNodePatch (M w first second : ℝ) : Patch :=
  radialPatch ![first, second] ![M*w, M*(1-w)]

private theorem weights_nonnegative {M w : ℝ} (mass : 0 ≤ M) (lo : 0 ≤ w) (hi : w ≤ 1) :
    ∀ i : Fin 2, 0 ≤ (![M*w, M*(1-w)] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i
  · exact mul_nonneg mass lo
  · exact mul_nonneg mass (sub_nonneg.mpr hi)

private theorem nodes_nonnegative {a b : ℝ} (first : 0 ≤ a) (second : 0 ≤ b) :
    ∀ i : Fin 2, 0 ≤ (![a,b] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i
  · exact first
  · exact second

theorem twoNodePatch_admitted {d M w a b : ℝ} (floor : 0 < d) (mass : 0 ≤ M)
    (lo : 0 ≤ w) (hi : w ≤ 1) (first : a = 0 ∨ d^2 ≤ a ∧ a ≤ 1) (second : b = 0 ∨ d^2 ≤ b ∧ b ≤ 1) :
    (twoNodePatch M w a b).Admitted d M := by
  refine radialPatch_admitted floor _ _ ?_ (weights_nonnegative mass lo hi) ?_
  · intro i
    fin_cases i
    · exact first
    · exact second
  · simp [Fin.sum_univ_two]
    ring

theorem twoNodePatch_heat {M w a b : ℝ} (mass : 0 ≤ M) (lo : 0 ≤ w) (hi : w ≤ 1)
    (first : 0 ≤ a) (second : 0 ≤ b) (t : ℕ) (v : ℝ) :
    (twoNodePatch M w a b).heat t v =
      M*w*(1-a/2)^t*(v^2+a) + M*(1-w)*(1-b/2)^t*(v^2+b) := by
  rw [twoNodePatch, radialPatch_heat _ _ (nodes_nonnegative first second) (weights_nonnegative mass lo hi)]
  simp [Fin.sum_univ_two]

theorem twoNodePatch_lifetime {M w a b : ℝ} (mass : 0 ≤ M) (lo : 0 ≤ w) (hi : w ≤ 1)
    (first : 0 ≤ a) (second : 0 ≤ b) :
    (twoNodePatch M w a b).lifetime = (if a = 0 then 0 else 2*(M*w)) +
      (if b = 0 then 0 else 2*(M*(1-w))) := by
  rw [twoNodePatch, radialPatch_lifetime _ _ (nodes_nonnegative first second) (weights_nonnegative mass lo hi)]
  simp [Fin.sum_univ_two]

/-- The radial pair lifts to one pair of physical states for the entire query family. -/
theorem lift_hardPair {d M V ε : ℝ} (floor : 0 < d) (floor_le : d^2 ≤ 1) (mass : 0 < M)
    (cap : 0 ≤ V) (pair : HardPair (d^2) (V^2) (ε/M)) :
    ∃ hi lo : State d M,
      |lifetime hi - lifetime lo| / 2 = M*(1-pair.β) ∧
      ∀ q : Query V, |predict q hi - predict q lo| ≤ 2*ε := by
  have a_pos : 0 < d^2 := sq_pos_of_pos floor
  have c_pos := a_pos.trans_le pair.c_ge_floor
  let hi : State d M := ⟨twoNodePatch M pair.w (d^2) 1,
    twoNodePatch_admitted floor mass.le pair.w_nonneg pair.w_le_one
      (Or.inr ⟨le_rfl, floor_le⟩) (Or.inr ⟨floor_le, le_rfl⟩)⟩
  let lo : State d M := ⟨twoNodePatch M pair.β pair.c 0,
    twoNodePatch_admitted floor mass.le pair.beta_nonneg pair.beta_le_one
      (Or.inr ⟨pair.c_ge_floor, pair.c_le_one⟩) (Or.inl rfl)⟩
  have hiHeat (t : ℕ) (v : ℝ) := twoNodePatch_heat mass.le pair.w_nonneg pair.w_le_one a_pos.le
    zero_le_one t v
  have loHeat (t : ℕ) (v : ℝ) := twoNodePatch_heat mass.le pair.beta_nonneg pair.beta_le_one c_pos.le
    (le_refl 0) t v
  refine ⟨hi, lo, ?_, ?_⟩
  · have gap : lifetime hi - lifetime lo = 2*M*(1-pair.β) := by
      dsimp only [lifetime, hi, lo]
      rw [twoNodePatch_lifetime mass.le pair.w_nonneg pair.w_le_one a_pos.le zero_le_one,
        twoNodePatch_lifetime mass.le pair.beta_nonneg pair.beta_le_one c_pos.le (le_refl 0)]
      simp only [if_neg a_pos.ne', if_neg c_pos.ne', one_ne_zero, if_false, if_true, add_zero]
      ring
    have nonnegative : 0 ≤ 2*M*(1-pair.β) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr pair.beta_le_one)
    rw [gap, abs_of_nonneg nonnegative]
    ring
  · rintro ⟨t, v, voltage⟩
    have sqCap : v^2 ≤ V^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg cap] using voltage)
    have scale {x : ℝ} (hx : |x| ≤ 2*(ε/M)) : |M*x| ≤ 2*ε := by
      rw [abs_mul, abs_of_pos mass]
      calc
        M*|x| ≤ M*(2*(ε/M)) := mul_le_mul_of_nonneg_left hx mass.le
        _ = 2*ε := by field_simp
    fin_cases t
    · change |(twoNodePatch M pair.w (d^2) 1).heat 0 v -
        (twoNodePatch M pair.β pair.c 0).heat 0 v| ≤ 2*ε
      rw [hiHeat, loHeat]
      convert scale pair.d0_bound using 1
      congr 1
      unfold D0
      ring
    · change |(twoNodePatch M pair.w (d^2) 1).heat 1 v -
        (twoNodePatch M pair.β pair.c 0).heat 1 v| ≤ 2*ε
      rw [hiHeat, loHeat]
      convert scale (pair.late_bound (sq_nonneg v) sqCap) using 1
      congr 1
      unfold D0 D1
      ring

private theorem estimate_radius {d M V ε r : ℝ} (floor : 0 < d) (floor_le : d^2 ≤ 1)
    (mass : 0 < M) (affine : AffineCertificate (d^2) (V^2) (ε/M) r)
    (state : State d M) {y : ℝ}
    (fit : |y - ∑ i, state.val.weight i * affine.contrast.kernel ((state.val.drive i)^2)| ≤ ε) :
    |estimate M affine.l affine.u y - lifetime state| ≤ M*r := by
  have ordered := (affine.lower _ le_rfl floor_le).trans (affine.upper _ le_rfl floor_le)
  have bound := estimate_error floor state.property affine.contrast.kernel affine.contrast.kernel_zero
    affine.l_pos ordered (fun z below above => ⟨affine.lower z below above, affine.upper z below above⟩) fit
  have radius : M * (1 - affine.l / affine.u) + 2*ε/affine.u = M*r := calc
    _ = M * (1 - affine.l/affine.u + 2*(ε/M)/affine.u) := by
      field_simp [mass.ne', (affine.u_pos floor_le).ne']
    _ = M*r := congrArg (M * ·) affine.radius
  exact bound.trans_eq radius

private theorem affine_schedule {d M V ε r : ℝ} (floor : 0 < d) (floor_le : d^2 ≤ 1)
    (mass : 0 < M) (cap : 0 ≤ V) (affine : AffineCertificate (d^2) (V^2) (ε/M) r) :
    ∃ schedule : FixedSchedule V, ∀ extra, RiskLe (floor := d) (mass := M) ε (schedule.policy extra) (M*r) := by
  have one (t : Fin 2) (signal : ∀ patch : Patch, patch.heat t 0 =
      ∑ i, patch.weight i * affine.contrast.kernel ((patch.drive i)^2)) :
      ∃ schedule : FixedSchedule V, ∀ extra, RiskLe (floor := d) (mass := M) ε
        (schedule.policy extra) (M*r) := by
    let q : Query V := ⟨t, 0, by simpa only [abs_zero] using cap⟩
    refine ⟨.one q (estimate M affine.l affine.u), fun _ => riskLe_fixedOne_iff.mpr ?_⟩
    intro state y fit
    apply estimate_radius floor floor_le mass affine state
    rw [← signal]
    exact fit
  have two (reverse : Bool) (square : ℝ)
      (contrast : affine.contrast = if reverse then .reversed square else .late square) :
      ∃ schedule : FixedSchedule V, ∀ extra, RiskLe (floor := d) (mass := M) ε
        (schedule.policy extra) (M*r) := by
    have sameSquare : affine.contrast.square = square := by cases reverse <;> simp [contrast, Contrast.square]
    have nonneg : 0 ≤ square := sameSquare ▸ affine.square_nonneg
    have bounded : square ≤ V^2 := sameSquare ▸ affine.square_le_cap
    let v := Real.sqrt square
    have squared : v^2 = square := Real.sq_sqrt nonneg
    have legal : |v| ≤ V := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨cap, bounded⟩
    let positive : Query V := ⟨1, v, legal⟩
    let negative : Query V := ⟨1, -v, by simpa only [abs_neg] using legal⟩
    let observed (y z : ℝ) := if reverse then M*square - (y+z)/2 else (y+z)/2 - M*square
    refine ⟨.two positive negative le_rfl
      (fun y z => estimate M affine.l affine.u (observed y z)), fun _ => riskLe_fixedTwo_iff.mpr ?_⟩
    intro state y z first second
    apply estimate_radius floor floor_le mass affine state
    have mean := mean_error first second
    change |(y+z)/2 - (state.val.heat 1 v + state.val.heat 1 (-v))/2| ≤ ε at mean
    have centered := late_mean state.val v
    rw [state.property.1, squared] at centered
    change _ = (∑ i, state.val.weight i * (Contrast.late square).kernel ((state.val.drive i)^2)) at centered
    rw [contrast]
    cases reverse
    · simp only [Bool.false_eq_true, if_false, observed]
      rw [← centered]
      convert mean using 1
      congr 1
      ring
    · have reversed : (∑ i, state.val.weight i * (Contrast.reversed square).kernel ((state.val.drive i)^2)) =
          -(∑ i, state.val.weight i * (Contrast.late square).kernel ((state.val.drive i)^2)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [Contrast.kernel]; ring
      simp only [if_true, observed]
      rw [reversed, ← centered, ← abs_neg]
      convert mean using 1
      congr 1
      ring
  cases contrast : affine.contrast with
  | early =>
    apply one 0
    intro patch
    simp [Patch.heat, contrast, Contrast.kernel]
  | late square =>
    by_cases zero : square = 0
    · apply one 1
      intro patch
      simpa [contrast, zero, Contrast.kernel, add_div] using late_mean patch 0
    · exact two false square contrast
  | reversed square => exact two true square contrast

/-- A matching hard pair and contrast make the radius attainable with at
most two reads and a lower bound at every finite adaptive budget. -/
theorem certify_design {d M V ε r : ℝ} (floor : 0 < d) (floor_le : d^2 ≤ 1) (mass : 0 < M)
    (cap : 0 ≤ V) (certificate : Certificate (d^2) (V^2) (ε/M) r) :
    OptimalRadius d M V ε (M*r) := by
  obtain ⟨hi, lo, gap, overlap⟩ := lift_hardPair floor floor_le mass cap certificate.pair
  have lower (budget : ℕ) (policy : Policy (@Query.time V) budget 0) (candidate : ℝ)
      (risk : RiskLe (floor := d) (mass := M) ε policy candidate) : M*r ≤ candidate := by
    rw [← certificate.radius, ← gap]
    exact gap_le_risk_of_indistinguishable overlap risk
  cases certificate.upper with
  | affine affine =>
    obtain ⟨schedule, upper⟩ := affine_schedule floor floor_le mass cap affine
    exact ⟨schedule, upper, lower⟩
  | constant radius =>
    refine ⟨.constant M, fun _ => riskLe_stop_iff.mpr ?_, lower⟩
    intro state
    rw [radius, mul_one]
    exact constant_error state.property

/-- All one-update noise regimes in which the balanced pair is available. -/
theorem minimax {d M V ε : ℝ} (floor : 0 < d) (floor_lt_one : d < 1) (mass : 0 < M)
    (cap : 0 ≤ V) (balanced : 1 - d^2 ≤ V^2) (noise : 0 ≤ ε) :
    OptimalRadius d M V ε (M * radius (d^2) (V^2) (ε/M)) := by
  have square_lt_one : d^2 < 1 := by
    simpa using (sq_lt_sq₀ floor.le (zero_le_one : (0 : ℝ) ≤ 1)).2 floor_lt_one
  exact certify_design floor square_lt_one.le mass cap
    (certify (sq_pos_of_pos floor) square_lt_one balanced (div_nonneg noise mass.le))

end

end Max.FrozenPatchOneUpdateDesign
