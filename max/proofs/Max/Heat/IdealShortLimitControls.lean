import Max.Heat.IdealShortLimit

/-! Exact controls for ideal shorts on two parallel represented faces. -/

namespace Max.IdealShortLimitControls

open CurrentCertificate (Circuit finiteSum)
open IdealShortLimit
open SteadyDriveResponse (driveWork)
open SteadyResistanceUpdate (resistance)
open Matrix
open scoped BigOperators

set_option autoImplicit false

private def parallel (drive : Fin 2 → ℚ) (inflow : ℚ) : Circuit 1 1 2 where
  tail _ := .cell 0
  head _ := .electrode 0
  conductance _ := 1
  conductance_pos _ := by norm_num
  electrodePotential := 0
  motionalVoltage := drive
  portInflow _ := inflow

private def portCircuit : Circuit 1 1 2 := parallel 0 1
private def poweredCircuit : Circuit 1 1 2 := parallel ![1, -1] 0
private def idealCurrent : Fin 2 → ℚ := ![1, 0]
private def opposedCurrent : Fin 2 → ℚ := ![1, -1]
private def bothFaces : Finset (Fin 2) := Finset.univ
private def firstFace : Finset (Fin 2) := {0}

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → ℚ) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

private theorem parallel_outflow (drive : Fin 2 → ℚ) (inflow : ℚ)
    (i : Fin 2 → ℚ) (v : Fin 1) :
    (parallel drive inflow).outflow i v = i 0 + i 1 := by
  have hInc (f : Fin 2) : (parallel drive inflow).incidence v f = 1 := by
    change portCircuit.incidence v f = 1
    fin_cases v
    fin_cases f <;> decide +kernel
  simp [Circuit.outflow, finiteSum_eq_sum, Fin.sum_univ_two, hInc]

private def shortPair (r s : ℚ) (hr : 0 < r) (hs : 0 < s) : Regularization bothFaces where
  shortResistance f := ![r, s] f.val
  positive f := by
    obtain ⟨e, _⟩ := f
    fin_cases e
    · exact hr
    · exact hs

private def parallelPotential (r s : ℚ) : Fin 1 → ℚ := fun _ => r * s / (r + s)

private theorem port_resistance (r s : ℚ) (hr : 0 < r) (hs : 0 < s) (f : Fin 2) :
    resistance ((shortPair r s hr hs).circuit portCircuit) f = ![r, s] f := by
  rw [Regularization.circuit_resistance]
  simp [idealResistance, Regularization.added, bothFaces, shortPair]

private theorem port_replay (r s : ℚ) (hr : 0 < r) (hs : 0 < s) :
    ((shortPair r s hr hs).circuit portCircuit).replay (parallelPotential r s) =
      ![s / (r + s), r / (r + s)] := by
  have hSum : r + s ≠ 0 := (add_pos hr hs).ne'
  funext f
  let c := (shortPair r s hr hs).circuit portCircuit
  have hGradient : c.gradient (parallelPotential r s) f = r * s / (r + s) := sub_zero _
  have hOffset : c.offset f = 0 := by
    change portCircuit.offset f = 0
    fin_cases f <;> decide +kernel
  have hConduct := congrArg (fun x : ℚ => x⁻¹) (port_resistance r s hr hs f)
  rw [resistance, inv_inv] at hConduct
  change c.replay (parallelPotential r s) f = _
  rw [Circuit.replay, hConduct, hGradient, hOffset, add_zero]
  fin_cases f <;> simp <;> field_simp

private theorem port_steady (r s : ℚ) (hr : 0 < r) (hs : 0 < s) :
    ((shortPair r s hr hs).circuit portCircuit).Steady (parallelPotential r s) := by
  have hSum : r + s ≠ 0 := (add_pos hr hs).ne'
  unfold Circuit.Steady
  rw [port_replay]
  intro v
  change (parallel 0 1).outflow _ v = 1
  rw [parallel_outflow]
  change s / (r + s) + r / (r + s) = 1
  field_simp
  ring

private theorem port_heat (r s : ℚ) (hr : 0 < r) (hs : 0 < s) :
    let c := (shortPair r s hr hs).circuit portCircuit
    c.heat (c.replay (parallelPotential r s)) = r * s / (r + s) := by
  have hSum : r + s ≠ 0 := (add_pos hr hs).ne'
  dsimp only
  rw [port_replay]
  simp only [Circuit.heat, Circuit.faceHeat, finiteSum_eq_sum, Fin.sum_univ_two, div_eq_mul_inv]
  rw [← resistance, ← resistance, port_resistance, port_resistance]
  simp
  field_simp
  ring

/-- The same ideal short and fixed port allow distinct branch-current limits. -/
theorem branch_current_depends_on_relative_resistance (a : ℚ) (ha : 0 < a) :
    let c₁ := (shortPair a a ha ha).circuit portCircuit
    let c₂ := (shortPair a (3 * a) ha (mul_pos (by norm_num) ha)).circuit portCircuit
    let p₁ := parallelPotential a a
    let p₂ := parallelPotential a (3 * a)
    c₁.Steady p₁ ∧ c₂.Steady p₂ ∧
      c₁.replay p₁ = ![1 / 2, 1 / 2] ∧ c₂.replay p₂ = ![3 / 4, 1 / 4] ∧
      c₁.heat (c₁.replay p₁) = a / 2 ∧ c₂.heat (c₂.replay p₂) = 3 * a / 4 := by
  dsimp only
  refine ⟨port_steady a a ha ha, port_steady a (3 * a) ha (mul_pos (by norm_num) ha),
    ?_, ?_, ?_, ?_⟩
  · rw [port_replay]
    have hSum : a + a ≠ 0 := (add_pos ha ha).ne'
    funext f
    fin_cases f <;> change a / (a + a) = 1 / 2 <;> field_simp <;> ring
  · rw [port_replay]
    have hSum : a + 3 * a ≠ 0 := (add_pos ha (mul_pos (by norm_num) ha)).ne'
    funext f
    fin_cases f
    · change 3 * a / (a + 3 * a) = 3 / 4
      field_simp
      ring
    · change a / (a + 3 * a) = 1 / 4
      field_simp
      ring
  · rw [port_heat]
    have hSum : a + a ≠ 0 := (add_pos ha ha).ne'
    field_simp
    ring
  · rw [port_heat]
    have hSum : a + 3 * a ≠ 0 := (add_pos ha (mul_pos (by norm_num) ha)).ne'
    field_simp
    ring

private def unitFirst : Regularization firstFace :=
  ⟨fun _ => 1, by intro _; norm_num⟩

private theorem ideal_port_one : IdealSteady portCircuit firstFace idealCurrent := by
  refine ⟨(portCircuit.checkFeasible_iff _).mp (by decide +kernel), ?_⟩
  intro j _
  have hWeight (f : Fin 2) : idealResistance portCircuit firstFace f * idealCurrent f = 0 := by
    fin_cases f <;> decide +kernel
  have hOffset (f : Fin 2) : portCircuit.offset f = 0 := by fin_cases f <;> decide +kernel
  simp [resistancePair, driveWork, finiteSum_eq_sum, hWeight, hOffset]

/-- No universal coefficient smaller than one quarter can bound every retained energy. -/
theorem retained_quarter_attained :
    let c := unitFirst.circuit portCircuit
    let p : Fin 1 → ℚ := fun _ => 1 / 2
    IdealSteady portCircuit firstFace idealCurrent ∧ c.Steady p ∧
      resistanceEnergy (idealResistance portCircuit firstFace) (c.replay p - idealCurrent) =
        (1 / 4 : ℚ) ∧ resistanceEnergy unitFirst.added idealCurrent = 1 :=
  ⟨ideal_port_one, ((unitFirst.circuit portCircuit).checkFeasible_iff _).mp (by decide +kernel),
    by decide +kernel, by decide +kernel⟩

private theorem powered_direction : ShortDirection poweredCircuit bothFaces opposedCurrent where
  balanced := by
    intro v
    change (parallel ![1, -1] 0).outflow opposedCurrent v = 0
    rw [parallel_outflow]
    decide +kernel
  zeroOutside := by simp [bothFaces]

/-- The powered ideal short is incompatible, and its unit replay reaches the reciprocal bound. -/
theorem powered_short_sharp :
    let s := shortPair 1 1 (by norm_num) (by norm_num)
    let c := s.circuit poweredCircuit
    (¬ ∃ i, IdealSteady poweredCircuit bothFaces i) ∧ c.Steady 0 ∧
      (driveWork poweredCircuit.offset opposedCurrent) ^ 2 =
        c.heat (c.replay 0) * resistanceEnergy s.added opposedCurrent ∧ c.heat (c.replay 0) = 2 := by
  dsimp only
  refine ⟨?_, (((shortPair 1 1 _ _).circuit poweredCircuit).checkFeasible_iff _).mp
    (by decide +kernel), by decide +kernel, by decide +kernel⟩
  rintro ⟨i, hi⟩
  have hWork := hi.compatible opposedCurrent powered_direction
  exact (show driveWork poweredCircuit.offset opposedCurrent ≠ 0 from by decide +kernel) hWork

end Max.IdealShortLimitControls

/-- info: 'Max.IdealShortLimitControls.branch_current_depends_on_relative_resistance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimitControls.branch_current_depends_on_relative_resistance

/-- info: 'Max.IdealShortLimitControls.retained_quarter_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimitControls.retained_quarter_attained

/-- info: 'Max.IdealShortLimitControls.powered_short_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimitControls.powered_short_sharp
