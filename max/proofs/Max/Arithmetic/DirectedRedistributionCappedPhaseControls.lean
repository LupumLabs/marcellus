import Max.Arithmetic.DirectedRedistributionCappedPhase
import Max.Arithmetic.DirectedRedistributionPeriod

/-! Exact controls for capped reserve registration. -/

namespace Max.DirectedRedistribution.Network.CappedPhaseControls

open scoped BigOperators

set_option autoImplicit false

private def two : Network (Fin 2) where
  amount := ![![0, 2], ![3, 0]]
  loopless := by decide +kernel

private def twoPeriod : two.PeriodRegistration where
  period := ![3, 2]
  positive := by decide +kernel
  laplacian_zero := by decide +kernel
  generates := by
    intro z hz
    have row0 := congrFun hz 0
    norm_num [laplacian, degree, two, Fin.sum_univ_succ] at row0
    refine ⟨z 0 - z 1, fun v => ?_⟩
    fin_cases v <;> norm_num <;> (first | rfl | omega)

private def reserve : Fin 2 → ℕ := ![1, 1]
private def witness : Fin 2 → ℕ := ![1, 1]

theorem equalityBoundary :
    two.laplacian (fun v => (witness v : ℤ)) 1 = two.phaseDeficit reserve 1 ∧
    two.checkBadPhase twoPeriod reserve witness = true ∧
    ¬ two.Universal reserve :=
  ⟨by decide +kernel, by decide +kernel,
    two.checkBadPhase_sound twoPeriod reserve witness (by decide +kernel)⟩

theorem malformedReject :
    two.checkBadPhase twoPeriod reserve 0 = false ∧
    two.checkBadPhase twoPeriod reserve twoPeriod.period = false ∧
    two.checkBadPhase twoPeriod ![1, 3] witness = false := by decide +kernel

private def upperCap : Fin 2 → ℕ := ![1, 2]

theorem capMaximumUniversal : two.Universal upperCap := by
  apply (two.universal_iff_no_badPhase twoPeriod upperCap (by decide +kernel)).mpr
  rintro ⟨q, hq⟩
  have h0 := hq.2.2.2 0
  have h1 := hq.2.2.2 1
  norm_num [phaseDeficit, laplacian, degree, two, upperCap, Fin.sum_univ_succ] at h0 h1
  have hz : two.laplacian (fun v => (q v : ℤ)) = 0 := by
    funext v
    fin_cases v <;> norm_num [laplacian, degree, two, Fin.sum_univ_succ] <;> omega
  have leZero := twoPeriod.reduced_le q 0 hq.reducedPhase.2.1 (fun v => by
    rw [show two.laplacian (fun w => (q w : ℤ)) v = 0 from congrFun hz v]
    simp [laplacian])
  apply hq.1
  funext v
  exact Nat.eq_zero_of_le_zero (leZero v)

private def three : Network (Fin 3) where
  amount := ![![0, 0, 1], ![0, 0, 1], ![1, 2, 0]]
  loopless := by decide +kernel

private def threePeriod : three.PeriodRegistration where
  period := ![1, 2, 1]
  positive := by decide +kernel
  laplacian_zero := by decide +kernel
  generates := by
    intro z hz
    have row0 := congrFun hz 0
    have row1 := congrFun hz 1
    norm_num [laplacian, degree, three, Fin.sum_univ_succ] at row0 row1
    refine ⟨z 2, fun v => ?_⟩
    fin_cases v <;> norm_num <;> (first | rfl | omega)

private def largePhase : Fin 3 → ℕ := ![0, 4, 2]
private def trimmed : Fin 3 → ℕ := fun v => largePhase v - threePeriod.period v

theorem trimsOutsideBox :
    three.ReducedPhase threePeriod 0 largePhase ∧
    three.checkBadPhase threePeriod 0 largePhase = false ∧
    trimmed = ![0, 2, 1] ∧
    three.checkBadPhase threePeriod 0 trimmed = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold ReducedPhase
  decide +kernel

private def cycle : Network (Fin 3) where
  amount := ![![0, 2, 0], ![0, 0, 1], ![2, 0, 0]]
  loopless := by decide +kernel

private theorem cycleStrong : cycle.StrongSupport := by
  have step01 : Relation.ReflTransGen (fun u v => 0 < cycle.amount u v) 0 1 :=
    .single (by decide +kernel)
  have step12 : Relation.ReflTransGen (fun u v => 0 < cycle.amount u v) 1 2 :=
    .single (by decide +kernel)
  have step20 : Relation.ReflTransGen (fun u v => 0 < cycle.amount u v) 2 0 :=
    .single (by decide +kernel)
  intro u v
  fin_cases u <;> fin_cases v <;>
    first
    | exact .refl
    | exact step01
    | exact step12
    | exact step20
    | exact step01.trans step12
    | exact step12.trans step20
    | exact step20.trans step01

private def cyclePeriod : cycle.PeriodRegistration :=
  cycle.periodRegistrationOfBezout cycleStrong ![1, 2, 1] ![1, 0, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cyclePeriodAccepted :
    (cycle.validatePeriod cycleStrong ![1, 2, 1] ![1, 0, 0]).isSome = true := by
  decide +kernel

private theorem lastCycleRow (z : Fin 3 → ℤ) : cycle.laplacian z 2 = 2 * z 2 - z 1 := by
  rw [laplacian, Fin.sum_univ_three,
    show cycle.degree 2 = 2 by decide +kernel,
    show cycle.amount 0 2 = 0 by decide +kernel,
    show cycle.amount 1 2 = 1 by decide +kernel,
    show cycle.amount 2 2 = 0 by decide +kernel]
  simp

private def cycleFailReserve : Fin 3 → ℕ := ![1, 0, 0]
private def cyclePassReserve : Fin 3 → ℕ := ![0, 0, 1]

theorem cycleWitness : cycle.checkBadPhase cyclePeriod cycleFailReserve ![1, 1, 1] = true := by
  decide +kernel

theorem cyclePassUniversal : cycle.Universal cyclePassReserve := by
  apply (cycle.universal_iff_no_badPhase cyclePeriod cyclePassReserve (by decide +kernel)).mpr
  rintro ⟨q, hq⟩
  have h0 := hq.2.2.2 0
  have h1 := hq.2.2.2 1
  have h2 := hq.2.2.2 2
  norm_num [phaseDeficit, laplacian, degree, cycle, cyclePassReserve, Fin.sum_univ_succ] at h0 h1
  rw [lastCycleRow, show cycle.phaseDeficit cyclePassReserve 2 = 0 by decide +kernel] at h2
  have hz : cycle.laplacian (fun v => (q v : ℤ)) = 0 := by
    funext v
    fin_cases v
    · change cycle.laplacian (fun j => (q j : ℤ)) 0 = 0
      norm_num [laplacian, degree, cycle, Fin.sum_univ_succ]
      omega
    · change cycle.laplacian (fun j => (q j : ℤ)) 1 = 0
      norm_num [laplacian, degree, cycle, Fin.sum_univ_succ]
      omega
    · change cycle.laplacian (fun j => (q j : ℤ)) 2 = 0
      rw [lastCycleRow]
      omega
  have leZero := cyclePeriod.reduced_le q 0 hq.reducedPhase.2.1 (fun v => by
    rw [show cycle.laplacian (fun w => (q w : ℤ)) v = 0 from congrFun hz v]
    simp [laplacian])
  exact hq.1 (funext fun v => Nat.eq_zero_of_le_zero (leZero v))

theorem cycleSameMassOppositeResults :
    (∑ v, cycleFailReserve v) = (∑ v, cyclePassReserve v) ∧
      ¬ cycle.Universal cycleFailReserve ∧ cycle.Universal cyclePassReserve :=
  ⟨by decide +kernel,
    cycle.checkBadPhase_sound cyclePeriod cycleFailReserve ![1, 1, 1] cycleWitness,
    cyclePassUniversal⟩



end Max.DirectedRedistribution.Network.CappedPhaseControls
