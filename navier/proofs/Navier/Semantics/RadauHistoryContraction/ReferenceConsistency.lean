import Navier.Semantics.RadauHistoryContraction.ReferenceInterpolation

/-! Local defects of the six clocked stages with exact common-boundary history.
The second fine step uses the endpoint obtained by solving the first step. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

private def substepTaylor (A : Port L P) (B : Port R P) (ref : ℝ → L × R)
    (t s K : ℝ) : Prop :=
  let f := generator A B (ref t)
  let g := generator A B f
  let k := generator A B g
  let z₁ := ref (t+s/3)
  let z₂ := ref (t+s)
  LocalTaylor s K (ref t) f g k z₁ z₂ (generator A B z₁) (generator A B z₂)

private theorem physical_node_times (t h : ℝ) :
    t+coarseNode 0*h = t+h/3 ∧ t+coarseNode 1*h = t+h ∧
    t+fineNode 0*h = t+(h/2)/3 ∧ t+fineNode 1*h = t+h/2 ∧
    t+fineNode 2*h = t+h/2+(h/2)/3 ∧ t+fineNode 3*h = t+h := by
  have c₀ : MultirateWork.radauFullAtNodes.time 0 = 1/3 := by decide +kernel
  have c₁ : MultirateWork.radauFullAtNodes.time 1 = 1 := by decide +kernel
  have f₀ : MultirateWork.radauHalvesAtNodes.time 0 = 1/6 := by decide +kernel
  have f₁ : MultirateWork.radauHalvesAtNodes.time 1 = 1/2 := by decide +kernel
  have f₂ : MultirateWork.radauHalvesAtNodes.time 2 = 2/3 := by decide +kernel
  have f₃ : MultirateWork.radauHalvesAtNodes.time 3 = 1 := by decide +kernel
  simp only [coarseNode, fineNode, c₀, c₁, f₀, f₁, f₂, f₃]
  push_cast
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem forall_four_stages {P : Fin 4 → Prop}
    (p₀ : P 0) (p₁ : P 1) (p₂ : P 2) (p₃ : P 3) : ∀ j, P j := by
  intro j
  fin_cases j <;> assumption

private theorem consistency_of_samples (A : Port L P) (B : Port R P) (ref : ℝ → L × R)
    {h t K : ℝ} (hh : 0 ≤ h) (small : h ≤ 1/1024) (hK : 0 ≤ K)
    (coarseJet : substepTaylor A B ref t h K) (firstJet : substepTaylor A B ref t (h/2) K)
    (secondJet : substepTaylor A B ref (t+h/2) (h/2) K) :
    let Y := sampledHistory A B ref h t
    (∀ i, ‖coarseWave B.output Y i - B.output (ref (t+coarseNode i*h)).2‖ ≤ 28*K*h^3) →
    (∀ j, ‖fineWave A.output Y j - A.output (ref (t+fineNode j*h)).1‖ ≤ 28*K*h^3) →
    ‖macroEndpoint A B h Y - ref (t+h)‖ ≤ 56*K*h^4 ∧
    (∀ i, ‖coarseStages A B h Y i - (ref (t+coarseNode i*h)).1‖ ≤ 10*K*h^3) ∧
    (∀ j, ‖fineStages A B h Y j - (ref (t+fineNode j*h)).2‖ ≤ 10*K*h^3) ∧
    ‖fineStages A B h Y 1 - (ref (t+h/2)).2‖ ≤ 17*K*h^4 := by
  intro Y cw fw
  let v := coarseForcing A B Y
  let w := fineForcing A B Y
  have ec (i : Fin 2) : let z := ref (t+coarseNode i*h)
      ‖(-2 : ℝ) • z.1 + v i - (generator A B z).1‖ ≤ 28*K*h^3 := by
    change ‖(-2 : ℝ) • _ + A.input _ - ((-2 : ℝ) • _ + A.input _)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact (A.input_le _).trans (cw i)
  have ef (j : Fin 4) : let z := ref (t+fineNode j*h)
      ‖(-2 : ℝ) • z.2 + w j - (generator A B z).2‖ ≤ 28*K*h^3 := by
    change ‖(-2 : ℝ) • _ + B.input _ - ((-2 : ℝ) • _ + B.input _)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact (B.input_le _).trans (fw j)
  obtain ⟨c₀,c₁,f₀,f₁,f₂,f₃⟩ := physical_node_times t h
  have fromCoarse := coarse_consistency hh small hK (LocalTaylor.fst coarseJet) (v 0) (v 1)
    (by simpa only [c₀] using ec 0) (by simpa only [c₁] using ec 1)
  have fromFirst := half_consistency hh small hK (LocalTaylor.snd firstJet) (w 0) (w 1)
    (by simpa only [f₀] using ef 0) (by simpa only [f₁] using ef 1)
  have boundary : t+h/2+h/2 = t+h := by ring
  have fromSecond := half_consistency hh small hK (LocalTaylor.snd secondJet) (w 2) (w 3)
    (by simpa only [f₂] using ef 2) (by simpa only [f₃,boundary] using ef 3)
  rw [boundary] at fromSecond
  let mid := localEndpoint (h/2) (ref t).2 (w 0) (w 1)
  let exactMid := (ref (t+h/2)).2
  let finalPair := ((ref (t+h/2+(h/2)/3)).2, (ref (t+h)).2)
  have hm : ‖mid-exactMid‖ ≤ 17*K*h^4 := fromFirst.2
  have halfNonneg : 0 ≤ h/2 := by linarith
  have perturb := local_sensitivity halfNonneg (by linarith) mid exactMid (w 2) (w 3) (w 2) (w 3)
  simp only [sub_self, norm_zero, mul_zero, add_zero] at perturb
  have hscale : 0 ≤ K*h^3 := by positivity
  have secondStage : ‖stageValues (h/2) mid (w 2) (w 3) - finalPair‖ ≤ 10*K*h^3 := by
    calc
      _ ≤ ‖stageValues (h/2) mid (w 2) (w 3) - stageValues (h/2) exactMid (w 2) (w 3)‖ +
          ‖stageValues (h/2) exactMid (w 2) (w 3) - finalPair‖ := by
        simpa only [dist_eq_norm] using dist_triangle (stageValues (h/2) mid (w 2) (w 3))
          (stageValues (h/2) exactMid (w 2) (w 3)) finalPair
      _ ≤ (512/511)*(17*K*h^4) + 2*K*h^3 := add_le_add
        (perturb.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) fromSecond.1
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right small hscale, hscale]
  have firstStageBound := fromFirst.1.trans (show 2*K*h^3 ≤ 10*K*h^3 by nlinarith only [hscale])
  refine ⟨macroEndpoint_error_of_local A B hh small hK Y exactMid (ref (t+h))
    fromCoarse.2 fromFirst.2 fromSecond.2, ?_, ?_, hm⟩
  · have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
    intro i
    rcases cases i with rfl | rfl
    · rw [c₀]
      exact (le_max_left _ _).trans fromCoarse.1
    · rw [c₁]
      exact (le_max_right _ _).trans fromCoarse.1
  · apply forall_four_stages
    · rw [f₀]
      exact (le_max_left _ _).trans firstStageBound
    · rw [f₁]
      exact (le_max_right _ _).trans firstStageBound
    · rw [f₂]
      exact (le_max_left _ _).trans secondStage
    · rw [f₃]
      exact (le_max_right _ _).trans secondStage

variable [CompleteSpace L] [CompleteSpace R]

/-- All six exact-history local stage defects and the block endpoint defect
against the undelayed solution. The reference scale is that of the macro start,
including for the second fine step. -/
theorem reference_consistency (A : Port L P) (B : Port R P) (x : L × R) {h t M : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/1024) (ht : 0 ≤ t) (size : ‖x‖ ≤ M) :
    let ref := reference A B x
    let Y := sampledHistory A B ref h t
    let K := M*Real.exp (-t)
    ‖macroEndpoint A B h Y - ref (t+h)‖ ≤ 56*K*h^4 ∧
    (∀ i, ‖coarseStages A B h Y i - (ref (t+coarseNode i*h)).1‖ ≤ 10*K*h^3) ∧
    (∀ j, ‖fineStages A B h Y j - (ref (t+fineNode j*h)).2‖ ≤ 10*K*h^3) ∧
    ‖fineStages A B h Y 1 - (ref (t+h/2)).2‖ ≤ 17*K*h^4 := by
  let ref := reference A B x
  let K := M*Real.exp (-t)
  have hM := (norm_nonneg x).trans size
  have hK : 0 ≤ K := mul_nonneg hM (Real.exp_nonneg _)
  have jet (u s : ℝ) (hu : t ≤ u) (hlen : 0 ≤ s) : substepTaylor A B ref u s K := by
    apply reference_localTaylor A B x (ht.trans hu) hlen
    rw [show K = Real.exp (-t)*M by exact mul_comm _ _]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hu)) size (norm_nonneg x) (Real.exp_nonneg _)
  have halfNonneg : 0 ≤ h/2 := by linarith
  obtain ⟨cw,fw⟩ := exact_frozen_bounds A B x hh hs ht size
  exact consistency_of_samples A B ref hh hs hK (jet t h le_rfl hh) (jet t (h/2) le_rfl halfNonneg)
    (jet (t+h/2) (h/2) (le_add_of_nonneg_right halfNonneg) halfNonneg) cw fw

end

/-- info: 'Navier.Semantics.RadauHistoryContraction.reference_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reference_consistency

end Navier.Semantics.RadauHistoryContraction
