import Max.Heat.CandidateHeat
import Mathlib.Analysis.Real.Sqrt

/-!
# Dual-pair heat identity

The current side uses a feasible candidate and a drive-row adjoint. The potential side
uses the replay of a trial potential and a port potential with an equilibrated residual
flow, as in `PortResponseData.correctedHeatEnclosure`. The hypercircle splits the gap
into the two squared errors, so the mean of the two centres less half the gap is exact
up to one joint Cauchy–Schwarz remainder.
-/

namespace Max.CandidateHeat

open Max.CurrentCertificate (Circuit finiteSum PortResponseData)
open Max.SteadyDriveResponse (Balanced driveWork)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → Rat) : finiteSum f = ∑ i, f i :=
  List.sum_ofFn

/-- Current-side heat centre `H(j) − 2 aᵀ(R j − h)`. -/
def currentCentre (a j : Fin faces → Rat) : Rat := c.heat j - 2 * correction c a j

/-- Potential-side heat centre `H(r) + 2 zᵀ(q − A r)` with `r` the replay of `u`. -/
def potentialCentre (u z : Fin cells → Rat) : Rat :=
  c.heat (c.replay u) +
    2 * finiteSum (fun v => z v * (c.portInflow v - c.outflow (c.replay u) v))

/-- The dual-pair centre `½[X + Y − gap(u, j)]`. -/
def dualCentre (a j : Fin faces → Rat) (u z : Fin cells → Rat) : Rat :=
  (currentCentre c a j + potentialCentre c u z - c.gap u j) / 2

/-- The potential-side centre is the existing corrected centre of a port response. -/
theorem potentialCentre_eq_correctedCenter {columns : Nat}
    (d : PortResponseData cells faces columns) (θ : Fin columns → Rat) (u : Fin cells → Rat) :
    potentialCentre c u (d.trialPotential θ) = d.correctedCenter c θ u := rfl

/-- With zero adjoints both centres are replay heats, and `½[H(j) + H(r) − gap]` is the
mixed power `qᵀ u + hᵀ j`. -/
theorem mixedPairing {j : Fin faces → Rat} (hj : c.Feasible j) (u : Fin cells → Rat) :
    (c.heat j + c.heat (c.replay u) - c.gap u j) / 2 = c.portWork u + driveWork c.offset j := by
  have hDiff : (fun e => c.replay u e - j e) = c.replay u + fun e => -j e := by
    funext e
    simp only [Pi.add_apply]
    ring
  have hGap : c.gap u j = c.heat (c.replay u) + c.heat j +
      2 * c.weightedInner (c.replay u) (fun e => -j e) := by
    unfold Circuit.gap
    rw [hDiff, c.heat_add_current, c.heat_neg_current]
  have hNeg : c.weightedInner (c.replay u) (fun e => -j e) = -c.weightedInner (c.replay u) j := by
    simp only [Circuit.weightedInner, finiteSum_eq_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hPair := weightedInner_replay c u j
  have hPort : finiteSum (fun v => u v * c.outflow j v) = c.portWork u := by
    unfold Circuit.portWork
    apply congrArg finiteSum
    funext v
    rw [hj v]
  linarith

/-- Exact dual-pair identity `2 H(i) = X + Y − gap + 2(tᵀ e − ⟨r − i, k⟩_R)`. Here `t` is the
drive-row adjoint residual, `e = j − i` and `A k = q − L z` on every free row. -/
theorem dualPair_identity {p : Fin cells → Rat} (hp : c.Steady p) {j a k : Fin faces → Rat}
    {u ψ z : Fin cells → Rat} (hj : c.Feasible j) (ha : Balanced c a)
    (hk : ∀ v, c.outflow (c.gradientCurrent z + k) v = c.portInflow v) :
    2 * c.heat (c.replay p) = currentCentre c a j + potentialCentre c u z - c.gap u j +
      2 * (driveWork (adjointResidual c c.offset a ψ) (j - c.replay p) -
        c.weightedInner (c.replay u - c.replay p) k) := by
  have hHeat := heat_sub_steady c hp hj
  have hEq := probe_eq c hp hj ha c.offset ψ
  have hw := driveWork_sub c.offset j (c.replay p)
  have hd : c.gradientCurrent (fun v => u v - p v) = c.replay u - c.replay p := by
    funext e
    exact (c.replay_sub u p e).symm
  have hBias := c.heatBias (p := u) hp
  have hErr : c.currentErrorSq u p = c.heat (c.replay u - c.replay p) := rfl
  have hGap := c.hypercircle (p := u) hp hj
  have hSelf : c.gap p j = c.heat (j - c.replay p) := by
    have hNeg : (fun e => c.replay p e - j e) = fun e => -((j - c.replay p) e) := by
      funext e
      simp only [Pi.sub_apply, neg_sub]
    unfold Circuit.gap
    rw [hNeg, c.heat_neg_current]
  have hOut : ∀ v, c.outflow (c.replay u - c.replay p) v =
      c.outflow (c.replay u) v - c.portInflow v := by
    intro v
    rw [c.outflow_sub_current, Pi.sub_apply, hp v]
  have hPort : c.portWork (fun v => u v - p v) =
      c.weightedInner (c.replay u - c.replay p) k -
        finiteSum (fun v => z v * (c.portInflow v - c.outflow (c.replay u) v)) := by
    calc c.portWork (fun v => u v - p v)
        = finiteSum (fun v => (u v - p v) * c.outflow (c.gradientCurrent z + k) v) := by
          unfold Circuit.portWork
          apply congrArg finiteSum
          funext v
          rw [hk v]
      _ = c.weightedInner (c.replay u - c.replay p) (c.gradientCurrent z + k) := by
          rw [← hd, c.gradientCurrent_pair]
      _ = finiteSum (fun v => z v * c.outflow (c.replay u - c.replay p) v) +
            c.weightedInner (c.replay u - c.replay p) k := by
          rw [c.weightedInner_add_right, c.weightedInner_comm _ (c.gradientCurrent z),
            c.gradientCurrent_pair]
      _ = _ := by
          have hNeg : finiteSum (fun v => z v * c.outflow (c.replay u - c.replay p) v) =
              -finiteSum (fun v => z v * (c.portInflow v - c.outflow (c.replay u) v)) := by
            simp only [hOut, finiteSum_eq_sum, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro v _
            ring
          rw [hNeg]
          ring
  unfold currentCentre potentialCentre
  rw [hGap, hSelf, hErr]
  rw [hErr, hPort] at hBias
  linarith

private theorem add_sq_le {x y A B C D : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hx : x ^ 2 ≤ A * B) (hy : y ^ 2 ≤ C * D) :
    (x + y) ^ 2 ≤ (A + C) * (B + D) := by
  have hProd : x ^ 2 * y ^ 2 ≤ (A * B) * (C * D) :=
    mul_le_mul hx hy (sq_nonneg _) (mul_nonneg hA hB)
  have hAM : (A * D + C * B) ^ 2 - 4 * ((A * B) * (C * D)) = (A * D - C * B) ^ 2 := by ring
  have hCross : (2 * x * y) ^ 2 ≤ (A * D + C * B) ^ 2 := by
    have h4 : (2 * x * y) ^ 2 = 4 * (x ^ 2 * y ^ 2) := by ring
    nlinarith [sq_nonneg (A * D - C * B)]
  have hLin := (abs_le_of_sq_le_sq' hCross
    (add_nonneg (mul_nonneg hA hD) (mul_nonneg hC hB))).2
  have hL : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
  have hR : (A + C) * (B + D) = A * B + (A * D + C * B) + C * D := by ring
  linarith

/-- Dual-pair remainder: `(H(i) − m)² ≤ gap(u, j) · (Σ g t² + ‖k‖²_R)` for the dual centre `m`. -/
theorem dualPair_sq_le {p : Fin cells → Rat} (hp : c.Steady p) {j a k : Fin faces → Rat}
    {u ψ z : Fin cells → Rat} (hj : c.Feasible j) (ha : Balanced c a)
    (hk : ∀ v, c.outflow (c.gradientCurrent z + k) v = c.portInflow v) :
    (c.heat (c.replay p) - dualCentre c a j u z) ^ 2 ≤
      c.gap u j * (dualEnergy c (adjointResidual c c.offset a ψ) + c.heat k) := by
  have hId := dualPair_identity c hp hj ha (u := u) (ψ := ψ) hk
  let t := adjointResidual c c.offset a ψ
  let e := j - c.replay p
  let d := c.replay u - c.replay p
  have hDiff : c.heat (c.replay p) - dualCentre c a j u z =
      driveWork t e + -c.weightedInner d k := by
    unfold dualCentre
    linarith
  have hx := driveWork_sq_le c t e
  have hy : (-c.weightedInner d k) ^ 2 ≤ c.heat k * c.heat d := by
    rw [neg_sq, mul_comm]
    exact c.weightedInner_sq_le_heat_mul d k
  have hGap : c.gap u j = c.heat e + c.heat d := by
    rw [c.hypercircle (p := u) hp hj]
    have hNeg : (fun e => c.replay p e - j e) = fun x => -((j - c.replay p) x) := by
      funext x
      simp only [Pi.sub_apply, neg_sub]
    unfold Circuit.gap
    rw [hNeg, c.heat_neg_current]
    rfl
  rw [hDiff, hGap]
  have h := add_sq_le (dualEnergy_nonneg c t) (c.heat_nonneg e) (c.heat_nonneg k)
    (c.heat_nonneg d) hx hy
  linarith

/-- Dual-pair enclosure with `E ≥ gap(u, j)`, `Z ≥ Σ g t²`, `K ≥ ‖k‖²_R`, `ν ≥ 0` and
`ν² ≥ E (Z + K)`. The centre keeps the exact gap. The lower end is not clamped at zero. -/
theorem dualPair_enclosure {j a k : Fin faces → Rat} {u ψ z : Fin cells → Rat} {E Z K ν : Rat}
    (hj : c.Feasible j) (ha : Balanced c a)
    (hk : ∀ v, c.outflow (c.gradientCurrent z + k) v = c.portInflow v)
    (hE : c.gap u j ≤ E) (hZ : dualEnergy c (adjointResidual c c.offset a ψ) ≤ Z)
    (hK : c.heat k ≤ K) (hν : 0 ≤ ν) (hR : E * (Z + K) ≤ ν ^ 2) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      dualCentre c a j u z - ν ≤ H ∧ H ≤ dualCentre c a j u z + ν := by
  obtain ⟨p, hp⟩ := c.steady_exists_of_feasible hj
  have hSq := dualPair_sq_le c hp hj ha (u := u) (ψ := ψ) hk
  have hT := dualEnergy_nonneg c (adjointResidual c c.offset a ψ)
  have hK0 := c.heat_nonneg k
  have hG0 : 0 ≤ c.gap u j := c.heat_nonneg _
  have hBound : (c.heat (c.replay p) - dualCentre c a j u z) ^ 2 ≤ ν ^ 2 := by
    calc _ ≤ c.gap u j * (dualEnergy c (adjointResidual c c.offset a ψ) + c.heat k) := hSq
      _ ≤ E * (Z + K) := mul_le_mul hE (add_le_add hZ hK) (add_nonneg hT hK0) (hG0.trans hE)
      _ ≤ ν ^ 2 := hR
  obtain ⟨hLo, hHi⟩ := abs_le_of_sq_le_sq' hBound hν
  have hHeat : c.IsSteadyHeat (c.heat (c.replay p)) := ⟨p, hp, rfl⟩
  exact ⟨_, ⟨hHeat, by linarith, by linarith⟩, fun _ h => c.isSteadyHeat_unique h.1 hHeat⟩

/-- The real form of the dual-pair remainder, with the square root of the exact product. -/
theorem dualPair_abs_le_sqrt {p : Fin cells → Rat} (hp : c.Steady p) {j a k : Fin faces → Rat}
    {u ψ z : Fin cells → Rat} (hj : c.Feasible j) (ha : Balanced c a)
    (hk : ∀ v, c.outflow (c.gradientCurrent z + k) v = c.portInflow v) :
    |(c.heat (c.replay p) : ℝ) - (dualCentre c a j u z : ℝ)| ≤
      Real.sqrt ((c.gap u j : ℝ) *
        ((dualEnergy c (adjointResidual c c.offset a ψ) : ℝ) + (c.heat k : ℝ))) := by
  apply Real.abs_le_sqrt
  exact_mod_cast dualPair_sq_le c hp hj ha (u := u) (ψ := ψ) hk

/-- Exact adjoints on both sides make the dual centre the steady heat. -/
theorem dualPair_exact {j a k : Fin faces → Rat} {u ψ z : Fin cells → Rat}
    (hj : c.Feasible j) (ha : Balanced c a)
    (hk : ∀ v, c.outflow (c.gradientCurrent z + k) v = c.portInflow v)
    (hZ : dualEnergy c (adjointResidual c c.offset a ψ) = 0) (hK : c.heat k = 0) :
    c.IsSteadyHeat (dualCentre c a j u z) := by
  obtain ⟨H, ⟨hH, hLo, hHi⟩, _⟩ := dualPair_enclosure c (E := c.gap u j) (ν := 0) hj ha hk le_rfl
    hZ.le hK.le le_rfl (by simp)
  rwa [show H = dualCentre c a j u z by linarith] at hH

private theorem outflow_add (f g : Fin faces → Rat) (v : Fin cells) :
    c.outflow (f + g) v = c.outflow f v + c.outflow g v := by
  simp only [Circuit.outflow, finiteSum_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem outflow_combine {columns : Nat} (x : Fin columns → Fin faces → Rat)
    (θ : Fin columns → Rat) (v : Fin cells) :
    c.outflow (fun e => finiteSum (fun l => θ l * x l e)) v =
      finiteSum (fun l => θ l * c.outflow (x l) v) := by
  simp only [Circuit.outflow, finiteSum_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem gradientCurrent_combine {columns : Nat} (y : Fin columns → Fin cells → Rat)
    (θ : Fin columns → Rat) :
    c.gradientCurrent (fun v => finiteSum (fun l => θ l * y l v)) =
      fun e => finiteSum (fun l => θ l * c.gradientCurrent (y l) e) := by
  funext e
  simp only [Circuit.gradientCurrent, c.gradient_eq_incidence_sum, finiteSum_eq_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- A valid port response whose load matches supplies the potential-side flow condition. -/
theorem responseData_outflow {columns : Nat} (d : PortResponseData cells faces columns)
    (hd : d.Valid c) (θ : Fin columns → Rat) (hLoad : d.load θ = c.portInflow) (v : Fin cells) :
    c.outflow (c.gradientCurrent (d.trialPotential θ) + d.combinedResidual θ) v =
      c.portInflow v := by
  have hz : d.trialPotential θ = fun v => finiteSum (fun l => θ l * d.trial l v) := rfl
  have hk : d.combinedResidual θ = fun e => finiteSum (fun l => θ l * d.residualFlow l e) := rfl
  have hq : d.load θ v = finiteSum (fun l => θ l * d.pattern l v) := rfl
  have hCol (l : Fin columns) : c.outflow (d.residualFlow l) v =
      d.pattern l v - c.outflow (c.gradientCurrent (d.trial l)) v := hd l v
  rw [← hLoad, hq, outflow_add, hz, hk, gradientCurrent_combine,
    outflow_combine, outflow_combine]
  simp only [hCol, finiteSum_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The current-side enclosure, `correctedHeatEnclosure` and the dual pair hold together
for the same steady heat. The port response is the potential-side adjoint. The first two
intervals are clamped at zero and the dual interval is not. -/
theorem dualPair_correctedHeat_enclosure {columns : Nat} (d : PortResponseData cells faces columns)
    (hd : d.Valid c) (θ : Fin columns → Rat) (hLoad : d.load θ = c.portInflow)
    {j a : Fin faces → Rat} {u ψ : Fin cells → Rat} {E Z μ ρ ν : Rat}
    (hj : c.Feasible j) (hE : c.gap u j ≤ E) (ha : Balanced c a)
    (hZ : dualEnergy c (adjointResidual c c.offset a ψ) ≤ Z) (hμ : 0 ≤ μ)
    (hEZ : E * Z ≤ μ ^ 2) (hρ : 0 ≤ ρ) (hEK : E * d.gap c θ ≤ ρ ^ 2) (hν : 0 ≤ ν)
    (hR : E * (Z + d.gap c θ) ≤ ν ^ 2) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      (max 0 (c.heat j - E - 2 * correction c a j - 2 * μ) ≤ H ∧
        H ≤ c.heat j - 2 * correction c a j + 2 * μ) ∧
      (max 0 (d.correctedCenter c θ u - E - 2 * ρ) ≤ H ∧
        H ≤ d.correctedCenter c θ u + 2 * ρ) ∧
      (dualCentre c a j u (d.trialPotential θ) - ν ≤ H ∧
        H ≤ dualCentre c a j u (d.trialPotential θ) + ν) := by
  obtain ⟨H₁, ⟨h₁, l₁, u₁⟩, _⟩ := candidateHeat_enclosure c hj hE ha hZ hμ hEZ
  obtain ⟨H₂, ⟨h₂, l₂, u₂⟩, _⟩ := d.correctedHeatEnclosure c hd θ hLoad hj hE hρ hEK
  obtain ⟨H₃, ⟨h₃, l₃, u₃⟩, _⟩ := dualPair_enclosure c hj ha
    (responseData_outflow c d hd θ hLoad) hE hZ le_rfl hν hR
  have e₂ := c.isSteadyHeat_unique h₂ h₁
  have e₃ := c.isSteadyHeat_unique h₃ h₁
  subst e₂ e₃
  exact ⟨_, ⟨h₁, ⟨l₁, u₁⟩, ⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩, fun _ h => c.isSteadyHeat_unique h.1 h₁⟩

/-- Width comparison against the unclamped current-side interval
`[X − g − 2√(g Z), X + 2√(g Z)]`, before its lower end is raised to zero. With the exact gap
`g > 0` as `E` and the least radii, the dual-pair width `2√(g(Z + K))` is below the
unclamped width `g + 4√(g Z)` exactly when `4 K < g + 12 Z + 8 √(g Z)`. The returned
current-side interval can be narrower; see `dualPair_narrower_than_clamped_iff_of_nonneg`. -/
theorem dualPair_narrower_than_unclamped_iff {g Z K : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (hK : 0 ≤ K) :
    2 * Real.sqrt (g * (Z + K)) < g + 4 * Real.sqrt (g * Z) ↔
      4 * K < g + 12 * Z + 8 * Real.sqrt (g * Z) := by
  have hs0 := Real.sqrt_nonneg (g * Z)
  have hs2 := Real.sq_sqrt (mul_nonneg hg.le hZ)
  have ht0 := Real.sqrt_nonneg (g * (Z + K))
  have ht2 := Real.sq_sqrt (mul_nonneg hg.le (add_nonneg hZ hK))
  rw [← sq_lt_sq₀ (by linarith) (by linarith)]
  have hL : (2 * Real.sqrt (g * (Z + K))) ^ 2 = 4 * (g * (Z + K)) := by
    rw [mul_pow, ht2]
    ring
  have hR : (g + 4 * Real.sqrt (g * Z)) ^ 2 =
      g * (g + 8 * Real.sqrt (g * Z)) + 16 * (g * Z) := by
    rw [add_sq, mul_pow, hs2]
    ring
  rw [hL, hR]
  constructor
  · intro h
    have h' : g * (4 * K) < g * (g + 12 * Z + 8 * Real.sqrt (g * Z)) := by nlinarith
    exact lt_of_mul_lt_mul_left h' hg.le
  · intro h
    have h' := mul_lt_mul_of_pos_left h hg
    nlinarith

/-- Width comparison against the returned current-side interval
`[max 0 (X − g − 2√(g Z)), X + 2√(g Z)]` with current centre `X`. When the raw lower end is
nonnegative the clamp is inactive and the unclamped criterion applies. The dual interval is
the unclamped `[m − ν, m + ν]` returned by `dualPair_enclosure`. -/
theorem dualPair_narrower_than_clamped_iff_of_nonneg {X g Z K : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z)
    (hK : 0 ≤ K) (hRaw : 0 ≤ X - g - 2 * Real.sqrt (g * Z)) :
    2 * Real.sqrt (g * (Z + K)) <
        (X + 2 * Real.sqrt (g * Z)) - max 0 (X - g - 2 * Real.sqrt (g * Z)) ↔
      4 * K < g + 12 * Z + 8 * Real.sqrt (g * Z) := by
  rw [max_eq_right hRaw,
    show X + 2 * Real.sqrt (g * Z) - (X - g - 2 * Real.sqrt (g * Z)) =
      g + 4 * Real.sqrt (g * Z) by ring]
  exact dualPair_narrower_than_unclamped_iff hg hZ hK

end Max.CandidateHeat

/-- info: 'Max.CandidateHeat.mixedPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.mixedPairing

/-- info: 'Max.CandidateHeat.dualPair_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_identity

/-- info: 'Max.CandidateHeat.dualPair_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_sq_le

/-- info: 'Max.CandidateHeat.dualPair_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_enclosure

/-- info: 'Max.CandidateHeat.dualPair_abs_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_abs_le_sqrt

/-- info: 'Max.CandidateHeat.dualPair_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_exact

/-- info: 'Max.CandidateHeat.responseData_outflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.responseData_outflow

/-- info: 'Max.CandidateHeat.dualPair_correctedHeat_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_correctedHeat_enclosure

/-- info: 'Max.CandidateHeat.dualPair_narrower_than_unclamped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_narrower_than_unclamped_iff

/-- info: 'Max.CandidateHeat.dualPair_narrower_than_clamped_iff_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualPair_narrower_than_clamped_iff_of_nonneg
