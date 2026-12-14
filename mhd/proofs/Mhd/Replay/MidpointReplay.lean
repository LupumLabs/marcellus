import Mhd.Replay.MidpointReplayLedger
import Mhd.Replay.SignedCurrentReplay

/-!
# Midpoint replay for the exact finite-graph projection

The decoded face current and positive resistance fix the conservation repair.
In the native layout, each distinct endpoint is one half-face owner.
-/

namespace Mhd.MidpointReplay

open Aeneas Aeneas.Std Result
open Mhd.Generated.Midpoint.midpoint_replay.kernel
open MidpointReplayLedger LocalHeatAdjoint
open scoped BigOperators Matrix

abbrev Units := SignedCurrentReplay.Units

noncomputable def heatUnit (u : Units) : ℝ := u.duration * u.resistance * u.current ^ 2 / 8

theorem heatUnit_pos (u : Units) : 0 < heatUnit u := by
  unfold heatUnit
  positivity [u.duration_pos, u.resistance_pos, u.current_pos]

noncomputable def binaryUnits (currentExp resistanceExp durationExp : ℤ)
    (denominator durationWord : ℕ) (positiveDenominator : 0 < denominator)
    (positiveDuration : 0 < durationWord) : Units where
  current := (2 : ℝ) ^ currentExp
  resistance := (2 : ℝ) ^ resistanceExp / denominator
  duration := durationWord * (2 : ℝ) ^ durationExp
  current_pos := by positivity
  resistance_pos := by positivity
  duration_pos := by positivity

theorem binary_heat_unit (j r d : ℤ) (denominator durationWord : ℕ)
    (denom : 0 < denominator) (duration : 0 < durationWord) :
    heatUnit (binaryUnits j r d denominator durationWord denom duration) =
      ((durationWord : ℝ) / denominator) * (2 : ℝ) ^ (2 * j + r + d - 3) := by
  have h₂ : (2 : ℝ) ≠ 0 := by norm_num
  have twice : (2 : ℝ) ^ (2 * j) = ((2 : ℝ) ^ j)^2 := by
    rw [mul_comm (2 : ℤ) j, zpow_mul]
    exact zpow_natCast _ _
  have power : (2 : ℝ) ^ (2 * j + r + d - 3) =
      ((2 : ℝ) ^ j)^2 * (2 : ℝ) ^ r * (2 : ℝ) ^ d / 8 := by
    rw [sub_eq_add_neg, zpow_add₀ h₂, zpow_add₀ h₂, zpow_add₀ h₂, twice]
    norm_num [zpow_natCast, div_eq_mul_inv]
  rw [power]
  simp only [heatUnit, binaryUnits]
  ring

variable (m : Input) {cells : ℕ} (layout : Layout m cells) (u : Units)

abbrev Edge (m : Input) := Fin m.faces.length

def tail (e : Edge m) : Fin cells := ⟨(m.face e).tail.val, layout.tail e e.isLt⟩

def head (e : Edge m) : Fin cells := ⟨(m.face e).head.val, layout.head e e.isLt⟩

variable (resistive : ∀ e : Edge m, 0 < (m.face e).r.val)

noncomputable def faces (e : Edge m) : SingleCurrentEvidence.Face (Fin cells) (Fin cells) :=
  SignedCurrentReplay.physicalFace u (tail m layout e) (head m layout e)
    (tail m layout e) (head m layout e) _ (resistive e)

noncomputable def graph : Graph (Fin cells) (Edge m) := Graph.ofFaces (faces m layout u resistive)

noncomputable def current (e : Edge m) : ℝ := u.current * (m.face e).j.val

noncomputable def trial (e : Edge m) : ℝ := u.current * (m.trial e).val

noncomputable def gradient (e : Edge m) : ℝ := u.current * (m.gradient e).val

noncomputable def potential (v : Fin cells) : ℝ := u.current * u.resistance * (m.potential v).val

noncomputable def weight (v : Fin cells) (e : Edge m) : ℝ := (faces m layout u resistive e).weight v

private theorem weight_nonneg (v : Fin cells) (e : Edge m) : 0 ≤ weight m layout u resistive v e :=
  (faces m layout u resistive e).weight_nonneg v

private theorem weight_le_half (v : Fin cells) (e : Edge m) : weight m layout u resistive v e ≤ 1/2 := by
  have distinct : tail m layout e ≠ head m layout e :=
    fun same => layout.distinct e e.isLt (congrArg (fun v : Fin cells => v.val) same)
  by_cases t : tail m layout e = v <;> by_cases h : head m layout e = v
  · exact (distinct (t.trans h.symm)).elim
  all_goals norm_num [weight, faces, SignedCurrentReplay.physicalFace, SingleCurrentEvidence.Face.weight, t, h]

theorem incidence_difference (v : Fin cells) :
    (graph m layout u resistive).divergence (trial m u - current m u) v =
      u.current * (m.charge m.faces.length v : ℝ) := by
  have difference : trial m u - current m u = fun e : Edge m => u.current * (m.delta e : ℝ) := by
    funext e
    simp only [Pi.sub_apply, trial, current, Input.delta, Int.cast_sub, mul_sub]
  rw [difference]
  unfold graph
  rw [Graph.ofFaces_divergence]
  unfold faces
  rw [SignedCurrentReplay.netInflow_mantissas]
  have counts : (∑ e : Edge m, SignedCurrentReplay.chargeTerm (tail m layout e) (head m layout e)
      v (m.delta e)) = m.charge m.faces.length v := by
    calc
      _ = ∑ e : Edge m, chargeTerm (m.face e).tail.val (m.face e).head.val v.val (m.delta e) := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [SignedCurrentReplay.chargeTerm, chargeTerm, ← Fin.val_inj, tail, head]
      _ = _ := Fin.sum_univ_eq_sum_range
        (fun i => chargeTerm (m.face i).tail.val (m.face i).head.val v.val (m.delta i)) m.faces.length
  rw [counts]

theorem gradient_eq {rows : Slice Row} {gap : U128}
    (ledger : Ledger m cells m.faces.length rows gap) :
    (graph m layout u resistive).gradient (potential m u) = gradient m u := by
  funext e
  let G := graph m layout u resistive
  have rhs : (G.incidenceᵀ *ᵥ potential m u) e =
      potential m u (head m layout e) - potential m u (tail m layout e) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, G, graph, Graph.incidence,
      Graph.ofFaces, faces, SignedCurrentReplay.physicalFace, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib]
    simp [eq_comm]
  have drop : ((m.potential (m.face e).head.val).val : ℝ) - (m.potential (m.face e).tail.val).val =
      ((m.face e).r.val : ℝ) * (m.gradient e).val := by
    exact_mod_cast ledger.gradient e e.isLt
  change (G.incidenceᵀ *ᵥ potential m u) e / G.resistance e = gradient m u e
  rw [rhs, div_eq_iff (G.resistance_pos e).ne']
  change u.current * u.resistance * (m.potential (m.face e).head.val).val -
    u.current * u.resistance * (m.potential (m.face e).tail.val).val =
    u.current * (m.gradient e).val * (u.resistance * (m.face e).r.val)
  calc
    _ = u.current * u.resistance *
        (((m.potential (m.face e).head.val).val : ℝ) - (m.potential (m.face e).tail.val).val) := by ring
    _ = _ := by rw [drop]; ring

private noncomputable def halfCurrent (u : Units) : Units where
  current := u.current / 2
  duration := u.duration
  resistance := u.resistance
  current_pos := by positivity [u.current_pos]
  duration_pos := u.duration_pos
  resistance_pos := u.resistance_pos

theorem midpoint_heat (v : Fin cells) :
    SingleCurrentEvidence.ownerHeat (faces m layout u resistive) u.duration
      (fun e => current m u e - (trial m u e + gradient m u e) / 2) v =
    heatUnit u * (m.heat m.faces.length v : ℝ) := by
  let jMid := fun e : Edge m => 2 * (m.face e).j.val - (m.trial e).val - (m.gradient e).val
  have center : (fun e => current m u e - (trial m u e + gradient m u e) / 2) =
      fun e => (halfCurrent u).current * (jMid e : ℝ) := by
    funext e
    simp only [current, trial, gradient, halfCurrent, jMid, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have unit_eq : (halfCurrent u).heat = heatUnit u := by
    simp only [halfCurrent, SignedCurrentReplay.Units.heat, heatUnit]
    ring
  rw [center]
  have counts : (∑ e : Edge m, SignedCurrentReplay.slotTerm (tail m layout e) (head m layout e) v
      (SignedCurrentReplay.faceEnergy 1 (m.face e).r.val (jMid e))) = m.heat m.faces.length v := by
    calc
      _ = ∑ e : Edge m, slotTerm (m.face e).tail.val (m.face e).head.val v.val (m.ownerTerm e) := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [SignedCurrentReplay.slotTerm, SignedCurrentReplay.faceEnergy, jMid,
          slotTerm, Input.ownerTerm, one_mul, ← Fin.val_inj, tail, head]
      _ = _ := Fin.sum_univ_eq_sum_range
        (fun i => slotTerm (m.face i).tail.val (m.face i).head.val v.val (m.ownerTerm i)) m.faces.length
  have scaled := SignedCurrentReplay.ownerHeat_mantissas (halfCurrent u) (tail m layout) (head m layout)
    (tail m layout) (head m layout) (fun e => (m.face e).r.val) resistive jMid 1 v
  rw [unit_eq, counts] at scaled
  unfold faces
  simpa only [SignedCurrentReplay.physicalFace, halfCurrent, Nat.cast_one, mul_one] using scaled

theorem midpoint_radius :
    u.duration * (1/2) * (graph m layout u resistive).energy (trial m u - gradient m u) / 4 =
      heatUnit u * (m.gap m.faces.length : ℝ) := by
  have split : (graph m layout u resistive).energy (trial m u - gradient m u) =
      (u.resistance * u.current^2) * ∑ e : Edge m, (m.gapTerm e : ℝ) := by
    rw [Graph.energy, Graph.energyPair, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have term : (m.gapTerm e : ℝ) = (m.face e).r.val *
        (((m.trial e).val : ℝ) - (m.gradient e).val)^2 := by
      exact_mod_cast m.gapTerm_int e
    rw [term]
    change u.resistance * (m.face e).r.val * (u.current * (m.trial e).val - u.current * (m.gradient e).val) *
      (u.current * (m.trial e).val - u.current * (m.gradient e).val) = _
    ring
  rw [split, Input.gap, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun e => (m.gapTerm e : ℝ))]
  unfold heatUnit
  ring

private theorem scale_interval (H q w lo hi x : ℝ) (pos : 0 < H)
    (margin : lo ≤ (max 0 (Real.sqrt q - Real.sqrt w))^2 ∧ (Real.sqrt q + Real.sqrt w)^2 ≤ hi)
    (enclosed : x ∈ Set.Icc ((max 0 (Real.sqrt (H*q) - Real.sqrt (H*w)))^2)
      ((Real.sqrt (H*q) + Real.sqrt (H*w))^2)) : x ∈ Set.Icc (H*lo) (H*hi) := by
  have hs : (Real.sqrt H)^2 = H := Real.sq_sqrt pos.le
  have nonneg : 0 ≤ Real.sqrt H := Real.sqrt_nonneg _
  have lower : (max 0 (Real.sqrt (H*q) - Real.sqrt (H*w)))^2 =
      H * (max 0 (Real.sqrt q - Real.sqrt w))^2 := by
    have maximum : max 0 (Real.sqrt H * (Real.sqrt q - Real.sqrt w)) =
        Real.sqrt H * max 0 (Real.sqrt q - Real.sqrt w) := by
      simpa only [mul_zero] using (mul_max_of_nonneg 0 _ nonneg).symm
    rw [Real.sqrt_mul pos.le, Real.sqrt_mul pos.le, ← mul_sub, maximum, mul_pow, hs]
  have upper : (Real.sqrt (H*q) + Real.sqrt (H*w))^2 = H * (Real.sqrt q + Real.sqrt w)^2 := by
    rw [Real.sqrt_mul pos.le, Real.sqrt_mul pos.le, ← mul_add, mul_pow, hs]
  rw [lower, upper] at enclosed
  exact ⟨(mul_le_mul_of_nonneg_left margin.1 pos.le).trans enclosed.1,
    enclosed.2.trans (mul_le_mul_of_nonneg_left margin.2 pos.le)⟩

/-- On acceptance, the heat of the unique minimum-energy repair lies in every owner box.
The input shape and initialized scratch are established by the Rust preparation and wrapper. -/
theorem verified_owner_heat (m : Input) (scratch : Slice Row) (layout : Layout m scratch.length)
    (u : Units) (resistive : ∀ e : Edge m, 0 < (m.face e).r.val)
    (zeroCharge : ∀ v, rowCharge scratch v = 0) (zeroHeat : ∀ v, rowHeat scratch v = 0)
    {out : Slice Row} {w : U128}
    (complete : accumulate m.faces m.witness scratch = ok (.Complete w, out))
    (lower upper : Fin scratch.length → U128)
    (balanced : ∀ v : Fin scratch.length, rowCharge out v = 0)
    (accepted : ∀ v : Fin scratch.length, contains (entry out v zeroRow).heat w (lower v) (upper v) = ok true) :
    let G := graph m layout u resistive
    let j := current m u
    ∃ c : Correction G (G.divergence j),
      G.divergence (j - c.current) = 0 ∧
      ∀ v, SingleCurrentEvidence.ownerHeat (faces m layout u resistive) u.duration (j - c.current) v ∈
        Set.Icc (heatUnit u * (lower v).val) (heatUnit u * (upper v).val) := by
  let G := graph m layout u resistive
  let j := current m u
  have ledger := ledger_of_complete m scratch layout zeroCharge zeroHeat complete
  have feasibility : G.divergence (trial m u) = G.divergence j := by
    apply sub_eq_zero.mp
    rw [← G.divergence_sub]
    funext v
    rw [show G.divergence (trial m u - j) v = _ from incidence_difference m layout u resistive v,
      ← ledger.charge, balanced, Int.cast_zero, mul_zero]
    rfl
  let witness : Witness G (G.divergence j) := ⟨trial m u, potential m u, feasibility⟩
  have grad : witness.gradient = gradient m u := gradient_eq m layout u resistive ledger
  refine ⟨witness.exactCorrection, witness.corrected_current_conserved j, fun v => ?_⟩
  have enclosure := witness.certified_midpoint_heat_interval (weight m layout u resistive v) j
    u.duration_pos.le (weight_nonneg m layout u resistive v) (weight_le_half m layout u resistive v)
  dsimp only at enclosure
  have center : j - witness.midpoint = fun e => current m u e - (trial m u e + gradient m u e) / 2 := by
    funext e
    change current m u e - (1/2 : ℝ) * (trial m u e + witness.gradient e) = _
    rw [grad]
    ring
  have q_eq : G.regionHeat (weight m layout u resistive v) u.duration (j - witness.midpoint) =
      heatUnit u * (rowHeat out v : ℝ) := by
    rw [center]
    change (Graph.ofFaces (faces m layout u resistive)).regionHeat
      (fun e => (faces m layout u resistive e).weight v) _ _ = _
    rw [Graph.ofFaces_regionHeat_eq_ownerHeat, midpoint_heat, ledger.heat]
  have w_eq : u.duration * (1/2) * witness.gapSq / 4 = heatUnit u * (w.val : ℝ) := by
    rw [Witness.gapSq, grad, ledger.gap]
    exact midpoint_radius m layout u resistive
  rw [q_eq, w_eq] at enclosure
  have margin := (MidpointReplayArithmetic.contains_endpoints_iff (entry out v zeroRow).heat w (lower v) (upper v)).mp
    (accepted v)
  have scaled := scale_interval _ _ _ _ _ _ (heatUnit_pos u) margin enclosure
  change (Graph.ofFaces (faces m layout u resistive)).regionHeat
    (fun e => (faces m layout u resistive e).weight v) _ _ ∈ _ at scaled
  rw [Graph.ofFaces_regionHeat_eq_ownerHeat] at scaled
  exact scaled

/-- info: 'Mhd.MidpointReplay.binary_heat_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_heat_unit

/-- info: 'Mhd.MidpointReplay.verified_owner_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified_owner_heat

end Mhd.MidpointReplay
