import Navier.Semantics.MovingKinetics

/-! Volume-coordinate shells and harmonic observations. No floating or PDE refinement claim. -/

namespace Navier.Semantics.MovingShells

open Finset MovingRadial MovingKinetics

noncomputable section

def faceCube (eps outer stock x : ℝ) : ℝ :=
  3 * eps * stock * (1 - x) + outer ^ 3 * x

def volume (eps outer stock left right : ℝ) : ℝ :=
  (right - left) * (outer ^ 3 / 3 - eps * stock)

def sweep (eps oldStock newStock x : ℝ) : ℝ :=
  -eps * (1 - x) * (oldStock - newStock)

theorem volume_from_faces (eps outer stock left right : ℝ) :
    (faceCube eps outer stock right - faceCube eps outer stock left) / 3 =
      volume eps outer stock left right := by
  unfold faceCube volume
  ring

theorem exact_sweep (eps outer oldStock newStock x : ℝ) :
    (faceCube eps outer newStock x - faceCube eps outer oldStock x) / 3 =
      sweep eps oldStock newStock x := by
  unfold faceCube sweep
  ring

theorem volume_change (eps outer oldStock newStock left right : ℝ) :
    volume eps outer newStock left right - volume eps outer oldStock left right =
      eps * (right - left) * (oldStock - newStock) := by
  unfold volume
  ring

theorem geometric_balance (eps outer oldStock newStock left right : ℝ) :
    volume eps outer newStock left right - volume eps outer oldStock left right =
      sweep eps oldStock newStock right - sweep eps oldStock newStock left := by
  unfold volume sweep
  ring

theorem constant_transport (eps outer oldStock newStock left right c : ℝ) :
    volume eps outer newStock left right * c =
      volume eps outer oldStock left right * c +
      relativeTransfer 0 (sweep eps oldStock newStock left) c -
      relativeTransfer 0 (sweep eps oldStock newStock right) c :=
  geometric_constant _ _ _ _ c (geometric_balance eps outer oldStock newStock left right)

theorem swept_face_nonpositive (eps oldStock newStock x : ℝ)
    (heps : 0 ≤ eps) (hstock : newStock ≤ oldStock) (hx : x ≤ 1) :
    sweep eps oldStock newStock x ≤ 0 := by
  unfold sweep
  nlinarith [mul_nonneg (mul_nonneg heps (sub_nonneg.mpr hx)) (sub_nonneg.mpr hstock)]

theorem volume_positive (eps outer stock left right : ℝ)
    (hwidth : left < right) (hcapacity : eps * stock < outer ^ 3 / 3) :
    0 < volume eps outer stock left right :=
  mul_pos (sub_pos.mpr hwidth) (sub_pos.mpr hcapacity)

def moment (low high : ℝ) : ℝ :=
  3 * (high + low) / (2 * (high ^ 2 + high * low + low ^ 2))

theorem harmonic_mean (low high a b : ℝ)
    (hgap : high - low ≠ 0) (hsquare : high ^ 2 + high * low + low ^ 2 ≠ 0) :
    (a * shellVolume low high + b * (high ^ 2 - low ^ 2) / 2) /
      shellVolume low high = a + b * moment low high := by
  let q := high ^ 2 + high * low + low ^ 2
  have hq : q ≠ 0 := hsquare
  have hv : shellVolume low high = (high - low) * q / 3 := by
    unfold shellVolume q
    ring
  rw [hv]
  change (a * ((high - low) * q / 3) + b * (high ^ 2 - low ^ 2) / 2) /
    ((high - low) * q / 3) = a + b * (3 * (high + low) / (2 * q))
  field_simp [hgap, hq]
  dsimp [q]
  ring

theorem left_resistance (low high : ℝ) (hlow : low ≠ 0)
    (hsquare : high ^ 2 + high * low + low ^ 2 ≠ 0) :
    1 / low - moment low high =
      (high - low) * (2 * high + low) / (2 * low * (high ^ 2 + high * low + low ^ 2)) := by
  let q := high ^ 2 + high * low + low ^ 2
  have hq : q ≠ 0 := hsquare
  change 1 / low - 3 * (high + low) / (2 * q) =
    (high - low) * (2 * high + low) / (2 * low * q)
  field_simp [hlow, hq]
  dsimp [q]
  ring

theorem right_resistance (low high : ℝ) (hhigh : high ≠ 0)
    (hsquare : high ^ 2 + high * low + low ^ 2 ≠ 0) :
    moment low high - 1 / high =
      (high - low) * (high + 2 * low) / (2 * high * (high ^ 2 + high * low + low ^ 2)) := by
  let q := high ^ 2 + high * low + low ^ 2
  have hq : q ≠ 0 := hsquare
  change 3 * (high + low) / (2 * q) - 1 / high =
    (high - low) * (high + 2 * low) / (2 * high * q)
  field_simp [hhigh, hq]
  dsimp [q]
  ring

theorem moment_between_faces (low high : ℝ) (hlow : 0 < low) (hgap : low < high) :
    1 / high < moment low high ∧ moment low high < 1 / low := by
  have hhigh : 0 < high := lt_trans hlow hgap
  have hsquare : 0 < high ^ 2 + high * low + low ^ 2 := by positivity
  have left := left_resistance low high (ne_of_gt hlow) (ne_of_gt hsquare)
  have right := right_resistance low high (ne_of_gt hhigh) (ne_of_gt hsquare)
  have hleft : 0 < (high - low) * (2 * high + low) /
      (2 * low * (high ^ 2 + high * low + low ^ 2)) := by positivity
  have hright : 0 < (high - low) * (high + 2 * low) /
      (2 * high * (high ^ 2 + high * low + low ^ 2)) := by positivity
  constructor <;> linarith

theorem shared_resistance (low face high : ℝ) :
    (moment low face - 1 / face) + (1 / face - moment face high) =
      moment low face - moment face high := by ring

/-- The same stock loss supplies geometry, sweep and the intrinsic transfer. -/
theorem intrinsic_stock_closure (eps loss k d c : ℝ)
    (hden : k + d + eps * loss ≠ 0)
    (hstock : loss = k * (1 - intrinsicTrace k d (eps * loss) c)) :
    d * (intrinsicTrace k d (eps * loss) c - c) =
      (1 - eps * intrinsicTrace k d (eps * loss) c) * loss := by
  have h := intrinsic_elimination k d (eps * loss) c hden
  rw [← hstock] at h
  unfold relativeTransfer at h
  nlinarith

theorem intrinsic_trace_above_cell (eps loss k d c : ℝ)
    (heps : 0 ≤ eps) (heps1 : eps < 1) (hloss : 0 ≤ loss)
    (hk : 0 < k) (hd : 0 < d) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hstock : loss = k * (1 - intrinsicTrace k d (eps * loss) c)) :
    c ≤ intrinsicTrace k d (eps * loss) c := by
  have hrange := intrinsic_trace_range k d (eps * loss) c hk hd.le (mul_nonneg heps hloss) hc
  have hden : k + d + eps * loss ≠ 0 := by positivity
  have h := intrinsic_stock_closure eps loss k d c hden hstock
  have hnonneg : 0 ≤ 1 - eps * intrinsicTrace k d (eps * loss) c := by
    nlinarith [mul_nonneg heps (sub_nonneg.mpr hrange.2)]
  have : 0 ≤ d * (intrinsicTrace k d (eps * loss) c - c) := by
    rw [h]
    exact mul_nonneg hnonneg hloss
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hd).mp this)

/-- Unique continuous trace at fixed stock and first-cell concentration. -/
theorem continuous_trace_unique (eps k d c x y : ℝ)
    (heps : 0 ≤ eps) (heps1 : eps < 1) (hk : 0 < k) (hd : 0 < d)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hxeq : d * (x - c) = k * (1 - eps * x) * (1 - x))
    (hyeq : d * (y - c) = k * (1 - eps * y) * (1 - y)) : x = y := by
  have hpositive : 0 < d + k * (1 - eps) + k * eps * (2 - x - y) := by
    have : 0 ≤ k * eps * (2 - x - y) := mul_nonneg (mul_nonneg hk.le heps) (by linarith)
    have : 0 < k * (1 - eps) := mul_pos hk (by linarith)
    linarith
  have hfactor : (x - y) * (d + k * (1 - eps) + k * eps * (2 - x - y)) = 0 := by
    nlinarith [hxeq, hyeq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpositive))

/-- Shared signed transfers reuse the balanced Minerva account, including bath influx. -/
theorem amount_ledger {cells : ℕ} (stock₀ stock₁ escaped₀ escaped₁ : ℝ)
    (fluid₀ fluid₁ : Fin cells → ℝ) (transfer : Fin (cells + 1) → ℝ)
    (balance : account stock₁ fluid₁ escaped₁ = advance (account stock₀ fluid₀ escaped₀) transfer) :
    stock₁ + ∑ i, fluid₁ i + escaped₁ = stock₀ + ∑ i, fluid₀ i + escaped₀ :=
  discrete_ledger stock₀ stock₁ escaped₀ escaped₁ fluid₀ fluid₁ transfer balance

end

end Navier.Semantics.MovingShells

/-- info: 'Navier.Semantics.MovingShells.volume_from_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.volume_from_faces

/-- info: 'Navier.Semantics.MovingShells.exact_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.exact_sweep

/-- info: 'Navier.Semantics.MovingShells.volume_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.volume_change

/-- info: 'Navier.Semantics.MovingShells.geometric_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.geometric_balance

/-- info: 'Navier.Semantics.MovingShells.constant_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.constant_transport

/-- info: 'Navier.Semantics.MovingShells.swept_face_nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.swept_face_nonpositive

/-- info: 'Navier.Semantics.MovingShells.volume_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.volume_positive

/-- info: 'Navier.Semantics.MovingShells.harmonic_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.harmonic_mean

/-- info: 'Navier.Semantics.MovingShells.left_resistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.left_resistance

/-- info: 'Navier.Semantics.MovingShells.right_resistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.right_resistance

/-- info: 'Navier.Semantics.MovingShells.moment_between_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.moment_between_faces

/-- info: 'Navier.Semantics.MovingShells.shared_resistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.shared_resistance

/-- info: 'Navier.Semantics.MovingShells.intrinsic_stock_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.intrinsic_stock_closure

/-- info: 'Navier.Semantics.MovingShells.intrinsic_trace_above_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.intrinsic_trace_above_cell

/-- info: 'Navier.Semantics.MovingShells.continuous_trace_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.continuous_trace_unique

/-- info: 'Navier.Semantics.MovingShells.amount_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingShells.amount_ledger
