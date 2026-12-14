import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls.Topology
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseLift

/-! # Cell cuts and phase seams for an oriented face ledger

Each table row is one oriented atomic face. Its signed rate includes the subface length.
An internal face carries the same rate at both incidences, including periodic self-faces.
The cell law accounts for all rows. Interpreting a table on a mesh requires binding these
incidences and amounts to the actual pieces of its sides. On the periodic patch,
`Controls.segments_at_faces` locates each overlap and `Controls.segments_cover_sides`
proves that the segment table covers each side tile exactly once. -/

open MeasureTheory Set
open scoped Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseNetwork

noncomputable section

variable {n m : ℕ} {R : Type*} [AddCommGroup R]

/-- A boundary face has one endpoint in the table. Parallel and self-faces are allowed. -/
inductive Face (n : ℕ)
  | internal (depart arrive : Fin n)
  | entering (arrive : Fin n)
  | leaving (depart : Fin n)
  deriving DecidableEq

/-- Signed contribution to the amount of one cell. -/
def Face.atCell (cell : Fin n) (q : R) : Face n → R
  | .internal d a => (if a = cell then q else 0) - (if d = cell then q else 0)
  | .entering a => if a = cell then q else 0
  | .leaving d => -(if d = cell then q else 0)

/-- A crossing contributes with its orientation. A face internal to the cut contributes zero. -/
def Face.across (cut : Finset (Fin n)) (q : R) : Face n → R
  | .internal d a =>
    if d ∈ cut then (if a ∈ cut then 0 else -q) else (if a ∈ cut then q else 0)
  | .entering a => if a ∈ cut then q else 0
  | .leaving d => if d ∈ cut then -q else 0

def cellInflow (faces : Fin m → Face n) (q : Fin m → R) (c : Fin n) : R :=
  ∑ e, (faces e).atCell c (q e)

def cutInflow (faces : Fin m → Face n) (q : Fin m → R) (cut : Finset (Fin n)) : R :=
  ∑ e, (faces e).across cut (q e)

def stock (cut : Finset (Fin n)) (mass : Fin n → R) : R := ∑ c ∈ cut, mass c

private theorem face_sum (f : Face n) (q : R) (cut : Finset (Fin n)) :
    ∑ c ∈ cut, f.atCell c q = f.across cut q := by
  cases f with
  | internal d a =>
    by_cases hd : d ∈ cut <;> by_cases ha : a ∈ cut <;>
      simp [Face.atCell, Face.across, Finset.sum_sub_distrib, hd, ha]
  | entering a => simp [Face.atCell, Face.across]
  | leaving d =>
    by_cases hd : d ∈ cut <;> simp [Face.atCell, Face.across, Finset.sum_neg_distrib, hd]

/-- Discrete divergence theorem for every choice of cells and every signed face vector. -/
theorem sum_cellInflow (faces : Fin m → Face n) (q : Fin m → R) (cut : Finset (Fin n)) :
    stock cut (cellInflow faces q) = cutInflow faces q cut := by
  unfold stock cellInflow cutInflow
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => face_sum (faces e) (q e) cut

/-- All cuts recover the exact labelled cell balances by testing singletons. -/
theorem cell_balance_iff_cuts (faces : Fin m → Face n) (q : Fin m → R) (start finish : Fin n → R) :
    (∀ c, finish c - start c = cellInflow faces q c) ↔
      ∀ cut, stock cut finish - stock cut start = cutInflow faces q cut := by
  constructor
  · intro cellLaw cut
    rw [← sum_cellInflow]
    simpa only [stock, ← Finset.sum_sub_distrib] using
      (Finset.sum_congr (s₁ := cut) rfl fun c _ => cellLaw c)
  · intro cuts c
    simpa only [← sum_cellInflow, stock, Finset.sum_singleton] using cuts {c}

/-- The stock derivative on a cut uses only its crossing rates at the same physical time. -/
theorem cut_derivative (faces : Fin m → Face n) (q : ℝ → Fin m → ℝ) (mass : Fin n → ℝ → ℝ)
    (cut : Finset (Fin n)) {t : ℝ}
    (cellLaw : ∀ c ∈ cut, HasDerivAt (mass c) (cellInflow faces (q t) c) t) :
    HasDerivAt (fun s => stock cut (fun c => mass c s)) (cutInflow faces (q t) cut) t := by
  rw [← sum_cellInflow]
  exact HasDerivAt.fun_sum cellLaw

/-- On a closed panel the cell laws are needed only in its interior. -/
theorem cut_integral (faces : Fin m → Face n) (q : ℝ → Fin m → ℝ) (mass : Fin n → ℝ → ℝ)
    (cut : Finset (Fin n)) {a b : ℝ} (ordered : a ≤ b)
    (endpoint : ∀ c ∈ cut, ContinuousOn (mass c) (Icc a b))
    (cellLaw : ∀ t ∈ Ioo a b, ∀ c ∈ cut, HasDerivAt (mass c) (cellInflow faces (q t) c) t)
    (integrable : ∀ e, IntervalIntegrable (fun t => q t e) volume a b) :
    (∫ t in a..b, cutInflow faces (q t) cut) =
      stock cut (fun c => mass c b) - stock cut (fun c => mass c a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    (continuousOn_finsetSum cut endpoint) (fun t ht => cut_derivative faces q mass cut (cellLaw t ht))
  have intFace (e : Fin m) :
      IntervalIntegrable (fun t => (faces e).across cut (q t e)) volume a b := by
    cases faces e with
    | internal d v =>
      by_cases hd : d ∈ cut <;> by_cases hv : v ∈ cut <;>
        simp only [Face.across, hd, hv, if_true, if_false] <;>
        first | exact integrable e | exact (integrable e).neg | exact intervalIntegrable_const
    | entering v =>
      by_cases hv : v ∈ cut <;> simp only [Face.across, hv, if_true, if_false] <;>
        first | exact integrable e | exact intervalIntegrable_const
    | leaving d =>
      by_cases hd : d ∈ cut <;> simp only [Face.across, hd, if_true, if_false] <;>
        first | exact (integrable e).neg | exact intervalIntegrable_const
  convert! IntervalIntegrable.sum Finset.univ (fun e _ => intFace e) using 1
  funext t
  simp only [cutInflow, Finset.sum_apply]

/-- Exact two-panel additivity on every cut holds precisely when the seam stocks agree
cell by cell. Face tables and transfers can differ between panels. -/
theorem seam_balance_iff {k : ℕ} (left : Fin m → Face n) (right : Fin k → Face n)
    (q : Fin m → R) (r : Fin k → R) (start pre post finish : Fin n → R)
    (first : ∀ c, pre c - start c = cellInflow left q c)
    (second : ∀ c, finish c - post c = cellInflow right r c) :
    (∀ cut, stock cut finish - stock cut start = cutInflow left q cut + cutInflow right r cut) ↔
      pre = post := by
  have h₁ := (cell_balance_iff_cuts left q start pre).1 first
  have h₂ := (cell_balance_iff_cuts right r post finish).1 second
  constructor
  · intro cuts
    funext c
    have same := cuts {c}
    rw [← h₁, ← h₂] at same
    simp only [stock, Finset.sum_singleton] at same
    apply sub_eq_zero.mp
    calc
      pre c - post c = (pre c - start c + (finish c - post c)) - (finish c - start c) := by abel
      _ = 0 := by rw [← same, sub_self]
  · rintro rfl cut
    rw [← h₁, ← h₂]
    abel

/-- The complete internal segment table of the existing five-cell periodic patch. -/
def patchFaces (e : Controls.Edge) : Face 5 :=
  .internal (Controls.segment e).depart (Controls.segment e).arrive

private theorem cellInflow_scale (faces : Fin m → Face n) (q : Fin m → ℝ) (c : Fin n) (v : ℝ) :
    cellInflow faces (fun e => v * q e) c = v * cellInflow faces q c := by
  unfold cellInflow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases faces e <;> simp [Face.atCell, mul_ite, mul_sub]

/-- A positive physical duration normalizes each signed cut transfer to its submitted amount. -/
theorem cubic_cut_integral (faces : Fin m → Face n) (q : Fin m → ℝ) (cut : Finset (Fin n))
    {duration : ℝ} (hd : 0 < duration) :
    (∫ t in (0 : ℝ)..duration, cutInflow faces (fun e => PhaseLift.rate duration t * q e) cut) =
      cutInflow faces q cut := by
  have scale (v : ℝ) : cutInflow faces (fun e => v * q e) cut = v * cutInflow faces q cut := by
    simp only [← sum_cellInflow, stock, cellInflow_scale, Finset.mul_sum]
  simp only [scale, intervalIntegral.integral_mul_const, PhaseLift.rate_integral hd, one_mul]

/-- The rate used on a periodic patch edge equals its length times the actual departing
outward trace, and the negative of its length times the actual arriving outward trace. -/
theorem periodic_face_rates (placed : Bool) (q : Controls.Ledger ℝ) (sides : Controls.SideValues ℝ)
    (matched : Controls.Matches q sides) (duration t : ℝ) (e : Controls.Edge) (r₁ r₂ : ℝ) :
    let f := Controls.segment e
    let trace c side r := PhaseLift.outwardTrace (Controls.physicalSquare placed c) side
      (PhaseLift.current (Controls.physicalSquare placed c) (Controls.physicalFaces sides c) duration t) r
    Controls.length e * trace f.depart f.axis.departSide r₁ = PhaseLift.rate duration t * q e ∧
      Controls.length e * trace f.arrive f.axis.arriveSide r₂ = -(PhaseLift.rate duration t * q e) := by
  dsimp only
  rw [PhaseLift.current_trace, PhaseLift.current_trace]
  constructor
  · rw [matched.depart e, mul_left_comm]
    cases (Controls.segment e).axis <;> rfl
  · rw [matched.arrive e, mul_left_comm]
    cases (Controls.segment e).axis <;> dsimp [Controls.Axis.arriveSide,
      HangingFaceFlux.RepairContract.OldOptimum.Side.normal, Controls.physicalFaces] <;> ring

private theorem patch_cell_balance (placed : Bool) (q : Controls.Ledger ℝ) (sides : Controls.SideValues ℝ)
    (matched : Controls.Matches q sides) (a b : Controls.Cell → ℝ)
    (balance : ∀ c, b c - a c = -(Controls.physicalSquare placed c).side * (Controls.physicalFaces sides c).net)
    (c : Controls.Cell) : b c - a c = cellInflow patchFaces q c := by
  change b c - a c = Controls.balance q c
  rw [balance c, matched.balance_eq_net, Controls.physicalSquare_side]
  rfl

/-- Signed segment totals are bound to both whole-side traces by length. For every cut and
every time on the common cubic clock, the derivative of the actual integrated densities is
the oriented sum of the instantaneous crossing transfers. -/
theorem periodic_cubic_cut (placed : Bool) (q : Controls.Ledger ℝ) (sides : Controls.SideValues ℝ)
    (matched : Controls.Matches q sides) (a b : Controls.Cell → ℝ)
    (balance : ∀ c, b c - a c = -(Controls.physicalSquare placed c).side * (Controls.physicalFaces sides c).net)
    (duration : ℝ) (cut : Finset Controls.Cell) (t : ℝ) :
    HasDerivAt (fun u => stock cut fun c => ∫ z in (Controls.physicalSquare placed c).cell,
        PhaseLift.density (Controls.physicalSquare placed c) (a c) (b c) duration u z)
      (cutInflow patchFaces (fun e => PhaseLift.rate duration t * q e) cut) t := by
  simp only [PhaseLift.density_mass]
  apply cut_derivative patchFaces (fun u e => PhaseLift.rate duration u * q e)
    (fun c u => phaseMass (a c) (b c) (u / duration)) cut
  intro c _
  have clock : HasDerivAt (fun u => FiniteAction.clock (u / duration)) (PhaseLift.rate duration t) t := by
    apply ((FiniteAction.clock_derivative _).comp t ((hasDerivAt_id t).div_const duration)).congr_deriv
    change FiniteAction.speed (t / duration) * (1 / duration) = _
    rw [PhaseLift.rate, mul_one_div]
  apply (((clock.const_sub 1).mul_const (a c)).add (clock.mul_const (b c))).congr_deriv
  rw [cellInflow_scale, ← patch_cell_balance placed q sides matched a b balance c]
  ring

/-- The stored signed crossing totals equal the change of the physical stock from the
start to the finish of a positive-duration phase, on every cut of the periodic patch. -/
theorem periodic_endpoint_cut (placed : Bool) (q : Controls.Ledger ℝ) (sides : Controls.SideValues ℝ)
    (matched : Controls.Matches q sides) (a b : Controls.Cell → ℝ)
    (balance : ∀ c, b c - a c = -(Controls.physicalSquare placed c).side * (Controls.physicalFaces sides c).net)
    {duration : ℝ} (hd : 0 < duration) (cut : Finset Controls.Cell) :
    let amount t c := ∫ z in (Controls.physicalSquare placed c).cell,
      PhaseLift.density (Controls.physicalSquare placed c) (a c) (b c) duration t z
    stock cut (amount duration) - stock cut (amount 0) = cutInflow patchFaces q cut := by
  dsimp only
  have endpoints (c : Controls.Cell) := PhaseLift.endpoint_masses (Controls.physicalSquare placed c) (a c) (b c) hd
  simp_rw [fun c => (endpoints c).2, fun c => (endpoints c).1]
  exact (cell_balance_iff_cuts patchFaces q a b).1 (patch_cell_balance placed q sides matched a b balance) cut

/-! ## Controls for independent clocks and seam stocks -/

/-- A second scheduling of the same unit transfer on the unit time interval. -/
def delayedRate (t : ℝ) : ℝ := 12 * t ^ 2 * (1 - t)

/-- Cumulative amount for the delayed rate. -/
def delayedClock (t : ℝ) : ℝ := 4 * t ^ 3 - 3 * t ^ 4

private theorem delayed_derivative (t : ℝ) : HasDerivAt delayedClock (delayedRate t) t := by
  apply (((hasDerivAt_pow 3 t).const_mul 4).sub ((hasDerivAt_pow 4 t).const_mul 3)).congr_deriv
  unfold delayedRate
  ring

/-- Both rates are nonnegative, vanish at the endpoints, agree at the midpoint, and
integrate to one on the same unit interval. -/
theorem equal_amount_rates :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ FiniteAction.speed t ∧ 0 ≤ delayedRate t) ∧
      (FiniteAction.speed 0 = 0 ∧ delayedRate 0 = 0) ∧
      (FiniteAction.speed 1 = 0 ∧ delayedRate 1 = 0) ∧
      FiniteAction.speed (1 / 2) = delayedRate (1 / 2) ∧
      (∫ u in (0 : ℝ)..1, FiniteAction.speed u) = 1 ∧ (∫ u in (0 : ℝ)..1, delayedRate u) = 1 := by
  refine ⟨?_, by norm_num [FiniteAction.speed, delayedRate], by norm_num [FiniteAction.speed, delayedRate],
    by norm_num [FiniteAction.speed, delayedRate], ?_, ?_⟩
  · intro t ht
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2),
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) (sub_nonneg.mpr ht.2)⟩
  · simpa only [PhaseLift.rate, div_one] using PhaseLift.rate_integral (by norm_num : (0 : ℝ) < 1)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => delayed_derivative u)
      ((by unfold delayedRate; fun_prop : Continuous delayedRate).intervalIntegrable ..)]
    norm_num [delayedClock]

/-- The half-face rates disagree at every other interior time. -/
theorem interior_rate_agreement {t : ℝ} (inside : t ∈ Ioo 0 1) :
    FiniteAction.speed t = delayedRate t ↔ t = 1 / 2 := by
  have pos : 0 < FiniteAction.speed t :=
    mul_pos (mul_pos (by norm_num) inside.1) (sub_pos.mpr inside.2)
  have scale : delayedRate t = FiniteAction.speed t * (2 * t) := by
    unfold delayedRate FiniteAction.speed
    ring
  rw [scale]
  constructor
  · intro h
    have same : FiniteAction.speed t * 1 = FiniteAction.speed t * (2 * t) := by simpa only [mul_one]
    linarith only [mul_left_cancel₀ pos.ne' same]
  · rintro rfl
    norm_num

/-- Subtract the receiver's inflow from the donor's outflow. During every strict prefix
of the phase their combined stock has lost exactly the indicated positive amount. -/
theorem strict_prefix_loss {t : ℝ} (inside : t ∈ Ioo 0 1) :
    let loss := ∫ u in (0 : ℝ)..t, FiniteAction.speed u - delayedRate u
    loss = 3 * t ^ 2 * (1 - t) ^ 2 ∧ 0 < loss := by
  have continuousRate : Continuous (fun u => FiniteAction.speed u - delayedRate u) := by
    unfold FiniteAction.speed delayedRate
    fun_prop
  dsimp only
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => (FiniteAction.clock_derivative u).sub (delayed_derivative u)) (continuousRate.intervalIntegrable ..)]
  have value : FiniteAction.clock t - delayedClock t - (FiniteAction.clock 0 - delayedClock 0) =
      3 * t ^ 2 * (1 - t) ^ 2 := by unfold FiniteAction.clock delayedClock; ring
  have positive : 0 < 3 * t ^ 2 * (1 - t) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos inside.1)) (sq_pos_of_pos (sub_pos.mpr inside.2))
  exact ⟨value, value.symm ▸ positive⟩

/-- Labelled donor and receiver stocks when the two half-faces use independent clocks. -/
def splitClockStock (t : ℝ) : Fin 2 → ℝ := ![2 - FiniteAction.clock t, 1 + delayedClock t]

/-- Each cell obeys its own half-face law and stays wet. The total stock still has a
strict interior deficit, with value three at both endpoints. -/
theorem wet_stock_leak {t : ℝ} (inside : t ∈ Icc 0 1) :
    HasDerivAt (fun u => splitClockStock u 0) (-FiniteAction.speed t) t ∧
      HasDerivAt (fun u => splitClockStock u 1) (delayedRate t) t ∧
      (∀ c, 1 ≤ splitClockStock t c) ∧
      stock Finset.univ (splitClockStock t) = 3 - 3 * t ^ 2 * (1 - t) ^ 2 := by
  refine ⟨(FiniteAction.clock_derivative t).const_sub 2, (delayed_derivative t).const_add 1, ?_, ?_⟩
  · have upper := FiniteAction.clock_increasing.monotoneOn inside (show (1 : ℝ) ∈ Icc 0 1 by norm_num) inside.2
    rw [FiniteAction.clock_endpoints.2] at upper
    have lower : 0 ≤ delayedClock t := by
      rw [delayedClock, show 4 * t ^ 3 - 3 * t ^ 4 = t ^ 3 * (4 - 3 * t) by ring]
      exact mul_nonneg (pow_nonneg inside.1 _) (by linarith only [inside.2])
    intro c
    fin_cases c
    · change 1 ≤ 2 - FiniteAction.clock t
      linarith only [upper]
    · change 1 ≤ 1 + delayedClock t
      linarith only [lower]
  · simp [stock, Fin.sum_univ_two, splitClockStock, FiniteAction.clock, delayedClock]
    ring

/-- Exchanging two parallel face rates leaves every cut sum unchanged. In particular, the
two profiles above can be interchanged by the receiving cell with no change to its balance. -/
theorem parallel_faces_same_cuts (d a : Fin n) (x y : R) (cut : Finset (Fin n)) :
    cutInflow (fun _ : Fin 2 => Face.internal d a) ![x, y] cut =
      cutInflow (fun _ : Fin 2 => Face.internal d a) ![y, x] cut := by
  simpa only [cutInflow, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    add_comm ((Face.internal d a).across cut x) ((Face.internal d a).across cut y)

/-- Two wet cells are held constant on each of two abutting phases. -/
def seamStock (t : ℝ) (c : Fin 2) : ℝ :=
  if t < 0 then ![2, 1] c else ![1, 2] c

/-- Zero rates suffice on each open phase, and total stock is three through the seam.
Both labelled stock paths jump there. -/
theorem aggregate_seam_hides_jump :
    (∀ t, stock Finset.univ (seamStock t) = 3) ∧
      (∀ t c, 0 < seamStock t c) ∧
      (∀ t ≠ 0, ∀ c, HasDerivAt (fun u => seamStock u c) 0 t) ∧
      ∀ c, ¬ ContinuousAt (fun u => seamStock u c) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    by_cases h : t < 0 <;> norm_num [stock, Fin.sum_univ_two, seamStock, h]
  · intro t c
    by_cases h : t < 0 <;> fin_cases c <;> norm_num [seamStock, h]
  · intro t ht c
    rcases lt_or_gt_of_ne ht with left | right
    · apply (hasDerivAt_const t (![2, 1] c : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds left] with u hu
      exact if_pos hu
    · apply (hasDerivAt_const t (![1, 2] c : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds right] with u hu
      exact if_neg (not_lt.mpr (le_of_lt hu))
  · intro c cont
    have fromLeft : Filter.Tendsto (fun u => seamStock u c) (𝓝[<] 0) (𝓝 (![2, 1] c : ℝ)) := by
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (if_pos hu).symm
    have jump : (![2, 1] c : ℝ) ≠ ![1, 2] c := by fin_cases c <;> norm_num
    apply jump
    simpa [seamStock] using tendsto_nhds_unique fromLeft (cont.continuousWithinAt (s := Iio 0))

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseNetwork
