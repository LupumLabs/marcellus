import Navier.ObservationCertificates.ResidualMemory
import Navier.ObservationCertificates.SamplingCalendar
import Mathlib.Logic.Equiv.Bool
import Mathlib.Data.Nat.Dist

/-! Exact obstructions to summarizing a stationary sampling calendar by its closed
variance or by a fixed window of future cross-covariance probes. -/

open scoped BigOperators

namespace Navier.ObservationCertificates.SamplingCalendar.Controls

open StationaryKernel ResidualMemory ProjectedRate

noncomputable section

/-- The newest sign is at coordinate zero and the oldest sign is at coordinate `m`. -/
abbrev Register (m : ℕ) := Fin (m + 1) → Bool

private def push {m : ℕ} (x : Register m) (b : Bool) : Register m :=
  Fin.cons b fun i => x i.castSucc

private def restore {m : ℕ} (y : Register m) (b : Bool) : Register m :=
  Fin.snoc (Fin.tail y) b

/-- Accounting for the discarded bit makes the shift a permutation. -/
private def shiftEquiv (m : ℕ) : Register m × Bool ≃ Register m × Bool where
  toFun p := (push p.1 p.2, p.1 (Fin.last m))
  invFun p := (restore p.1 p.2, p.1 0)
  left_inv p := by
    apply Prod.ext
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [push, restore]
    · simp [push]
  right_inv p := by
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [push, restore, Fin.tail]
    · simp [restore]

private def registerTransition {m : ℕ} (x y : Register m) : ℝ :=
  ∑ b : Bool, if push x b = y then 1 / 2 else 0

private theorem registerRow {m : ℕ} (x : Register m) (f : Register m → ℝ) :
    (∑ y, registerTransition x y * f y) = (f (push x false) + f (push x true)) / 2 := by
  classical
  simp only [registerTransition, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp
  ring

private theorem registerColumn {m : ℕ} (y : Register m) :
    (∑ x, registerTransition x y) = 1 := by
  classical
  unfold registerTransition
  calc
    _ = ∑ p : Register m × Bool, if push p.1 p.2 = y then (1 / 2 : ℝ) else 0 :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ p : Register m × Bool, if p.1 = y then (1 / 2 : ℝ) else 0 :=
      Fintype.sum_equiv (shiftEquiv m) _ _ fun _ => rfl
    _ = 1 := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

/-- The kernel shifts in a fair sign each step. The law is uniform over all registers. -/
def registerKernel (m : ℕ) : StationaryKernel (Register m) where
  transition := registerTransition
  weight _ := (Fintype.card (Register m) : ℝ)⁻¹
  transition_nonneg x y := Finset.sum_nonneg fun b _ => by split <;> norm_num
  weight_nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  row_sum x := by simpa using registerRow x (fun _ => 1)
  weight_sum := by
    simp
  stationary y := by rw [← Finset.mul_sum, registerColumn, mul_one]

private theorem registerAction {m : ℕ} (f : Register m → ℝ) (x : Register m) :
    action (registerKernel m) f x = (f (push x false) + f (push x true)) / 2 :=
  registerRow x f

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

private theorem sign_square (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private def flipBit {m : ℕ} (i : Fin (m + 1)) : Register m ≃ Register m :=
  Equiv.piCongrRight fun j => if j = i then Equiv.boolNot else Equiv.refl Bool

private theorem flipBit_self {m : ℕ} (i : Fin (m + 1)) (x : Register m) :
    flipBit i x i = !x i := by simp [flipBit, Equiv.boolNot]

private theorem flipBit_ne {m : ℕ} {i j : Fin (m + 1)} (h : j ≠ i) (x : Register m) :
    flipBit i x j = x j := by simp [flipBit, h]

private theorem average_zero_of_flip {m : ℕ} (i : Fin (m + 1)) (f : Register m → ℝ)
    (h : ∀ x, f x = -f (flipBit i x)) : (registerKernel m).average f = 0 := by
  have hf := Fintype.sum_equiv (flipBit i) f (fun x => -f x) h
  rw [Finset.sum_neg_distrib] at hf
  have hz : ∑ x, f x = 0 := by linarith only [hf]
  change (∑ x, (Fintype.card (Register m) : ℝ)⁻¹ * f x) = 0
  rw [← Finset.mul_sum, hz, mul_zero]

private def coord {m : ℕ} (i : Fin (m + 1)) : Register m → ℝ :=
  fun x => sign (x i)

private theorem average_coord {m : ℕ} (i : Fin (m + 1)) :
    (registerKernel m).average (coord i) = 0 :=
  average_zero_of_flip i (coord i) fun x => by simp [coord, flipBit_self, sign_not]

private theorem pairing_coord {m : ℕ} (i j : Fin (m + 1)) :
    pairing (registerKernel m) (coord i) (coord j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [pairing, coord, sign_square, average, (registerKernel m).weight_sum]
  · rw [if_neg h, pairing]
    exact average_zero_of_flip i _ fun x => by
      simp [coord, flipBit_self, flipBit_ne (Ne.symm h), sign_not]

private theorem action_coord_zero (m : ℕ) :
    action (registerKernel m) (coord 0) = 0 := by
  funext x
  norm_num [registerAction, coord, push, sign]

private theorem action_coord_succ {m : ℕ} (i : Fin m) :
    action (registerKernel m) (coord i.succ) = coord i.castSucc := by
  funext x
  simp [registerAction, coord, push]

private theorem action_add' {m : ℕ} (f g : Register m → ℝ) :
    action (registerKernel m) (f + g) = action (registerKernel m) f + action (registerKernel m) g := by
  funext x
  simp only [registerAction, Pi.add_apply]
  ring

private theorem action_zero' {m : ℕ} : action (registerKernel m) 0 = 0 := by
  funext x
  simp [registerAction]

private theorem power_coord {m : ℕ} (k : ℕ) (i : Fin (m + 1)) :
    power (registerKernel m) k (coord i) =
      if h : k ≤ i.val then coord ⟨i.val - k, by omega⟩ else 0 := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    rw [power, ih]
    by_cases hk : k < i.val
    · rw [dif_pos hk.le, dif_pos (by omega)]
      let j : Fin m := ⟨i.val - (k + 1), by omega⟩
      have hs : (⟨i.val - k, by omega⟩ : Fin (m + 1)) = j.succ := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [hs, action_coord_succ j]
      rfl
    · rw [dif_neg (show ¬ k + 1 ≤ i.val by omega)]
      by_cases he : k = i.val
      · rw [dif_pos he.le]
        have hz : (⟨i.val - k, by omega⟩ : Fin (m + 1)) = 0 := by
          apply Fin.ext
          simp [he]
        rw [hz, action_coord_zero]
      · rw [dif_neg (by omega), action_zero']

private theorem power_add' {m : ℕ} (k : ℕ) (f g : Register m → ℝ) :
    power (registerKernel m) k (f + g) = power (registerKernel m) k f + power (registerKernel m) k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power, ih, action_add', power, power]

/-- The MA(`m`) readout is the sum of the newest and oldest signs. -/
def maReadout (m : ℕ) : Register m → ℝ := coord 0 + coord (Fin.last m)

theorem maReadout_centered (m : ℕ) : (registerKernel m).average (maReadout m) = 0 := by
  simp only [maReadout, average, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  change (registerKernel m).average (coord 0) +
    (registerKernel m).average (coord (Fin.last m)) = 0
  rw [average_coord, average_coord, add_zero]

/-- The moving average has variance two, covariance one at lag `m`, and zero at
every other positive lag. -/
theorem maCovariance (m : ℕ) (hm : 0 < m) (k : ℕ) :
    covariance (registerKernel m) (maReadout m) k =
      if k = 0 then 2 else if k = m then 1 else 0 := by
  rw [covariance_eq_pairing_of_centered _ _ (maReadout_centered m), maReadout,
    power_add', power_coord, power_coord]
  simp only [Fin.val_zero, Fin.val_last]
  have hm0 : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.le_refl, Nat.zero_le, dite_true, Nat.sub_zero]
    change pairing (registerKernel m) (coord 0 + coord (Fin.last m))
      (coord 0 + coord (Fin.last m)) = 2
    calc
      _ = pairing (registerKernel m) (coord 0) (coord 0) +
          pairing (registerKernel m) (coord 0) (coord (Fin.last m)) +
          (pairing (registerKernel m) (coord (Fin.last m)) (coord 0) +
          pairing (registerKernel m) (coord (Fin.last m)) (coord (Fin.last m))) := by
            simp only [pairing, average, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
            ring
      _ = _ := by norm_num [pairing_coord, hm0, hm0.symm]
  · rw [dif_neg (by omega), if_neg hk, zero_add]
    by_cases hl : k ≤ m
    · rw [dif_pos hl]
      let j : Fin (m + 1) := ⟨m - k, by omega⟩
      change pairing (registerKernel m) (coord 0 + coord (Fin.last m)) (coord j) = _
      have hjm : Fin.last m ≠ j := by
        intro h
        have := congrArg Fin.val h
        dsimp [j] at this
        omega
      have hj0 : (0 : Fin (m + 1)) = j ↔ k = m := by
        constructor
        · intro h
          have := congrArg Fin.val h
          dsimp [j] at this
          omega
        · intro h
          apply Fin.ext
          simp [j, h]
      calc
        _ = pairing (registerKernel m) (coord 0) (coord j) +
            pairing (registerKernel m) (coord (Fin.last m)) (coord j) := by
              simp only [pairing, average, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        _ = _ := by simp [pairing_coord, hjm, hj0]
    · rw [dif_neg hl, if_neg (by omega)]
      simp [pairing, average]


/-- One absolute lag for each unordered pair of list positions. -/
def pairLags : List ℕ → List ℕ
  | [] => []
  | t :: ts => ts.map (fun u => Nat.dist u t) ++ pairLags ts

/-- The variance of the sum of unit-weight samples for a stationary covariance. -/
def closedVariance (c : ℕ → ℝ) (ts : List ℕ) : ℝ :=
  (ts.length : ℝ) * c 0 + 2 * ((pairLags ts).map c).sum

/-- The cross covariance of the observed sum and the sample at `u`. -/
def crossCovariance (c : ℕ → ℝ) (ts : List ℕ) (u : ℕ) : ℝ :=
  (ts.map fun t => c (Nat.dist t u)).sum

private theorem closedVariance_cons (c : ℕ → ℝ) (t : ℕ) (ts : List ℕ) :
    closedVariance c (t :: ts) = c 0 + 2 * crossCovariance c ts t + closedVariance c ts := by
  simp only [closedVariance, pairLags, crossCovariance, List.length_cons, Nat.cast_add,
    Nat.cast_one, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  ring

/-- The diagonal plus the two copies of each off-diagonal term give the full covariance sum. -/
theorem closedVariance_eq_doubleSum (c : ℕ → ℝ) (ts : List ℕ) :
    closedVariance c ts = (ts.map (crossCovariance c ts)).sum := by
  induction ts with
  | nil => simp [closedVariance, pairLags]
  | cons t ts ih =>
    rw [closedVariance_cons, ih, List.map_cons, List.sum_cons]
    have hc (u : ℕ) : crossCovariance c (t :: ts) u =
        c (Nat.dist u t) + crossCovariance c ts u := by
      simp [crossCovariance, Nat.dist_comm t u]
    have h : (ts.map (crossCovariance c (t :: ts))).sum =
        crossCovariance c ts t + (ts.map (crossCovariance c ts)).sum := by
      change (ts.map (fun u => crossCovariance c (t :: ts) u)).sum = _
      simp_rw [hc, List.sum_map_add]
      rfl
    rw [h]
    simp only [crossCovariance, List.map_cons, List.sum_cons, Nat.dist_eq_zero rfl]
    ring

/-- Dilate one homometric pair to remove lag one, then translate the left calendar
one tick forward. Both calendars end before cursor 36. -/
def homometricLeft : List ℕ := [1, 3, 9, 21, 25, 35]

def homometricRight : List ℕ := [0, 2, 16, 22, 26, 34]

theorem homometric_distinct_chronological :
    homometricLeft ≠ homometricRight ∧ homometricLeft.Pairwise (· < ·) ∧
    homometricRight.Pairwise (· < ·) := by
  decide

theorem homometric_pairLags : (pairLags homometricLeft).Perm (pairLags homometricRight) := by
  decide

theorem homometric_closedVariance (c : ℕ → ℝ) :
    closedVariance c homometricLeft = closedVariance c homometricRight := by
  unfold closedVariance
  rw [(homometric_pairLags.map c).sum_eq]
  rfl

/-- Calendar variance on the exact finite MA source. -/
def maCalendarVariance (m : ℕ) : List ℕ → ℝ :=
  closedVariance (covariance (registerKernel m) (maReadout m))

/-- At the common elapsed horizon 36 both closed variances are twelve. Sampling
the same next time yields sixteen for the left calendar and fourteen for the right. -/
theorem homometric_next_sample :
    (∀ t ∈ homometricLeft, t < 36) ∧ (∀ t ∈ homometricRight, t < 36) ∧
    maCalendarVariance 1 homometricLeft = 12 ∧ maCalendarVariance 1 homometricRight = 12 ∧
    maCalendarVariance 1 (homometricLeft ++ [36]) = 16 ∧
    maCalendarVariance 1 (homometricRight ++ [36]) = 14 := by
  norm_num [homometricLeft, homometricRight, maCalendarVariance, closedVariance, pairLags,
    Nat.dist, maCovariance 1 (by decide)]

private def sharedSamples (width : ℕ) : List ℕ := List.range' 2 (width + 1)

/-- The two calendars differ only in their first observation. Their common cursor
is `width + 3`. -/
def delayedLeft (width : ℕ) : List ℕ := 0 :: sharedSamples width

def delayedRight (width : ℕ) : List ℕ := 1 :: sharedSamples width

private theorem sharedSamples_bounds {width t : ℕ} (h : t ∈ sharedSamples width) :
    2 ≤ t ∧ t < width + 3 := by
  have := List.mem_range'_1.mp h
  omega

theorem delayed_chronological (width : ℕ) :
    (delayedLeft width).Pairwise (· < ·) ∧ (delayedRight width).Pairwise (· < ·) := by
  have hshared : (sharedSamples width).Pairwise (· < ·) := List.pairwise_lt_range'
  exact ⟨List.pairwise_cons.mpr ⟨fun _ ht => by have := sharedSamples_bounds ht; omega, hshared⟩,
    List.pairwise_cons.mpr ⟨fun _ ht => by have := sharedSamples_bounds ht; omega, hshared⟩⟩

theorem delayed_common_suffix (width : ℕ) :
    (∀ t ∈ delayedLeft width, t < width + 3) ∧ (∀ t ∈ delayedRight width, t < width + 3) ∧
    (delayedLeft width).filter (fun t => decide (width + 3 - width ≤ t)) =
      (delayedRight width).filter (fun t => decide (width + 3 - width ≤ t)) ∧
    (delayedLeft width).drop ((delayedLeft width).length - width) =
      (delayedRight width).drop ((delayedRight width).length - width) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · exact (sharedSamples_bounds ht).2
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · exact (sharedSamples_bounds ht).2
  · rw [show width + 3 - width = 3 by omega]
    simp [delayedLeft, delayedRight]
  · have h : (sharedSamples width).length = width + 1 := by simp [sharedSamples]
    have hd : width + 1 + 1 - width = 2 := by omega
    simp [delayedLeft, delayedRight, h, hd]

private theorem maCovariance_zero_of_bounds {m t u : ℕ} (hm : 0 < m)
    (h : t < u) (hu : u < t + m) :
    covariance (registerKernel m) (maReadout m) (Nat.dist t u) = 0 := by
  rw [Nat.dist_eq_sub_of_le h.le, maCovariance m hm, if_neg (by omega), if_neg (by omega)]

private theorem crossCovariance_zero_of_bounds {m t : ℕ} (hm : 0 < m) (ts : List ℕ)
    (hts : ∀ u ∈ ts, t < u ∧ u < t + m) :
    crossCovariance (covariance (registerKernel m) (maReadout m)) ts t = 0 := by
  unfold crossCovariance
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  have hb := hts u hu
  rw [Nat.dist_comm u t, maCovariance_zero_of_bounds hm hb.1 hb.2]

/-- The complete prefix of cross-covariance probes agrees up to the same fixed depth. -/
theorem delayed_probe_value_agrees (width depth offset : ℕ) (h : offset < depth) :
    let m := width + 3 + depth
    let c := covariance (registerKernel m) (maReadout m)
    crossCovariance c (delayedLeft width) (width + 3 + offset) =
      crossCovariance c (delayedRight width) (width + 3 + offset) := by
  dsimp only
  unfold delayedLeft delayedRight crossCovariance
  simp only [List.map_cons, List.sum_cons]
  rw [maCovariance_zero_of_bounds (by omega) (by omega) (by omega),
    maCovariance_zero_of_bounds (by omega) (by omega) (by omega)]

/-- Any common continuation inside the first `depth` ticks gives the same variance.
The empty continuation gives equality of the already closed variances. -/
theorem delayed_prefix_agrees (width depth : ℕ) (future : List ℕ)
    (hfuture : ∀ t ∈ future, width + 3 ≤ t ∧ t < width + 3 + depth) :
    maCalendarVariance (width + 3 + depth) (delayedLeft width ++ future) =
      maCalendarVariance (width + 3 + depth) (delayedRight width ++ future) := by
  unfold delayedLeft delayedRight maCalendarVariance
  rw [List.cons_append, List.cons_append, closedVariance_cons, closedVariance_cons]
  have htail : ∀ t ∈ sharedSamples width ++ future, 2 ≤ t ∧ t < width + 3 + depth := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · have := sharedSamples_bounds ht
      omega
    · have := hfuture t ht
      omega
  have hcross (t : ℕ) (ht : t < 2) := crossCovariance_zero_of_bounds
    (m := width + 3 + depth) (t := t) (by omega) (sharedSamples width ++ future) fun u hu => by
      have := htail u hu
      omega
  rw [hcross 0 (by decide), hcross 1 (by decide)]

/-- The first excluded tick can separate the equal summaries by exactly two. -/
theorem delayed_probe_separates (width depth : ℕ) :
    maCalendarVariance (width + 3 + depth) (delayedLeft width ++ [width + 3 + depth]) =
      maCalendarVariance (width + 3 + depth) (delayedRight width ++ [width + 3 + depth]) + 2 := by
  let m := width + 3 + depth
  have hm : 0 < m := by omega
  change maCalendarVariance m (delayedLeft width ++ [m]) =
    maCalendarVariance m (delayedRight width ++ [m]) + 2
  unfold delayedLeft delayedRight maCalendarVariance
  rw [List.cons_append, List.cons_append, closedVariance_cons, closedVariance_cons]
  have happend (t : ℕ) : crossCovariance (covariance (registerKernel m) (maReadout m))
      (sharedSamples width ++ [m]) t =
      crossCovariance (covariance (registerKernel m) (maReadout m)) (sharedSamples width) t +
        covariance (registerKernel m) (maReadout m) (Nat.dist m t) := by
    simp [crossCovariance]
  have hcross (t : ℕ) (ht : t < 2) :=
    crossCovariance_zero_of_bounds hm (t := t) (sharedSamples width) fun u hu => by
      have := sharedSamples_bounds hu
      omega
  rw [happend, happend, hcross 0 (by decide), hcross 1 (by decide)]
  rw [Nat.dist_eq_sub_of_le_right (show (0 : ℕ) ≤ m by omega),
    Nat.dist_eq_sub_of_le_right (show (1 : ℕ) ≤ m by omega)]
  simp only [Nat.sub_zero, maCovariance m hm, if_neg (by omega : m ≠ 0), if_true,
    if_neg (by omega : m - 1 ≠ 0), if_neg (by omega : m - 1 ≠ m)]
  ring

/-- Convert chronological absolute sample times to the core's newest-first, unit-weight ages. -/
def atCursor (cursor : ℕ) (ts : List ℕ) : Calendar ℝ :=
  ts.reverse.map fun t => (cursor - t, 1)

private theorem weightedSum_unit_map (ageOf : ℕ → ℕ) (ts : List ℕ) (f : ℕ → ℝ) :
    weightedSum (ts.map fun t => (ageOf t, 1)) f = (ts.map fun t => f (ageOf t)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [weightedSum, ih]

private theorem weightedSum_atCursor (cursor : ℕ) (ts : List ℕ) (f : ℕ → ℝ) :
    weightedSum (atCursor cursor ts) f = (ts.map fun t => f (cursor - t)).sum := by
  rw [atCursor, weightedSum_unit_map, List.map_reverse, List.sum_reverse]

theorem quadratic_atCursor (c : ℕ → ℝ) (cursor : ℕ) (ts : List ℕ)
    (hts : ∀ t ∈ ts, t ≤ cursor) :
    quadratic c (atCursor cursor ts) = closedVariance c ts := by
  rw [quadratic, weightedSum_atCursor, closedVariance_eq_doubleSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [weightedSum_atCursor, crossCovariance]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  congr 1
  have ht' := hts t ht
  have hu' := hts u hu
  unfold Nat.dist
  omega

theorem signature_atCursor (c : ℕ → ℝ) (cursor : ℕ) (ts : List ℕ)
    (hts : ∀ t ∈ ts, t ≤ cursor) (k : ℕ) :
    signature c (atCursor cursor ts) k = crossCovariance c ts (cursor + k) := by
  rw [signature, weightedSum_atCursor, crossCovariance]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have ht' := hts t ht
  rw [Nat.dist_eq_sub_of_le (by omega)]
  congr 1
  omega

theorem observe_atCursor (cursor : ℕ) (ts : List ℕ) (hts : ∀ t ∈ ts, t ≤ cursor) (k : ℕ) :
    observe (atCursor cursor ts) (k, 1) = atCursor (cursor + k) (ts ++ [cursor + k]) := by
  simp only [observe, atCursor, List.reverse_append, List.reverse_singleton, List.cons_append,
    List.nil_append, List.map_cons, List.map_map, age, Nat.sub_self]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht' := hts t (List.mem_reverse.mp ht)
  simp only [Function.comp_def, Prod.mk.injEq, and_true]
  omega

theorem quadratic_observe_atCursor (c : ℕ → ℝ) (cursor : ℕ) (ts : List ℕ)
    (hts : ∀ t ∈ ts, t ≤ cursor) (k : ℕ) :
    quadratic c (observe (atCursor cursor ts) (k, 1)) = closedVariance c (ts ++ [cursor + k]) := by
  rw [observe_atCursor cursor ts hts, quadratic_atCursor]
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact (hts t ht).trans (Nat.le_add_right cursor k)
  · exact (List.mem_singleton.mp ht).le

/-- At the shared cursor the weighted core gives equal completed quadratics and
distinguishes the calendars with a unit observation at offset zero. -/
theorem homometric_weighted :
    let c := covariance (registerKernel 1) (maReadout 1)
    let p := atCursor 36 homometricLeft
    let q := atCursor 36 homometricRight
    quadratic c p = 12 ∧ quadratic c q = 12 ∧
      quadratic c (observe p (0, 1)) = 16 ∧ quadratic c (observe q (0, 1)) = 14 ∧
      ¬ ContinuationEq c p q := by
  dsimp only
  obtain ⟨hl, hr, hvl, hvr, hel, her⟩ := homometric_next_sample
  let c := covariance (registerKernel 1) (maReadout 1)
  have hl' : ∀ t ∈ homometricLeft, t ≤ 36 := fun t ht => (hl t ht).le
  have hr' : ∀ t ∈ homometricRight, t ≤ 36 := fun t ht => (hr t ht).le
  have hel' := (quadratic_observe_atCursor c 36 homometricLeft hl' 0).trans hel
  have her' := (quadratic_observe_atCursor c 36 homometricRight hr' 0).trans her
  refine ⟨(quadratic_atCursor c 36 homometricLeft hl').trans hvl,
    (quadratic_atCursor c 36 homometricRight hr').trans hvr, hel', her', ?_⟩
  intro h
  have he : (16 : ℝ) = 14 := hel'.symm.trans ((h [(0, 1)]).trans her')
  norm_num at he

/-- Arbitrary fixed-depth probes on the weighted core can all agree even when its
continuation-equivalence test fails at the first excluded offset. -/
theorem delayed_weighted (width depth : ℕ) :
    let cursor := width + 3
    let c := covariance (registerKernel (cursor + depth)) (maReadout (cursor + depth))
    let p := atCursor cursor (delayedLeft width)
    let q := atCursor cursor (delayedRight width)
    quadratic c p = quadratic c q ∧
      (∀ k < depth, signature c p k = signature c q k) ∧
      signature c p depth = signature c q depth + 1 ∧
      quadratic c (observe p (depth, 1)) = quadratic c (observe q (depth, 1)) + 2 ∧
      ¬ ContinuationEq c p q := by
  dsimp only
  let cursor := width + 3
  let c := covariance (registerKernel (cursor + depth)) (maReadout (cursor + depth))
  have hl : ∀ t ∈ delayedLeft width, t ≤ cursor :=
    fun t ht => ((delayed_common_suffix width).1 t ht).le
  have hr : ∀ t ∈ delayedRight width, t ≤ cursor :=
    fun t ht => ((delayed_common_suffix width).2.1 t ht).le
  let p := atCursor cursor (delayedLeft width)
  let q := atCursor cursor (delayedRight width)
  have hv : quadratic c p = quadratic c q := by
    dsimp only [p, q]
    rw [quadratic_atCursor c cursor _ hl, quadratic_atCursor c cursor _ hr]
    simpa only [List.append_nil, maCalendarVariance] using
      delayed_prefix_agrees width depth [] (by simp)
  have he : quadratic c (observe p (depth, 1)) = quadratic c (observe q (depth, 1)) + 2 := by
    dsimp only [p, q]
    rw [quadratic_observe_atCursor c cursor _ hl, quadratic_observe_atCursor c cursor _ hr]
    exact delayed_probe_separates width depth
  have hd : signature c p depth = signature c q depth + 1 := by
    have h := he
    rw [quadratic_observe, quadratic_observe, hv] at h
    norm_num at h
    linarith only [h]
  refine ⟨hv, ?_, hd, he, ?_⟩
  · intro k hk
    rw [signature_atCursor c cursor _ hl, signature_atCursor c cursor _ hr]
    exact delayed_probe_value_agrees width depth k hk
  · intro h
    have hs := ((continuationEq_iff c p q).mp h).2 depth
    linarith only [hs, hd]

/-- A sample older than the MA(1) memory contributes only to the completed quadratic. -/
theorem ma1_same_signature_distinct_quadratic :
    let c := covariance (registerKernel 1) (maReadout 1)
    (∀ k, signature c [(2, 1)] k = signature c [] k) ∧
      quadratic c [(2, 1)] = 2 ∧ quadratic c [] = 0 := by
  dsimp only
  refine ⟨?_, ?_, rfl⟩
  · intro k
    have h1 : 2 + k ≠ 1 := by omega
    simp [signature, weightedSum, maCovariance 1 (by decide), h1]
  · norm_num [quadratic, weightedSum, maCovariance 1 (by decide)]

end

end Navier.ObservationCertificates.SamplingCalendar.Controls

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.maCovariance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.maCovariance

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.homometric_closedVariance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.homometric_closedVariance

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.homometric_next_sample'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.homometric_next_sample

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.delayed_prefix_agrees'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.delayed_prefix_agrees

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.delayed_probe_separates'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.delayed_probe_separates

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.homometric_weighted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.homometric_weighted

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.delayed_weighted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.delayed_weighted

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.Controls.ma1_same_signature_distinct_quadratic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.Controls.ma1_same_signature_distinct_quadratic
