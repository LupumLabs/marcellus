import Navier.Channel3.Certificate.WallOperators

/-! Counted wall energy bounds and the centered positive-operator estimate. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.WallGap

open WallOperators
open FaceTable CenteredCoordinates
noncomputable section

def lineSquared {n : Nat} (q : Fin n → ℝ) : ℝ := ∑ i, q i ^ 2

def endpointEnergy {n : Nat} (q : Fin n → ℝ) : ℝ :=
  ∑ i, ((if i.val = 0 then q i ^ 2 else 0) + (if i.val + 1 = n then q i ^ 2 else 0))

def edgeEnergy {n : Nat} (q : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (n - 1), (q ⟨j.val + 1, by have := j.isLt; omega⟩ - q ⟨j.val, by have := j.isLt; omega⟩) ^ 2

def lineEnergy {n : Nat} (tangent : Bool) (q : Fin n → ℝ) : ℝ :=
  edgeEnergy q + (if tangent then 2 else 1) * endpointEnergy q

theorem before_zero {n : Nat} (q : Fin (n + 1) → ℝ) : before q 0 = 0 := by simp only [before, Fin.val_zero, lt_self_iff_false, ↓reduceDIte]
theorem after_last {n : Nat} (q : Fin (n + 1) → ℝ) : after q (Fin.last n) = 0 := by simp only [after, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

theorem before_succ {n : Nat} (q : Fin (n + 1) → ℝ) (i : Fin n) : before q i.succ = q i.castSucc := by
  simp only [before, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
  congr 1

theorem after_castSucc {n : Nat} (q : Fin (n + 1) → ℝ) (i : Fin n) : after q i.castSucc = q i.succ := by
  have bound : i.val + 1 < n + 1 := by omega
  simp only [after, Fin.val_castSucc, bound, ↓reduceDIte]
  congr 1

theorem endpoint_succ {n : Nat} (q : Fin (n + 1) → ℝ) : endpointEnergy q = q 0 ^ 2 + q (Fin.last n) ^ 2 := by
  have first (i : Fin (n + 1)) : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
  have last (i : Fin (n + 1)) : i.val + 1 = n + 1 ↔ i = Fin.last n := by
    rw [Fin.ext_iff]
    simp only [Fin.val_last]
    omega
  simp only [endpointEnergy, sum_add_distrib, first, last, sum_ite_eq', mem_univ, ite_true]

theorem line_work {n : Nat} (tangent : Bool) (q : Fin n → ℝ) :
    (∑ i, q i * lineSecond tangent q i) = lineEnergy tangent q := by
  cases n with
  | zero => simp [lineEnergy, edgeEnergy, endpointEnergy]
  | succ n =>
    have before_sum : (∑ i, q i * before q i) = ∑ i : Fin n, q i.succ * q i.castSucc := by
      rw [Fin.sum_univ_succ]
      simp only [before_zero, before_succ, mul_zero, zero_add]
    have after_sum : (∑ i, q i * after q i) = ∑ i : Fin n, q i.castSucc * q i.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [after_last, after_castSucc, mul_zero, add_zero]
    have left := Fin.sum_univ_succ (fun i => q i ^ 2)
    have right := Fin.sum_univ_castSucc (fun i => q i ^ 2)
    have edges : edgeEnergy q = (∑ i : Fin n, q i.succ ^ 2) + (∑ i : Fin n, q i.castSucc ^ 2) -
        2 * ∑ i : Fin n, q i.succ * q i.castSucc := by
      change (∑ i : Fin n, (q i.succ - q i.castSucc) ^ 2) = _
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
      ring
    have first (i : Fin (n + 1)) : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
    have last (i : Fin (n + 1)) : i.val + 1 = n + 1 ↔ i = Fin.last n := by rw [Fin.ext_iff]; simp only [Fin.val_last]; omega
    have product (i : Fin (n + 1)) : q i * (2 * q i) = 2 * q i ^ 2 := by ring
    have self (i : Fin (n + 1)) : q i * q i = q i ^ 2 := by ring
    cases tangent <;>
      simp only [lineSecond, lineEnergy, Bool.false_eq_true, false_and, true_and,
        ↓reduceIte, add_zero, mul_sub, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_sub_distrib,
        first, last, sum_ite_eq', mem_univ, product, self, ← mul_sum, one_mul, endpoint_succ]
    all_goals simp only [before_sum, after_sum, mul_comm] at *
    all_goals linarith

theorem line_upper {n : Nat} (tangent : Bool) (q : Fin n → ℝ) : lineEnergy tangent q ≤ 4 * lineSquared q := by
  cases n with
  | zero => simp [lineEnergy, lineSquared, edgeEnergy, endpointEnergy]
  | succ n =>
    have left := Fin.sum_univ_succ (fun i => q i ^ 2)
    have right := Fin.sum_univ_castSucc (fun i => q i ^ 2)
    have young : edgeEnergy q ≤ 2 * ((∑ i : Fin n, q i.succ ^ 2) + ∑ i : Fin n, q i.castSucc ^ 2) := by
      change (∑ i : Fin n, (q i.succ - q i.castSucc) ^ 2) ≤ _
      calc
        _ ≤ ∑ i : Fin n, 2 * (q i.succ ^ 2 + q i.castSucc ^ 2) :=
          sum_le_sum (fun i _ => by nlinarith [sq_nonneg (q i.succ + q i.castSucc)])
        _ = _ := by rw [← mul_sum, sum_add_distrib]
    have endpoint_nonnegative : 0 ≤ q 0 ^ 2 + q (Fin.last n) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    cases tangent <;> simp only [lineEnergy, endpoint_succ, Bool.false_eq_true, ↓reduceIte, one_mul, lineSquared]
    all_goals linarith

def odd {n : Nat} (q : Fin n → ℝ) (i : Fin (n + n)) : ℝ :=
  if i.val < n then q (PathPoincare.reflectIndex n i) else -q (PathPoincare.reflectIndex n i)

theorem odd_left {n : Nat} (q : Fin n → ℝ) (i : Fin n) : odd q (Fin.castAdd n i) = q i := by
  simp only [odd, Fin.val_castAdd, i.isLt, ↓reduceIte, PathPoincare.reflect_left]

theorem odd_right {n : Nat} (q : Fin n → ℝ) (i : Fin n) : odd q (Fin.natAdd n i) = -q (Fin.rev i) := by
  have outside : ¬n + i.val < n := by omega
  simp only [odd, Fin.val_natAdd, outside, ↓reduceIte, PathPoincare.reflect_right]

theorem odd_total {n : Nat} (q : Fin n → ℝ) : ∑ i, odd q i = 0 := by
  rw [PathPoincare.sum_halves]
  simp only [odd_left, odd_right, sum_neg_distrib]
  have reverse := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) q
  change (∑ i, q (Fin.rev i)) = _ at reverse
  rw [reverse, add_neg_cancel]

theorem odd_squared {n : Nat} (q : Fin n → ℝ) : lineSquared (odd q) = 2 * lineSquared q := by
  rw [lineSquared, PathPoincare.sum_halves]
  simp only [odd_left, odd_right, neg_sq]
  have reverse := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun i => q i ^ 2)
  change (∑ i, q (Fin.rev i) ^ 2) = _ at reverse
  rw [reverse]
  simp only [lineSquared]
  ring

theorem rotate_left_inner {n : Nat} (i : Fin n) :
    finRotate ((n + 1) + (n + 1)) (Fin.castAdd (n + 1) i.castSucc) = Fin.castAdd (n + 1) i.succ := by
  apply Fin.ext
  rw [PressureCoordinates.rotate_val]
  simp only [Navier.Channel3.periodicDigit, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ, ↓reduceIte]
  split_ifs <;> have := i.isLt <;> omega

theorem rotate_left_last (n : Nat) :
    finRotate ((n + 1) + (n + 1)) (Fin.castAdd (n + 1) (Fin.last n)) = Fin.natAdd (n + 1) 0 := by
  apply Fin.ext
  rw [PressureCoordinates.rotate_val]
  simp only [Navier.Channel3.periodicDigit, Fin.val_castAdd, Fin.val_last, Fin.val_natAdd, Fin.val_zero, ↓reduceIte]
  split_ifs <;> omega

theorem rotate_right_inner {n : Nat} (i : Fin n) :
    finRotate ((n + 1) + (n + 1)) (Fin.natAdd (n + 1) i.castSucc) = Fin.natAdd (n + 1) i.succ := by
  apply Fin.ext
  rw [PressureCoordinates.rotate_val]
  simp only [Navier.Channel3.periodicDigit, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ, ↓reduceIte]
  split_ifs <;> have := i.isLt <;> omega

theorem rotate_right_last (n : Nat) :
    finRotate ((n + 1) + (n + 1)) (Fin.natAdd (n + 1) (Fin.last n)) = Fin.castAdd (n + 1) 0 := by
  apply Fin.ext
  rw [PressureCoordinates.rotate_val]
  simp only [Navier.Channel3.periodicDigit, Fin.val_natAdd, Fin.val_last, Fin.val_castAdd, Fin.val_zero, ↓reduceIte]
  split_ifs <;> omega

theorem odd_edge_energy {n : Nat} (positive : 0 < n) (q : Fin n → ℝ) :
    (∑ i, (odd q (finRotate (n + n) i) - odd q i) ^ 2) = 2 * lineEnergy true q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [PathPoincare.sum_halves, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [rotate_left_inner, rotate_left_last, rotate_right_inner, rotate_right_last,
    odd_left, odd_right, Fin.rev_zero, Fin.rev_last, Fin.rev_succ, Fin.rev_castSucc]
  have reverse := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m))
    (fun i => (q i.succ - q i.castSucc) ^ 2)
  change (∑ i, (q (Fin.rev i).succ - q (Fin.rev i).castSucc) ^ 2) = _ at reverse
  have reversed : (∑ i : Fin m, (-q (Fin.rev i).castSucc - -q (Fin.rev i).succ) ^ 2) =
      ∑ i : Fin m, (q i.succ - q i.castSucc) ^ 2 := by
    rw [← reverse]
    apply sum_congr rfl
    intro i _
    ring
  rw [reversed]
  simp only [lineEnergy, endpoint_succ, ↓reduceIte]
  change _ = 2 * ((∑ i : Fin m, (q i.succ - q i.castSucc) ^ 2) + 2 * (q 0 ^ 2 + q (Fin.last m) ^ 2))
  ring

theorem tangential_gap {n : Nat} (positive : 0 < n) (q : Fin n → ℝ) :
    (4 / (n : ℝ) ^ 2) * lineSquared q ≤ lineEnergy true q := by
  letI : NeZero (n + n) := ⟨by omega⟩
  have cycle := Navier.Semantics.CyclicPoincare.poincare_of_sum_eq_zero (odd q) (odd_total q)
  rw [odd_edge_energy positive] at cycle
  change (16 / (n + n : Nat) ^ 2) * lineSquared (odd q) ≤ _ at cycle
  rw [odd_squared] at cycle
  have coefficient : (16 / ((n + n : Nat) : ℝ) ^ 2) = 4 / (n : ℝ) ^ 2 := by
    have nonzero : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr positive)
    rw [Nat.cast_add]
    field_simp
    ring
  rw [coefficient] at cycle
  linarith

def primitive (n : Nat) (v : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j.val < i.val then v j else 0

theorem primitive_gradient (n : Nat) (v : Fin (n - 1) → ℝ) : lineG n (primitive n v) = v := by
  funext i
  change (∑ j, if j.val < i.val + 1 then v j else 0) - (∑ j, if j.val < i.val then v j else 0) = _
  rw [← sum_sub_distrib]
  have difference (j : Fin (n - 1)) :
      (if j.val < i.val + 1 then v j else 0) - (if j.val < i.val then v j else 0) =
        if j = i then v j else 0 := by
    by_cases same : j = i
    · subst j
      simp only [lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte, sub_zero]
    · have different : j.val ≠ i.val := fun h => same (Fin.ext h)
      split_ifs <;> first | omega | ring
  simp only [difference, sum_ite_eq', mem_univ, ite_true]

theorem line_adjoint {n : Nat} (positive : 0 < n) (q : Fin n → ℝ) (v : Fin (n - 1) → ℝ) :
    (∑ i, q i * lineD n v i) = -(∑ j, lineG n q j * v j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simp only [Nat.succ_sub_one] at v ⊢
  have outgoing : (∑ i, q i * (if h : i.val < m then v ⟨i.val, h⟩ else 0)) =
      ∑ j : Fin m, q j.castSucc * v j := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
    apply sum_congr rfl
    intro j _
    simp only [j.isLt, ↓reduceDIte]
  have incoming : (∑ i, q i * (if h : 0 < i.val then v ⟨i.val - 1, by have := i.isLt; omega⟩ else 0)) =
      ∑ j : Fin m, q j.succ * v j := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
      Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
  simp only [lineD, Nat.succ_sub_one, mul_sub, sum_sub_distrib, outgoing, incoming,
    lineG, sub_mul]
  change (∑ j : Fin m, q j.castSucc * v j) - (∑ j : Fin m, q j.succ * v j) =
    -((∑ j : Fin m, q j.succ * v j) - ∑ j : Fin m, q j.castSucc * v j)
  ring

theorem normal_energy {n : Nat} (positive : 0 < n) (v : Fin (n - 1) → ℝ) :
    (∑ i : Fin n, lineD n v i ^ 2) = lineEnergy false v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simp only [Nat.succ_sub_one] at v ⊢
  cases m with
  | zero => simp [lineD, lineEnergy, edgeEnergy, endpointEnergy]
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [lineD, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      Nat.succ_sub_one, Nat.succ_pos, lt_self_iff_false, ↓reduceDIte,
      lineEnergy, Bool.false_eq_true, ↓reduceIte, one_mul, endpoint_succ]
    have bounds (j : Fin m) : j.val + 1 < m + 1 := by have := j.isLt; omega
    simp only [bounds, ↓reduceDIte, sub_zero, zero_sub, neg_sq]
    change v 0 ^ 2 + ((∑ j : Fin m, (v j.succ - v j.castSucc) ^ 2) + v (Fin.last m) ^ 2) = _
    unfold edgeEnergy
    change _ = (∑ j : Fin m, (v j.succ - v j.castSucc) ^ 2) + (v 0 ^ 2 + v (Fin.last m) ^ 2)
    ring

theorem normal_gap {n : Nat} (positive : 0 < n) (v : Fin (n - 1) → ℝ) :
    (4 / (n : ℝ) ^ 2) * lineSquared v ≤ lineEnergy false v := by
  let q := primitive n v
  let mean := (∑ i, q i) / (n : ℝ)
  let centered := fun i => q i - mean
  have gradient : lineG n centered = v := by
    funext j
    have equation := congrFun (primitive_gradient n v) j
    change q _ - q _ = v j at equation
    change (q _ - mean) - (q _ - mean) = _
    linarith
  have work := line_adjoint positive centered v
  rw [gradient] at work
  have square (j : Fin (n - 1)) : v j * v j = v j ^ 2 := by ring
  simp only [square] at work
  have gap := PathPoincare.poincare positive q
  simp only [Semantics.ProductPoincare.edgeEnergy] at gap
  rw [← PressureGap.path_sum positive] at gap
  simp only [Semantics.ProductPoincare.variance, Semantics.ProductPoincare.mean, Fintype.card_fin] at gap
  change (4 / (n : ℝ) ^ 2) * (∑ i, centered i ^ 2) ≤ ∑ j, lineG n q j ^ 2 at gap
  rw [show lineG n q = v from primitive_gradient n v] at gap
  have cauchy := sum_mul_sq_le_sq_mul_sq univ centered (lineD n v)
  rw [work, neg_sq, normal_energy positive] at cauchy
  have coefficient : 0 < 4 / (n : ℝ) ^ 2 := by positivity
  have nonnegative := sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin (n - 1)))) => sq_nonneg (v i))
  by_cases zero : lineSquared v = 0
  · rw [zero, mul_zero]
    rw [← normal_energy positive]
    exact sum_nonneg (fun i _ => sq_nonneg _)
  · have strict : 0 < lineSquared v := lt_of_le_of_ne nonnegative (Ne.symm zero)
    have first := mul_le_mul_of_nonneg_left cauchy (le_of_lt coefficient)
    have second := mul_le_mul_of_nonneg_right gap (show 0 ≤ lineEnergy false v by rw [← normal_energy positive]; positivity)
    apply (mul_le_mul_iff_left₀ strict).mp
    change _ ≤ lineEnergy false v * lineSquared v
    unfold lineSquared at *
    nlinarith

def columnSum (grid : ChannelLayout3)
    (f : (component : Axis3) → Fin (nx grid) → Fin (nz grid) → ℝ) : ℝ :=
  ∑ direction : Fin 3, ∑ x : Fin (nx grid), ∑ z : Fin (nz grid),
    f (SourceBridge.axisOf direction) x z

theorem squared_columns (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) :
    squaredNorm grid u = columnSum grid (fun component x z =>
      lineSquared (fun y => value grid admitted u component (x, y, z))) := by
  rw [squaredNorm, sum_components grid admitted]
  unfold coordinateSum columnSum lineSquared
  apply sum_congr rfl
  intro direction _
  apply sum_congr rfl
  intro x _
  exact sum_comm

theorem vertical_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    pair grid u (viscousMap grid admitted (verticalRate rate) u) =
      (rate .Y : ℝ) * columnSum grid (fun component x z =>
        lineEnergy (!isNormal component) (fun y => value grid admitted u component (x, y, z))) := by
  rw [pair, sum_components grid admitted]
  simp only [coordinateSum, vertical_row, columnSum, mul_sum]
  apply sum_congr rfl
  intro direction _
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← line_work, mul_sum]
  simp only [value]
  apply sum_congr rfl
  intro y _
  ring

def lambdaL (grid : ChannelLayout3) (rate : Axis3 → ℝ≥0) : ℝ := 4 * (rate .Y : ℝ) / (ny grid : ℝ) ^ 2

def midpoint (grid : ChannelLayout3) (rate : Axis3 → ℝ≥0) : ℝ :=
  (4 * (rate .Y : ℝ) + lambdaL grid rate) / 2

def delta (grid : ChannelLayout3) (rate : Axis3 → ℝ≥0) : ℝ :=
  (4 * (rate .Y : ℝ) - lambdaL grid rate) / 2

theorem component_gap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component : Axis3) (q : Fin (rowCount grid component) → ℝ) :
    (4 / (ny grid : ℝ) ^ 2) * lineSquared q ≤ lineEnergy (!isNormal component) q := by
  have positive : 0 < ny grid := by have := admitted.ny_min; omega
  cases component
  · exact tangential_gap positive q
  · exact normal_gap positive q
  · exact tangential_gap positive q

theorem vertical_lower (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    lambdaL grid rate * squaredNorm grid u ≤ pair grid u (viscousMap grid admitted (verticalRate rate) u) := by
  rw [vertical_work grid admitted, squared_columns grid admitted]
  unfold columnSum
  have same : lambdaL grid rate = (rate .Y : ℝ) * (4 / (ny grid : ℝ) ^ 2) := by unfold lambdaL; ring
  rw [same, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rate .Y).coe_nonneg
  simp only [mul_sum]
  apply sum_le_sum
  intro direction _
  apply sum_le_sum
  intro x _
  exact sum_le_sum (fun z _ => component_gap grid admitted _ _)

theorem vertical_upper (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    pair grid u (viscousMap grid admitted (verticalRate rate) u) ≤ 4 * (rate .Y : ℝ) * squaredNorm grid u := by
  rw [vertical_work grid admitted, squared_columns grid admitted]
  rw [mul_comm 4 (rate .Y : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rate .Y).coe_nonneg
  simp only [columnSum, mul_sum]
  apply sum_le_sum
  intro direction _
  apply sum_le_sum
  intro x _
  exact sum_le_sum (fun z _ => line_upper _ _)

theorem viscous_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : 0 ≤ pair grid u (viscousMap grid admitted rate u) := by
  rw [viscous_energy]
  exact (Viscosity.model grid admitted rate).dissipation_nonnegative u

theorem coercivity (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    lambdaL grid rate * squaredNorm grid u ≤ pair grid u (viscousMap grid admitted rate u) := by
  rw [viscous_split, Projection.pair_add_right]
  exact (vertical_lower grid admitted rate u).trans
    (le_add_of_nonneg_left (viscous_nonnegative grid admitted (horizontalRate rate) u))

theorem pair_self (grid : ChannelLayout3) (u : Faces grid → ℝ) : pair grid u u = squaredNorm grid u := by
  simp only [pair, squaredNorm, pow_two]

theorem pair_smul_right (grid : ChannelLayout3) (t : ℝ) (u v : Faces grid → ℝ) :
    pair grid u (t • v) = t * pair grid u v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_sum]

theorem form_cauchy (grid : ChannelLayout3) (T : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ))
    (symmetric : ∀ u v, pair grid u (T v) = pair grid (T u) v)
    (nonnegative : ∀ u, 0 ≤ pair grid u (T u)) (u v : Faces grid → ℝ) :
    pair grid u (T v) ^ 2 ≤ pair grid u (T u) * pair grid v (T v) := by
  have symm : pair grid v (T u) = pair grid u (T v) :=
    (symmetric v u).trans (Projection.pair_comm grid _ _)
  have polynomial : ∀ t : ℝ, 0 ≤ pair grid v (T v) * (t * t) +
      (2 * pair grid u (T v)) * t + pair grid u (T u) := by
    intro t
    have positive := nonnegative (u + t • v)
    simp only [map_add, map_smul, Projection.pair_add_left, Projection.pair_add_right,
      pair_smul_right, Projection.pair_comm grid (t • v)] at positive
    rw [Projection.pair_comm grid (T u) v, symm] at positive
    rw [Projection.pair_comm grid (T v) v] at positive
    nlinarith
  have bound := discrim_le_zero polynomial
  dsimp [discrim] at bound
  nlinarith

theorem positive_norm_squared (grid : ChannelLayout3) (T : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ))
    (symmetric : ∀ u v, pair grid u (T v) = pair grid (T u) v)
    (nonnegative : ∀ u, 0 ≤ pair grid u (T u)) (upper : ℝ)
    (upperBound : ∀ u, pair grid u (T u) ≤ upper * squaredNorm grid u) (u : Faces grid → ℝ) :
    squaredNorm grid (T u) ≤ upper * pair grid u (T u) := by
  have cs := form_cauchy grid T symmetric nonnegative u (T u)
  rw [symmetric, pair_self] at cs
  have product := mul_le_mul_of_nonneg_left (upperBound (T u)) (nonnegative u)
  by_cases zero : squaredNorm grid (T u) = 0
  · rw [zero]
    have range : 0 ≤ upper * squaredNorm grid u := (nonnegative u).trans (upperBound u)
    by_cases pos : 0 < squaredNorm grid u
    · have up : 0 ≤ upper := (mul_nonneg_iff_of_pos_right pos).mp range
      exact mul_nonneg up (nonnegative u)
    · have uu : squaredNorm grid u = 0 := le_antisymm (le_of_not_gt pos) (squared_nonnegative grid u)
      have pairing : pair grid u (T u) = 0 := le_antisymm (by simpa only [uu, mul_zero] using upperBound u) (nonnegative u)
      rw [pairing, mul_zero]
  · have positive : 0 < squaredNorm grid (T u) := lt_of_le_of_ne (squared_nonnegative grid _) (Ne.symm zero)
    apply (mul_le_mul_iff_left₀ positive).mp
    nlinarith

theorem centered_norm_squared (grid : ChannelLayout3) (T : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ))
    (symmetric : ∀ u v, pair grid u (T v) = pair grid (T u) v) (lower upper : ℝ)
    (lowerBound : ∀ u, lower * squaredNorm grid u ≤ pair grid u (T u))
    (upperBound : ∀ u, pair grid u (T u) ≤ upper * squaredNorm grid u) (u : Faces grid → ℝ) :
    squaredNorm grid (T u - ((upper + lower) / 2) • u) ≤
      ((upper - lower) / 2) ^ 2 * squaredNorm grid u := by
  let S := T - lower • LinearMap.id
  have form (x y : Faces grid → ℝ) : pair grid x (S y) = pair grid x (T y) - lower * pair grid x y := by
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
      mul_left_comm, mul_sum]
  have sym : ∀ x y, pair grid x (S y) = pair grid (S x) y := by
    intro x y
    rw [form, Projection.pair_comm grid (S x), form, symmetric, Projection.pair_comm grid y,
      Projection.pair_comm grid y x]
  have nn : ∀ x, 0 ≤ pair grid x (S x) := by intro x; rw [form, pair_self]; linarith [lowerBound x]
  have ub : ∀ x, pair grid x (S x) ≤ (upper - lower) * squaredNorm grid x := by
    intro x
    rw [form, pair_self]
    nlinarith [upperBound x]
  have bound := positive_norm_squared grid S sym nn (upper - lower) ub u
  have expansion : squaredNorm grid (T u - ((upper + lower) / 2) • u) =
      squaredNorm grid (S u) - (upper - lower) * pair grid u (S u) +
        ((upper - lower) / 2) ^ 2 * squaredNorm grid u := by
    simp only [S, squaredNorm, pair, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro face _
    ring
  rw [expansion]
  linarith

theorem lambda_nonnegative (grid : ChannelLayout3) (rate : Axis3 → ℝ≥0) : 0 ≤ lambdaL grid rate := by
  unfold lambdaL
  positivity

theorem lambda_positive (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (positive : 0 < rate .Y) : 0 < lambdaL grid rate := by
  have rowPositive : 0 < ny grid := by have := admitted.ny_min; omega
  have coefficient : (0 : ℝ) < rate .Y := positive
  unfold lambdaL
  positivity

theorem lambda_upper (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) : lambdaL grid rate ≤ 4 * (rate .Y : ℝ) := by
  have one : (1 : ℝ) ≤ (ny grid : ℝ) := by exact_mod_cast admitted.ny_min
  have pos : 0 < (ny grid : ℝ) ^ 2 := by positivity
  rw [lambdaL, div_le_iff₀ pos]
  have square : 1 ≤ (ny grid : ℝ) ^ 2 := by nlinarith
  nlinarith [(rate .Y).coe_nonneg]

theorem delta_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) : 0 ≤ delta grid rate := by
  unfold delta
  linarith [lambda_upper grid admitted rate]

theorem vertical_centered_squared (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    squaredNorm grid (viscousMap grid admitted (verticalRate rate) u - midpoint grid rate • u) ≤
      delta grid rate ^ 2 * squaredNorm grid u :=
  centered_norm_squared grid _ (viscous_symmetric grid admitted (verticalRate rate))
    (lambdaL grid rate) (4 * (rate .Y : ℝ)) (vertical_lower grid admitted rate)
    (vertical_upper grid admitted rate) u

theorem vertical_centered_norm (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    countedNorm grid (viscousMap grid admitted (verticalRate rate) u - midpoint grid rate • u) ≤
      delta grid rate * countedNorm grid u := by
  apply counted_le_of_squared grid _ _ (mul_nonneg (delta_nonnegative grid admitted rate) (counted_nonnegative grid u))
  rw [mul_pow, counted_squared]
  exact vertical_centered_squared grid admitted rate u

theorem thin_delta_zero (grid : ChannelLayout3) (rate : Axis3 → ℝ≥0) (thin : ny grid = 1) : delta grid rate = 0 := by
  simp only [delta, lambdaL, thin, Nat.cast_one, one_pow, div_one, sub_self, zero_div]

theorem cycle_work {n : Nat} (q : Fin n → ℝ) :
    (∑ i, q i * cycleSecond q i) = ∑ i, (q (finRotate n i) - q i) ^ 2 := by
  have incoming := Equiv.sum_comp (finRotate n) (fun i => q i * q ((finRotate n).symm i))
  simp only [Equiv.symm_apply_apply] at incoming
  have squares := Equiv.sum_comp (finRotate n) (fun i => q i ^ 2)
  simp only [cycleSecond, mul_sub, sum_sub_distrib]
  have diagonal (i : Fin n) : q i * (2 * q i) = 2 * q i ^ 2 := by ring
  simp only [diagonal, ← mul_sum]
  have expansion : (∑ i, (q (finRotate n i) - q i) ^ 2) =
      (∑ i, q (finRotate n i) ^ 2) + (∑ i, q i ^ 2) - 2 * ∑ i, q i * q (finRotate n i) := by
    calc
      _ = ∑ i, (q (finRotate n i) ^ 2 + q i ^ 2 - 2 * (q i * q (finRotate n i))) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [expansion, squares, ← incoming]
  simp only [mul_comm]
  ring

theorem cycle_upper {n : Nat} (q : Fin n → ℝ) :
    (∑ i, q i * cycleSecond q i) ≤ 4 * lineSquared q := by
  rw [cycle_work]
  have squares := Equiv.sum_comp (finRotate n) (fun i => q i ^ 2)
  calc
    _ ≤ ∑ i, 2 * (q (finRotate n i) ^ 2 + q i ^ 2) :=
      sum_le_sum (fun i _ => by nlinarith [sq_nonneg (q (finRotate n i) + q i)])
    _ = _ := by rw [← mul_sum, sum_add_distrib, squares]; unfold lineSquared; ring

theorem sum_x_last {a b c : Nat} (f : Fin a → Fin b → Fin c → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_comm

theorem sum_y_last {a b c : Nat} (f : Fin a → Fin b → Fin c → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ x, ∑ z, ∑ y, f x y z := by
  apply sum_congr rfl
  intro x _
  exact sum_comm

theorem x_work_upper {a b c : Nat} (q : Fin a → Fin b → Fin c → ℝ) :
    (∑ x, ∑ y, ∑ z, q x y z * cycleSecond (fun x' => q x' y z) x) ≤
      4 * ∑ x, ∑ y, ∑ z, q x y z ^ 2 := by
  rw [sum_x_last, sum_x_last (fun x y z => q x y z ^ 2)]
  simp only [mul_sum]
  exact sum_le_sum (fun y _ => sum_le_sum (fun z _ => by
    simpa only [lineSquared, mul_sum] using cycle_upper (fun x => q x y z)))

theorem y_work_upper {a b c : Nat} (tangent : Bool) (q : Fin a → Fin b → Fin c → ℝ) :
    (∑ x, ∑ y, ∑ z, q x y z * lineSecond tangent (fun y' => q x y' z) y) ≤
      4 * ∑ x, ∑ y, ∑ z, q x y z ^ 2 := by
  rw [sum_y_last, sum_y_last (fun x y z => q x y z ^ 2)]
  simp only [mul_sum, line_work]
  exact sum_le_sum (fun x _ => sum_le_sum (fun z _ => by
    simpa only [lineSquared, mul_sum] using line_upper tangent (fun y => q x y z)))

theorem z_work_upper {a b c : Nat} (q : Fin a → Fin b → Fin c → ℝ) :
    (∑ x, ∑ y, ∑ z, q x y z * cycleSecond (fun z' => q x y z') z) ≤
      4 * ∑ x, ∑ y, ∑ z, q x y z ^ 2 := by
  simp only [mul_sum]
  exact sum_le_sum (fun x _ => sum_le_sum (fun y _ => by
    simpa only [lineSquared, mul_sum] using cycle_upper (fun z => q x y z)))

def Lambda (rate : Axis3 → ℝ≥0) : ℝ := 4 * ((rate .X : ℝ) + rate .Y + rate .Z)

theorem viscous_upper (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    pair grid u (viscousMap grid admitted rate u) ≤ Lambda rate * squaredNorm grid u := by
  rw [pair, sum_components grid admitted, squaredNorm, sum_components grid admitted]
  unfold coordinateSum
  rw [mul_sum]
  apply sum_le_sum
  intro direction _
  let component := SourceBridge.axisOf direction
  let q := fun x y z => value grid admitted u component (x, y, z)
  change (∑ x, ∑ y, ∑ z, q x y z * viscousMap grid admitted rate u (componentFace grid admitted component (x, y, z))) ≤ _
  simp only [component_row]
  have expand : (∑ x, ∑ y, ∑ z, q x y z *
      ((rate .X : ℝ) * cycleSecond (fun x' => q x' y z) x +
        (rate .Y : ℝ) * lineSecond (!isNormal component) (fun y' => q x y' z) y +
        (rate .Z : ℝ) * cycleSecond (fun z' => q x y z') z)) =
      (rate .X : ℝ) * (∑ x, ∑ y, ∑ z, q x y z * cycleSecond (fun x' => q x' y z) x) +
      (rate .Y : ℝ) * (∑ x, ∑ y, ∑ z, q x y z * lineSecond (!isNormal component) (fun y' => q x y' z) y) +
      (rate .Z : ℝ) * (∑ x, ∑ y, ∑ z, q x y z * cycleSecond (fun z' => q x y z') z) := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro x _ <;> apply sum_congr rfl <;> intro y _ <;>
        apply sum_congr rfl <;> intro z _ <;> ring
    · apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      ring
  change _ ≤ Lambda rate * (∑ x, ∑ y, ∑ z, q x y z ^ 2)
  rw [expand]
  have bound := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (x_work_upper q) (rate .X).coe_nonneg)
      (mul_le_mul_of_nonneg_left (y_work_upper (!isNormal component) q) (rate .Y).coe_nonneg))
    (mul_le_mul_of_nonneg_left (z_work_upper q) (rate .Z).coe_nonneg)
  unfold Lambda
  nlinarith

theorem viscous_norm (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    countedNorm grid (viscousMap grid admitted rate u) ≤ Lambda rate * countedNorm grid u := by
  have bound := positive_norm_squared grid (viscousMap grid admitted rate)
    (viscous_symmetric grid admitted rate) (viscous_nonnegative grid admitted rate)
    (Lambda rate) (viscous_upper grid admitted rate) u
  have up := viscous_upper grid admitted rate u
  have positive : 0 ≤ Lambda rate := by unfold Lambda; positivity
  apply counted_le_of_squared grid _ _ (mul_nonneg positive (counted_nonnegative grid u))
  rw [mul_pow, counted_squared]
  nlinarith [mul_le_mul_of_nonneg_left up positive]

end
end Navier.Channel3.Certificate.WallGap
