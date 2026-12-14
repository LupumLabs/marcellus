import Navier.Endpoint.JointGuard.BenchmarkReplay.Mesh

/-! Decoding the integer replay into cell averages on the registered physical overlap meshes. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

noncomputable section

/-- Registered initial cell average, expressed in the same face units as the mesh. -/
def registeredInitial (N : ℕ) (positive : 0 < N) (a b : ℝ) (i : Fin N) : ℝ :=
  let c := registeredCell N positive false i
  let E : ℝ := 3 * (N : ℝ)
  let L : ℝ := c.left
  let R : ℝ := c.right
  1 + a * ((L + R) / E - 1) +
    b * (2 * (L ^ 2 + L * R + R ^ 2) / E ^ 2 - 3 * (L + R) / E + 1)

/-- Change in a cell average over one full time window of duration `1/N`. -/
def registeredSourceIncrement (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) : ℝ :=
  ((registeredCell N positive shifted i).sourceNumerator : ℝ) / (2 * (3 * (N : ℝ)) ^ 2)

/-- Signed, integrated observation row on the given mesh. -/
def registeredGapWeight (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) : ℝ :=
  ((registeredCell N positive shifted i).gapNumerator : ℝ) / (16 * (3 * (N : ℝ)) ^ 3)

/-- The sparse integer stencil represents the exact physical weight, including the boundary cells. -/
theorem overlapFactor_div_twelve (N : ℕ) (positive : 0 < N) (shifted : Bool) (j i : Fin N) :
    (overlapFactor (registeredCell N positive shifted i)
      (registeredCell N positive (!shifted) j) : ℝ) / 12 =
      (registeredOverlap N positive shifted).weight j i := by
  let target := registeredCell N positive (!shifted) j
  let width := target.right - target.left
  let units := overlapUnits (registeredCell N positive shifted i) target
  obtain ⟨widthPos, divides⟩ := registeredCell_width N positive (!shifted) j
  have exactWidth : (12 / width : ℕ) * width = 12 := Nat.div_mul_cancel divides
  have exactReal : ((12 / width : ℕ) : ℝ) * (width : ℝ) = 12 := by exact_mod_cast exactWidth
  have widthNe : (width : ℝ) ≠ 0 := by exact_mod_cast widthPos.ne'
  rw [registeredOverlap_weight, overlapFactor_eq, Int.cast_natCast, Nat.cast_mul]
  change ((12 / width : ℕ) : ℝ) * (units : ℝ) / 12 = (units : ℝ) / (width : ℝ)
  apply (div_eq_div_iff (by norm_num) widthNe).2
  calc
    _ = (((12 / width : ℕ) : ℝ) * (width : ℝ)) * (units : ℝ) := by ring
    _ = _ := by rw [exactReal]; ring

private def neighborValue {I : Type*} (f : I → ℝ) : Option I → ℝ
  | none => 0
  | some i => f i

private theorem sum_two_entries {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ)
    (j : I) (neighbor : Option I) (distinct : ∀ i, neighbor = some i → i ≠ j)
    (support : ∀ i, i ≠ j → neighbor ≠ some i → f i = 0) :
    (∑ i, f i) = f j + neighborValue f neighbor := by
  cases neighbor with
  | none =>
    simp only [neighborValue, add_zero]
    exact Finset.sum_eq_single j (fun i _ ne => support i ne (by simp)) (by simp)
  | some k =>
    have ne := distinct k rfl
    calc
      _ = ∑ i, ((if i = j then f i else 0) + (if i = k then f i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases same : i = j
        · subst i
          simp [ne.symm]
        by_cases other : i = k
        · subst i
          simp [same]
        simp [same, other, support i same (by simpa using Ne.symm other)]
      _ = _ := by simp [Finset.sum_add_distrib, neighborValue]

private theorem registered_remap_sparse (N : ℕ) (positive : 0 < N) (shifted : Bool)
    (v : Fin N → ℝ) (j : Fin N) :
    let R := registeredOverlap N positive shifted
    R.remap v j = R.weight j j * v j +
      neighborValue (fun i => R.weight j i * v i) (neighborIndex shifted j) := by
  dsimp only
  unfold Overlap.remap
  apply sum_two_entries (fun i => (registeredOverlap N positive shifted).weight j i * v i)
    j (neighborIndex shifted j)
  · intro i equal same
    subst i
    have adjacent := (neighborIndex_some_iff shifted j j).mp equal
    cases shifted <;> simp at adjacent
  · intro i different outside
    have empty : overlapUnits (registeredCell N positive shifted i)
        (registeredCell N positive (!shifted) j) = 0 := by
      by_contra nonzero
      rcases registeredOverlap_support N positive shifted i j (Nat.pos_of_ne_zero nonzero) with
        same | adjacent
      · exact different (Fin.ext same)
      · exact outside ((neighborIndex_some_iff shifted j i).mpr adjacent)
    simp only [registeredOverlap_weight, empty, Nat.cast_zero, zero_div, zero_mul]

/-- Interpret a complete cell array at the positive scale carried by its mesh state. -/
def decodedCell {N : ℕ} (state : ReplayState N) (values : CellValues N)
    (a b : ℝ) (i : Fin N) : ℝ :=
  (valueAt values i).eval a b / (2 * (3 * (N : ℝ)) ^ 2 * (state.scaleMultiplier : ℝ))

/-- Each target entry of the actual integer transfer equals the full physical remap. -/
theorem transfer_eq_registered_remap (N : ℕ) (positive : 0 < N) (state : ReplayState N)
    (finish : CellValues N) (a b : ℝ) (j : Fin N) :
    let next := transfer (register N positive) state finish
    decodedCell next next.cellValues a b j =
      (registeredOverlap N positive state.shifted).remap
        (decodedCell state finish a b) j := by
  let old := registeredCell N positive state.shifted
  let target := registeredCell N positive (!state.shifted) j
  let R := registeredOverlap N positive state.shifted
  let value (i : Fin N) := (valueAt finish i).eval a b
  let scale : ℝ := 2 * (3 * (N : ℝ)) ^ 2 * state.scaleMultiplier
  have coefficient (i : Fin N) : (overlapFactor (old i) target : ℝ) = R.weight j i * 12 :=
    (div_eq_iff (by norm_num : (12 : ℝ) ≠ 0)).mp (overlapFactor_div_twelve N positive state.shifted j i)
  have nPos : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have mPos : (0 : ℝ) < state.scaleMultiplier := Nat.cast_pos.mpr state.scaleMultiplier_pos
  have scaleNe : scale ≠ 0 := by dsimp [scale]; positivity
  simp only [registered_remap_sparse, decodedCell,
    transfer_value_eval N positive state finish,
    transfer_scaleMultiplier, Nat.cast_mul, Nat.cast_ofNat]
  change (_ + _) / (2 * (3 * (N : ℝ)) ^ 2 * ((state.scaleMultiplier : ℝ) * 12)) = _
  rw [← mul_assoc (2 * (3 * (N : ℝ)) ^ 2) (state.scaleMultiplier : ℝ) 12]
  change ((overlapFactor (old j) target : ℝ) * value j +
      (match neighborIndex state.shifted j with
        | none => 0
        | some i => (overlapFactor (old i) target : ℝ) * value i)) / (scale * 12) =
    R.weight j j * (value j / scale) +
      neighborValue (fun i => R.weight j i * (value i / scale)) (neighborIndex state.shifted j)
  cases neighborIndex state.shifted j <;> simp only [neighborValue, coefficient, add_zero] <;> field_simp

/-- The integer replay preserves the physical integral of every decoded incoming cell state. -/
theorem transfer_conservative (N : ℕ) (positive : 0 < N) (state : ReplayState N)
    (finish : CellValues N) (a b : ℝ) :
    let R := registeredOverlap N positive state.shifted
    let next := transfer (register N positive) state finish
    (∑ j, R.newMass j * decodedCell next next.cellValues a b j) =
      ∑ i, R.oldMass i * decodedCell state finish a b i := by
  dsimp only
  simp_rw [transfer_eq_registered_remap N positive state finish]
  exact Overlap.remap_conservative _ _

theorem decoded_initial (N : ℕ) (positive : 0 < N) (a b : ℝ) (i : Fin N) :
    let state := initial (register N positive)
    decodedCell state state.cellValues a b i = registeredInitial N positive a b i := by
  have nNe : (N : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  simp only [decodedCell, initial_value_eval, initial_scaleMultiplier,
    Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, mul_one, registeredInitial]
  field_simp
  ring

theorem decoded_advance (N : ℕ) (positive : 0 < N) (state : ReplayState N) (a b : ℝ) (i : Fin N) :
    decodedCell state (advance (register N positive) state).2 a b i =
      decodedCell state state.cellValues a b i +
        registeredSourceIncrement N positive state.shifted i := by
  have nNe : (N : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have scaleNe : (state.scaleMultiplier : ℝ) ≠ 0 := by exact_mod_cast state.scaleMultiplier_pos.ne'
  simp only [decodedCell, advance_value_eval N positive state,
    registeredSourceIncrement]
  field_simp

private theorem normalize_observe {I : Type*} [Fintype I] (row value : I → ℝ)
    (rowScale valueScale : ℝ) (rowNe : rowScale ≠ 0) (valueNe : valueScale ≠ 0) :
    (100 * (∑ i, row i * value i) + rowScale * valueScale) / (100 * (rowScale * valueScale)) =
      1 / 100 + ∑ i, (row i / rowScale) * (value i / valueScale) := by
  calc
    _ = 1 / 100 + (∑ i, row i * value i) / (rowScale * valueScale) := by
      field_simp
      ring
    _ = _ := by simp only [Finset.sum_div, div_mul_div_comm]

private theorem interpolate_observe {I : Type*} [Fintype I] (row value change : I → ℝ) (t : ℝ) :
    (1 - t) * (1 / 100 + ∑ i, row i * value i) +
      t * (1 / 100 + ∑ i, row i * (value i + change i)) =
      1 / 100 + ∑ i, row i * (value i + t * change i) := by
  have linear : (∑ i, row i * (t * change i)) = t * ∑ i, row i * change i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, Finset.sum_add_distrib, linear]
  ring

/-- The fixed signed row measures every point of the source trajectory between the two
stored endpoint observations. Phase zero and one include both one-sided values at each remesh. -/
theorem advance_observes_cells (N : ℕ) (positive : 0 < N) (state : ReplayState N) (a b phase : ℝ) :
    (advance (register N positive) state).1.value a b phase =
      1 / 100 + ∑ i, registeredGapWeight N positive state.shifted i *
        (decodedCell state state.cellValues a b i +
          phase * registeredSourceIncrement N positive state.shifted i) := by
  let grid := register N positive
  let w := (advance grid state).1
  let row (i : Fin N) : ℝ := (registeredCell N positive state.shifted i).gapNumerator
  let rowScale : ℝ := 16 * (3 * (N : ℝ)) ^ 3
  let valueScale : ℝ := 2 * (3 * (N : ℝ)) ^ 2 * state.scaleMultiplier
  have nPos : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have mPos : (0 : ℝ) < state.scaleMultiplier := Nat.cast_pos.mpr state.scaleMultiplier_pos
  have rowNe : rowScale ≠ 0 := by dsimp [rowScale]; positivity
  have valueNe : valueScale ≠ 0 := by dsimp [valueScale]; positivity
  have scale : ((grid.gapBaseScale * state.scaleMultiplier : ℕ) : ℝ) = rowScale * valueScale := by
    simp only [grid, register_gap_base_scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      rowScale, valueScale, mul_assoc]
  have fullScale : (w.scale : ℝ) = 100 * (rowScale * valueScale) := by
    simp only [w, advance_gap_scale, Nat.cast_mul 100, Nat.cast_ofNat, scale]
  have endpoint (x : Affine) (values : CellValues N)
      (observation : x.eval a b = 100 * (∑ i, row i * (valueAt values i).eval a b) +
        ((grid.gapBaseScale * state.scaleMultiplier : ℕ) : ℝ)) :
      x.eval a b / w.scale = 1 / 100 + ∑ i, registeredGapWeight N positive state.shifted i *
        decodedCell state values a b i := by
    rw [observation, scale, fullScale]
    exact normalize_observe row (fun i => (valueAt values i).eval a b)
      rowScale valueScale rowNe valueNe
  have start := endpoint w.start state.cellValues (advance_start_eval N positive state a b)
  have finish := endpoint w.finish (advance grid state).2 (advance_finish_eval N positive state a b)
  calc
    _ = (1 - phase) * (w.start.eval a b / w.scale) + phase * (w.finish.eval a b / w.scale) := by
      change w.value a b phase = _
      unfold GapWindow.value
      ring
    _ = _ := by
      rw [start, finish]
      simp_rw [show grid = register N positive from rfl, decoded_advance N positive state a b]
      exact interpolate_observe _ _ _ _

/-- A zeroed transfer fails the physical row test on the constant input `1` on either mesh. -/
theorem zero_transfer_fails (N : ℕ) (positive : 0 < N) (shifted : Bool) (j : Fin N) :
    (0 : ℝ) ≠ (registeredOverlap N positive shifted).remap (fun _ => 1) j := by
  rw [Overlap.remap_const]
  norm_num

/-- A zeroed transfer of unit input loses strictly positive total mass. -/
theorem zero_transfer_loses_mass (N : ℕ) (positive : 0 < N) (shifted : Bool) :
    (∑ j, (registeredOverlap N positive shifted).newMass j * (0 : ℝ)) <
      ∑ i, (registeredOverlap N positive shifted).oldMass i * (1 : ℝ) := by
  let R := registeredOverlap N positive shifted
  simp only [mul_zero, Finset.sum_const_zero, mul_one]
  exact Finset.sum_pos' (fun i _ => (R.oldMass_pos i).le)
    ⟨⟨0, positive⟩, Finset.mem_univ _, R.oldMass_pos _⟩

end
end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
