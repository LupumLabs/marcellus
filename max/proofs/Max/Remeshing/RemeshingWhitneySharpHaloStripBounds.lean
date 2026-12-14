import Max.Remeshing.RemeshingWhitneySharpHaloStripEnergy
import Max.Remeshing.RemeshingWhitneySharpHaloStripMinimum

/-! # Quantitative native Whitney write halos on all capped strips

A copied exterior face fixes its entire local Whitney energy on the normalized
worst detail. Cutting the *potential* supplies a closed lift, including all seams.
-/

namespace Max.RemeshingWhitneyWriteHaloStrip

open LinearMap (BilinForm)

noncomputable section
set_option autoImplicit false
variable {n : ℕ}

theorem exterior_cell_energy {r : ℕ} {h : Coarse n} (lift : LiftsExterior r h)
    (o : Ordinary n) (out : r < level (some o)) : cellEnergy h (some o) = cellEnergy (p n) (some o) := by
  have loc : coarseLocal h (some o) = -coarseLocal (p n) (some o) := by
    funext j
    have row := lift.2 (ordinaryIncidence o j).1 (some o) j rfl out
    by_cases sign : (ordinaryIncidence o j).2 <;> simp [coarseLocal, signed, coarseIncidence, sign, row]
  rw [cellEnergy, cellEnergy, loc, BilinForm.neg_left, BilinForm.neg_right, neg_neg]

theorem leftEnergy_nonneg {h : Coarse n} (closed : ∀ c, curl h c = 0) : 0 ≤ leftEnergy h :=
  add_nonneg (cellEnergy_nonneg _ (closed _)) (add_nonneg (cellEnergy_nonneg _ (closed _))
    (cellEnergy_nonneg _ (closed _)))

theorem columnEnergy_nonneg {h : Coarse n} (closed : ∀ c, curl h c = 0) (i : Fin n) :
    0 ≤ columnEnergy h i :=
  add_nonneg (add_nonneg (cellEnergy_nonneg _ (closed _)) (cellEnergy_nonneg _ (closed _)))
    (add_nonneg (cellEnergy_nonneg _ (closed _)) (cellEnergy_nonneg _ (closed _)))

/-- All complete exterior cells remain in the physical budget. The bound applies at fixed
strip length down to the nearest entire exterior column. -/
theorem exterior_suffix_with_left {r k : ℕ} (hk : k ≤ n) (hr : r ≤ 2*k+1)
    {h : Coarse n} (lift : LiftsExterior r h) : leftEnergy h + 2*(amplitude k)^2 ≤ coarseMass n h h := by
  rw [← suffix_energy k hk, energy_partition]
  have columns (i : Fin n) : (if k ≤ i.val then columnEnergy (p n) i else 0) ≤ columnEnergy h i := by
    by_cases hi : k ≤ i.val
    · have copied (t f : Bool) := exterior_cell_energy lift (.column i t f)
        (by cases f <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;> omega)
      rw [if_pos hi]
      simp only [columnEnergy, copied, le_refl]
    · rw [if_neg hi]
      exact columnEnergy_nonneg lift.1 i
  have right : rightEnergy h = rightEnergy (p n) := by
    have cap (t : Bool) := exterior_cell_energy lift (.right t) (by change r < 2*n+2; omega)
    have tip := exterior_cell_energy lift .tip (by change r < 2*n+3; omega)
    simp only [rightEnergy, cap, tip]
  rw [right]
  linarith only [Finset.sum_le_sum (s := Finset.univ) (fun i _ => columns i)]

theorem exterior_suffix_lower {r k : ℕ} (hk : k ≤ n) (hr : r ≤ 2*k+1)
    {h : Coarse n} (lift : LiftsExterior r h) : 2*(amplitude k)^2 ≤ coarseMass n h h :=
  (le_add_of_nonneg_left (leftEnergy_nonneg lift.1)).trans (exterior_suffix_with_left hk hr lift)

theorem odd_lower (k : ℕ) (hk : k ≤ n) : 13/(212*4^k) ≤ sharpExcess n (2*k+1) := by
  have h := exterior_suffix_lower hk le_rfl (bestLift_lifts n (2*k+1))
  rw [amplitude_square] at h
  unfold sharpExcess
  calc
    13/(212*4^k) = (26/53)*(2*(1/(16*4^k))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

/-- Once the entire exterior suffix agrees with −p the original curl and signed row equations hold. -/
theorem traceField_lifts {k : ℕ} (hk : k ≤ n) (w : ℕ → ℝ) (l : ℝ)
    (agree : ∀ i, k ≤ i → w i = -amplitude i) : LiftsExterior (2*k+1) (traceField n w l) := by
  refine ⟨curl_gradient _, ?_⟩
  intro e c j eq out
  have vertex (t : Fin 3) : tracePotential n w l (coarseVertices c t) = -potential (coarseVertices c t) := by
    cases c with
    | none => change 2*k+1 < 0 at out; omega
    | some o =>
      cases o with
      | left top => change 2*k+1 < 1 at out; omega
      | column i top first =>
        have hi : k ≤ i.val := by cases first <;> simp [level] at out <;> omega
        have hs : k ≤ i.val+1 := by omega
        cases top <;> cases first <;> fin_cases t <;> simp [coarseVertices, ordinaryVertices,
          tracePotential, potential, Matrix.cons_val_two, Fin.val_succ, agree i.val hi, agree _ hs]
      | right top =>
        cases top <;> fin_cases t <;> simp [coarseVertices, ordinaryVertices, tracePotential,
          potential, Matrix.cons_val_two, agree n hk]
      | tip =>
        fin_cases t <;> simp [coarseVertices, ordinaryVertices, tracePotential, potential,
          Matrix.cons_val_two, agree n hk]
  have localEq : coarseLocal (traceField n w l) c j = -coarseLocal (p n) c j := by
    rw [traceField, p, local_gradient, local_gradient, vertex, vertex]
    ring
  by_cases sign : (coarseIncidence c j).2
  · simpa [coarseLocal, signed, sign, eq] using localEq
  · exact neg_eq_iff_eq_neg.mp (by simpa [coarseLocal, signed, sign, eq] using localEq)

def cutTrace (k i : ℕ) : ℝ := if k ≤ i then -amplitude i else 0

/-- Error of the abrupt potential cutoff relative to the global physical projection. -/
def cutoffLift (n k : ℕ) : Coarse n := traceField n (cutTrace k) 0

theorem cutoff_lifts (k : ℕ) (hk : k ≤ n) : LiftsExterior (2*k+1) (cutoffLift n k) :=
  traceField_lifts hk _ _ (fun _ hi => if_pos hi)

private theorem cut_jump {k i : ℕ} (hk : 0 < k) :
    (cutTrace k (i+1)+cutTrace k i/2)^2 = if i = k-1 then (amplitude k)^2 else 0 := by
  by_cases eq : i = k-1
  · have succ : i+1 = k := by omega
    have before : ¬ k ≤ i := by omega
    rw [if_pos eq, succ]
    simp [cutTrace, before]
  · rw [if_neg eq]
    by_cases hi : k ≤ i
    · have hs : k ≤ i+1 := by omega
      simp only [cutTrace, if_pos hi, if_pos hs, amplitude_succ]
      ring
    · have hs : ¬ k ≤ i+1 := by omega
      simp [cutTrace, hi, hs]

/-- The abrupt cutoff has the proposed mass and therefore the proposed exact map gain. -/
theorem cutoff_energy {k : ℕ} (positive : 0 < k) (hk : k ≤ n) :
    coarseMass n (cutoffLift n k) (cutoffLift n k) = 11/(16*4^k) := by
  rw [cutoffLift, trace_energy]
  have zero : cutTrace k 0 = 0 := if_neg (by omega)
  let j : Fin n := ⟨k-1, by omega⟩
  have eq (i : Fin n) : i.val = k-1 ↔ i = j := (Fin.ext_iff (a := i) (b := j)).symm
  simp only [zero, cut_jump positive, eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_div,
    amplitude_square]
  ring

theorem cutoff_gain_iff {k : ℕ} (positive : 0 < k) (hk : k ≤ n) (ε : ℝ) :
    PhysicalBudget (liftMap (cutoffLift n k)) ε ↔ 143/(424*4^k) ≤ ε := by
  rw [liftMap_budget_iff, cutoff_energy positive hk]
  ring_nf

/-- A boundary edge of the last affected column is genuinely written on a full native input. -/
theorem cutoff_writes_last {k : ℕ} (positive : 0 < k) (hk : k ≤ n) :
    ¬ CopiesOutside (2*k) (liftMap (cutoffLift n k)) := by
  let i : Fin n := ⟨k-1, by omega⟩
  let e : Common n := .horizontal i 0
  have prior : i.val < k := by dsimp [i]; omega
  have succ : i.val+1 = k := by dsimp [i]; omega
  have touches : (coarseIncidence (some (.column i false true)) 0).1 = .inl e := rfl
  have out : 2*k < level (some (.column i false true)) := by change 2*k < 2*i.val+3; omega
  intro copies
  have tested := copies e _ 0 touches out (worstDetail n)
  change project n (worstDetail n) (.inl e) + beta n (worstDetail n)*cutoffLift n k (.inl e) = _ at tested
  rw [(worst_detail_data n).1, (worst_detail_data n).2.1, worst_common] at tested
  change 0 + 1*(cutTrace k (i.val+1)-cutTrace k i.val) =
    -(amplitude (i.val+1)-amplitude i.val) at tested
  rw [succ, cutTrace, if_pos le_rfl, cutTrace, if_neg (Nat.not_le_of_lt prior)] at tested
  have nz : amplitude i.val ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  exact nz (by linarith)

/-- An upper squared-excess certificate for all strip sizes, even when the halo already fills the strip. -/
theorem odd_upper (n k : ℕ) : sharpExcess n (2*k+1) ≤ 143/(424*4^k) := by
  by_cases inside : k ≤ n
  · apply (permitsBudget_iff_sharp ..).1
    rw [permitsBudget_iff_lift]
    refine ⟨cutoffLift n k, cutoff_lifts k inside, ?_⟩
    by_cases zero : k = 0
    · subst k
      rw [cutoffLift, trace_energy]
      have terms (i : Fin n) : (cutTrace 0 (i.val+1) + cutTrace 0 i.val/2)^2 = 0 := by
        simp only [cutTrace, Nat.zero_le, if_true, amplitude_succ]
        ring
      rw [Finset.sum_eq_zero (fun i _ => terms i)]
      norm_num [cutTrace]
    · rw [cutoff_energy (by omega) inside]
      apply le_of_eq
      ring
  · rw [(sharp_zero_iff n _).2 (by omega)]
    positivity

/-- A single logarithmic integer radius works for every positive budget and every strip length. -/
def sufficientRadius (ε : ℝ) : ℕ := 2 * Nat.clog 4 ⌈143/(424*ε)⌉₊ + 1

theorem sufficientRadius_passes (n : ℕ) {ε : ℝ} (positive : 0 < ε) :
    PermitsBudget n (sufficientRadius ε) ε := by
  let j := Nat.clog 4 ⌈143/(424*ε)⌉₊
  have hnat : ⌈143/(424*ε)⌉₊ ≤ 4 ^ j := Nat.le_pow_clog (by decide) _
  have hreal : 143/(424*ε) ≤ (4 : ℝ)^j :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have bound := (div_le_iff₀ (show (0 : ℝ) < 424*ε by positivity)).1 hreal
  apply (permitsBudget_iff_sharp ..).2
  apply (odd_upper n j).trans
  apply (div_le_iff₀ (by positivity)).2
  linarith

/-- A size-independent promise must pass on one sufficiently long original physical strip. -/
theorem uniform_budget_necessary (r : ℕ) (ε : ℝ) (pass : ∀ n, 1 ≤ n → PermitsBudget n r ε) :
    13/(212*4^(r/2)) ≤ ε := by
  let k := r/2
  let m := k+1
  have h := (permitsBudget_iff_sharp m r ε).1 (pass m (by dsimp [m]; omega))
  exact (odd_lower (n := m) k (by dsimp [m]; omega)).trans
    ((sharp_antitone m (show r ≤ 2*k+1 by dsimp [k]; omega)).trans h)

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.odd_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.odd_lower

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.cutoff_gain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.cutoff_gain_iff

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.sufficientRadius_passes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.sufficientRadius_passes

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.uniform_budget_necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.uniform_budget_necessary
