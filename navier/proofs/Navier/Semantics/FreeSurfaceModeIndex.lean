import Navier.Semantics.FreeSurfaceHorizontalRealization

/-! One canonical real cosine/sine pair for each nonzero horizontal sign pair. -/

namespace Navier.Semantics.FreeSurfaceModeIndex

open FreeSurfaceModeFamily FreeSurfaceHorizontalRealization FreeSurfaceCellCertificate
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def Positive (v : Fin 2 → ℤ) : Prop := 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1)

/-- Lexicographically positive integer wavevectors, excluding the horizontal mean. -/
abbrev Index := {v : Fin 2 → ℤ // Positive v}

instance : Countable Index := inferInstance
instance : DecidableEq Index := inferInstance

def xAxis (n : ℕ) : Index := ⟨![(n : ℤ) + 1, 0], Or.inl (by simp)⟩
def yAxis (n : ℕ) : Index := ⟨![0, (n : ℤ) + 1], Or.inr ⟨rfl, by simp⟩⟩

theorem xAxis_injective : Function.Injective xAxis := by
  intro m n same
  have coordinate := congrArg (fun i : Index => i.1 0) same
  simp only [xAxis, Matrix.cons_val_zero, add_left_inj, Nat.cast_inj] at coordinate
  exact coordinate

instance : Infinite Index := Infinite.of_injective xAxis xAxis_injective

theorem positive_nonzero {v : Fin 2 → ℤ} (h : Positive v) : v ≠ 0 := by
  intro zero
  rcases h with first | second
  · simp only [zero, Pi.zero_apply, lt_self_iff_false] at first
  · have last := second.2
    simp only [zero, Pi.zero_apply, lt_self_iff_false] at last

def frequency (i : Index) : Frequency := ⟨i.1, positive_nonzero i.2⟩

theorem frequency_wavevector (i : Index) : (frequency i).wavevector = i.1 := rfl

theorem positive_neg_exclusive {v w : Fin 2 → ℤ} (hv : Positive v) (hw : Positive w) : v ≠ -w := by
  intro opposite
  have first := congrFun opposite 0
  have second := congrFun opposite 1
  simp only [Pi.neg_apply] at first second
  rcases hv with hv | hv <;> rcases hw with hw | hw <;> omega

theorem positive_or_negative (k : Frequency) : Positive k.wavevector ∨ Positive (-k.wavevector) := by
  by_cases first : k.wavevector 0 = 0
  · have second : k.wavevector 1 ≠ 0 := by
      intro zero
      apply k.nonzero
      funext i
      fin_cases i <;> simp [first, zero]
    by_cases sign : 0 < k.wavevector 1
    · exact Or.inl (Or.inr ⟨first, sign⟩)
    · exact Or.inr (Or.inr ⟨by simp only [Pi.neg_apply, first, neg_zero], by
        simp only [Pi.neg_apply]
        omega⟩)
  · by_cases sign : 0 < k.wavevector 0
    · exact Or.inl (Or.inl sign)
    · exact Or.inr (Or.inl (by simp only [Pi.neg_apply]; omega))

noncomputable def canonical (k : Frequency) : Index := by
  classical
  exact if h : Positive k.wavevector then ⟨k.wavevector, h⟩
    else ⟨-k.wavevector, (positive_or_negative k).resolve_left h⟩

theorem canonical_spec (k : Frequency) :
    (canonical k).1 = k.wavevector ∨ (canonical k).1 = -k.wavevector := by
  classical
  unfold canonical
  split_ifs <;> simp

theorem sign_representative_unique (k : Frequency) :
    ∃! i : Index, i.1 = k.wavevector ∨ i.1 = -k.wavevector := by
  refine ⟨canonical k, canonical_spec k, ?_⟩
  intro i hi
  apply Subtype.ext
  rcases hi with hi | hi <;> rcases canonical_spec k with hj | hj
  · exact hi.trans hj.symm
  · exfalso
    exact positive_neg_exclusive i.2 (canonical k).2 (by rw [hi, hj, neg_neg])
  · exfalso
    exact positive_neg_exclusive i.2 (canonical k).2 (by rw [hi, hj])
  · exact hi.trans hj.symm

theorem canonical_frequency (i : Index) : canonical (frequency i) = i := by
  classical
  unfold canonical
  simp only [frequency, dif_pos i.2]

/-- Integer nonzero modes have no arbitrarily small horizontal magnitude. -/
theorem waveNumber_ge_one (k : Frequency) : 1 ≤ waveNumber k := by
  have positiveInteger : 0 < (k.wavevector 0) ^ 2 + (k.wavevector 1) ^ 2 := by
    have nonzero : k.wavevector 0 ≠ 0 ∨ k.wavevector 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact k.nonzero (by funext i; fin_cases i <;> simp [h.1, h.2])
    rcases nonzero with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (k.wavevector 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (k.wavevector 0)]
  have discrete : 1 ≤ (k.wavevector 0) ^ 2 + (k.wavevector 1) ^ 2 := by omega
  have realBound : (1 : ℝ) ≤ waveSquare k := by
    unfold waveSquare
    exact_mod_cast discrete
  nlinarith [waveNumber_sq k, waveNumber_pos k]

def band : Band Index where
  frequency := frequency
  distinct := fun _ _ same => Subtype.ext same
  noOpposite := fun i j => positive_neg_exclusive i.2 j.2

def finiteBand (s : Finset Index) : Band ↥s where
  frequency := fun i => frequency i.1
  distinct := fun _ _ same => Subtype.ext (Subtype.ext same)
  noOpposite := fun i j => positive_neg_exclusive i.1.2 j.1.2

def reversePhase (a : PhaseVector) : PhaseVector := WithLp.toLp 2 ![a 0, -a 1]

theorem reversePhase_norm (a : PhaseVector) : ‖reversePhase a‖ = ‖a‖ := by
  have squared : ‖reversePhase a‖ ^ 2 = ‖a‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, reversePhase, Fin.sum_univ_two]
  nlinarith [norm_nonneg (reversePhase a), norm_nonneg a]

/-- Reversing the frequency reverses only the real sine coefficient; sqrt2 is unchanged. -/
theorem height_neg_frequency (v : Fin 2 → ℤ) (a : PhaseVector) (x : Horizontal) :
    height (-v) (reversePhase a) x = height v a x := by
  have angleNeg : angle (-v) x = -angle v x := by simp [angle]; ring
  rw [height_apply, height_apply, angleNeg, Real.cos_neg, Real.sin_neg]
  simp [reversePhase]

theorem finiteBand_parseval (s : Finset Index) (a : ↥s → PhaseVector) :
    patchMean (fun x => bandHeight (finiteBand s) a x ^ 2) = ∑ i, ‖a i‖ ^ 2 :=
  bandHeight_mean_square (finiteBand s) a

end Navier.Semantics.FreeSurfaceModeIndex
