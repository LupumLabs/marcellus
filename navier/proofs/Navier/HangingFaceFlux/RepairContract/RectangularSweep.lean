import Mathlib.Analysis.InnerProductSpace.PiL2
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Basic

/-! The energy comparison for the coarse-first rectangular repair on the five-cell patch.
Local residual bounds and certified comparison updates control the assembled repair. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep

noncomputable section

/-- The local constant from the divergence lift and the partial normal lift. -/
def localConstant (D L : ℝ) : ℝ := D + L * (1 + D)

theorem localConstant_nonneg {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) :
    0 ≤ localConstant D L := by
  unfold localConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E]

/-- Two lift estimates and a bound by their combined residual imply the local error bound. -/
theorem local_error_le_of_lifts {D L : ℝ} {target comparison repair b s : E}
    (hL : 0 ≤ L) (hb : ‖b‖ ≤ D * ‖target - comparison‖)
    (hs : ‖s‖ ≤ L * ‖target - b - comparison‖) (hrepair : ‖target - repair‖ ≤ ‖b + s‖) :
    ‖target - repair‖ ≤ localConstant D L * ‖target - comparison‖ := by
  have hres : ‖target - b - comparison‖ ≤ (1 + D) * ‖target - comparison‖ := calc
    ‖target - b - comparison‖ = ‖(target - comparison) - b‖ := by rw [sub_right_comm]
    _ ≤ ‖target - comparison‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ ‖target - comparison‖ + D * ‖target - comparison‖ := add_le_add_right hb _
    _ = (1 + D) * ‖target - comparison‖ := by ring
  calc
    ‖target - repair‖ ≤ ‖b + s‖ := hrepair
    _ ≤ ‖b‖ + ‖s‖ := norm_add_le _ _
    _ ≤ D * ‖target - comparison‖ + L * ((1 + D) * ‖target - comparison‖) :=
      add_le_add hb (hs.trans (mul_le_mul_of_nonneg_left hres hL))
    _ = localConstant D L * ‖target - comparison‖ := by unfold localConstant; ring

/-- The bound (H = A + 1) follows from the triangle inequality on the current cell. -/
theorem discrepancy_le {A : ℝ} {target comparison repair : E}
    (h : ‖target - repair‖ ≤ A * ‖target - comparison‖) :
    ‖repair - comparison‖ ≤ (A + 1) * ‖target - comparison‖ := calc
  ‖repair - comparison‖ ≤ ‖repair - target‖ + ‖target - comparison‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  _ ≤ A * ‖target - comparison‖ + ‖target - comparison‖ := by
    rw [norm_sub_rev repair target]
    exact add_le_add_left h _
  _ = (A + 1) * ‖target - comparison‖ := by ring

/-- A stage with squared reflection multiplicity `m` inflates the sum of the current cell
and remaining cell energies by at most `1 + m * (A + 1)^2`. -/
theorem reflection_step_sq {A m current remaining discrepancy extension next : ℝ}
    (hA : 0 ≤ A) (hm : 0 ≤ m) (hcurrent : 0 ≤ current) (hdiscrepancy : 0 ≤ discrepancy)
    (hextension : 0 ≤ extension) (hnext : 0 ≤ next)
    (hlocal : discrepancy ≤ (A + 1) * current)
    (hreflection : extension ^ 2 ≤ m * discrepancy ^ 2)
    (htriangle : next ≤ remaining + extension) :
    next ^ 2 ≤ (1 + m * (A + 1) ^ 2) * (current ^ 2 + remaining ^ 2) := by
  let r := Real.sqrt m * (A + 1)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrsq : r ^ 2 = m * (A + 1) ^ 2 := by dsimp [r]; rw [mul_pow, Real.sq_sqrt hm]
  have hext : extension ≤ r * current := by
    apply (sq_le_sq₀ hextension (mul_nonneg hr hcurrent)).mp
    rw [mul_pow, hrsq]
    calc
      extension ^ 2 ≤ m * discrepancy ^ 2 := hreflection
      _ ≤ m * ((A + 1) * current) ^ 2 :=
        mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hdiscrepancy (by positivity)).mpr hlocal) hm
      _ = m * (A + 1) ^ 2 * current ^ 2 := by ring
  have hsum : next ≤ remaining + r * current := htriangle.trans (add_le_add_right hext _)
  calc
    next ^ 2 ≤ (remaining + r * current) ^ 2 :=
      (sq_le_sq₀ hnext (hnext.trans hsum)).mpr hsum
    _ ≤ (1 + r ^ 2) * (current ^ 2 + remaining ^ 2) := by
      nlinarith only [sq_nonneg (current - r * remaining)]
    _ = (1 + m * (A + 1) ^ 2) * (current ^ 2 + remaining ^ 2) := by rw [hrsq]

/-- The cells in sweep order are coarse, lower left, lower right, upper right and upper left. -/
abbrev Cell := Fin 5

/-- A product with the physical squared-mismatch norm, given the cellwise norms. -/
abbrev Broken (V : Cell → Type*) := PiLp 2 V

/-- Squared reflection multiplicities into the remaining cells in sweep order. -/
def reflectionMultiplicity : Fin 4 → ℝ := ![1, 3, 1, 1]

def alpha (A : ℝ) : ℝ := 1 + (A + 1) ^ 2

def beta (A : ℝ) : ℝ := 1 + 3 * (A + 1) ^ 2

/-- The sum of the five squared comparison factors. -/
def patchFactor (A : ℝ) : ℝ :=
  1 + alpha A + alpha A * beta A + alpha A ^ 2 * beta A + alpha A ^ 3 * beta A

def patchConstant (A : ℝ) : ℝ := A * Real.sqrt (patchFactor A)

theorem patchFactor_nonneg (A : ℝ) : 0 ≤ patchFactor A := by
  unfold patchFactor alpha beta
  positivity

variable {V : Cell → Type*} [∀ c, NormedAddCommGroup (V c)]

/-- Keep the current and later cells, with zero in every already processed cell. -/
def tail (i : Cell) (v : Broken V) : Broken V :=
  WithLp.toLp 2 (fun c => if i ≤ c then v c else 0)

@[simp] theorem tail_zero (v : Broken V) : tail 0 v = v := by
  apply PiLp.ext
  intro c
  simp [tail]

theorem tail_sub (i : Cell) (v w : Broken V) : tail i (v - w) = tail i v - tail i w := by
  apply PiLp.ext
  intro c
  by_cases hc : i ≤ c <;> simp [tail, hc, PiLp.sub_apply]

private theorem tail_energy_split (i : Fin 4) (v : Broken V) :
    ‖tail i.castSucc v‖ ^ 2 = ‖v i.castSucc‖ ^ 2 + ‖tail i.succ v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, tail]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)]
  simp only [le_refl, if_true]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i.castSucc)]
  have hn : ¬ i.succ ≤ i.castSucc := by
    change ¬ i.val + 1 ≤ i.val
    omega
  simp only [hn, if_false, norm_zero, zero_pow two_ne_zero, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hne := (Finset.mem_erase.mp hc).1
  have h : i.castSucc ≤ c ↔ i.succ ≤ c := by
    change i.val ≤ c.val ↔ i.val + 1 ≤ c.val
    have hn' : i.val ≠ c.val := fun he => hne (Fin.ext he.symm)
    omega
  simp only [h]

private theorem current_energy_le_tail (i : Cell) (v : Broken V) :
    ‖v i‖ ^ 2 ≤ ‖tail i v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have h := Finset.single_le_sum (f := fun c : Cell => ‖tail i v c‖ ^ 2)
    (fun c _ => sq_nonneg ‖tail i v c‖) (Finset.mem_univ i)
  simpa only [tail, PiLp.toLp_apply, le_refl, if_true] using h

variable [∀ c, InnerProductSpace ℝ (V c)]

/-- A comparison update stays admissible, agrees on every completed cell, and satisfies
the energy bound of the current reflection stage. -/
structure ReflectionEvidence (continuous : Submodule ℝ (Broken V)) (i : Fin 4)
    (repair comparison next : Broken V) : Prop where
  admissible : next ∈ continuous
  agrees : ∀ c ≤ i.castSucc, next c = repair c
  energy_le : ‖tail i.succ (next - comparison)‖ ^ 2 ≤
    reflectionMultiplicity i * ‖repair i.castSucc - comparison i.castSucc‖ ^ 2

/-- The five local error bounds and four comparison updates from one initial field. -/
structure SweepEvidence (continuous : Submodule ℝ (Broken V)) (A : ℝ)
    (target repair initial : Broken V) where
  comparison : Cell → Broken V
  starts : comparison 0 = initial
  localErrorLe : ∀ i, ‖target i - repair i‖ ≤ A * ‖target i - comparison i i‖
  reflection : ∀ i : Fin 4, ReflectionEvidence continuous i repair
    (comparison i.castSucc) (comparison i.succ)

/-- A fixed feasible repair with a comparison history for every admissible initial field. -/
structure AdmittedSweep (native continuous : Submodule ℝ (Broken V)) (A : ℝ)
    (target repair : Broken V) : Prop where
  feasible : repair ∈ native
  compare : ∀ initial ∈ continuous, Nonempty (SweepEvidence continuous A target repair initial)

variable {continuous : Submodule ℝ (Broken V)} {A : ℝ} {target repair initial : Broken V}

/-- Before each solve the comparison is admissible and already agrees with the repair on
each processed cell. -/
theorem SweepEvidence.comparison_admissible (h : SweepEvidence continuous A target repair initial)
    (hinit : initial ∈ continuous) (i : Cell) :
    h.comparison i ∈ continuous ∧ ∀ c < i, h.comparison i c = repair c := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨h.starts.symm ▸ hinit, fun c hc => (Fin.not_lt_zero c hc).elim⟩
  · exact ⟨(h.reflection j).admissible, fun c hc =>
      (h.reflection j).agrees c (Fin.le_castSucc_iff.mpr hc)⟩

/-- The actual recurrence for each of the four reflection stages. -/
theorem SweepEvidence.step_sq (h : SweepEvidence continuous A target repair initial)
    (hA : 0 ≤ A) (i : Fin 4) :
    ‖tail i.succ (target - h.comparison i.succ)‖ ^ 2 ≤
      (1 + reflectionMultiplicity i * (A + 1) ^ 2) *
        ‖tail i.castSucc (target - h.comparison i.castSucc)‖ ^ 2 := by
  rw [tail_energy_split i, PiLp.sub_apply]
  have hm : 0 ≤ reflectionMultiplicity i := by
    fin_cases i <;> norm_num [reflectionMultiplicity]
  apply reflection_step_sq hA hm
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (discrepancy_le (h.localErrorLe i.castSucc)) (h.reflection i).energy_le
  have hp : target - h.comparison i.succ =
      (target - h.comparison i.castSucc) - (h.comparison i.succ - h.comparison i.castSucc) := by
    abel
  rw [hp, tail_sub]
  exact norm_sub_le _ _

/-- Squared physical mismatch after all five local solves. -/
theorem SweepEvidence.comparison_sq (h : SweepEvidence continuous A target repair initial)
    (hA : 0 ≤ A) :
    ‖target - repair‖ ^ 2 ≤
      A ^ 2 * patchFactor A * ‖target - initial‖ ^ 2 := by
  let energy (i : Cell) := ‖tail i (target - h.comparison i)‖ ^ 2
  have ha : 0 ≤ alpha A := by unfold alpha; positivity
  have hb : 0 ≤ beta A := by unfold beta; positivity
  have h01 : energy 1 ≤ alpha A * energy 0 := by
    simpa [energy, alpha, reflectionMultiplicity] using h.step_sq hA 0
  have h12 : energy 2 ≤ beta A * energy 1 := by
    simpa [energy, beta, reflectionMultiplicity] using h.step_sq hA 1
  have h23 : energy 3 ≤ alpha A * energy 2 := by
    simpa [energy, alpha, reflectionMultiplicity] using h.step_sq hA 2
  have h34 : energy 4 ≤ alpha A * energy 3 := by
    simpa [energy, alpha, reflectionMultiplicity] using h.step_sq hA 3
  have h2 : energy 2 ≤ alpha A * beta A * energy 0 := calc
    energy 2 ≤ beta A * energy 1 := h12
    _ ≤ beta A * (alpha A * energy 0) := mul_le_mul_of_nonneg_left h01 hb
    _ = alpha A * beta A * energy 0 := by ring
  have h3 : energy 3 ≤ alpha A ^ 2 * beta A * energy 0 := calc
    energy 3 ≤ alpha A * energy 2 := h23
    _ ≤ alpha A * (alpha A * beta A * energy 0) := mul_le_mul_of_nonneg_left h2 ha
    _ = alpha A ^ 2 * beta A * energy 0 := by ring
  have h4 : energy 4 ≤ alpha A ^ 3 * beta A * energy 0 := calc
    energy 4 ≤ alpha A * energy 3 := h34
    _ ≤ alpha A * (alpha A ^ 2 * beta A * energy 0) := mul_le_mul_of_nonneg_left h3 ha
    _ = alpha A ^ 3 * beta A * energy 0 := by ring
  have hsum : ∑ i, energy i ≤ patchFactor A * energy 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change energy 0 + (energy 1 + (energy 2 + (energy 3 + energy 4))) ≤
      patchFactor A * energy 0
    calc
      _ ≤ energy 0 + (alpha A * energy 0 + (alpha A * beta A * energy 0 +
            (alpha A ^ 2 * beta A * energy 0 + alpha A ^ 3 * beta A * energy 0))) :=
        add_le_add_right (add_le_add h01 (add_le_add h2 (add_le_add h3 h4))) _
      _ = _ := by unfold patchFactor; ring
  have hlocal (i : Cell) : ‖(target - repair) i‖ ^ 2 ≤ A ^ 2 * energy i := calc
    ‖(target - repair) i‖ ^ 2 ≤ (A * ‖(target - h.comparison i) i‖) ^ 2 := by
      simp only [PiLp.sub_apply]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mpr
        (h.localErrorLe i)
    _ ≤ A ^ 2 * energy i := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (current_energy_le_tail _ _) (sq_nonneg A)
  have hstart : energy 0 = ‖target - initial‖ ^ 2 := by simp [energy, h.starts]
  calc
    ‖target - repair‖ ^ 2 = ∑ i, ‖(target - repair) i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
    _ ≤ ∑ i, A ^ 2 * energy i := Finset.sum_le_sum (fun i _ => hlocal i)
    _ = A ^ 2 * ∑ i, energy i := (Finset.mul_sum _ _ _).symm
    _ ≤ A ^ 2 * (patchFactor A * energy 0) := mul_le_mul_of_nonneg_left hsum (sq_nonneg A)
    _ = _ := by rw [hstart, ← mul_assoc]

theorem SweepEvidence.comparison_norm (h : SweepEvidence continuous A target repair initial)
    (hA : 0 ≤ A) :
    ‖target - repair‖ ≤ patchConstant A * ‖target - initial‖ := by
  have hc : 0 ≤ patchConstant A :=
    mul_nonneg hA (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [patchConstant, mul_pow, mul_pow, Real.sq_sqrt (patchFactor_nonneg _)]
  exact h.comparison_sq hA

open FiniteComparison (affineMinimizer minimumError)

variable {native : Submodule ℝ (Broken V)}

/-- Compare the fixed sweep output with the attained continuous affine minimum. -/
theorem AdmittedSweep.error_le_continuous_minimum
    [continuous.HasOrthogonalProjection] {a q : Broken V}
    (h : AdmittedSweep native continuous A (q - a) repair) (hA : 0 ≤ A) :
    ‖q - (a + repair)‖ ≤ patchConstant A * minimumError continuous a q := by
  let p := continuous.starProjection (q - a)
  obtain ⟨run⟩ := h.compare p (continuous.starProjection_apply_mem _)
  have hres : q - (a + repair) = (q - a) - repair := by abel
  rw [hres, minimumError, FiniteComparison.affineMinimizer_residual]
  exact run.comparison_norm hA

/-- Affine minimum comparison by inclusion and the feasible sweep. At zero continuous
error the sweep itself recovers the target. -/
theorem AdmittedSweep.affine_minima
    [native.HasOrthogonalProjection] [continuous.HasOrthogonalProjection] {a q : Broken V}
    (h : AdmittedSweep native continuous A (q - a) repair) (nested : native ≤ continuous)
    (hA : 0 ≤ A) :
    minimumError continuous a q ≤ minimumError native a q ∧
      minimumError native a q ≤ patchConstant A * minimumError continuous a q ∧
      (minimumError continuous a q = 0 → a + repair = q) := by
  have hfeasible : a + repair - a ∈ native := by simpa using h.feasible
  have hsweep := h.error_le_continuous_minimum hA
  refine ⟨FiniteComparison.minimumError_le continuous
    (nested (FiniteComparison.affineMinimizer_feasible native a q)),
    (FiniteComparison.minimumError_le native hfeasible).trans hsweep, ?_⟩
  intro hz
  rw [hz, mul_zero] at hsweep
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hsweep (norm_nonneg _)))).symm

end

end Navier.HangingFaceFlux.RepairContract.RectangularSweep
