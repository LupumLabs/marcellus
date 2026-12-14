import Mhd.Hall.HallGuideFormBound
import Mhd.Hall.HallMidpointDirectional

/-!
# Directional Hall midpoint coercivity from the variation of the weighted current

The symmetric part of the centered rate is a sum of three native guide
forms. For coordinate `i`, its scalar coefficient is the corresponding
component of `k G J c`, sampled *after* the transverse edge gather. The
polarization in `nativeGuideForm` counts the diagonal twice. Consequently
the work bound has a factor of one half and the midpoint loss a factor of
one quarter. Only the test fields must be closed.
-/

namespace Mhd.HallCurrentStress

open HallAdjoint (Triple dot hallCross)
open NativeHallGuide HallGuideCovariance HallGuideStress HallGuideFormBound
open HallMidpoint HallTerminalObservation

noncomputable section

variable {Site : Type*}

def unitGuide : Fin 3 → Triple := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

theorem coordinate_unitGuide (i j : Fin 3) :
    coordinate (unitGuide i) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordinate, unitGuide]

/-- The three scalar coefficient arrays in the polarized work formula. -/
def currentWeight (m : Grid Site) (k : Site → ℝ) (c : Density Site)
    (i : Fin 3) (q : Site) : ℝ :=
  k q * coordinate (gatherEdges m (current m c) q) i

/-- Row `i`, column `j` bounds the absolute physical forward difference along
axis `j` of weighted gathered current component `i`. -/
def CurrentDifferenceBound (m : Grid Site) (k : Site → ℝ) (c : Density Site)
    (D : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i, FirstDifferenceBound m (currentWeight m k c i) (D i)

/-- A constant magnetic guide changes neither the gathered current nor
any of the differences used by the certificate. -/
theorem currentWeight_add_constant (m : Grid Site) (k : Site → ℝ) (c : Density Site)
    (g : Triple) :
    currentWeight m k (c + constant g) = currentWeight m k c := by
  funext i q
  simp only [currentWeight, map_add, current_constant, add_zero]

theorem CurrentDifferenceBound.add_constant {m : Grid Site} {k : Site → ℝ} {c : Density Site}
    {D : Fin 3 → Fin 3 → ℝ} (hD : CurrentDifferenceBound m k c D) (g : Triple) :
    CurrentDifferenceBound m k (c + constant g) D := by
  unfold CurrentDifferenceBound
  rw [currentWeight_add_constant]
  exact hD

/-- All three components retain the same lower-vertex anchor under a common
periodic shift of the center and coefficient. -/
theorem currentWeight_translate {m : Grid Site} {s : Equiv.Perm Site}
    (hs : CommutesWithWraps m s) (k : Site → ℝ) (c : Density Site) (i : Fin 3) :
    currentWeight m (k ∘ s) (c ∘ s) i = currentWeight m k c i ∘ s := by
  have hc {t : Equiv.Perm Site} (ht : Commute s t) (q : Site) :
      s (t q) = t (s q) := DFunLike.congr_fun ht.eq q
  have hg (u : Density Site) : gatherEdges m (u ∘ s) = gatherEdges m u ∘ s := by
    funext q
    simp [gatherEdges, Module.End.mul_apply, HallAdjoint.Periodic.Field.ofComponents,
      HallAdjoint.Periodic.Field.x, HallAdjoint.Periodic.Field.y, HallAdjoint.Periodic.Field.z,
      Function.comp_def, hc hs.x, hc hs.y, hc hs.z]
  funext q
  simp only [currentWeight, current_translate hs, hg, Function.comp_apply]

theorem CurrentDifferenceBound.translate {m : Grid Site} {k : Site → ℝ} {c : Density Site}
    {D : Fin 3 → Fin 3 → ℝ} (hD : CurrentDifferenceBound m k c D) {s : Equiv.Perm Site}
    (hs : CommutesWithWraps m s) : CurrentDifferenceBound m (k ∘ s) (c ∘ s) D := by
  intro i
  rw [currentWeight_translate hs]
  exact (hD i).translate hs

/-- Allowance for the sum of the two transposed contractions. -/
def currentStressCap (m : Grid Site) (D : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, directionCap m (D i) i

theorem currentStressCap_eq_formCap (m : Grid Site) (D : Fin 3 → Fin 3 → ℝ) :
    currentStressCap m D = ∑ i, formCap m (unitGuide i) (D i) := by
  simp [currentStressCap, formCap, coordinate_unitGuide, apply_ite abs]

theorem currentStressCap_nonneg {m : Grid Site} {k : Site → ℝ} {c : Density Site}
    {D : Fin 3 → Fin 3 → ℝ} (hD : CurrentDifferenceBound m k c D) :
    0 ≤ currentStressCap m D := by
  rw [currentStressCap_eq_formCap]
  exact Finset.sum_nonneg fun i _ ↦ formCap_nonneg m _ _ (hD i).nonneg

/-- Uniform in the grid size for a bounded aspect ratio `ρ` and a common
bound `K` on the nine physical first differences. -/
theorem currentStressCap_le_uniform {m : Grid Site} {D : Fin 3 → Fin 3 → ℝ} {ρ K : ℝ}
    (hρ : ∀ i j, axisSpacing m j ≤ ρ * axisSpacing m i)
    (hD : ∀ i j, 0 ≤ D i j) (hK : ∀ i j, D i j ≤ K) :
    currentStressCap m D ≤ 3 * (1 + ρ + Real.sqrt 2) * K := by
  have hK₀ := (hD 0 0).trans (hK 0 0)
  have hrow (i : Fin 3) : directionCap m (D i) i ≤ (1 + ρ + Real.sqrt 2) * K := by
    have hprod (j : Fin 3) : axisSpacing m j * D i j ≤ ρ * axisSpacing m i * K :=
      mul_le_mul (hρ i j) (hK i j) (hD i j) ((axisSpacing_pos m j).le.trans (hρ i j))
    have hw (j : Fin 3) : transverseWidth m (D i) j ≤ ρ * K * axisSpacing m i := by
      unfold transverseWidth
      linarith only [hprod (j+1), hprod (j+2)]
    have hwidth : maxTransverseWidth m (D i) / axisSpacing m i ≤ ρ * K :=
      (div_le_iff₀ (axisSpacing_pos m i)).mpr (max_le (hw 0) (max_le (hw 1) (hw 2)))
    have hside : Real.sqrt (∑ j ∈ Finset.univ.erase i, D i j ^ 2) ≤ Real.sqrt 2 * K := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg (Real.sqrt_nonneg _) hK₀, ?_⟩
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, K ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (hD i j) (hK i j) 2
        _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i)]
          norm_num
    unfold directionCap diagonalCap
    linarith only [hK i i, hwidth, hside]
  calc
    _ ≤ ∑ _i : Fin 3, (1 + ρ + Real.sqrt 2) * K := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = _ := by rw [Fin.sum_univ_three]; ring

private theorem cell_work (k : ℝ) (x y z : Triple) :
    dot x (hallCross k y z) =
      ∑ i, dot (hallCross (k * coordinate x i) y z) (unitGuide i) := by
  rw [Fin.sum_univ_three]
  simp [dot, hallCross, unitGuide, coordinate]
  ring

variable [Fintype Site]

private theorem rate_work (m : Grid Site) (k : Site → ℝ) (c u v : Density Site) :
    metricPair m (bilinearRate m k c v) u =
      ∑ i, m.volume * ∑ q, dot (hallCross (currentWeight m k c i q)
        (gatherEdges m (current m u) q) (gatherEdges m (pairing m v) q)) (unitGuide i) := by
  rw [metricPair_comm, bilinearRate_skew, bilinearRate, ← neg_one_smul ℝ (curl m _),
    metricPair_smul_right, neg_one_mul, neg_neg, curl_adjoint, bilinearElectric,
    scatter_adjoint, metricPair, HallAdjoint.Periodic.pair]
  simp only [cell_work, currentWeight, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Exact polarized work, before imposing closure. The sign follows from
the minus curl in the rate and the exchange of the two current slots. -/
theorem polarized_eq_guide (m : Grid Site) (k : Site → ℝ) (c u v : Density Site) :
    metricPair m (bilinearRate m k c v) u + metricPair m (bilinearRate m k c u) v =
      ∑ i, nativeGuideForm m (currentWeight m k c i) (unitGuide i) u v := by
  simp only [rate_work, nativeGuideForm_apply, mul_add, Finset.sum_add_distrib]

/-- On a diagonal the sum of guide forms equals twice the work of `B(c,d)`. -/
theorem bilinearRate_work_eq_guide (m : Grid Site) (k : Site → ℝ) (c d : Density Site) :
    2 * metricPair m (bilinearRate m k c d) d =
      ∑ i, nativeGuideForm m (currentWeight m k c i) (unitGuide i) d d := by
  rw [two_mul, polarized_eq_guide]

/-- The center paired with the quadratic rate has the opposite sign. -/
theorem rate_work_eq_guide (m : Grid Site) (k : Site → ℝ) (c d : Density Site) :
    -2 * metricPair m c (rate m k d) =
      ∑ i, nativeGuideForm m (currentWeight m k c i) (unitGuide i) d d := by
  rw [← bilinearRate_work_eq_guide, metricPair_comm m (bilinearRate m k c d),
    bilinearRate_skew, bilinearRate_self, mul_neg, neg_mul]

variable {m : Grid Site} {k : Site → ℝ} {c u v d : Density Site} {D : Fin 3 → Fin 3 → ℝ}

/-- The bound also holds on closed fields containing a harmonic component. -/
theorem polarized_le (hD : CurrentDifferenceBound m k c D)
    (hu : divergence m u = 0) (hv : divergence m v = 0) :
    |metricPair m (bilinearRate m k c v) u + metricPair m (bilinearRate m k c u) v| ≤
      currentStressCap m D * nativeSize m u * nativeSize m v := by
  rw [polarized_eq_guide, currentStressCap_eq_formCap, Finset.sum_mul, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦
    nativeGuideForm_le m _ _ _ (hD i) hu hv)

theorem rate_work_le (hD : CurrentDifferenceBound m k c D) (hd : divergence m d = 0) :
    |metricPair m c (rate m k d)| ≤ currentStressCap m D / 2 * nativeSize m d ^ 2 := by
  have hw := polarized_le hD hd hd
  rw [← two_mul, metricPair_comm m (bilinearRate m k c d), bilinearRate_skew,
    bilinearRate_self, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hw
  linarith only [hw]

/-- The lower bound allows a closed displacement with arbitrary mean. -/
theorem closed_work_lower (hD : CurrentDifferenceBound m k c D) (h : ℝ)
    (hd : divergence m d = 0) :
    (1 - |h| * currentStressCap m D / 4) * nativeSize m d ^ 2 ≤
      nativeSize m d ^ 2 + (h / 2) * metricPair m c (rate m k d) := by
  have hw := rate_work_le hD hd
  have hlo := neg_le_abs (h * metricPair m c (rate m k d))
  rw [abs_mul] at hlo
  linarith only [hlo.trans (mul_le_mul_of_nonneg_left hw (abs_nonneg h))]

/-- Directional coercivity on the exact sector, for any signed step, center
and coefficient. No inverse estimate for the displacement is required. -/
theorem directionalCoercive (hD : CurrentDifferenceBound m k c D) (h : ℝ) :
    DirectionalCoercive m k h c (1 - |h| * currentStressCap m D / 4) := by
  rintro d ⟨a, rfl⟩
  exact closed_work_lower hD h (divergence_curl m a)

/-- The runtime may round the measured loss up and the resulting margin down. -/
theorem directionalCoercive_of_loss (hD : CurrentDifferenceBound m k c D)
    {h loss α : ℝ} (hloss : |h| * currentStressCap m D / 4 ≤ loss) (hα : α ≤ 1 - loss) :
    DirectionalCoercive m k h c α := by
  intro d hd
  exact (mul_le_mul_of_nonneg_right (hα.trans (sub_le_sub_left hloss 1))
    (sq_nonneg _)).trans (directionalCoercive hD h d hd)

/-- Under uniform variation and aspect-ratio bounds the loss contains no
mesh spacing, cell volume or number of sites. -/
theorem directionalCoercive_uniform (hD : CurrentDifferenceBound m k c D) (h : ℝ)
    {ρ K : ℝ} (hρ : ∀ i j, axisSpacing m j ≤ ρ * axisSpacing m i) (hK : ∀ i j, D i j ≤ K) :
    DirectionalCoercive m k h c (1 - |h| * (3 * (1 + ρ + Real.sqrt 2) * K) / 4) := by
  intro d hd
  have hcap := currentStressCap_le_uniform hρ (fun i ↦ (hD i).nonneg) hK
  refine le_trans ?_ (directionalCoercive hD h d hd)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (abs_nonneg h))
      (by norm_num)) _) (sq_nonneg _)

/-- If the weighted gathered current is invariant under the elementary
wraps, its magnitude has no cost, even on disconnected periodic lattices. -/
theorem directionalCoercive_of_flat (h : ℝ)
    (hflat : ∀ i j q, currentWeight m k c i (axisWrap m j q) = currentWeight m k c i q) :
    DirectionalCoercive m k h c 1 := by
  have hD : CurrentDifferenceBound m k c (fun _ _ ↦ 0) := by
    intro i
    refine ⟨fun _ ↦ le_rfl, fun j q ↦ ?_⟩
    simp [hflat]
  simpa [currentStressCap, directionCap, diagonalCap, maxTransverseWidth,
    transverseWidth] using directionalCoercive hD h

end

/-- info: 'Mhd.HallCurrentStress.CurrentDifferenceBound.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CurrentDifferenceBound.translate

/-- info: 'Mhd.HallCurrentStress.currentStressCap_le_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms currentStressCap_le_uniform

/-- info: 'Mhd.HallCurrentStress.polarized_eq_guide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polarized_eq_guide

/-- info: 'Mhd.HallCurrentStress.rate_work_eq_guide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_work_eq_guide

/-- info: 'Mhd.HallCurrentStress.polarized_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polarized_le

/-- info: 'Mhd.HallCurrentStress.directionalCoercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directionalCoercive

/-- info: 'Mhd.HallCurrentStress.directionalCoercive_of_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directionalCoercive_of_loss

/-- info: 'Mhd.HallCurrentStress.directionalCoercive_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directionalCoercive_uniform

/-- info: 'Mhd.HallCurrentStress.directionalCoercive_of_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directionalCoercive_of_flat

end Mhd.HallCurrentStress
