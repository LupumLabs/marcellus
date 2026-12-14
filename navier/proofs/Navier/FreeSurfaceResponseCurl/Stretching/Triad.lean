import Navier.FreeSurfaceResponse.Readout

/-! Exact horizontal averaging of three scalar fields on the response catalogue. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The phase product for waves in catalogue order, with the common real
normalization factored out. The third angle is the sum of the first two. -/
def triadPhaseProduct {R : Type*} [CommRing R] (a b c : Fin 2 → R) : R :=
  (a 0 * b 0 - a 1 * b 1) * c 0 + (a 1 * b 0 + a 0 * b 1) * c 1

/-- The six assignments of three scalar factors to the three resonant waves.
All arithmetic in this fold is available over the rationals. -/
def triadFold {R : Type*} [CommRing R] (a b c : Fin 3 → Fin 2 → R) : R :=
  triadPhaseProduct (a 0) (b 1) (c 2) + triadPhaseProduct (a 0) (c 1) (b 2) +
  triadPhaseProduct (b 0) (a 1) (c 2) + triadPhaseProduct (b 0) (c 1) (a 2) +
  triadPhaseProduct (c 0) (a 1) (b 2) + triadPhaseProduct (c 0) (b 1) (a 2)

theorem triadFold_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c : Fin 3 → Fin 2 → R) :
    f (triadFold a b c) = triadFold (fun m s => f (a m s))
      (fun m s => f (b m s)) (fun m s => f (c m s)) := by
  simp [triadFold, triadPhaseProduct]

private theorem catalogue_mode_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem triadFold_eq_zero_of_missing {R : Type*} [CommRing R] (m : Fin 3)
    (a b c : Fin 3 → Fin 2 → R) (ha : ∀ s, a m s = 0) (hb : ∀ s, b m s = 0)
    (hc : ∀ s, c m s = 0) : triadFold a b c = 0 := by
  rcases catalogue_mode_cases m with rfl | rfl | rfl <;> simp [triadFold, triadPhaseProduct, ha, hb, hc]

private def differencePhases (a b : PhaseVector) : PhaseVector :=
  WithLp.toLp 2 ![a 0 * b 0 + a 1 * b 1, a 1 * b 0 - a 0 * b 1]

private def sumPhases (a b : PhaseVector) : PhaseVector :=
  WithLp.toLp 2 ![a 0 * b 0 - a 1 * b 1, a 1 * b 0 + a 0 * b 1]

private theorem height_product_as_heights (k l : Wavevector) (a b : PhaseVector)
    (x : Horizontal) :
    height k a x * height l b x = (Real.sqrt 2 / 2) *
      (height (k - l) (differencePhases a b) x + height (k + l) (sumPhases a b) x) := by
  have scale : (Real.sqrt 2 / 2) * Real.sqrt 2 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [height_product]
  simp only [height_apply, differencePhases, sumPhases, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← mul_add, ← mul_assoc, scale, one_mul]
  ring

private theorem patchMean_height_triple (k l m : Wavevector) (a b c : PhaseVector) :
    patchMean (fun x => height k a x * height l b x * height m c x) = (Real.sqrt 2 / 2) *
      (((if k - l = m then inner ℝ (differencePhases a b) c else 0) +
        (if k - l = -m then (differencePhases a b) 0 * c 0 - (differencePhases a b) 1 * c 1 else 0)) +
       ((if k + l = m then inner ℝ (sumPhases a b) c else 0) +
        (if k + l = -m then (sumPhases a b) 0 * c 0 - (sumPhases a b) 1 * c 1 else 0))) := by
  let f : Horizontal → ℝ := fun x => height (k - l) (differencePhases a b) x * height m c x
  let g : Horizontal → ℝ := fun x => height (k + l) (sumPhases a b) x * height m c x
  have hf : Continuous f := (height_continuous _ _).mul (height_continuous _ _)
  have hg : Continuous g := (height_continuous _ _).mul (height_continuous _ _)
  have expand : (fun x => height k a x * height l b x * height m c x) =
      (Real.sqrt 2 / 2) • (f + g) := by
    funext x
    rw [height_product_as_heights]
    simp only [f, g, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [expand, patchMean_smul, patchMean_add hf hg]
  simp only [f, g, patchMean_height_product]

private def catalogueProduct (i j k : Fin 3) (a b c : PhaseVector) : ℝ :=
  if i = 0 ∧ j = 1 ∧ k = 2 then triadPhaseProduct a b c else
  if i = 0 ∧ j = 2 ∧ k = 1 then triadPhaseProduct a c b else
  if i = 1 ∧ j = 0 ∧ k = 2 then triadPhaseProduct b a c else
  if i = 1 ∧ j = 2 ∧ k = 0 then triadPhaseProduct c a b else
  if i = 2 ∧ j = 0 ∧ k = 1 then triadPhaseProduct b c a else
  if i = 2 ∧ j = 1 ∧ k = 0 then triadPhaseProduct c b a else 0

set_option maxHeartbeats 1500000 in
private theorem patchMean_catalogue_height_triple (i j k : Fin 3) (a b c : PhaseVector) :
    patchMean (fun x => height (responseBand.frequency i).wavevector a x *
      height (responseBand.frequency j).wavevector b x *
      height (responseBand.frequency k).wavevector c x) =
      (Real.sqrt 2 / 2) * catalogueProduct i j k a b c := by
  rw [patchMean_height_triple]
  congr 1
  rcases catalogue_mode_cases i with rfl | rfl | rfl <;>
    rcases catalogue_mode_cases j with rfl | rfl | rfl <;>
    rcases catalogue_mode_cases k with rfl | rfl | rfl <;>
    simp (disch := decide) only [catalogue_words, catalogueProduct, if_pos, if_neg, add_zero, zero_add]
  all_goals (simp [PiLp.inner_apply, Fin.sum_univ_two, sumPhases, differencePhases, triadPhaseProduct]; ring)

private theorem patchMean_sum_three (f : Fin 3 → Fin 3 → Fin 3 → Horizontal → ℝ)
    (hf : ∀ i j k, Continuous (f i j k)) :
    patchMean (fun x => ∑ i, ∑ j, ∑ k, f i j k x) = ∑ i, ∑ j, ∑ k, patchMean (f i j k) := by
  rw [patchMean_sum _ (fun i => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => hf i j k)]
  apply Finset.sum_congr rfl
  intro i _
  rw [patchMean_sum _ (fun j => continuous_finsetSum _ fun k _ => hf i j k)]
  apply Finset.sum_congr rfl
  intro j _
  exact patchMean_sum (f i j) (hf i j)

set_option maxHeartbeats 1000000 in
/-- The three original real-phase fields have an exact signed area mean.
Only assignments using each catalogue wave once survive horizontal integration. -/
theorem physicalHeight_product_three_mean (p : Parameters) (a b c : Fin 3 → PhaseVector) :
    normalizedMean p (fun x => physicalHeight p a x * physicalHeight p b x * physicalHeight p c x) =
      (Real.sqrt 2 / 2) * triadFold (fun m s => a m s) (fun m s => b m s) (fun m s => c m s) := by
  simp only [normalizedMean, physicalHeight, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]
  let f (i j k : Fin 3) (x : Horizontal) :=
    height (responseBand.frequency i).wavevector (a i) x *
    height (responseBand.frequency j).wavevector (b j) x *
    height (responseBand.frequency k).wavevector (c k) x
  have continuous (i j k : Fin 3) : Continuous (f i j k) :=
    ((height_continuous _ _).mul (height_continuous _ _)).mul (height_continuous _ _)
  have expand : (fun x => bandHeight responseBand a x * bandHeight responseBand b x *
      bandHeight responseBand c x) = (fun x => ∑ i, ∑ j, ∑ k, f i j k x) := by
    funext x
    simp only [bandHeight, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs =>
      arg 1
      rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, f]
  have average (i j k) : patchMean (f i j k) =
      (Real.sqrt 2 / 2) * catalogueProduct i j k (a i) (b j) (c k) :=
    patchMean_catalogue_height_triple i j k _ _ _
  rw [expand, patchMean_sum_three f continuous]
  simp only [average, ← Finset.mul_sum]
  congr 1
  simp (disch := decide) only [Fin.sum_univ_three, catalogueProduct, triadFold, if_pos, if_neg,
    add_zero, zero_add]
  ring

theorem physicalHeight_product_three_mean_eq_zero_of_missing (p : Parameters)
    (a b c : Fin 3 → PhaseVector) (m : Fin 3) (ha : a m = 0) (hb : b m = 0) (hc : c m = 0) :
    normalizedMean p (fun x => physicalHeight p a x * physicalHeight p b x * physicalHeight p c x) = 0 := by
  rw [physicalHeight_product_three_mean, triadFold_eq_zero_of_missing m _ _ _]
  · exact mul_zero _
  · intro s
    simp [ha]
  · intro s
    simp [hb]
  · intro s
    simp [hc]

theorem normalizedMean_sum {ι : Type*} [Fintype ι] (p : Parameters) (f : ι → Horizontal → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    normalizedMean p (fun x => ∑ i, f i x) = ∑ i, normalizedMean p (f i) := by
  unfold normalizedMean
  exact patchMean_sum (fun i x => f i (p.fundamental⁻¹ • x)) (fun i => (hf i).comp (by fun_prop))

theorem physicalHeight_continuous (p : Parameters) (a : Fin 3 → PhaseVector) :
    Continuous (physicalHeight p a) :=
  (bandHeight_continuous _ _).comp (by fun_prop : Continuous (fun x : Horizontal => p.fundamental • x))

/-- Signed contraction of signed curl and velocity-gradient amplitudes, indexed by
mode first, then by Cartesian component and differentiation direction. -/
theorem normalizedMean_modal_stretching (p : Parameters) (omega : Fin 3 → Fin 3 → PhaseVector)
    (gradient : Fin 3 → Fin 3 → Fin 3 → PhaseVector) :
    normalizedMean p (fun x => ∑ i, ∑ j, physicalHeight p (fun m => omega m i) x *
      physicalHeight p (fun m => gradient m i j) x * physicalHeight p (fun m => omega m j) x) =
      (Real.sqrt 2 / 2) * ∑ i, ∑ j, triadFold (fun m phase => omega m i phase)
        (fun m phase => gradient m i j phase) (fun m phase => omega m j phase) := by
  let f (i j : Fin 3) (x : Horizontal) := physicalHeight p (fun m => omega m i) x *
    physicalHeight p (fun m => gradient m i j) x * physicalHeight p (fun m => omega m j) x
  have smooth (i j : Fin 3) : Continuous (f i j) :=
    ((physicalHeight_continuous _ _).mul (physicalHeight_continuous _ _)).mul (physicalHeight_continuous _ _)
  change normalizedMean p (fun x => ∑ i, ∑ j, f i j x) = _
  rw [normalizedMean_sum _ _ (fun i => continuous_finsetSum _ fun j _ => smooth i j)]
  have row (i : Fin 3) := normalizedMean_sum p (f i) (smooth i)
  simp only [row, f, physicalHeight_product_three_mean, ← Finset.mul_sum]

end
end Navier.FreeSurfaceResponseCurl.Stretching
