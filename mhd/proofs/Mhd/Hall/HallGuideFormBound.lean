import Mhd.Hall.HallGuideStress

/-!
# Bounds for the native guide stress from first sample differences

All scalar arrays carry the same cell-volume weight as the native face norm.
The two transverse entries in each polarized row are estimated together.
-/

namespace Mhd.HallGuideFormBound

open HallAdjoint (Triple)
open HallAdjoint.Periodic (Field)
open NativeHallGuide HallGuideCovariance HallTerminalObservation HallGuideStress
open HallMidpoint (nativeSize_nonneg nativeSize_sq)
open scoped BigOperators

noncomputable section

variable {Site : Type*}

/-- The physical scalar norm on one copy of the anchor lattice. -/
def scalarSize [Fintype Site] (m : Grid Site) (f : Site → ℝ) : ℝ :=
  Real.sqrt (m.volume * ∑ q, f q ^ 2)

/-- Componentwise outward bounds on the actual sampled forward differences. -/
structure FirstDifferenceBound (m : Grid Site) (k : Site → ℝ) (D : Fin 3 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ D i
  bound : ∀ i q, |forwardDifference (axisWrap m i) (axisSpacing m i) k q| ≤ D i

/-- A simultaneous relabeling keeps the same bounds in physical coordinates. -/
theorem FirstDifferenceBound.translate {m : Grid Site} {k : Site → ℝ} {D : Fin 3 → ℝ}
    (hD : FirstDifferenceBound m k D) {s : Equiv.Perm Site} (h : CommutesWithWraps m s) :
    FirstDifferenceBound m (k ∘ s) D := by
  refine ⟨hD.nonneg, fun i q ↦ ?_⟩
  have hc : Commute s (axisWrap m i) := by
    fin_cases i
    exacts [h.x, h.y, h.z]
  have he : s (axisWrap m i q) = axisWrap m i (s q) := DFunLike.congr_fun hc.eq q
  simpa only [forwardDifference_apply, Function.comp_apply, he] using hD.bound i (s q)

section Scalar

variable [Fintype Site] (m : Grid Site)

theorem scalarSize_nonneg (f : Site → ℝ) : 0 ≤ scalarSize m f :=
  Real.sqrt_nonneg _

theorem scalarSize_sq (f : Site → ℝ) :
    scalarSize m f ^ 2 = m.volume * ∑ q, f q ^ 2 :=
  Real.sq_sqrt (mul_nonneg m.volume_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Pullback by any lattice permutation preserves the physical scalar norm. -/
theorem scalarSize_translate (s : Equiv.Perm Site) (f : Site → ℝ) :
    scalarSize m (f ∘ s) = scalarSize m f :=
  congrArg (fun a ↦ Real.sqrt (m.volume * a)) (Equiv.sum_comp s (fun q ↦ f q ^ 2))

private theorem abs_weighted_sum_le (f g : Site → ℝ) :
    |m.volume * ∑ q, f q * g q| ≤ scalarSize m f * scalarSize m g := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (scalarSize_nonneg ..) (scalarSize_nonneg ..))
  rw [mul_pow, mul_pow, scalarSize_sq, scalarSize_sq]
  calc
    _ ≤ m.volume ^ 2 * ((∑ q, f q ^ 2) * ∑ q, g q ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)
    _ = _ := by ring

theorem scalarSize_add_le (f g : Site → ℝ) :
    scalarSize m (f + g) ≤ scalarSize m f + scalarSize m g := by
  apply le_of_sq_le_sq _ (add_nonneg (scalarSize_nonneg ..) (scalarSize_nonneg ..))
  have hexp : (∑ q, ((f + g) q) ^ 2) =
      (∑ q, f q ^ 2) + 2 * (∑ q, f q * g q) + ∑ q, g q ^ 2 := by
    simp only [Pi.add_apply, add_sq, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [scalarSize_sq, hexp, add_sq, scalarSize_sq, scalarSize_sq]
  linarith [(abs_le.mp (abs_weighted_sum_le m f g)).2]

theorem scalarSize_smul (a : ℝ) (f : Site → ℝ) :
    scalarSize m (a • f) = |a| * scalarSize m f := by
  apply (sq_eq_sq₀ (scalarSize_nonneg ..) (mul_nonneg (abs_nonneg _) (scalarSize_nonneg ..))).mp
  simp only [scalarSize_sq, mul_pow, sq_abs, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem scalarSize_neg (f : Site → ℝ) : scalarSize m (-f) = scalarSize m f := by
  simpa using scalarSize_smul m (-1) f

theorem scalarSize_sub_le (f g : Site → ℝ) :
    scalarSize m (f - g) ≤ scalarSize m f + scalarSize m g := by
  simpa only [sub_eq_add_neg, scalarSize_neg] using scalarSize_add_le m f (-g)

/-- A pointwise multiplier needs only an absolute bound on its real entries. -/
theorem scalarSize_mul_le {K : ℝ} (hK : 0 ≤ K) {k : Site → ℝ}
    (hk : ∀ q, |k q| ≤ K) (f : Site → ℝ) :
    scalarSize m (k * f) ≤ K * scalarSize m f := by
  apply le_of_sq_le_sq _ (mul_nonneg hK (scalarSize_nonneg ..))
  rw [scalarSize_sq, mul_pow, scalarSize_sq]
  calc
    _ ≤ m.volume * ∑ q, K ^ 2 * f q ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ m.volume_pos.le
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [Pi.mul_apply, mul_pow, ← sq_abs (k q)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hk q) 2) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem scalarSize_forwardAverage_le (s : Equiv.Perm Site) (f : Site → ℝ) :
    scalarSize m (forwardAverage s f) ≤ scalarSize m f := by
  have havg : forwardAverage s f = (1 / 2 : ℝ) • (f + f ∘ s) := rfl
  rw [havg, scalarSize_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := scalarSize_add_le m f (f ∘ s)
  rw [scalarSize_translate] at h
  linarith

end Scalar

/-- Scalar-array operator bound in the physical norm. -/
def ScalarOperatorBound [Fintype Site] (m : Grid Site) (T : Stencil Site) (a : ℝ) : Prop :=
  ∀ f, scalarSize m (T f) ≤ a * scalarSize m f

section Operators

variable [Fintype Site] {m : Grid Site}

private theorem ScalarOperatorBound.mul {T U : Stencil Site} {a b : ℝ}
    (hT : ScalarOperatorBound m T a) (hU : ScalarOperatorBound m U b) (ha : 0 ≤ a) :
    ScalarOperatorBound m (T * U) (a * b) := by
  intro f
  rw [Module.End.mul_apply, mul_assoc]
  exact (hT _).trans (mul_le_mul_of_nonneg_left (hU f) ha)

private theorem ScalarOperatorBound.add {T U : Stencil Site} {a b : ℝ}
    (hT : ScalarOperatorBound m T a) (hU : ScalarOperatorBound m U b) :
    ScalarOperatorBound m (T + U) (a + b) := by
  intro f
  rw [LinearMap.add_apply, add_mul]
  exact (scalarSize_add_le m _ _).trans (add_le_add (hT f) (hU f))

private theorem ScalarOperatorBound.comm_symm {T U : Stencil Site} {a : ℝ}
    (hTU : ScalarOperatorBound m (comm T U) a) : ScalarOperatorBound m (comm U T) a := by
  intro f
  have hrev : comm U T f = -(comm T U f) := by simp [HallGuideStress.comm]
  rw [hrev, scalarSize_neg]
  exact hTU f

variable (m)

theorem average_bound (i : Fin 3) : ScalarOperatorBound m (average m i) 1 := by
  intro f
  simpa only [average, one_mul] using scalarSize_forwardAverage_le m (axisWrap m i) f

theorem smooth_bound (i : Fin 3) : ScalarOperatorBound m (smooth m i) 1 := by
  intro f
  rw [one_mul]
  exact (scalarSize_forwardAverage_le m _ _).trans (scalarSize_forwardAverage_le m _ f)

theorem transverse_bound (i : Fin 3) : ScalarOperatorBound m (transverse m i) 1 := by
  simpa only [transverse, one_mul] using
    (smooth_bound m (i+1)).mul (smooth_bound m (i+2)) zero_le_one

theorem centered_bound (i : Fin 3) :
    ScalarOperatorBound m (centered m i) (axisSpacing m i)⁻¹ := by
  intro f
  let s := axisWrap m i
  let d := axisSpacing m i
  have hd : 0 < d⁻¹ := inv_pos.mpr (axisSpacing_pos m i)
  have hn : centered m i f = (d⁻¹ / 2) • (f ∘ s - f ∘ s.symm) := by
    ext q
    simp only [centered_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, s, d]
    ring
  rw [hn, scalarSize_smul, abs_of_nonneg (div_nonneg hd.le (by norm_num))]
  have h := scalarSize_sub_le m (f ∘ s) (f ∘ s.symm)
  rw [scalarSize_translate, scalarSize_translate] at h
  change d⁻¹ / 2 * _ ≤ d⁻¹ * _
  linarith only [mul_le_mul_of_nonneg_left h hd.le]

variable {m} {k : Site → ℝ} {D : Fin 3 → ℝ}

private theorem difference_products_le (hD : FirstDifferenceBound m k D) (i : Fin 3)
    (f : Site → ℝ) :
    let s := axisWrap m i
    let δ := forwardDifference s (axisSpacing m i) k
    scalarSize m (δ * (f ∘ s)) + scalarSize m ((δ ∘ s.symm) * (f ∘ s.symm)) ≤
      2 * (D i * scalarSize m f) := by
  dsimp only
  have hp := scalarSize_mul_le m (hD.nonneg i) (hD.bound i) (f ∘ axisWrap m i)
  have hm := scalarSize_mul_le m (hD.nonneg i)
    (k := forwardDifference (axisWrap m i) (axisSpacing m i) k ∘ (axisWrap m i).symm)
    (fun q ↦ hD.bound i ((axisWrap m i).symm q)) (f ∘ (axisWrap m i).symm)
  rw [scalarSize_translate] at hp hm
  linarith only [hp, hm]

/-- The centered commutator uses two shifted coefficient differences with
weights of magnitude one half. -/
theorem centered_comm_bound (hD : FirstDifferenceBound m k D) (i : Fin 3) :
    ScalarOperatorBound m (comm (centered m i) (multiply k)) (D i) := by
  intro f
  let s := axisWrap m i
  let δ := forwardDifference s (axisSpacing m i) k
  have he : comm (centered m i) (multiply k) f =
      (1 / 2 : ℝ) • (δ * (f ∘ s) + (δ ∘ s.symm) * (f ∘ s.symm)) := by
    ext q
    simp only [HallGuideStress.comm, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, centered_apply,
      multiply_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
      δ, s, forwardDifference_apply, Equiv.apply_symm_apply]
    ring
  rw [he, scalarSize_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := (scalarSize_add_le m _ _).trans (difference_products_le hD i f)
  linarith only [h]

/-- Each nonidentity shift in the three-point smoother has weight one quarter. -/
theorem smooth_comm_bound (hD : FirstDifferenceBound m k D) (i : Fin 3) :
    ScalarOperatorBound m (comm (smooth m i) (multiply k)) (axisSpacing m i * D i / 2) := by
  intro f
  let s := axisWrap m i
  let d := axisSpacing m i
  let δ := forwardDifference s d k
  have hd : 0 < d := axisSpacing_pos m i
  have he : comm (smooth m i) (multiply k) f =
      (d / 4) • (δ * (f ∘ s) - (δ ∘ s.symm) * (f ∘ s.symm)) := by
    ext q
    simp only [HallGuideStress.comm, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, smooth_apply,
      multiply_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,
      δ, s, d, forwardDifference_apply, Equiv.apply_symm_apply]
    field_simp [(axisSpacing_pos m i).ne']
    ring
  rw [he, scalarSize_smul, abs_of_nonneg (div_nonneg hd.le (by norm_num))]
  have h := (scalarSize_sub_le m _ _).trans (difference_products_le hD i f)
  change d / 4 * _ ≤ d * D i / 2 * _
  linarith only [mul_le_mul_of_nonneg_left h hd.le]

end Operators

/-- The coefficient-difference allowance for the two transverse smoothing factors. -/
def transverseWidth (m : Grid Site) (D : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  axisSpacing m (j+1) * D (j+1) / 2 + axisSpacing m (j+2) * D (j+2) / 2

private theorem transverseWidth_nonneg {m : Grid Site} {D : Fin 3 → ℝ} (hD : ∀ j, 0 ≤ D j)
    (j : Fin 3) : 0 ≤ transverseWidth m D j :=
  add_nonneg (div_nonneg (mul_nonneg (axisSpacing_pos ..).le (hD _)) (by norm_num))
    (div_nonneg (mul_nonneg (axisSpacing_pos ..).le (hD _)) (by norm_num))

section StressOperators

variable [Fintype Site] {m : Grid Site} {k : Site → ℝ} {D : Fin 3 → ℝ}

theorem transverse_comm_bound (hD : FirstDifferenceBound m k D) (j : Fin 3) :
    ScalarOperatorBound m (comm (transverse m j) (multiply k)) (transverseWidth m D j) := by
  have comm_mul (A B M : Stencil Site) : comm (A * B) M =
      comm A M * B + A * comm B M := by
    simp only [HallGuideStress.comm, sub_mul, mul_sub, mul_assoc]
    abel
  rw [transverse, comm_mul]
  have h₁ := (smooth_comm_bound hD (j+1)).mul (smooth_bound m (j+2))
    (div_nonneg (mul_nonneg (axisSpacing_pos ..).le (hD.nonneg _)) (by norm_num))
  have h₂ := (smooth_bound m (j+1)).mul (smooth_comm_bound hD (j+2)) zero_le_one
  simpa only [one_mul, mul_one, transverseWidth] using h₁.add h₂

theorem diagonal_bound (hD : FirstDifferenceBound m k D) (i j : Fin 3) :
    ScalarOperatorBound m (diagonal m k i j) (D i + transverseWidth m D j * (axisSpacing m i)⁻¹) := by
  have ht := (transverse_comm_bound hD j).comm_symm.mul (centered_bound m i)
    (transverseWidth_nonneg hD.nonneg j)
  unfold diagonal
  split_ifs
  · have hc := (transverse_bound m j).mul (centered_comm_bound hD i).comm_symm zero_le_one
    simpa only [one_mul, add_comm (D i)] using ht.add hc
  · have hc := (centered_comm_bound hD i).mul (transverse_bound m j) (hD.nonneg i)
    simpa only [mul_one] using hc.add ht

theorem offDiagonal_bound (hD : FirstDifferenceBound m k D) (j : Fin 3) :
    ScalarOperatorBound m (offDiagonal m k j) (D j) := by
  simpa only [offDiagonal, mul_one] using
    (centered_comm_bound hD j).mul (transverse_bound m j) (hD.nonneg j)

end StressOperators

private def lengthOn {α : Type*} (s : Finset α) (x : α → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ s, x j ^ 2)

private theorem lengthOn_sq {α : Type*} (s : Finset α) (x : α → ℝ) :
    lengthOn s x ^ 2 = ∑ j ∈ s, x j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem lengthOn_cs {α : Type*} (s : Finset α) (x y : α → ℝ) :
    (∑ j ∈ s, x j * y j) ≤ lengthOn s x * lengthOn s y :=
  Real.sum_mul_le_sqrt_mul_sqrt s x y

private theorem cs_two (a b c d : ℝ) :
    a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  nlinarith only [sq_nonneg (a * d - c * b)]

/-- The norm of the symmetric matrix with a single off-diagonal row and
column is the Euclidean length of that row. -/
private theorem star_sum_le (i : Fin 3) (D x y : Fin 3 → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    (∑ j ∈ Finset.univ.erase i, (x i * (D j * y j) + y i * (D j * x j))) ≤
      lengthOn (Finset.univ.erase i) D * lengthOn Finset.univ x * lengthOn Finset.univ y := by
  let s := Finset.univ.erase i
  have split (a : Fin 3 → ℝ) :
      a i ^ 2 + lengthOn s a ^ 2 = ∑ j, a j ^ 2 := by
    rw [lengthOn_sq, add_comm]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have htwo : x i * lengthOn s y + lengthOn s x * y i ≤
      lengthOn Finset.univ x * lengthOn Finset.univ y := by
    have h := cs_two (x i) (lengthOn s y) (lengthOn s x) (y i)
    rw [split, add_comm (lengthOn s y ^ 2), split] at h
    exact h
  change (∑ j ∈ s, _) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ x i * (lengthOn s D * lengthOn s y) + y i * (lengthOn s D * lengthOn s x) :=
      add_le_add (mul_le_mul_of_nonneg_left (lengthOn_cs s D y) (hx i))
        (mul_le_mul_of_nonneg_left (lengthOn_cs s D x) (hy i))
    _ = lengthOn s D * (x i * lengthOn s y + lengthOn s x * y i) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left htwo (Real.sqrt_nonneg _)

/-- Maximum of the transverse widths over the three physical components. -/
def maxTransverseWidth (m : Grid Site) (D : Fin 3 → ℝ) : ℝ :=
  max (transverseWidth m D 0) (max (transverseWidth m D 1) (transverseWidth m D 2))

private theorem width_le_max (m : Grid Site) (D : Fin 3 → ℝ) (j : Fin 3) :
    transverseWidth m D j ≤ maxTransverseWidth m D := by
  unfold maxTransverseWidth
  fin_cases j
  exacts [le_max_left .., (le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)]

/-- Diagonal operator allowance for the chosen guide direction. -/
def diagonalCap (m : Grid Site) (D : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  D i + maxTransverseWidth m D / axisSpacing m i

private theorem diagonalCap_nonneg {m : Grid Site} {D : Fin 3 → ℝ} (hD : ∀ i, 0 ≤ D i)
    (i : Fin 3) : 0 ≤ diagonalCap m D i :=
  add_nonneg (hD i) (div_nonneg ((transverseWidth_nonneg hD 0).trans (width_le_max m D 0))
    (axisSpacing_pos m i).le)

/-- The anisotropic coefficient for one coordinate of the guide. -/
def directionCap (m : Grid Site) (D : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  diagonalCap m D i + Real.sqrt (∑ j ∈ Finset.univ.erase i, D j ^ 2)

/-- Native form allowance from the actual first-sample differences. -/
def formCap (m : Grid Site) (guide : Triple) (D : Fin 3 → ℝ) : ℝ :=
  ∑ i, |coordinate guide i| * directionCap m D i

theorem formCap_nonneg (m : Grid Site) (guide : Triple) (D : Fin 3 → ℝ) (hD : ∀ i, 0 ≤ D i) :
    0 ≤ formCap m guide D :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
    (add_nonneg (diagonalCap_nonneg hD i) (Real.sqrt_nonneg _))

section Form

variable [Fintype Site]

private theorem component_length (m : Grid Site) (u : Density Site) :
    lengthOn Finset.univ (fun j ↦ scalarSize m (component u j)) = nativeSize m u := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (nativeSize_nonneg ..)).mp
  change lengthOn Finset.univ (fun j ↦ scalarSize m (component u j)) ^ 2 = _
  rw [lengthOn_sq, nativeSize_sq, metricPair_components, Fin.sum_univ_three]
  simp only [scalarSize_sq]
  change m.volume * (∑ q, u.x q ^ 2) + m.volume * (∑ q, u.y q ^ 2) +
    m.volume * (∑ q, u.z q ^ 2) = _
  simp only [scalarPair, sq]
  ring

private theorem normal_pair_le {m : Grid Site} {T : Stencil Site} {a : ℝ}
    (hT : ScalarOperatorBound m T a) (ha : 0 ≤ a) (u v : Density Site) (i j : Fin 3) :
    |pair m (normal m u i) (T (normal m v j))| ≤
      scalarSize m (component u i) * (a * scalarSize m (component v j)) := by
  have contract (z : Density Site) (l : Fin 3) :
      scalarSize m (normal m z l) ≤ scalarSize m (component z l) :=
    scalarSize_forwardAverage_le m _ _
  exact (abs_weighted_sum_le m _ _).trans (mul_le_mul (contract u i)
    ((hT _).trans (mul_le_mul_of_nonneg_left (contract v j) ha))
    (scalarSize_nonneg ..) (scalarSize_nonneg ..))

/-- Polarization incurs a single off-diagonal row norm in each guide direction. -/
theorem stressComponent_le {m : Grid Site} {k : Site → ℝ} {D : Fin 3 → ℝ}
    (hD : FirstDifferenceBound m k D) (i : Fin 3) (u v : Density Site) :
    |stressComponent m k i u v| ≤ directionCap m D i * nativeSize m u * nativeSize m v := by
  let x := fun j ↦ scalarSize m (component u j)
  let y := fun j ↦ scalarSize m (component v j)
  let s := Finset.univ.erase i
  let a := diagonalCap m D i
  let diag := fun j ↦ pair m (normal m u j) (diagonal m k i j (normal m v j))
  let side := fun j ↦ pair m (normal m u i) (offDiagonal m k j (normal m v j)) +
    pair m (normal m v i) (offDiagonal m k j (normal m u j))
  have ha : 0 ≤ a := diagonalCap_nonneg hD.nonneg i
  have hx : lengthOn Finset.univ x = nativeSize m u := component_length m u
  have hy : lengthOn Finset.univ y = nativeSize m v := component_length m v
  have hdiag (j : Fin 3) : |diag j| ≤ a * (x j * y j) := by
    have hcap : D i + transverseWidth m D j * (axisSpacing m i)⁻¹ ≤ a := by
      unfold a diagonalCap
      rw [div_eq_mul_inv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (width_le_max m D j)
        (inv_nonneg.mpr (axisSpacing_pos m i).le))
    have ht : ScalarOperatorBound m (diagonal m k i j) a := fun f ↦
      (diagonal_bound hD i j f).trans (mul_le_mul_of_nonneg_right hcap (scalarSize_nonneg ..))
    calc
      _ ≤ x j * (a * y j) := normal_pair_le ht ha u v j j
      _ = _ := by ring
  have hdiagSum : |∑ j, diag j| ≤ a * nativeSize m u * nativeSize m v := calc
    _ ≤ ∑ j, |diag j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, a * (x j * y j) := Finset.sum_le_sum fun j _ ↦ hdiag j
    _ = a * ∑ j, x j * y j := (Finset.mul_sum ..).symm
    _ ≤ a * (lengthOn Finset.univ x * lengthOn Finset.univ y) :=
      mul_le_mul_of_nonneg_left (lengthOn_cs _ _ _) ha
    _ = _ := by rw [hx, hy, mul_assoc]
  have hside (j : Fin 3) : |side j| ≤ x i * (D j * y j) + y i * (D j * x j) :=
    (abs_add_le ..).trans (add_le_add
      (normal_pair_le (offDiagonal_bound hD j) (hD.nonneg j) u v i j)
      (normal_pair_le (offDiagonal_bound hD j) (hD.nonneg j) v u i j))
  have hsideSum : |∑ j ∈ s, side j| ≤ lengthOn s D * nativeSize m u * nativeSize m v := calc
    _ ≤ ∑ j ∈ s, |side j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ s, (x i * (D j * y j) + y i * (D j * x j)) :=
      Finset.sum_le_sum fun j _ ↦ hside j
    _ ≤ lengthOn s D * lengthOn Finset.univ x * lengthOn Finset.univ y :=
      star_sum_le i D x y (fun _ ↦ scalarSize_nonneg ..) (fun _ ↦ scalarSize_nonneg ..)
    _ = _ := by rw [hx, hy]
  change |(∑ j, diag j) - ∑ j ∈ s, side j| ≤ (a + lengthOn s D) * _ * _
  calc
    _ ≤ |∑ j, diag j| + |∑ j ∈ s, side j| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (∑ j, diag j) (-∑ j ∈ s, side j)
    _ ≤ _ := (add_le_add hdiagSum hsideSum).trans_eq (by ring)

/-- Closed inputs include harmonic fields. The sampled coefficient may have either sign. -/
theorem nativeGuideForm_le (m : Grid Site) (k : Site → ℝ) (guide : Triple) (D : Fin 3 → ℝ)
    (hD : FirstDifferenceBound m k D) {u v : Density Site}
    (hu : divergence m u = 0) (hv : divergence m v = 0) :
    |nativeGuideForm m k guide u v| ≤ formCap m guide D * nativeSize m u * nativeSize m v := by
  rw [nativeGuideForm_eq_stress m k guide u v hu hv]
  calc
    _ ≤ ∑ i, |coordinate guide i * stressComponent m k i u v| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, |coordinate guide i| * (directionCap m D i * nativeSize m u * nativeSize m v) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (stressComponent_le hD i u v) (abs_nonneg _)
    _ = _ := by simp only [formCap, Finset.sum_mul, mul_assoc]

/-- Duality on exact curls, in the same volume metric as the stress estimate. -/
theorem nativeGuideOperator_le (m : Grid Site) (k : Site → ℝ) (guide : Triple) (D : Fin 3 → ℝ)
    (hD : FirstDifferenceBound m k D) (v : exactSector m) :
    nativeSize m (nativeGuideOperator m k guide v) ≤ formCap m guide D * nativeSize m v := by
  let w := nativeGuideOperator m k guide v
  have closed (u : exactSector m) : divergence m u = 0 := by
    obtain ⟨a, ha⟩ := u.property
    rw [← ha]
    exact divergence_curl m a
  have h := nativeGuideForm_le m k guide D hD (closed w) (closed v)
  rw [← metricPair_nativeGuideOperator m k guide w v] at h
  change |metricPair m w w| ≤ _ at h
  rw [← nativeSize_sq, abs_of_nonneg (sq_nonneg _)] at h
  change nativeSize m w ≤ _
  rcases (nativeSize_nonneg m w).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (formCap_nonneg m guide D hD.nonneg) (nativeSize_nonneg ..)
  · apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [h]

end Form

end

/-- info: 'Mhd.HallGuideFormBound.FirstDifferenceBound.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FirstDifferenceBound.translate

/-- info: 'Mhd.HallGuideFormBound.centered_comm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_comm_bound

/-- info: 'Mhd.HallGuideFormBound.smooth_comm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smooth_comm_bound

/-- info: 'Mhd.HallGuideFormBound.transverse_comm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transverse_comm_bound

/-- info: 'Mhd.HallGuideFormBound.nativeGuideForm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideForm_le

/-- info: 'Mhd.HallGuideFormBound.nativeGuideOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideOperator_le

end Mhd.HallGuideFormBound
