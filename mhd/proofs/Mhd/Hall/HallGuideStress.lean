import Mhd.Hall.HallGuideCovariance
import Mathlib.Tactic.FinCases

/-!
# Polarized stress identity for native Hall guide exchange

The scalar arrays keep their lower-vertex anchors and cell-volume weight. A
common three-axis smoothing of the forward divergence cancels on each closed
input. The remaining terms involve commutators with the sampled coefficient.
-/

namespace Mhd.HallGuideStress

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (Field)
open Mhd.NativeHallGuide
open Mhd.HallTerminalObservation (nativeGuideForm nativeGuideForm_apply)
open scoped BigOperators

noncomputable section

variable {Site : Type*}

def coordinate (h : Triple) : Fin 3 → ℝ := ![h.1, h.2.1, h.2.2]

def component (u : Density Site) : Fin 3 → Scalar Site := ![u.x, u.y, u.z]

def axisWrap (m : Grid Site) : Fin 3 → Equiv.Perm Site := ![m.wraps.x, m.wraps.y, m.wraps.z]

def axisSpacing (m : Grid Site) : Fin 3 → ℝ := coordinate m.spacing

theorem axisSpacing_pos (m : Grid Site) (i : Fin 3) : 0 < axisSpacing m i := by
  fin_cases i
  exacts [m.spacing_pos.1, m.spacing_pos.2.1, m.spacing_pos.2.2]

theorem axisWrap_commute (m : Grid Site) (i j : Fin 3) : Commute (axisWrap m i) (axisWrap m j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact Commute.refl _ | exact m.wraps.xy | exact m.wraps.xz | exact m.wraps.yz |
            exact m.wraps.xy.symm | exact m.wraps.xz.symm | exact m.wraps.yz.symm

def average (m : Grid Site) (i : Fin 3) : Stencil Site := forwardAverage (axisWrap m i)

def smooth (m : Grid Site) (i : Fin 3) : Stencil Site := smoothing (axisWrap m i)

/-- The two transverse three-point averages in the gathered paired field. -/
def transverse (m : Grid Site) (i : Fin 3) : Stencil Site := smooth m (i+1) * smooth m (i+2)

def centered (m : Grid Site) (i : Fin 3) : Stencil Site :=
  forwardAverage (axisWrap m i).symm * forwardDifference (axisWrap m i) (axisSpacing m i)

def normal (m : Grid Site) (u : Density Site) (i : Fin 3) : Scalar Site :=
  average m i (component u i)

def multiply (k : Scalar Site) : Stencil Site where
  toFun f q := k q * f q
  map_add' f g := by ext q; exact mul_add _ _ _
  map_smul' r f := by ext q; exact mul_left_comm _ _ _

def comm (T U : Stencil Site) : Stencil Site := T * U - U * T

/-- The stress on component `j` for guide direction `i`. The diagonal case
uses forward closure in the `i` direction. -/
def diagonal (m : Grid Site) (k : Scalar Site) (i j : Fin 3) : Stencil Site :=
  if j = i then
    comm (multiply k) (transverse m j) * centered m i +
      transverse m j * comm (multiply k) (centered m i)
  else
    comm (centered m i) (multiply k) * transverse m j +
      comm (multiply k) (transverse m j) * centered m i

def offDiagonal (m : Grid Site) (k : Scalar Site) (j : Fin 3) : Stencil Site :=
  comm (centered m j) (multiply k) * transverse m j

/-- Cell-volume weighted scalar-array pairing. -/
def pair [Fintype Site] (m : Grid Site) (f g : Scalar Site) : ℝ := m.volume * scalarPair f g

def stressComponent [Fintype Site] (m : Grid Site) (k : Scalar Site) (i : Fin 3)
    (u v : Density Site) : ℝ :=
  (∑ j, pair m (normal m u j) (diagonal m k i j (normal m v j))) -
    ∑ j ∈ Finset.univ.erase i,
      (pair m (normal m u i) (offDiagonal m k j (normal m v j)) +
       pair m (normal m v i) (offDiagonal m k j (normal m u j)))

@[simp] theorem multiply_apply (k f : Scalar Site) (q : Site) : multiply k f q = k q * f q := rfl

theorem smooth_apply (m : Grid Site) (i : Fin 3) (f : Scalar Site) (q : Site) :
    smooth m i f q = (2 * f q + f (axisWrap m i q) + f ((axisWrap m i).symm q)) / 4 := by
  simp only [smooth, smoothing, Module.End.mul_apply, forwardAverage_apply, Equiv.symm_apply_apply]
  ring

theorem centered_apply (m : Grid Site) (i : Fin 3) (f : Scalar Site) (q : Site) :
    centered m i f q = (axisSpacing m i)⁻¹ * (f (axisWrap m i q) - f ((axisWrap m i).symm q)) / 2 := by
  simp only [centered, Module.End.mul_apply, forwardAverage_apply, forwardDifference_apply,
    Equiv.apply_symm_apply]
  ring

private theorem average_centered_commute (m : Grid Site) (i j : Fin 3) :
    Commute (average m i) (centered m j) :=
  (average_commute (axisWrap_commute m i j).inv_right).mul_right
    (average_difference_commute (axisWrap_commute m i j) _)

private theorem centered_smooth_commute (m : Grid Site) (i j : Fin 3) :
    Commute (centered m i) (smooth m j) :=
  (average_smoothing_commute (axisWrap_commute m i j).inv_left).mul_left
    (difference_smoothing_commute (axisWrap_commute m i j) _)

private theorem centered_transverse_apply (m : Grid Site) (i j : Fin 3) (f : Scalar Site) :
    centered m i (transverse m j f) = transverse m j (centered m i f) :=
  DFunLike.congr_fun ((centered_smooth_commute m i (j+1)).mul_right
    (centered_smooth_commute m i (j+2))).eq f

/-- Gathering the backward difference gives the same centered stencil even
when the normal average has a kernel. -/
theorem average_backwardDifference (m : Grid Site) (i : Fin 3) :
    average m i * backwardDifference (axisWrap m i) (axisSpacing m i) = centered m i :=
  centered_eq _ _

theorem centered_average (m : Grid Site) (i : Fin 3) :
    centered m i * average m i =
      smooth m i * forwardDifference (axisWrap m i) (axisSpacing m i) := by
  rw [(average_centered_commute m i i).symm.eq]
  exact (mul_assoc _ _ _).symm

private theorem gathered_difference (m : Grid Site) (j l : Fin 3) (f g : Scalar Site) :
    (average m j * average m l) (backwardDifference (axisWrap m j) (axisSpacing m j) f -
      backwardDifference (axisWrap m l) (axisSpacing m l) g) =
      centered m j (average m l f) - centered m l (average m j g) := by
  have hac : Commute (average m j) (average m l) := average_commute (axisWrap_commute m j l)
  have h₁ : (average m j * average m l) * backwardDifference (axisWrap m j) (axisSpacing m j) =
      centered m j * average m l := by
    rw [hac.eq, mul_assoc, average_backwardDifference,
      (average_centered_commute m l j).eq]
  have h₂ : (average m j * average m l) * backwardDifference (axisWrap m l) (axisSpacing m l) =
      centered m l * average m j := by
    rw [mul_assoc, average_backwardDifference, (average_centered_commute m j l).eq]
  exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (DFunLike.congr_fun h₁ f) (DFunLike.congr_fun h₂ g))

private theorem gathered_current (m : Grid Site) (u : Density Site) (i : Fin 3) :
    component (gatherEdges m (current m u)) i =
      centered m (i+1) (normal m u (i+2)) - centered m (i+2) (normal m u (i+1)) := by
  fin_cases i
  exacts [gathered_difference m 1 2 u.z u.y, gathered_difference m 2 0 u.x u.z,
    gathered_difference m 0 1 u.y u.x]

private theorem gathered_field (m : Grid Site) (u : Density Site) (i : Fin 3) :
    component (gatherEdges m (pairing m u)) i = transverse m i (normal m u i) := by
  rw [gather_pairing]
  fin_cases i <;> rfl

private def common (m : Grid Site) : Stencil Site := smooth m 0 * (smooth m 1 * smooth m 2)

private theorem transverse_smooth (m : Grid Site) (j : Fin 3) : transverse m j * smooth m j = common m := by
  have h (i l : Fin 3) : Commute (smooth m i) (smooth m l) := smoothing_commute (axisWrap_commute m i l)
  fin_cases j
  · exact ((h 1 0).mul_left (h 2 0)).eq
  · change (smooth m 2 * smooth m 0) * smooth m 1 = smooth m 0 * (smooth m 1 * smooth m 2)
    rw [(h 2 0).eq, mul_assoc, (h 2 1).eq]
  · exact mul_assoc _ _ _

private theorem centered_transverse_normal (m : Grid Site) (v : Density Site) (j : Fin 3) :
    centered m j (transverse m j (normal m v j)) =
      common m (forwardDifference (axisWrap m j) (axisSpacing m j) (component v j)) := by
  rw [centered_transverse_apply]
  change ((transverse m j) * (centered m j * average m j)) (component v j) = _
  rw [centered_average, ← mul_assoc, transverse_smooth]
  rfl

private theorem sum_centered_transverse (m : Grid Site) (v : Density Site) (hv : divergence m v = 0) :
    (∑ j, centered m j (transverse m j (normal m v j))) = 0 := by
  simp only [centered_transverse_normal, ← map_sum, Fin.sum_univ_three]
  change common m (divergence m v) = 0
  rw [hv, map_zero]

private theorem diagonal_self_apply (m : Grid Site) (k : Scalar Site) (i : Fin 3) (g : Scalar Site) :
    diagonal m k i i g =
      multiply k (centered m i (transverse m i g)) - transverse m i (centered m i (multiply k g)) := by
  rw [diagonal, if_pos rfl]
  simp only [comm, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply, map_sub, centered_transverse_apply]
  abel

private theorem diagonal_other_apply (m : Grid Site) (k : Scalar Site) {i j : Fin 3}
    (hji : j ≠ i) (g : Scalar Site) :
    diagonal m k i j g =
      centered m i (multiply k (transverse m j g)) - transverse m j (multiply k (centered m i g)) := by
  simp only [diagonal, if_neg hji, comm, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply, centered_transverse_apply]
  abel

variable [Fintype Site]

private theorem pair_comm (m : Grid Site) (f g : Scalar Site) : pair m f g = pair m g f := by
  rw [pair, scalarPair_comm, ← pair]

private theorem pair_sub_left (m : Grid Site) (f g a : Scalar Site) :
    pair m (f - g) a = pair m f a - pair m g a := by
  simp only [pair, scalarPair_sub_left, mul_sub]

private theorem pair_sub_right (m : Grid Site) (f g a : Scalar Site) :
    pair m f (g - a) = pair m f g - pair m f a := by
  simp only [pair, scalarPair_sub_right, mul_sub]

private theorem pair_centered_left (m : Grid Site) (i : Fin 3) (f g : Scalar Site) :
    pair m (centered m i f) g = -pair m f (centered m i g) := by
  have h := centered_skew (axisWrap m i) (axisSpacing m i) g f
  change scalarPair g (centered m i f) = scalarPair (-centered m i g) f at h
  rw [scalarPair_neg_left, scalarPair_comm g, scalarPair_comm (centered m i g)] at h
  simp only [pair, h, mul_neg]

private theorem pair_transverse_right (m : Grid Site) (j : Fin 3) (f g : Scalar Site) :
    pair m f (transverse m j g) = pair m (transverse m j f) g := by
  have h : Adjoints (transverse m j) (transverse m j) :=
    self_adjoint_product (smoothing_adjoint _) (smoothing_adjoint _)
      (smoothing_commute (axisWrap_commute m (j+1) (j+2)))
  simp only [pair, h f g]

private theorem pair_multiply_right (m : Grid Site) (k f g : Scalar Site) :
    pair m f (multiply k g) = pair m (multiply k f) g := by
  simp only [pair, scalarPair, multiply_apply, mul_left_comm, mul_assoc]

private theorem other_sum (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j = f (i+1) + f (i+2) := by
  have h : ∀ l : Fin 3, Finset.univ.erase l = {l+1, l+2} := by decide
  have hne : ∀ l : Fin 3, l+1 ≠ l+2 := by decide
  simp [h, hne]

private def crossed (m : Grid Site) (k : Scalar Site) (i : Fin 3) (U W : Density Site) : ℝ :=
  pair m (component U (i+1)) (multiply k (component W (i+2))) -
  pair m (component U (i+2)) (multiply k (component W (i+1)))

private theorem dot_sum (m : Grid Site) (k : Scalar Site) (guide : Triple) (U W : Density Site) :
    m.volume * (∑ q, dot (hallCross (k q) (U q) (W q)) guide) =
      ∑ i, coordinate guide i * crossed m k i U W := by
  rw [Fin.sum_univ_three]
  change _ = guide.1 * (pair m U.y (multiply k W.z) - pair m U.z (multiply k W.y)) +
    guide.2.1 * (pair m U.z (multiply k W.x) - pair m U.x (multiply k W.z)) +
    guide.2.2 * (pair m U.x (multiply k W.y) - pair m U.y (multiply k W.x))
  simp only [pair, scalarPair, multiply_apply, ← Finset.sum_sub_distrib,
    ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [dot, hallCross, Field.x, Field.y, Field.z]
  ring

private def rawEntry (m : Grid Site) (k : Scalar Site) (i j : Fin 3) (u v : Density Site) : ℝ :=
  pair m (centered m j (normal m u i)) (multiply k (transverse m j (normal m v j))) -
    pair m (centered m i (normal m u j)) (multiply k (transverse m j (normal m v j)))

private theorem crossed_eq_sum (m : Grid Site) (k : Scalar Site) (i : Fin 3) (u v : Density Site) :
    crossed m k i (gatherEdges m (current m u)) (gatherEdges m (pairing m v)) =
      ∑ j ∈ Finset.univ.erase i, rawEntry m k i j u v := by
  have h₁ : ∀ x : Fin 3, x+1+1 = x+2 := by decide
  have h₂ : ∀ x : Fin 3, x+1+2 = x := by decide
  have h₃ : ∀ x : Fin 3, x+2+1 = x := by decide
  have h₄ : ∀ x : Fin 3, x+2+2 = x+1 := by decide
  simp only [crossed, gathered_current, gathered_field, h₁, h₂, h₃, h₄, pair_sub_left,
    other_sum, rawEntry]
  ring

private def directTerm (m : Grid Site) (k : Scalar Site) (i j : Fin 3) (u v : Density Site) : ℝ :=
  pair m (normal m u i) (multiply k (centered m j (transverse m j (normal m v j))))

private def offTerm (m : Grid Site) (k : Scalar Site) (i j : Fin 3) (u v : Density Site) : ℝ :=
  pair m (normal m u i) (offDiagonal m k j (normal m v j))

private def normalTerm (m : Grid Site) (k : Scalar Site) (i j : Fin 3) (u v : Density Site) : ℝ :=
  pair m (centered m i (normal m u j)) (multiply k (transverse m j (normal m v j)))

private theorem rawEntry_parts (m : Grid Site) (k : Scalar Site) (i j : Fin 3) (u v : Density Site) :
    rawEntry m k i j u v = -directTerm m k i j u v - offTerm m k i j u v - normalTerm m k i j u v := by
  simp only [rawEntry, directTerm, offTerm, offDiagonal, comm, Module.End.mul_apply,
    LinearMap.sub_apply, pair_sub_right, normalTerm, pair_centered_left]
  ring

private theorem directTerm_sum (m : Grid Site) (k : Scalar Site) (i : Fin 3) (u v : Density Site)
    (hv : divergence m v = 0) : ∑ j, directTerm m k i j u v = 0 := by
  have h := congrArg (fun f => pair m (normal m u i) (multiply k f)) (sum_centered_transverse m v hv)
  simp only [Fin.sum_univ_three, map_add, map_zero, pair, scalarPair_add_right, mul_add] at h
  simpa only [Fin.sum_univ_three, directTerm, pair, scalarPair, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero] using h

private theorem crossed_parts (m : Grid Site) (k : Scalar Site) (i : Fin 3) (u v : Density Site)
    (hv : divergence m v = 0) :
    crossed m k i (gatherEdges m (current m u)) (gatherEdges m (pairing m v)) =
      directTerm m k i i u v - (∑ j ∈ Finset.univ.erase i, offTerm m k i j u v) -
        ∑ j ∈ Finset.univ.erase i, normalTerm m k i j u v := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 3))
    (fun j => directTerm m k i j u v) (Finset.mem_univ i)
  rw [directTerm_sum m k i u v hv] at h
  simp only [crossed_eq_sum, rawEntry_parts, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linarith only [h]

private theorem transpose_direct (m : Grid Site) (k : Scalar Site) (i : Fin 3) (a b : Scalar Site) :
    pair m b (multiply k (centered m i (transverse m i a))) =
      -pair m a (transverse m i (centered m i (multiply k b))) := by
  rw [pair_multiply_right, pair_comm m (multiply k b), pair_centered_left, ← pair_transverse_right]

private theorem diagonal_self (m : Grid Site) (k : Scalar Site) (i : Fin 3) (u v : Density Site) :
    pair m (normal m u i) (diagonal m k i i (normal m v i)) =
      directTerm m k i i u v + directTerm m k i i v u := by
  simp only [diagonal_self_apply, pair_sub_right, directTerm]
  rw [transpose_direct m k i (normal m u i) (normal m v i)]
  ring

private theorem transpose_normal (m : Grid Site) (k : Scalar Site) (i j : Fin 3) (a b : Scalar Site) :
    pair m (centered m i b) (multiply k (transverse m j a)) =
      pair m a (transverse m j (multiply k (centered m i b))) := by
  rw [pair_multiply_right, pair_transverse_right, pair_comm]

private theorem diagonal_other (m : Grid Site) (k : Scalar Site) {i j : Fin 3}
    (hji : j ≠ i) (u v : Density Site) :
    pair m (normal m u j) (diagonal m k i j (normal m v j)) =
      -normalTerm m k i j u v - normalTerm m k i j v u := by
  simp only [diagonal_other_apply m k hji, pair_sub_right, normalTerm]
  rw [transpose_normal m k i j (normal m u j) (normal m v j), pair_centered_left]
  ring

private theorem polarized_component (m : Grid Site) (k : Scalar Site) (i : Fin 3) (u v : Density Site)
    (hu : divergence m u = 0) (hv : divergence m v = 0) :
    crossed m k i (gatherEdges m (current m u)) (gatherEdges m (pairing m v)) +
      crossed m k i (gatherEdges m (current m v)) (gatherEdges m (pairing m u)) =
        stressComponent m k i u v := by
  let d := fun j => pair m (normal m u j) (diagonal m k i j (normal m v j))
  have hsum : (∑ j ∈ Finset.univ.erase i, d j) + d i = ∑ j, d j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hrest : (∑ j ∈ Finset.univ.erase i, d j) =
      -(∑ j ∈ Finset.univ.erase i, normalTerm m k i j u v) -
        ∑ j ∈ Finset.univ.erase i, normalTerm m k i j v u := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ diagonal_other m k (Finset.ne_of_mem_erase hj) u v
  have hself : d i = directTerm m k i i u v + directTerm m k i i v u := diagonal_self m k i u v
  rw [hrest, hself] at hsum
  rw [crossed_parts m k i u v hv, crossed_parts m k i v u hu]
  change _ = (∑ j, d j) - ∑ j ∈ Finset.univ.erase i, (offTerm m k i j u v + offTerm m k i j v u)
  rw [Finset.sum_add_distrib, ← hsum]
  ring

/-- Weighted stress decomposition of the signed native polarization on closed
fields. The proof uses only the adjoints and commutation of the periodic wraps. -/
theorem nativeGuideForm_eq_stress (m : Grid Site) (k : Scalar Site) (guide : Triple) (u v : Density Site)
    (hu : divergence m u = 0) (hv : divergence m v = 0) :
    nativeGuideForm m k guide u v = ∑ i, coordinate guide i * stressComponent m k i u v := by
  rw [nativeGuideForm_apply, mul_add, dot_sum, dot_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, polarized_component m k i u v hu hv]

end

end Mhd.HallGuideStress
