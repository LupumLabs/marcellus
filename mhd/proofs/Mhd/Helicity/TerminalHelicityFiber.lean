import Mhd.Helicity.HelicityContinuationMoments

/-!
# The signed endpoint interval at fixed magnetic and true-current observations

On the unit six-layer periodic strip the retained transverse field has three
values, `(0,1)`, `(0,-1)` and `(0,0)`. For a specified observation of the
fine and discarded energies and true currents, the native helicities of all
admissible periodic potentials fill a closed interval.
-/

namespace Mhd.TerminalHelicityFiber

noncomputable section

open Matrix
open Mhd.NativeHallGuide
open Mhd.HallAdjoint (Triple dot)
open Mhd.HallAdjoint.Periodic (Field)
open Mhd.HelicityRestriction.SixLayer (grid next nativeRecord restrictDensity)
open Mhd.HelicityContinuationMoments (Strip)

private theorem xWrap : grid.wraps.x = Equiv.refl _ := rfl
private theorem yWrap : grid.wraps.y = Equiv.refl _ := rfl
private theorem zWrap : grid.wraps.z = next := rfl
private theorem spacing : grid.spacing = (1, 1, 1) := rfl
private theorem volume : grid.volume = 1 := by norm_num [Grid.volume, spacing]
private theorem nextRow : ∀ i : Fin 6, next i = ![1, 2, 3, 4, 5, 0] i := by decide +kernel
private theorem prevRow : ∀ i : Fin 6, next.symm i = ![5, 0, 1, 2, 3, 4] i := by decide +kernel

/-- The transverse coarse record has nonzero retained data and zero periods. -/
def coarse : Density (Fin 3) := ![(0, 1, 0), (0, -1, 0), (0, 0, 0)]

private def retainedY : Strip := ![1, 1, -1, -1, 0, 0]

/-- The six discarded half-differences of the two transverse components. -/
def field (u v : Triple) : Density (Fin 6) := fun i ↦ (HelicityContinuationMoments.hidden u i, retainedY i + HelicityContinuationMoments.hidden v i, 0)

/-- A periodic primitive for the entire retained fiber, including the seam. -/
def potential (u v : Triple) : Density (Fin 6) :=
  ![(0, 0, 0), (1 + v.1, -u.1, 0), (2, 0, 0), (1 + v.2.1, -u.2.1, 0),
    (0, 0, 0), (v.2.2, -u.2.2, 0)]

theorem curl_potential (u v : Triple) : curl grid (potential u v) = field u v := by
  funext i
  fin_cases i <;>
    simp [curl, xWrap, yWrap, zWrap, spacing, Field.ofComponents, Field.x, Field.y, Field.z,
      field, HelicityContinuationMoments.hidden, retainedY, potential, nextRow, Prod.ext_iff] <;> ring

private theorem restrict_field (u v : Triple) : restrictDensity (field u v) = coarse := by
  funext j
  fin_cases j <;> simp [restrictDensity, field, retainedY, HelicityContinuationMoments.hidden, coarse, Prod.ext_iff] <;> ring

/-- Only the signed difference of the first two discarded x components
enters the endpoint helicity on this entire retained fiber. -/
theorem helicity_potential (u v : Triple) : helicity grid (potential u v) = 2 * (u.2.1 - u.1) := by
  rw [helicity, curl_potential]
  simp [wedge, metricPair, gatherEdges, gatherFaces, xWrap, yWrap, zWrap, volume,
    Module.End.mul_apply, HallAdjoint.Periodic.pair, dot, Field.ofComponents, Field.x, Field.y,
    Field.z, potential, field, retainedY, HelicityContinuationMoments.hidden, nextRow, Fin.sum_univ_succ]
  ring

private theorem energy_field (u v : Triple) : energy grid (field u v) = 2 + dot u u + dot v v := by
  simp [energy, metricPair, volume, HallAdjoint.Periodic.pair, dot, Fin.sum_univ_succ,
    field, retainedY, HelicityContinuationMoments.hidden]
  ring

/-- Discard the piecewise-constant prolongation of the actual coarse data. -/
def tail (b : Density (Fin 6)) : Density (Fin 6) :=
  b - fun i ↦ restrictDensity b ⟨i.val / 2, by omega⟩

/-- Norm squared in the native edge metric before gathering the current. -/
def currentSq (b : Density (Fin 6)) : ℝ := metricPair grid (current grid b) (current grid b)

abbrev Observations := (Density (Fin 3) × Triple × ℝ) × ℝ × ℝ × ℝ

/-- Coarse faces, three fine cut fluxes, fine energy, fine true-current
norm squared, discarded energy, and discarded true-current norm squared. -/
def observe (b : Density (Fin 6)) : Observations :=
  (nativeRecord b, currentSq b, energy grid (tail b), currentSq (tail b))

def common : Observations := ((coarse, 0, 4), 16, 2, 10)

private theorem tail_field (u v : Triple) :
    tail (field u v) = fun i ↦ (HelicityContinuationMoments.hidden u i, HelicityContinuationMoments.hidden v i, 0) := by
  rw [tail, restrict_field]
  funext i
  fin_cases i <;> simp [field, HelicityContinuationMoments.hidden, retainedY, coarse]

private def direction (s t : ℝ) : Triple := (s + t, -s + t, -2 * t)

private theorem observe_direction (s t : ℝ) (h : s ^ 2 + 3 * t ^ 2 = 1) :
    observe (field (direction s t) 0) = common := by
  simp only [observe, common, nativeRecord, restrict_field, energy_field, tail_field, Prod.mk.injEq]
  simp [currentSq, current, energy, metricPair, volume, HallAdjoint.Periodic.pair, dot,
    xWrap, yWrap, zWrap, spacing, Field.ofComponents, Field.x, Field.y, Field.z,
    field, HelicityContinuationMoments.hidden, retainedY, direction, prevRow, Fin.sum_univ_succ]
  (repeat' apply And.intro) <;> nlinarith only [h]

private theorem field_of_restriction (b : Density (Fin 6)) (hz : ∀ i, (b i).2.2 = 0)
    (hr : restrictDensity b = coarse) : ∃ u v, b = field u v := by
  have h₀ := congrFun hr 0
  have h₁ := congrFun hr 1
  have h₂ := congrFun hr 2
  change (((b 0).1 + (b 1).1) / 2, ((b 0).2.1 + (b 1).2.1) / 2, (b 0).2.2) = (0, 1, 0) at h₀
  change (((b 2).1 + (b 3).1) / 2, ((b 2).2.1 + (b 3).2.1) / 2, (b 2).2.2) = (0, -1, 0) at h₁
  change (((b 4).1 + (b 5).1) / 2, ((b 4).2.1 + (b 5).2.1) / 2, (b 4).2.2) = (0, 0, 0) at h₂
  simp only [Prod.mk.injEq] at h₀ h₁ h₂
  let u : Triple := ((b 0).1, (b 2).1, (b 4).1)
  let v : Triple := ((b 0).2.1 - 1, (b 2).2.1 + 1, (b 4).2.1)
  refine ⟨u, v, ?_⟩
  funext i
  refine Prod.ext ?_ (Prod.ext ?_ (hz i)) <;> fin_cases i <;>
    simp [field, HelicityContinuationMoments.hidden, retainedY, u, v] <;> linarith [h₀.1, h₀.2.1, h₁.1, h₁.2.1, h₂.1, h₂.2.1]

/-- One signed difference between two fine x-face values determines the
helicity on this coarse fiber. -/
theorem helicity_of_restriction (a : Density (Fin 6)) (hr : restrictDensity (curl grid a) = coarse) :
    helicity grid a = 2 * ((curl grid a 2).1 - (curl grid a 0).1) := by
  have hz (i : Fin 6) : (curl grid a i).2.2 = 0 := by
    simp [curl, xWrap, yWrap, spacing, Field.ofComponents, Field.x, Field.y, Field.z]
  obtain ⟨u, v, hb⟩ := field_of_restriction _ hz hr
  rw [helicity_gauge_invariant grid a (potential u v) (hb.trans (curl_potential u v).symm),
    helicity_potential, hb]
  rfl

/-- The exact attainable interval over *all* periodic edge potentials with
this measured record. Positive native energy and both true-current norms
allow every signed value in the interval. -/
theorem attained_iff (z : ℝ) :
    (∃ a : Density (Fin 6), observe (curl grid a) = common ∧ helicity grid a = z) ↔
      z ∈ Set.Icc (-4 : ℝ) 4 := by
  constructor
  · rintro ⟨a, hr, rfl⟩
    have hc : restrictDensity (curl grid a) = coarse := congrArg (fun d : Observations ↦ d.1.1) hr
    have he : energy grid (curl grid a) = 4 := congrArg (fun d : Observations ↦ d.1.2.2) hr
    have hz (i : Fin 6) : (curl grid a i).2.2 = 0 := by
      simp [curl, xWrap, yWrap, spacing, Field.ofComponents, Field.x, Field.y, Field.z]
    obtain ⟨u, v, hb⟩ := field_of_restriction _ hz hc
    rw [helicity_gauge_invariant grid a (potential u v) (hb.trans (curl_potential u v).symm),
      helicity_potential]
    rw [hb, energy_field] at he
    unfold dot at he
    have hd : (u.2.1 - u.1) ^ 2 ≤ 4 := by
      nlinarith only [he, sq_nonneg (u.1 + u.2.1), sq_nonneg u.2.2, sq_nonneg v.1,
        sq_nonneg v.2.1, sq_nonneg v.2.2]
    constructor <;> nlinarith only [hd, sq_nonneg (u.2.1 - u.1 - 2), sq_nonneg (u.2.1 - u.1 + 2)]
  · intro hz
    let s := -z / 4
    have hs : 0 ≤ (1 - s ^ 2) / 3 := by
      dsimp [s]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
    let t := Real.sqrt ((1 - s ^ 2) / 3)
    have ht : t ^ 2 = (1 - s ^ 2) / 3 := Real.sq_sqrt hs
    refine ⟨potential (direction s t) 0, ?_, ?_⟩
    · rw [curl_potential]
      exact observe_direction s t (by nlinarith only [ht])
    · rw [helicity_potential]
      dsimp [direction, s]
      ring

/-- Exact worst-case absolute error of any proposed scalar at the common
record. The optimal center is zero and its sharp error is four. -/
theorem error_budget_iff (center budget : ℝ) :
    (∀ a : Density (Fin 6), observe (curl grid a) = common → |helicity grid a - center| ≤ budget) ↔
      4 + |center| ≤ budget := by
  constructor
  · intro h
    obtain ⟨a, ha, hz⟩ := (attained_iff (-4)).2 (by constructor <;> norm_num)
    obtain ⟨b, hb, hw⟩ := (attained_iff 4).2 (by constructor <;> norm_num)
    have hl := (abs_le.mp (h a ha)).1
    have hu := (abs_le.mp (h b hb)).2
    rw [hz] at hl
    rw [hw] at hu
    rcases le_total 0 center with hp | hn
    · rw [abs_of_nonneg hp]
      linarith
    · rw [abs_of_nonpos hn]
      linarith
  · intro h a ha
    have hz := (attained_iff (helicity grid a)).1 ⟨a, ha, rfl⟩
    exact abs_le.mpr ⟨by linarith [hz.1, le_abs_self center],
      by linarith [hz.2, neg_le_abs center]⟩

/-- Componentwise square profiles preserve the locally resolved unsigned values. -/
def squareProfile (b : Density (Fin 6)) : Density (Fin 6) := fun i ↦
  ((b i).1 ^ 2, (b i).2.1 ^ 2, (b i).2.2 ^ 2)

/-- Instantaneous signed Hall guide exchange for the fluctuation of the
supplied potential in the common unit axial guide. -/
def guideRate (k : Strip) (a : Density (Fin 6)) : ℝ :=
  2 * wedge grid (electricField grid k (totalField grid (0, 0, 1) a)) (constant (0, 0, 1))

private theorem total_potential (u v : Triple) :
    totalField grid (0, 0, 1) (potential u v) =
      HelicityContinuationMoments.stripField (HelicityContinuationMoments.hidden u)
        (retainedY + HelicityContinuationMoments.hidden v) := by
  rw [totalField, curl_potential]
  funext i
  simp [field, constant, HelicityContinuationMoments.stripField]

private theorem hidden_neg (u : Triple) :
    HelicityContinuationMoments.hidden (-u) = -(HelicityContinuationMoments.hidden u) := by
  funext i
  fin_cases i <;> simp [HelicityContinuationMoments.hidden]

private theorem current_profile_reflection (u v : Triple) :
    squareProfile (current grid (field (-u) v)) = squareProfile (current grid (field u v)) := by
  funext i
  simp [squareProfile, current, xWrap, yWrap, zWrap, spacing,
    Field.ofComponents, Field.x, Field.y, Field.z, field, hidden_neg]
  ring

private theorem guideRate_reflection (k : Strip) (u v : Triple) :
    guideRate k (potential (-u) v) = guideRate k (potential u v) := by
  simp only [guideRate, total_potential, HelicityContinuationMoments.native_rate, hidden_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [HelicityContinuationMoments.centralDiff, HelicityContinuationMoments.smooth, Pi.neg_apply]
  ring

/-- Both extremizers agree even on every component of the fine magnetic and
true-current square profiles and the instantaneous guide rate for every
sampled coefficient. Their signed endpoint helicities differ by eight. -/
theorem extremal_profiles :
    let a := potential (direction 1 0) 0
    let b := potential (direction (-1) 0) 0
    observe (curl grid a) = common ∧ observe (curl grid b) = common ∧
      squareProfile (curl grid a) = squareProfile (curl grid b) ∧
      squareProfile (current grid (curl grid a)) = squareProfile (current grid (curl grid b)) ∧
      (∀ k, guideRate k a = guideRate k b) ∧ helicity grid a = -4 ∧ helicity grid b = 4 := by
  dsimp only
  rw [curl_potential, curl_potential, helicity_potential, helicity_potential]
  refine ⟨observe_direction 1 0 (by norm_num), observe_direction (-1) 0 (by norm_num), ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [squareProfile, field, HelicityContinuationMoments.hidden, retainedY, direction]
  · have he : direction (-1) 0 = -(direction 1 0) := by norm_num [direction]
    rw [he, current_profile_reflection]
  · have he : direction (-1) 0 = -(direction 1 0) := by norm_num [direction]
    intro k
    rw [he, guideRate_reflection]
  · norm_num [direction]

end

/-- info: 'Mhd.TerminalHelicityFiber.helicity_of_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms helicity_of_restriction

/-- info: 'Mhd.TerminalHelicityFiber.attained_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attained_iff

/-- info: 'Mhd.TerminalHelicityFiber.error_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms error_budget_iff

/-- info: 'Mhd.TerminalHelicityFiber.extremal_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extremal_profiles

end Mhd.TerminalHelicityFiber
