import Mhd.Hall.HallMidpointDirectional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Singularity of an output-masked Hall solve on a signed slab

The physical operator on the unit torus uses the native backward curl,
transverse edge averages, cellwise cross product, adjoint scatter and forward
curl. Its homogeneous inverses at two different coefficients need not remain
injective when their **outputs** are spliced together. We exhibit a real mode
on a 4 × 4 × 4 grid and check a polynomial witness directly against this stencil.
-/

namespace Mhd.HallInterfaceObstruction

open HallAdjoint (Triple hallCross)
open HallAdjoint.Periodic (cartesian Field)
open HallMidpoint
open HallTerminalObservation (nativeSize)
open NativeHallGuide

noncomputable section

abbrev Site := Fin 4 × Fin 4 × Fin 4
abbrev Vector := Density Site
abbrev Profile := Fin 4 → ℝ

def grid : Grid Site where
  wraps := cartesian 4 4 4
  spacing := (1 / 4, 1 / 4, 1 / 4)
  spacing_pos := by norm_num

def guide : Triple := (0, 1, 0)

/-- The frozen field is just the guide. The midpoint multiplier is 1/2. -/
def physical (k : Site → ℝ) : Module.End ℝ Vector :=
  guidePreconditioner grid k guide 1

def bulk (a : ℝ) := physical (fun _ ↦ a)

theorem physical_bijective (k : Site → ℝ) : Function.Bijective (physical k) := by
  have hi := guidePreconditioner_injective grid k guide 1
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem bulk_bijective (a : ℝ) : Function.Bijective (bulk a) :=
  physical_bijective _

def solve (a : ℝ) : Vector ≃ₗ[ℝ] Vector :=
  (LinearEquiv.ofBijective (bulk a) (bulk_bijective a)).symm

@[simp] theorem solve_bulk (a : ℝ) (u : Vector) : solve a (bulk a u) = u :=
  (LinearEquiv.ofBijective (bulk a) (bulk_bijective a)).symm_apply_apply u

/-- Both homogeneous solves receive the entire load. -/
def outputMask (a b : ℝ) : Module.End ℝ Vector where
  toFun f q := if q.1.val < 2 then solve a f q else solve b f q
  map_add' u v := by
    funext q
    by_cases hq : q.1.val < 2 <;> simp only [hq, if_true, if_false, map_add, Pi.add_apply]
  map_smul' c u := by
    funext q
    by_cases hq : q.1.val < 2 <;>
      simp only [hq, if_true, if_false, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Real quadratures at tangential Fourier indices (1, 0). -/
def cosine : Profile := ![1, 0, -1, 0]
def sine : Profile := ![0, 1, 0, -1]

private theorem cos_next (j : Fin 4) : cosine (j + 1) = -sine j := by
  fin_cases j <;> norm_num [cosine, sine, Fin.add_def, Fin.sub_def, -zero_sub]

private theorem cos_prev (j : Fin 4) : cosine (j - 1) = sine j := by
  fin_cases j <;> norm_num [cosine, sine, Fin.add_def, Fin.sub_def, -zero_sub]

private theorem sin_next (j : Fin 4) : sine (j + 1) = cosine j := by
  fin_cases j <;> norm_num [cosine, sine, Fin.add_def, Fin.sub_def, -zero_sub]

private theorem sin_prev (j : Fin 4) : sine (j - 1) = -cosine j := by
  fin_cases j <;> norm_num [cosine, sine, Fin.add_def, Fin.sub_def, -zero_sub]

/-- The middle component carries a relative phase factor 1+i. -/
def mode (x y z : Profile) : Vector :=
  fun (i, j, _) ↦ (x i * cosine j, y i * (cosine j - sine j), z i * cosine j)

def diff (v : Profile) (i : Fin 4) := v (i + 1) - v (i - 1)

def third (x y : Profile) (i : Fin 4) := x i + x (i + 1) - diff y i

private theorem constant_pairing : pairing grid (constant guide) = constant guide := by
  simp only [pairing, LinearMap.comp_apply, gatherFaces_constant]
  funext q
  simp [scatter, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z,
    constant, guide]

private theorem gathered_mode (x y z : Profile) :
    gatherEdges grid (current grid (mode x y z)) =
      fun (i, j, _) ↦ (-4 * z i * sine j, -2 * diff z i * cosine j,
        2 * third x y i * sine j) := by
  funext ⟨i, j, l⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [gatherEdges, current, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y,
      Field.z, mode, grid, cartesian, cos_next, cos_prev, sin_next, sin_prev, third, diff] <;> ring

/-- The normal stencil follows from the real space gathers, with no Fourier
diagonalization assumption. -/
theorem bulk_mode (a : ℝ) (x y z : Profile) :
    bulk a (mode x y z) = mode
      (fun i ↦ x i - 4 * a * (z i + z (i - 1)))
      (fun i ↦ y i - 2 * a * diff z i)
      (fun i ↦ z i + 4 * a * third x y i) := by
  change mode x y z - (1 / 2 : ℝ) • bilinearRate grid (fun _ ↦ a)
    (mode x y z) (constant guide) = _
  simp only [bilinearRate, bilinearElectric, constant_pairing, gatherEdges_constant,
    gathered_mode]
  funext ⟨i, j, l⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [curl, scatter, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y,
      Field.z, mode, grid, cartesian, sin_next, sin_prev, diff,
      constant, guide, hallCross, smul_eq_mul] <;> ring

private theorem bulk_affine (a : ℝ) (u : Vector) :
    bulk a u = u + a • (bulk 1 u - u) := by
  have scale : bilinearElectric grid (fun _ ↦ a) u (constant guide) =
      a • bilinearElectric grid (fun _ ↦ 1) u (constant guide) := by
    unfold bilinearElectric
    rw [← map_smul]
    congr 1
    funext q
    simp [hallCross, smul_eq_mul]
  change u - (1 / 2 : ℝ) • bilinearRate grid (fun _ ↦ a) u (constant guide) =
    u + a • (u - (1 / 2 : ℝ) • bilinearRate grid (fun _ ↦ 1) u (constant guide) - u)
  simp only [bilinearRate, scale, map_smul]
  module

theorem outputMask_factor (a b : ℝ) (u : Vector) :
    outputMask a b (bulk a (bulk b u)) =
      fun q ↦ if q.1.val < 2 then bulk b u q else bulk a u q := by
  have comm : bulk a (bulk b u) = bulk b (bulk a u) := by
    rw [bulk_affine a (bulk b u), bulk_affine b (bulk a u), bulk_affine b u, bulk_affine a u]
    simp only [map_add, map_smul, map_sub]
    module
  funext q
  simp only [outputMask, LinearMap.coe_mk, AddHom.coe_mk]
  rw [solve_bulk, comm, solve_bulk]

/-- The slab has coefficient 1 on the first two planes and -r elsewhere.
The diagonal in the factorization has the two coefficients interchanged. -/
def slab (r : ℝ) (q : Site) : ℝ := if q.1.val < 2 then 1 else -r

def swapped (r : ℝ) (i : Fin 4) : ℝ := if i.val < 2 then -r else 1

/-- Eliminate the first two components of the factored equation pointwise. -/
def first (r : ℝ) (z : Profile) (i : Fin 4) := 4 * swapped r i * (z i + z (i - 1))

def second (r : ℝ) (z : Profile) (i : Fin 4) := 2 * swapped r i * diff z i

def reduced (r : ℝ) (z : Profile) (i : Fin 4) :=
  z i + 4 * swapped r i * third (first r z) (second r z) i

def lift (r : ℝ) (z : Profile) := mode (first r z) (second r z) z

theorem outputMask_reduced (r : ℝ) (z : Profile) :
    outputMask 1 (-r) (bulk 1 (bulk (-r) (lift r z))) = mode 0 0 (reduced r z) := by
  rw [outputMask_factor, lift, bulk_mode, bulk_mode]
  funext ⟨i, j, l⟩
  by_cases hi : i.val < 2 <;> simp [mode, reduced, first, second, swapped, hi]

/-- The polynomial is certified as a residual, so no determinant or root
is assumed. The witness is a sum of two columns of the reduced adjugate. -/
def residual (r : ℝ) :=
  -8192 * r ^ 5 + 66240 * r ^ 4 - 117504 * r ^ 3 + 70848 * r ^ 2 - 11072 * r + 769

def witness (r : ℝ) : Profile :=
  ![-64 * r ^ 3 + 1096 * r ^ 2 - 2296 * r + 769,
    -320 * r ^ 3 + 1624 * r ^ 2 - 1512 * r + 769,
    -64 * r ^ 3 + 64 * r ^ 2 - 200 * r - 328,
    -64 * r ^ 3 - 192 * r ^ 2 + 328 * r + 456]

theorem reduced_witness (r : ℝ) :
    reduced r (witness r) = ![residual r, residual r, 0, 0] := by
  funext i
  fin_cases i <;>
    norm_num [reduced, third, first, second, diff, witness, swapped, residual,
      Fin.add_def, Fin.sub_def, -zero_sub] <;> ring

/-- Adjacent dyadics at spacing 2⁻⁵⁰ isolate a zero near 5.895119847437666. -/
def lower : ℝ := 6637314887056171 / 2 ^ 50
def upper : ℝ := 6637314887056172 / 2 ^ 50

theorem dyadic_root : ∃ r ∈ Set.Ioo lower upper, residual r = 0 := by
  have hc : Continuous residual := by unfold residual; fun_prop
  exact intermediate_value_Ioo' (by norm_num [lower, upper] : lower ≤ upper) hc.continuousOn
    (show 0 ∈ Set.Ioo (residual upper) (residual lower) by norm_num [lower, upper, residual])

/-- After translating by 5 the nonconstant coefficients are strictly negative. -/
theorem residual_decreasing : StrictAntiOn residual (Set.Ici 5) := by
  have expand (x : ℝ) :
      residual x = 2828609 - 595392 * (x - 5) - 1995712 * (x - 5) ^ 2 -
        840704 * (x - 5) ^ 3 - 138560 * (x - 5) ^ 4 - 8192 * (x - 5) ^ 5 := by
    unfold residual
    ring
  intro a ha b _ hab
  have h := pow_le_pow_left₀ (sub_nonneg.mpr (show 5 ≤ a from ha)) (show a - 5 ≤ b - 5 by linarith)
  rw [expand, expand]
  linarith only [hab, h 2, h 3, h 4, h 5]

theorem residual_root_unique :
    ∃! r : ℝ, r ∈ Set.Ici 5 ∧ residual r = 0 := by
  obtain ⟨r, hr, he⟩ := dyadic_root
  have hl : r ∈ Set.Ici 5 := (show (5 : ℝ) ≤ lower by norm_num [lower]).trans hr.1.le
  exact ⟨r, ⟨hl, he⟩, fun _ h ↦ residual_decreasing.injOn h.1 hl (h.2.trans he.symm)⟩

theorem lift_ne_zero {r : ℝ} (hr : 5 < r) : lift r (witness r) ≠ 0 := by
  intro h
  have hz := congrArg (fun u : Vector ↦ (u (2, 0, 0)).2.2) h
  change (-64 * r ^ 3 + 64 * r ^ 2 - 200 * r - 328) * 1 = 0 at hz
  have hp : 0 < 64 * r ^ 2 * (r - 1) := by
    have : 0 < r - 1 := by linarith
    positivity
  linarith only [hp, hr, hz]

/-- A nonzero *load* is lost by the spliced inverses, even though both are
genuine inverses on all three components of the full real periodic grid. -/
theorem lost_load {r : ℝ} (hr : 5 < r) (he : residual r = 0) :
    ∃ f : Vector, f ≠ 0 ∧ outputMask 1 (-r) f = 0 := by
  refine ⟨bulk 1 (bulk (-r) (lift r (witness r))), ?_, ?_⟩
  · intro h
    rw [← map_zero (bulk 1)] at h
    have h' := (bulk_bijective 1).1 h
    rw [← map_zero (bulk (-r))] at h'
    exact lift_ne_zero hr ((bulk_bijective (-r)).1 h')
  · rw [outputMask_reduced, reduced_witness, he]
    have hz : (![0, 0, 0, 0] : Profile) = 0 := by funext i; fin_cases i <;> rfl
    rw [hz]
    funext ⟨i, j, l⟩
    simp [mode]

/-- At this same contrast the physical Hall equation has a unique solution
for every load and its inverse is contractive in the grid volume norm. -/
theorem signed_slab_obstruction :
    ∃ r ∈ Set.Ioo (5 : ℝ) 6, r ∈ Set.Ioo lower upper ∧ residual r = 0 ∧
      ¬ Function.Injective (outputMask 1 (-r)) ∧
      ¬ Function.Surjective (outputMask 1 (-r)) ∧
      Function.Bijective (physical (slab r)) ∧
      ∀ u, nativeSize grid u ≤ nativeSize grid (physical (slab r) u) := by
  obtain ⟨r, hd, he⟩ := dyadic_root
  have hr : r ∈ Set.Ioo (5 : ℝ) 6 :=
    ⟨lt_trans (by norm_num [lower]) hd.1, lt_trans hd.2 (by norm_num [upper])⟩
  obtain ⟨f, hf, hzero⟩ := lost_load hr.1 he
  have hi : ¬ Function.Injective (outputMask 1 (-r)) :=
    fun hinj ↦ hf (hinj (hzero.trans (map_zero _).symm))
  exact ⟨r, hr, hd, he, hi, mt LinearMap.injective_iff_surjective.mpr hi,
    physical_bijective _, nativeSize_le_guidePreconditioner grid _ guide 1⟩

private theorem mode_size (x y z : Profile) :
    nativeSize grid (mode x y z) ^ 2 =
      (1 / 8 : ℝ) * ∑ i, (x i ^ 2 + 2 * y i ^ 2 + z i ^ 2) := by
  rw [nativeSize_sq, metricPair, HallAdjoint.Periodic.pair, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Fintype.sum_prod_type, mode, HallAdjoint.dot, Fin.sum_univ_succ,
    cosine, sine, Grid.volume, grid]
  ring

def trialLoad (r : ℝ) := bulk 1 (bulk (-r) (lift r (witness r)))

private theorem load_coordinate (r : ℝ) :
    (trialLoad r (2, 0, 0)).2.2 = -8256 * r ^ 4 + 8512 * r ^ 3 + 7992 * r ^ 2 - 8776 * r := by
  rw [trialLoad, lift, bulk_mode, bulk_mode]
  have h2 : witness r 2 = -64 * r ^ 3 + 64 * r ^ 2 - 200 * r - 328 := rfl
  simp only [mode, third, first, second, diff, h2]
  norm_num [witness, cosine, swapped, Fin.add_def, Fin.sub_def, -zero_sub]
  ring

private theorem output_size (r : ℝ) :
    nativeSize grid (outputMask 1 (-r) (trialLoad r)) ^ 2 = residual r ^ 2 / 4 := by
  rw [trialLoad, outputMask_reduced, reduced_witness, mode_size]
  simp [Fin.sum_univ_succ]
  ring

private theorem component_bound (x y z : Profile) :
    ((mode x y z (2, 0, 0)).2.2) ^ 2 / 8 ≤ nativeSize grid (mode x y z) ^ 2 := by
  rw [mode_size]
  change (z 2 * 1) ^ 2 / 8 ≤ _
  rw [mul_one, div_eq_inv_mul, one_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h : z 2 ^ 2 ≤ x 2 ^ 2 + 2 * y 2 ^ 2 + z 2 ^ 2 :=
    le_add_of_nonneg_left (by positivity)
  exact h.trans (Finset.single_le_sum (f := fun i ↦ x i ^ 2 + 2 * y i ^ 2 + z i ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ _))

/-- This coefficient is representable with 53 binary significant bits.
The norm ratio is in exact arithmetic, independent of any rounding errors. -/
theorem dyadic_amplification :
    0 < nativeSize grid (outputMask 1 (-upper) (trialLoad upper)) ∧
    2 * 10 ^ 15 * nativeSize grid (outputMask 1 (-upper) (trialLoad upper)) <
      nativeSize grid (trialLoad upper) := by
  have bound : ((trialLoad upper (2, 0, 0)).2.2) ^ 2 / 8 ≤ nativeSize grid (trialLoad upper) ^ 2 := by
    rw [trialLoad, lift, bulk_mode, bulk_mode]
    exact component_bound _ _ _
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (nativeSize_nonneg _ _)
    rw [output_size]
    norm_num [residual, upper]
  · apply lt_of_pow_lt_pow_left₀ 2 (nativeSize_nonneg _ _)
    apply lt_of_lt_of_le _ bound
    rw [mul_pow, output_size, load_coordinate]
    norm_num [residual, upper]

end

end Mhd.HallInterfaceObstruction
