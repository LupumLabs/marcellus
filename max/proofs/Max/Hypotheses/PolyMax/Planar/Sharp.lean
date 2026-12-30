import Max.Hypotheses.PolyMax.Planar
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Tactic.FinCases

/-! # Sharp planar orders with integer data

At height 12 the squares of radii 5 and 9 are at distances 13 and 15
from zero. Alternating charges on a square cancel the field and leave
a diagonal Jacobian, proportional to the squared radius divided by the
fifth power of the distance. Two such squares can cancel this too.
-/

namespace Max.Hypotheses.PolyMax.Planar.Sharp

open Electrostatics EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val Matrix.cons_val_two Matrix.cons_val_three

def cross (r s : ℝ) : Fin 4 → Space :=
  ![!₂[r, 0, 12], !₂[-r, 0, 12], !₂[0, s, 12], !₂[0, -s, 12]]

def signs (a b : ℝ) : Fin 4 → ℝ := ![a, a, -b, -b]

private theorem cross_dist {r s u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : r ^ 2 + 144 = u ^ 2) (g : s ^ 2 + 144 = v ^ 2) (i : Fin 4) :
    dist 0 (cross r s i) = ![u, u, v, v] i := by
  have nonneg : 0 ≤ ![u, u, v, v] i := by fin_cases i <;> assumption
  rw [← sq_eq_sq₀ dist_nonneg nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> norm_num [cross, Real.dist_eq, sq_abs] <;> linarith

private theorem plane {n : ℕ} {p : Fin n → Space} (h : ∀ i, p i 2 = 12) :
    Coplanar ℝ (Set.range p) := by
  have hn : ‖(!₂[0, 0, 1] : Space)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  apply coplanar_of_level hn (b := 12)
  rintro _ ⟨i, rfl⟩
  simpa [PiLp.inner_apply, Fin.sum_univ_three] using h i

private theorem off {n : ℕ} {p : Fin n → Space} {s : ℝ} (hs : 0 < s)
    (mem : ∀ i, cross 5 s i ∈ Set.range p) : ¬Coplanar ℝ (insert 0 (Set.range p)) := by
  intro flat
  obtain ⟨v, hv, b, hb⟩ := normal flat
  have eq : b = 0 := by simpa using (hb 0 (Set.mem_insert _ _)).symm
  have h (i) := hb _ (Set.mem_insert_of_mem _ (mem i))
  have x := h 0
  have y := h 1
  have z := h 2
  norm_num [cross, PiLp.inner_apply, Fin.sum_univ_three, eq] at x y z
  have h0 : v 0 = 0 := by linarith
  have h2 : v 2 = 0 := by linarith
  have h1 : v 1 = 0 := (mul_eq_zero.mp (show s * v 1 = 0 by linarith)).resolve_left hs.ne'
  have : v = 0 := by ext i; fin_cases i <;> assumption
  simp [this] at hv

private theorem diff_radii {n : ℕ} {p : Fin n → Space} {s : ℝ} (hs : s ^ 2 ≠ 25)
    (h : ∀ i, cross 5 s i ∈ Set.range p) : ¬Concyclic (Set.range p) := by
  intro hc
  obtain ⟨c, r, hr⟩ := hc.1
  have eq (i) : dist (cross 5 s i) c ^ 2 = r ^ 2 := by rw [hr _ (h i)]
  have x := eq 0
  have y := eq 1
  have z := eq 2
  have w := eq 3
  norm_num [cross, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    at x y z w
  apply hs
  linarith

def sites : Fin 8 → Space := Fin.append (cross 5 5) (cross 9 9)

def charges : Fin 8 → ℝ :=
  let a : ℝ := 13 ^ 5 * 81
  let b : ℝ := -(15 ^ 5 * 25)
  Fin.append (signs a a) (signs b b)

private theorem inj : Function.Injective sites := by
  let label : Fin 8 → ℤ := ![5, -5, 10, -10, 9, -9, 18, -18]
  have h : ∀ i j, label i = label j → i = j := by unfold label; decide
  have code (i) : (label i : ℝ) = sites i 0 + 2 * sites i 1 := by
    fin_cases i <;> norm_num [label, sites, Fin.append, Fin.addCases, Fin.castLT, cross]
  intro i j he
  apply h
  apply Int.cast_injective (α := ℝ)
  rw [code, code, he]

private theorem radius (i : Fin 8) :
    dist 0 (sites i) = Fin.append ![13, 13, 13, 13] ![15, 15, 15, 15] i := by
  refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i
  · intro j
    simp only [sites, Fin.append_left]
    exact cross_dist (by norm_num) (by norm_num) (by norm_num) (by norm_num) j
  · intro j
    simp only [sites, Fin.append_right]
    exact cross_dist (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

private theorem field_zero : field sites charges 0 = 0 := by
  rw [field]
  simp only [weight, radius]
  simp only [Fin.sum_univ_add (a := 4) (b := 4), sites, charges,
    Fin.append_left, Fin.append_right, Fin.sum_univ_four]
  ext j
  fin_cases j <;> norm_num [cross, signs]

private theorem jacobian_zero : jacobian sites charges 0 = 0 := by
  ext u j
  rw [jacobian_apply]
  simp only [radius]
  simp only [Fin.sum_univ_add (a := 4) (b := 4), sites, charges, Fin.append_left,
    Fin.append_right, Fin.sum_univ_four, zero_sub, inner_neg_left]
  fin_cases j <;> norm_num [cross, signs, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- Eight nonconcyclic sites at zero potential attain the one-third bound.
The field order is two and the first nonconstant potential term is cubic. -/
theorem eight :
    Function.Injective sites ∧ (∀ i, charges i ≠ 0) ∧ Coplanar ℝ (Set.range sites) ∧
    ¬Coplanar ℝ (insert 0 (Set.range sites)) ∧ ¬Concyclic (Set.range sites) ∧
    Kelvin.potential sites charges 0 = 0 ∧ Equilibrium sites charges 0 ∧
    fderiv ℝ (field sites charges) 0 = 0 ∧ iteratedFDeriv ℝ 2 (field sites charges) 0 ≠ 0 ∧
    iteratedFDeriv ℝ 3 (Kelvin.potential sites charges) 0 ≠ 0 := by
  have hq (i) : charges i ≠ 0 := by
    refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i <;> intro j <;>
      simp only [charges, Fin.append_left, Fin.append_right] <;>
      fin_cases j <;> norm_num [signs]
  have height (i) : sites i 2 = 12 := by fin_cases i <;> rfl
  have away (i) : 0 ≠ sites i := by
    intro e
    have h := height i
    rw [← e] at h
    norm_num at h
  have ho := off (p := sites) (s := 5) (by norm_num) fun i =>
    ⟨Fin.castAdd 4 i, Fin.append_left _ _ _⟩
  have nc := diff_radii (p := sites) (s := 9) (by norm_num) (by
    intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩)
  have zero : Kelvin.potential sites charges 0 = 0 := by
    simp only [Kelvin.potential, radius]
    simp only [Fin.sum_univ_add (a := 4) (b := 4), charges, Fin.append_left, Fin.append_right,
      Fin.sum_univ_four]
    norm_num [signs]
  have hj : fderiv ℝ (field sites charges) 0 = 0 :=
    (fderiv_field away).trans jacobian_zero
  refine ⟨inj, hq, plane height, ho, nc, zero, ⟨away, field_zero⟩, hj, ?_⟩
  obtain ⟨k, hk, hf, hv⟩ := exists_spatial_jet_off_plane inj hq (plane height) ho (fun _ => nc)
  norm_num [count, zero] at hk
  have ne0 : k ≠ 0 := by
    rintro rfl
    apply hf
    ext m : 1
    rw [iteratedFDeriv_zero_apply, field_zero, ContinuousMultilinearMap.zero_apply]
  have ne1 : k ≠ 1 := by
    rintro rfl
    apply hf
    ext m : 1
    rw [iteratedFDeriv_one_apply, hj, zero_apply,
      ContinuousMultilinearMap.zero_apply]
  obtain rfl : k = 2 := by omega
  exact ⟨hf, hv⟩

/-- At s = 5 the square is concyclic and has zero potential, making the
exception in the one-third bound necessary. At s = 9 the potential is
nonzero and the one-third bound is attained. Take t = 13, 15 respectively. -/
theorem four {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ^ 2 + 144 = t ^ 2) :
    let p := cross 5 s
    let q := signs (13 ^ 3) (t ^ 3)
    Function.Injective p ∧ (∀ i, q i ≠ 0) ∧ Coplanar ℝ (Set.range p) ∧
    ¬Coplanar ℝ (insert 0 (Set.range p)) ∧ (Concyclic (Set.range p) ↔ s ^ 2 = 25) ∧
    Kelvin.potential p q 0 = 2 * (25 - s ^ 2) ∧ Equilibrium p q 0 ∧
    iteratedFDeriv ℝ 1 (field p q) 0 ≠ 0 ∧ iteratedFDeriv ℝ 2 (Kelvin.potential p q) 0 ≠ 0 := by
  intro p q
  have hp : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [p, cross, PiLp.ext_iff, Fin.forall_fin_succ, hs.ne', Ne.symm hs.ne'] <;>
      intro e <;> linarith
  have hq (i) : q i ≠ 0 := by fin_cases i <;> norm_num [q, signs, ht.ne']
  have pl : Coplanar ℝ (Set.range p) := plane (by intro i; fin_cases i <;> rfl)
  have ho : ¬Coplanar ℝ (insert 0 (Set.range p)) :=
    off hs (fun i => Set.mem_range_self i)
  have away (i) : 0 ≠ p i := by fin_cases i <;> norm_num [p, cross, PiLp.ext_iff,
    Fin.forall_fin_succ]
  have d (i) : dist 0 (p i) = ![13, 13, t, t] i :=
    cross_dist (r := 5) (by norm_num) ht.le (by norm_num) h i
  have zero : field p q 0 = 0 := by
    simp only [field, weight, d, Fin.sum_univ_four]
    ext j
    fin_cases j <;> norm_num [p, q, cross, signs, ht.ne']
  refine ⟨hp, hq, pl, ho, ?_, ?_, ⟨away, zero⟩, ?_⟩
  · constructor
    · exact fun hc => by_contra fun he => diff_radii he (fun i => Set.mem_range_self i) hc
    intro he
    have eq : t = 13 := (sq_eq_sq₀ ht.le (by norm_num)).mp (by linarith)
    refine ⟨⟨0, 13, ?_⟩, pl⟩
    rintro _ ⟨i, rfl⟩
    rw [dist_comm, d, eq]
    fin_cases i <;> rfl
  · simp only [Kelvin.potential, d, Fin.sum_univ_four]
    norm_num [q, signs]
    field_simp
    linear_combination 2 * h
  obtain ⟨k, hk, hf, hv⟩ := exists_planar_jet_off_plane hp hq pl ho
  have ne0 : k ≠ 0 := by
    rintro rfl
    apply hf
    ext m : 1
    rw [iteratedFDeriv_zero_apply, zero, ContinuousMultilinearMap.zero_apply]
  unfold count at hk
  obtain rfl : k = 1 := by split_ifs at hk <;> omega
  exact ⟨hf, hv⟩

end
end Max.Hypotheses.PolyMax.Planar.Sharp
