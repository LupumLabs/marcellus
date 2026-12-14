import Navier.Semantics.CyclicModes

/-! Supporting lines of the polygon of first Fourier moments of the periodic adjacent stencil. -/

namespace Navier.ReleaseInverse

open Navier.Semantics Navier.Semantics.HybridModel Navier.Semantics.CyclicSpectrum
open scoped NNReal Fin.IntCast
noncomputable section
set_option autoImplicit false

def first (n : ℕ) [NeZero n] : AddChar (Fin n) ℂ := frequency (1 : Fin n)
def angle (n : ℕ) : ℝ := 2 * Real.pi / n
def inradius (n : ℕ) : ℝ := Real.cos (Real.pi / n)
def height (n : ℕ) : ℝ := 1 + Real.cos (angle n)

variable {n : ℕ} [NeZero n]

def adjacent (i : Fin n) (u : ℝ) : Field n :=
  Pi.single i (1 - u) + Pi.single (finRotate n i) u

def chord (i : Fin n) (u : ℝ) : ℂ :=
  (1 - u) • first n i + u • first n (i + 1)

theorem coefficient_adjacent_field (i : Fin n) (u : ℝ) :
    coefficient (first n) (adjacent i u) = chord i u := by
  rw [adjacent, coefficient_adjacent, chord, (first n).map_add_eq_mul]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

omit [NeZero n] in
theorem adjacent_nonnegative (i : Fin n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∀ j, 0 ≤ adjacent i u j := by
  intro j
  simp only [adjacent, Pi.add_apply, Pi.single_apply]
  split_ifs <;> linarith

omit [NeZero n] in
theorem adjacent_mass (i : Fin n) (u : ℝ) : ∑ j, adjacent i u j = 1 := by
  simp [adjacent, Finset.sum_add_distrib, Pi.single_apply]

theorem first_re (k : Fin n) :
    (first n k).re = Real.cos (2 * Real.pi * (k.val : ℝ) / n) := by
  have hf := frequency_intCast_apply (cells := n) 1 (k.val : ℤ)
  have hk : ((k.val : ℤ) : Fin n) = k := by simp [Fin.intCast_def]
  have ho : ((1 : ℤ) : Fin n) = 1 := by apply Fin.ext; simp [Fin.intCast_def]
  rw [hk, ho] at hf
  rw [first, hf, Complex.exp_ofReal_mul_I_re]
  norm_num

theorem first_one_re (hn : 3 ≤ n) : (first n 1).re = Real.cos (angle n) := by
  have hi : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [first_re, hi]
  simp [angle]

omit [NeZero n] in
theorem cos_angle_lt_one (hn : 3 ≤ n) : Real.cos (angle n) < 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hu : angle n ≤ Real.pi := (div_le_iff₀ hn0).mpr (by nlinarith [Real.pi_pos])
  have hp : 0 < angle n := by unfold angle; positivity
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ (0 : ℝ) by norm_num) hu hp

omit [NeZero n] in
theorem inradius_pos (hn : 3 ≤ n) : 0 < inradius n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · exact lt_trans (by linarith [Real.pi_pos]) (div_pos Real.pi_pos hn0)
  · apply (div_lt_iff₀ hn0).mpr
    nlinarith [Real.pi_pos]

theorem height_eq (n : ℕ) : height n = 2 * inradius n ^ 2 := by
  rw [height, angle, show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / n) by ring,
    Real.cos_two_mul]
  unfold inradius
  ring

theorem first_re_le_adjacent {k : Fin n} (hk : k ≠ 0) :
    (first n k).re ≤ Real.cos (angle n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hkv : k.val ≠ 0 := fun h => hk (Fin.ext (by simpa using h))
  have hd : 1 ≤ distance k := by unfold distance; omega
  have hh : 2 * distance k ≤ n := by unfold distance; omega
  have h1 : (1 : ℝ) ≤ (distance k : ℝ) := by exact_mod_cast hd
  have h2 : 2 * (distance k : ℝ) ≤ n := by exact_mod_cast hh
  rw [first_re, frequency_cos_distance]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · unfold angle; positivity
  · apply (div_le_iff₀ hn0).mpr
    nlinarith [mul_le_mul_of_nonneg_right h2 Real.pi_pos.le]
  · apply (div_le_div_iff_of_pos_right hn0).mpr
    nlinarith [mul_le_mul_of_nonneg_right h1 Real.pi_pos.le]

def normal (i : Fin n) : ℂ := first n (-i) + first n (-(i + 1))

def support (i : Fin n) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (normal i * z).re
  map_add' x y := by simp [mul_add]
  map_smul' a z := by
    change (normal i * ((a : ℂ) * z)).re = a * (normal i * z).re
    rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem support_vertex (i j : Fin n) : support i (first n j) =
    (first n (j - i)).re + (first n (j - (i + 1))).re := by
  change ((first n (-i) + first n (-(i + 1))) * first n j).re = _
  rw [add_mul, Complex.add_re, ← (first n).map_add_eq_mul, ← (first n).map_add_eq_mul]
  simp [sub_eq_add_neg, add_comm]

theorem support_left (hn : 3 ≤ n) (i : Fin n) :
    support i (first n i) = height n := by
  rw [support_vertex, sub_self, show i - (i + 1) = -1 by abel,
    (first n).map_neg_eq_conj, Complex.conj_re, first_one_re hn]
  simp [height]

theorem support_right (hn : 3 ≤ n) (i : Fin n) :
    support i (first n (i + 1)) = height n := by
  rw [support_vertex, sub_self, add_sub_cancel_left, first_one_re hn]
  simp [height, add_comm]

/-- A vertex outside the two adjacent support vertices loses at least one spectral gap. -/
theorem support_deficit_of_outside {i j : Fin n} (hl : j ≠ i) (hr : j ≠ i + 1) :
    1 - Real.cos (angle n) ≤ height n - support i (first n j) := by
  rw [support_vertex, height]
  linarith [first_re_le_adjacent (sub_ne_zero.mpr hl), first_re_le_adjacent (sub_ne_zero.mpr hr)]

theorem support_strict (hn : 3 ≤ n) {i j : Fin n} (hl : j ≠ i) (hr : j ≠ i + 1) :
    support i (first n j) < height n :=
  sub_pos.mp ((sub_pos.mpr (cos_angle_lt_one hn)).trans_le (support_deficit_of_outside hl hr))

theorem support_vertex_le (hn : 3 ≤ n) (i j : Fin n) : support i (first n j) ≤ height n := by
  by_cases hl : j = i
  · simpa [hl] using (support_left hn i).le
  by_cases hr : j = i + 1
  · simpa [hr] using (support_right hn i).le
  exact (support_strict hn hl hr).le

theorem support_chord (hn : 3 ≤ n) (i : Fin n) (u : ℝ) :
    support i (chord i u) = height n := by
  rw [chord, map_add, map_smul, map_smul, support_left hn, support_right hn]
  simp only [smul_eq_mul]
  ring

theorem support_coefficient (i : Fin n) (p : Field n) :
    support i (coefficient (first n) p) = ∑ j, p j * support i (first n j) := by
  rw [coefficient_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change support i (p j • first n j) = _
  rw [map_smul, smul_eq_mul]

theorem support_le_of_probability (hn : 3 ≤ n) (i : Fin n) {p : Field n}
    (positive : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1) :
    support i (coefficient (first n) p) ≤ height n := by
  rw [support_coefficient]
  calc
    _ ≤ ∑ j, p j * height n := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (support_vertex_le hn i j) (positive j)
    _ = height n := by rw [← Finset.sum_mul, mass, one_mul]

/-- Exact norm of the unnormalized supporting normal. -/
theorem normal_norm (hn : 3 ≤ n) (i : Fin n) : ‖normal i‖ = 2 * inradius n := by
  have factor : normal i = first n (-i) * (1 + first n (-1)) := by
    rw [normal, neg_add_rev, (first n).map_add_eq_mul]
    ring
  rw [factor, norm_mul, (first n).norm_apply, one_mul]
  have squared : ‖(1 : ℂ) + first n (-1)‖ ^ 2 = 2 + 2 * Real.cos (angle n) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, (first n).norm_apply]
    simp only [one_pow, one_mul, Complex.conj_re, (first n).map_neg_eq_conj, first_one_re hn]
    ring
  have hr := height_eq n
  unfold height at hr
  have hp := inradius_pos hn
  nlinarith [norm_nonneg ((1 : ℂ) + first n (-1))]

theorem support_abs_le (hn : 3 ≤ n) (i : Fin n) (z : ℂ) :
    |support i z| ≤ (2 * inradius n) * ‖z‖ := by
  exact (Complex.abs_re_le_norm (normal i * z)).trans_eq (by rw [norm_mul, normal_norm hn])

private theorem left_mem_edge (hn : 3 ≤ n) {i j : Fin n} {u v : ℝ}
    (v0 : 0 ≤ v) (v1 : v < 1) (heq : chord i u = chord j v) : j = i ∨ j = i + 1 := by
  by_contra! outside
  have strict := support_strict hn outside.1 outside.2
  have other := support_vertex_le hn i (j + 1)
  have equal := congrArg (support i) heq
  rw [support_chord hn, chord, map_add, map_smul, map_smul] at equal
  simp only [smul_eq_mul] at equal
  nlinarith [mul_pos (sub_pos.mpr v1) (sub_pos.mpr strict),
    mul_nonneg v0 (sub_nonneg.mpr other)]

theorem adjacent_vertices_ne (hn : 3 ≤ n) (i : Fin n) : first n (i + 1) ≠ first n i := by
  rw [(first n).map_add_eq_mul]
  intro heq
  have hne : first n i ≠ 0 := by
    intro hz
    have h := (first n).norm_apply i
    rw [hz, norm_zero] at h
    exact zero_ne_one h
  have hone : first n 1 = 1 := mul_left_cancel₀ hne (heq.trans (mul_one _).symm)
  have hr := congrArg Complex.re hone
  rw [first_one_re hn, Complex.one_re] at hr
  exact (cos_angle_lt_one hn).ne hr

/-- The half-open edge convention gives a unique cell and subcell fraction at the periodic seam. -/
theorem chord_injective (hn : 3 ≤ n) {i j : Fin n} {u v : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (heq : chord i u = chord j v) : i = j ∧ u = v := by
  have hij : i = j := by
    rcases left_mem_edge hn hv.1 hv.2 heq with h | hj
    · exact h.symm
    rcases left_mem_edge hn hu.1 hu.2 heq.symm with h | hi
    · exact h
    have hsum : i + ((1 : Fin n) + 1) = i + 0 := by
      simp only [← add_assoc, ← hj, ← hi, add_zero]
    have hval := congrArg Fin.val (add_left_cancel hsum)
    change ((1 % n + 1 % n) % n) = 0 at hval
    rw [Nat.mod_eq_of_lt (show 1 < n by omega), show 1 + 1 = 2 by decide,
      Nat.mod_eq_of_lt (show 2 < n by omega)] at hval
    omega
  subst j
  have hz : ((u : ℂ) - (v : ℂ)) * (first n (i + 1) - first n i) = 0 := by
    simp only [chord, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at heq
    linear_combination heq
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (adjacent_vertices_ne hn i)))
  exact ⟨rfl, Complex.ofReal_injective hc⟩

end
end Navier.ReleaseInverse

/-- info: 'Navier.ReleaseInverse.chord_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.chord_injective
