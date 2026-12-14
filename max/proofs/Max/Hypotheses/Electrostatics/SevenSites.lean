import Max.Hypotheses.Electrostatics.Kelvin
import Max.Hypotheses.Electrostatics.SpanningSites
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Seven noncospherical sites with infinitely many exceptional equilibria

The eight mirror sources are translated by the negative of the
first upper source, so unit inversion gives the reported coordinates directly.
On the mirror plane one scalar equation remains. Opposite signs persist on
two parallel lines near the central slice, giving a zero on every nearby slice.
-/

namespace Max.Hypotheses.Electrostatics.SevenSites

open EuclideanGeometry Filter Topology

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val Matrix.cons_val_two

abbrev Point := EuclideanSpace ℝ (Fin 3)

private def loc (x y z : ℝ) : Point := !₂[x - 1, y, z - 1]

/-- The inversion center is indexed by `none`. -/
def seed : Option (Fin 7) → Point
  | none => loc 1 0 1
  | some i => ![loc 1 0 (-1), loc 0 1 1, loc 0 1 (-1), loc (-1) 0 1,
      loc (-1) 0 (-1), loc 0 0 1, loc 0 0 (-1)] i

def charge : Option (Fin 7) → ℝ
  | none => 2 * √2
  | some i => ![-(2 * √2), 2 * √2, -(2 * √2), -(2 * √2), 2 * √2, -1, 1] i

private def radius (x y : ℝ) := √(x ^ 2 + y ^ 2 + 1)

private theorem radius_pos (x y : ℝ) : 0 < radius x y := by
  unfold radius
  positivity

private theorem dist_loc (x y a b z : ℝ) (hz : z ^ 2 = 1) :
    dist (loc x y 0) (loc a b z) = radius (x - a) (y - b) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := loc x y 0) (y := loc a b z)),
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  unfold radius
  congr 1
  simp only [loc, Real.dist_eq, sq_abs, WithLp.ofLp_toLp, Matrix.cons_val]
  linear_combination hz

private theorem dist_up (x y a b : ℝ) :
    dist (loc x y 0) (loc a b 1) = radius (x - a) (y - b) :=
  dist_loc _ _ _ _ _ (by norm_num)

private theorem dist_down (x y a b : ℝ) :
    dist (loc x y 0) (loc a b (-1)) = radius (x - a) (y - b) :=
  dist_loc _ _ _ _ _ (by norm_num)

private def balance (x y : ℝ) : ℝ :=
  2 * √2 / radius (x - 1) y ^ 3 + 2 * √2 / radius x (y - 1) ^ 3 -
    2 * √2 / radius (x + 1) y ^ 3 - 1 / radius x y ^ 3

private theorem seed_zero (x y : ℝ) (h : balance x y = 0) :
    Exceptional seed charge (loc x y 0) ∧
    Kelvin.potential seed charge (loc x y 0) = 0 := by
  rw [exceptional_iff, Kelvin.potential]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    apply dist_pos.mp
    cases i with
    | none => simpa [seed, dist_up] using radius_pos (x - 1) y
    | some i =>
      fin_cases i <;> simp [seed, dist_up, dist_down] <;> exact radius_pos _ _
  · rw [Fintype.sum_option, Fin.sum_univ_seven]
    simp [weight, seed, charge, dist_up, dist_down]
    ring
  · rw [Fintype.sum_option, Fin.sum_univ_seven]
    simp [weight, seed, charge, dist_up, dist_down]
    ext j
    unfold balance at h
    fin_cases j <;> simp [loc]
    · ring
    · ring
    · linear_combination 2 * h
  · rw [Fintype.sum_option, Fin.sum_univ_seven]
    simp [seed, charge, dist_up, dist_down]
    ring

private theorem balance_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => balance (f t) (g t) := by
  unfold balance radius
  fun_prop (disch := intros; positivity)

private theorem signs : balance 0 (-1) < 0 ∧ 0 < balance 0 1 := by
  norm_num [balance, radius, add_sub_cancel_left]
  constructor
  · field_simp
    have h₅ : 2 < √5 := by norm_num [Real.lt_sqrt]
    have h₄ : √2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [show √5 ^ 3 = 5 * √5 by rw [pow_succ, Real.sq_sqrt (by norm_num)], h₄]
    linarith
  · field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem nearby : ∀ᶠ x in 𝓝 (0 : ℝ), ∃ y, balance x y = 0 := by
  have fixed (y : ℝ) : Continuous fun x => balance x y :=
    balance_cont continuous_id continuous_const
  filter_upwards [(fixed (-1)).continuousAt.eventually_lt continuousAt_const signs.1,
    continuousAt_const.eventually_lt (fixed 1).continuousAt signs.2] with x h₁ h₂
  have hc : Continuous (balance x) := balance_cont continuous_const continuous_id
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (balance x (-1)) (balance x 1) from ⟨h₁.le, h₂.le⟩)
  exact ⟨y, hy⟩

private theorem seed_injective : Function.Injective seed := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seed, loc, PiLp.ext_iff, Fin.forall_fin_succ]

def sites : Fin 7 → Point :=
  ![!₂[0, 0, -1 / 2], !₂[-1 / 2, 1 / 2, 0], !₂[-1 / 6, 1 / 6, -1 / 3],
    !₂[-1 / 2, 0, 0], !₂[-1 / 4, 0, -1 / 4], !₂[-1, 0, 0], !₂[-1 / 5, 0, -2 / 5]]

def charges : Fin 7 → ℝ := ![-√2, 2, -2 / √3, -√2, 1, -1, 1 / √5]

theorem sites_eq : Kelvin.sites seed = sites := by
  funext i
  rw [Kelvin.sites, inversion, div_pow, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_three, vsub_eq_sub, vadd_eq_add]
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [seed, sites, loc, Real.dist_eq, sq_abs]

theorem charges_eq : Kelvin.charges seed charge = charges := by
  funext i
  rw [Kelvin.charges, ← Real.sqrt_sq (dist_nonneg (x := seed (some i)) (y := seed none)),
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  have h₄ : √4 = (2 : ℝ) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have h₆ : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h₈ : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), h₄]
  fin_cases i <;> norm_num [seed, charge, charges, loc, Real.dist_eq, sq_abs, h₄, h₆, h₈] <;>
    field_simp

private def frame : Fin 4 → Fin 7 := ![0, 1, 3, 5]

private theorem independent : AffineIndependent ℝ (sites ∘ frame) := by
  apply (affineIndependent_iff_of_fintype ..).mpr
  intro w hs hw i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0 : Point),
    Finset.weightedVSubOfPoint_apply] at hw
  simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_four] at hs hw
  have h (j : Fin 3) := congrArg (fun v : Point => v j) hw
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [frame, sites] at h0 h1 h2
  fin_cases i <;> simp <;> linarith

theorem spanning : affineSpan ℝ (Set.range sites) = ⊤ := by
  have h := independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  apply top_unique
  rw [← h]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨frame i, rfl⟩

/-- Invert again and project to the original horizontal coordinate.
The projection contains a neighborhood of zero. -/
theorem infinite :
    Set.Infinite {p | Exceptional sites charges p ∧
      Kelvin.potential sites charges p = -(2 * √2)} := by
  apply Set.Infinite.of_image (fun p => inversion (seed none) 1 p 0 + 1)
  apply infinite_of_mem_nhds 0
  filter_upwards [nearby] with x hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨he, hu⟩ := seed_zero x y hy
  have hi := Kelvin.transfer seed_injective he hu
  rw [sites_eq, charges_eq] at hi
  refine ⟨inversion (seed none) 1 (loc x y 0), hi, ?_⟩
  simp [inversion_inversion _ one_ne_zero, loc]

/-- On a common sphere the weighted second moment would vanish with
the total weight, contradicting the nonzero potential. -/
theorem no_center (c : Point) : ¬ Center sites c := by
  intro hc
  obtain ⟨p, he, hu⟩ := infinite.nonempty
  have hm := Kelvin.second_moment he c
  simp only [dist_comm _ c, fun i => hc i 0, ← Finset.mul_sum, he.2, mul_zero, hu] at hm
  exact (neg_ne_zero.mpr (by positivity : 2 * √2 ≠ 0)) hm.symm

/-- Seven distinct nonzero sources spanning space, with no common sphere.
The displayed nonzero potential holds at infinitely many exceptional points. -/
theorem spanning_infinite :
    Function.Injective sites ∧ (∀ i, charges i ≠ 0) ∧
    affineSpan ℝ (Set.range sites) = ⊤ ∧ (∀ c, ¬ Center sites c) ∧
    Set.Infinite {p | Exceptional sites charges p ∧
      Kelvin.potential sites charges p = -(2 * √2)} := by
  refine ⟨sites_eq ▸ Kelvin.sites_injective seed_injective, ?_, spanning, no_center, infinite⟩
  intro i
  fin_cases i <;> norm_num [charges]

end
end Max.Hypotheses.Electrostatics.SevenSites
