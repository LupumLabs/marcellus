import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Cluster
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Tactic.FinCases

/-! # Regular Coulomb equilibria at prescribed points of a radius -/

namespace Max.Hypotheses.PolyMax.Cluster

open Electrostatics Set Filter Topology

set_option autoImplicit false
noncomputable section

def axis : Space := EuclideanSpace.single 2 1

private def site (t : ℝ) (b : Bool) : Space :=
  !₂[if b then √(1 - t^2) else -√(1 - t^2), 0, t]

private theorem rad {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t^2 := by
  nlinarith [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]

private theorem unit {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (b : Bool) :
    ‖site t b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  cases b <;> simp [site, Matrix.cons_val_two, Real.sq_sqrt (rad ht).le]

private def R (z t : ℝ) := √(1 + z^2 - 2*z*t)

private theorem R_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    0 < 1 + z^2 - 2*z*t := by nlinarith [rad ht, sq_nonneg (z - t)]

private theorem distance {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (z : ℝ) (b : Bool) :
    dist (z • axis) (site t b) = R z t := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [dist_eq_norm, norm_sub_sq_real, unit ht, norm_smul, real_inner_smul_left,
    Real.sq_sqrt (R_pos ht z).le]
  simp [axis, site, EuclideanSpace.inner_single_left, Matrix.cons_val_two]
  ring

variable {m : ℕ} {t w : Fin m → ℝ}

private def sites (t : Fin m → ℝ) (i : Fin m × Bool) := site (t i.1) i.2
private def charges (w : Fin m → ℝ) (i : Fin m × Bool) := w i.1 / 2

private theorem distinct (ht : ∀ j, t j ∈ Ioo (-1 : ℝ) 1) (inj : Function.Injective t) :
    Function.Injective (sites t) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ eq
  have he := congrArg (fun v : Space => v 2) eq
  simp [sites, site, Matrix.cons_val_two] at he
  obtain rfl := inj he
  have h := congrArg (fun v : Space => v 0) eq
  have hp := Real.sqrt_pos.mpr (rad (ht i))
  cases b <;> cases c <;> first | rfl | (simp [sites, site] at h; linarith)

private theorem values (ht : ∀ j, t j ∈ Ioo (-1 : ℝ) 1) (w : Fin m → ℝ) (z : ℝ) :
    field (sites t) (charges w) (z • axis) = (∑ j, w j * pair (t j) z) • axis := by
  rw [field, Fintype.sum_prod_type, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp only [weight, sites, charges, distance (ht j)]
  ext k
  fin_cases k <;> simp [site, pair, R, axis, Matrix.cons_val_two]
  ring

private def s (z t w : ℝ) := w / R z t ^ 3
private def d (z t w : ℝ) := s z t w - 3 * w * (z - t)^2 / R z t ^ 5

private def contribution (z : ℝ) (v : Space) (k : Fin 3) (p : Space) (q : ℝ) :=
  q / dist (z • axis) p ^ 3 * v k - 3 * q / dist (z • axis) p ^ 5 *
    inner ℝ (z • axis - p) v * ((z • axis) k - p k)

private theorem entries {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (z w : ℝ) (v : Space) (k : Fin 3) :
    (∑ b, contribution z v k (site t b) (w / 2)) =
      ![-s z t w - d z t w, s z t w, d z t w] k * v k := by
  have h := R_pos ht z
  simp only [Fintype.sum_bool, contribution, distance ht]
  fin_cases k <;>
    simp [site, s, d, R, axis, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two] <;>
    field_simp
  · linear_combination 6 * w * v 0 * Real.sq_sqrt h.le -
      6 * w * v 0 * Real.sq_sqrt (rad ht).le
  all_goals ring

private theorem diagonal (ht : ∀ j, t j ∈ Ioo (-1 : ℝ) 1) (w : Fin m → ℝ)
    (z : ℝ) (v : Space) (k : Fin 3) :
    jacobian (sites t) (charges w) (z • axis) v k =
      ![-(∑ j, s z (t j) (w j)) - ∑ j, d z (t j) (w j),
        ∑ j, s z (t j) (w j), ∑ j, d z (t j) (w j)] k * v k := by
  rw [jacobian_apply]
  change (PiLp.projₗ (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) k) _ = _
  rw [map_sum]
  change (∑ i, contribution z v k (sites t i) (charges w i)) = _
  rw [Fintype.sum_prod_type]
  simp only [sites, charges, entries (ht _)]
  fin_cases k <;> simp [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

private theorem realize (ht : ∀ j, t j ∈ Ioo (-1 : ℝ) 1)
    (hw : ∀ j, 0 < w j) (mass : ∑ j, w j = 1) {z δ : ℝ} (hδ : 0 < δ)
    (hz : (∑ j, w j * pair (t j) z) = 0)
    (hd : HasDerivAt (fun y => ∑ j, w j * pair (t j) y) δ z) :
    Nondegenerate (sites t) (charges w) (z • axis) ∧
      ∃ S : ℝ, S = ∑ j, |weight (sites t) (charges w) (z • axis) j| ∧
        0 < S ∧ ∀ (v : Space) (k : Fin 3),
        jacobian (sites t) (charges w) (z • axis) v k = ![-S - δ, S, δ] k * v k := by
  have away : ∀ i, z • axis ≠ sites t i := by
    rintro ⟨i, b⟩
    rw [← dist_pos, sites, distance (ht i)]
    exact Real.sqrt_pos.mpr (R_pos (ht i) z)
  have ha := hasDerivAt_axialField (q := charges w) away
  have hc (v : Space) : inner ℝ axis v = v 2 := by simp [axis, EuclideanSpace.inner_single_left]
  rw [hc, diagonal ht, show axis 2 = 1 by simp [axis], mul_one, Matrix.cons_val_two] at ha
  have eq : axialField (sites t) (charges w) axis =
      fun y => ∑ j, w j * pair (t j) y := by
    funext y
    rw [axialField, values ht, hc]
    simp [axis]
  rw [eq] at ha
  have hS : 0 < ∑ j, s z (t j) (w j) := by
    apply Finset.sum_pos
    · intro j _
      exact div_pos (hw j) (pow_pos (Real.sqrt_pos.mpr (R_pos (ht j) z)) _)
    · by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at mass
      exact zero_ne_one mass
  have hs : (∑ j, s z (t j) (w j)) =
      ∑ j, |weight (sites t) (charges w) (z • axis) j| := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have hp : 0 < R z (t i) := Real.sqrt_pos.mpr (R_pos (ht i) z)
    have hp' := hw i
    simp only [Fintype.sum_bool, weight, sites, charges, distance (ht i), s,
      abs_of_pos (show 0 < w i / 2 / R z (t i)^3 by positivity)]
    ring
  have diag (v : Space) (k : Fin 3) := diagonal ht w z v k
  have hd' : (∑ j, d z (t j) (w j)) = δ := ha.unique hd
  simp only [hd'] at diag
  refine ⟨⟨⟨away, by rw [values ht, hz, zero_smul]⟩, ?_⟩, _, hs, hS, diag⟩
  rw [fderiv_field away, bijective_iff_diagonal diag]
  intro i
  fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith

/-- Arbitrary points on one open radius can all be regular equilibria
of positive charges on the unit circle. Both transverse eigenvalues
have magnitude at least the absolute inverse-cube weight sum. -/
theorem prescribe {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (inj : Function.Injective x)
    {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ m ≤ 2 * Fintype.card ι + 1,
    ∃ (p : Fin m × Bool → Space) (q : Fin m × Bool → ℝ),
      Function.Injective p ∧ (∀ j, ‖p j‖ = 1 ∧ p j 1 = 0 ∧ 0 < q j) ∧
      ∑ j, q j = 1 ∧ ∀ i,
      Nondegenerate p q (x i • axis) ∧
      ∃ S : ℝ, S = ∑ j, |weight p q (x i • axis) j| ∧
        0 < S ∧ ∀ (v : Space) (k : Fin 3),
        jacobian p q (x i • axis) v k = ![-S - ε * B i, S, ε * B i] k * v k := by
  filter_upwards [(interpolate hx inj (fun _ => 0) B).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε hε he
  obtain ⟨m, hm, t, w, hti, ht, hw, mass, hz⟩ := hε
  refine ⟨m, hm, sites t, charges w, distinct ht hti, ?_, ?_, fun i => ?_⟩
  · rintro ⟨j, b⟩
    exact ⟨unit (ht j) b, by simp [sites, site], half_pos (hw j)⟩
  · rw [Fintype.sum_prod_type]
    simpa only [Fintype.sum_bool, charges, add_halves]
  · exact realize ht hw mass (mul_pos he (hB i)) (by simpa using (hz i).1) (hz i).2

end
end Max.Hypotheses.PolyMax.Cluster
