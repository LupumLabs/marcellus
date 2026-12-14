import Navier.Semantics.DriftAffineCosineIntegrals
import Navier.Semantics.DriftAffineSpectralCertificate
import Navier.Semantics.DriftAffineSpectralTail
import Navier.Semantics.DriftStepProfile

/-! The finite affine certificate applied to the actual signed spectral sums. -/

namespace Navier.Semantics.DriftAffineSpectralKernel

open Finset Filter
open DriftAffineSpectralCertificate DriftAffineSpectralTail
open scoped Topology

set_option autoImplicit false

theorem triangular_twice (n : ℕ) : triangular n + triangular n = n * (n + 1) := by
  unfold triangular
  have even : n * (n + 1) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with zero | one
    · simp [zero]
    · simp [one]
  omega

private theorem triangular_mono : Monotone triangular := by
  intro a b h
  have product := Nat.mul_le_mul h (Nat.succ_le_succ h)
  rw [← triangular_twice, ← triangular_twice] at product
  omega

theorem gram_integral (m n : ℕ) :
    gramCoeff Real.pi m n = ∫ x in (0 : ℝ)..1,
      x * Real.cos (((m : ℝ) + 1 / 2) * Real.pi * x) *
        Real.cos (((n : ℝ) + 1 / 2) * Real.pi * x) := by
  rw [DriftAffineCosineIntegrals.weighted_cos_pair_coeff]
  rfl

private theorem gram_monotone {p q : ℝ} (pos : 0 < p) (bound : p ≤ q) (m n : ℕ) :
    gramCoeff p m n ≤ gramCoeff q m n := by
  have inv (x : ℝ) : 1 / (q ^ 2 * x ^ 2) ≤ 1 / (p ^ 2 * x ^ 2) := by
    by_cases zero : x = 0
    · simp [zero]
    · apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le bound _) (sq_nonneg _)
  unfold gramCoeff
  split
  · linarith [inv (2 * (n : ℝ) + 1)]
  · split
    · simpa only [neg_div] using neg_le_neg (inv ((m : ℝ) - n))
    · simpa only [neg_div] using neg_le_neg (inv ((m : ℝ) + n + 1))

private theorem gram_rect_mono {p q z : ℝ} (pos : 0 < p) (bound : p ≤ q)
    (nonneg : 0 ≤ z) (count : ℕ) :
    gramRect p count z ≤ gramRect q count z := by
  unfold gramRect
  exact sum_le_sum fun m _ => sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_right (gram_monotone pos bound m n) (pow_nonneg nonneg _)

/-- Every finite spectral square with at least four modes obeys the same outward cap. -/
theorem spectral_moment_cap {w : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10) (count : ℕ) :
    4 * w ^ 2 * gramRect Real.pi (4 + count) (w ^ 8) ≤
      4 * w ^ 2 * gramRect (piUpper : ℝ) 4 (w ^ 8) + (tailMargin : ℝ) := by
  let z := w ^ 8
  let f : ℕ × ℕ → ℝ := fun i =>
    4 * w ^ 2 * (gramCoeff Real.pi i.1 i.2 * z ^ (triangular i.1 + triangular i.2))
  have z₀ : 0 ≤ z := pow_nonneg nonneg _
  have rect (n : ℕ) : (∑ i ∈ (range n ×ˢ range n), f i) =
      4 * w ^ 2 * gramRect Real.pi n z := by
    simp only [sum_product, f, gramRect, mul_sum]
  have off (m n : ℕ) (distinct : m ≠ n) : f (m, n) ≤ 0 := by
    have sign : gramCoeff Real.pi m n ≤ 0 := by
      unfold gramCoeff
      rw [if_neg distinct]
      split <;> exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg sign (pow_nonneg z₀ _))
  have diag (n : ℕ) : f (n, n) ≤ z ^ (n * (n + 1)) := by
    dsimp [f]
    rw [triangular_twice, gramCoeff, if_pos rfl, ← mul_assoc]
    apply mul_le_of_le_one_left (pow_nonneg z₀ _)
    have gram : 1 / 4 - 1 / (Real.pi ^ 2 * (2 * (n : ℝ) + 1) ^ 2) ≤ 1 / 4 :=
      sub_le_self _ (by positivity)
    have w2 : w ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ nonneg (upper.trans (by norm_num : (9 : ℝ) / 10 ≤ 1)) 2
    exact (mul_le_mul_of_nonneg_left gram (by positivity)).trans (by linarith)
  have cut := rectangle_le_of_diagonal z₀ (spectral_parameter_le nonneg upper) count off diag
  rw [rect, rect] at cut
  have retained := mul_le_mul_of_nonneg_left (gram_rect_mono Real.pi_pos pi_upper.le z₀ 4)
    (show 0 ≤ 4 * w ^ 2 by positivity)
  have margin : (tailMargin : ℝ) = 1 / 5000000 := by norm_num [tailMargin]
  rw [margin]
  exact cut.trans (add_le_add_left retained _)

noncomputable def alternatingTerm (z : ℝ) (n : ℕ) : ℝ :=
  z ^ triangular n / (2 * (n : ℝ) + 1)

private theorem alternatingTerm_antitone {z : ℝ} (nonneg : 0 ≤ z) (upper : z ≤ 1) :
    Antitone (alternatingTerm z) := by
  intro m n mn
  unfold alternatingTerm
  calc
    z ^ triangular n / (2 * (n : ℝ) + 1) ≤ z ^ triangular m / (2 * (n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (pow_le_pow_of_le_one nonneg upper (triangular_mono mn)) (by positivity)
    _ ≤ z ^ triangular m / (2 * (m : ℝ) + 1) :=
      div_le_div_of_nonneg_left (pow_nonneg nonneg _) (by positivity)
        (by linarith [show (m : ℝ) ≤ n by exact_mod_cast mn])

/-- The signed survival series is bounded below by the even four-term prefix. -/
theorem survivalLower_le {w S : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10)
    (survival : Tendsto
      (fun count => (4 / Real.pi) * w *
        ∑ n ∈ range count, (-1 : ℝ) ^ n * alternatingTerm (w ^ 8) n)
      atTop (𝓝 S)) : survivalLower w ≤ S := by
  by_cases zero : w = 0
  · subst w
    have constant : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 S) := by simpa using survival
    have eq : S = 0 := tendsto_nhds_unique constant tendsto_const_nhds
    simp [survivalLower, eq]
  let a := (4 / Real.pi) * w
  have positive : 0 < a := mul_pos (by positivity) (lt_of_le_of_ne nonneg (Ne.symm zero))
  have limit : Tendsto (fun count => ∑ n ∈ range count, (-1 : ℝ) ^ n * alternatingTerm (w ^ 8) n)
      atTop (𝓝 (S / a)) := by
    convert survival.div_const a using 1
    ext count
    change _ = a * _ / a
    rw [mul_comm a, mul_div_cancel_right₀ _ positive.ne']
  have anti := alternatingTerm_antitone (pow_nonneg nonneg 8)
    ((spectral_parameter_le nonneg upper).trans (by norm_num : (9 : ℝ) / 20 ≤ 1))
  have prefix_le := anti.alternating_series_le_tendsto limit 2
  have values : (∑ n ∈ range (2 * 2), (-1 : ℝ) ^ n * alternatingTerm (w ^ 8) n) =
      1 - w ^ 8 / 3 + (w ^ 8) ^ 3 / 5 - (w ^ 8) ^ 6 / 7 := by
    norm_num [sum_range_succ, alternatingTerm, triangular]
    ring
  rw [values] at prefix_le
  have a_bound : (4 / (piUpper : ℝ)) * w ≤ a := by
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos pi_upper.le) nonneg
  have prefix₀ : 0 ≤ 1 - w ^ 8 / 3 + (w ^ 8) ^ 3 / 5 - (w ^ 8) ^ 6 / 7 := by
    have zle := (spectral_parameter_le nonneg upper).trans (by norm_num : (9 : ℝ) / 20 ≤ 1)
    have z6 : (w ^ 8) ^ 6 ≤ 1 := by
      simpa using pow_le_pow_left₀ (pow_nonneg nonneg 8) zle 6
    linarith [pow_nonneg (pow_nonneg nonneg 8) 3]
  exact (mul_le_mul_of_nonneg_right a_bound prefix₀).trans
    (by rw [mul_comm a]; exact (le_div_iff₀ positive).mp prefix_le)

/-- The spectral moment and survival limits yield the affine bound on the same kernel. -/
theorem sqrt_moment_le_affine {w S J : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10)
    (survival : Tendsto
      (fun count => (4 / Real.pi) * w *
        ∑ n ∈ range count, (-1 : ℝ) ^ n * alternatingTerm (w ^ 8) n)
      atTop (𝓝 S))
    (moment : Tendsto (fun count => 4 * w ^ 2 * gramRect Real.pi (4 + count) (w ^ 8)) atTop (𝓝 J)) :
    Real.sqrt J ≤ (intercept : ℝ) + (slope : ℝ) * S := by
  have lower := survivalLower_le nonneg upper survival
  have right₀ : 0 ≤ (intercept : ℝ) + (slope : ℝ) * S :=
    add_nonneg intercept_pos.le (mul_nonneg slope_pos.le ((survivalLower_nonneg nonneg upper).trans lower))
  have cap := (le_of_tendsto moment (Eventually.of_forall (spectral_moment_cap nonneg upper))).trans
    (affine_square_ge nonneg upper)
  have linear : (intercept : ℝ) + (slope : ℝ) * survivalLower w ≤
      (intercept : ℝ) + (slope : ℝ) * S :=
    add_le_add_right (mul_le_mul_of_nonneg_left lower slope_pos.le) _
  have squared := pow_le_pow_left₀
    (add_nonneg intercept_pos.le (mul_nonneg slope_pos.le (survivalLower_nonneg nonneg upper))) linear 2
  exact (Real.sqrt_le_iff).2 ⟨right₀, cap.trans squared⟩

end Navier.Semantics.DriftAffineSpectralKernel

/-- info: 'Navier.Semantics.DriftAffineSpectralKernel.sqrt_moment_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineSpectralKernel.sqrt_moment_le_affine
