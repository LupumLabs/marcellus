import Max.Hypotheses.PolyMax.Balance.Mean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A positive pairing of two inverse-cube profiles

The normalized squared radii at a site satisfy `v² - u² = d R - D`,
where `R` is its squared distance from the distinguished site, `d` is a
scalar common to all sites, and `D` is a linear functional on displacements.
A single test of the zeroth and first moments forces both `d` and `D` to
vanish. No division by either difference is needed.
-/

namespace Max.Hypotheses.PolyMax.Balance

set_option autoImplicit false
noncomputable section

private def pairing (q u v d D T : ℝ) : ℝ :=
  (q / u ^ 3 - q / v ^ 3) * (d - T * D) +
    3 / 4 * (q / u ^ 3 + q / v ^ 3) * D * d

private def secant (q u v : ℝ) : ℝ :=
  q * (u ^ 2 + u * v + v ^ 2) / (u ^ 3 * v ^ 3 * (u + v))

private theorem factor {u v R d D : ℝ} (hu : 0 < u) (hv : 0 < v) (q T : ℝ)
    (link : v ^ 2 - u ^ 2 = d * R - D) :
    pairing q u v d D T = secant q u v *
      (R * d ^ 2 + (meanSq u v - 1 - T * R) * D * d + T * D ^ 2) := by
  have diff : q / u ^ 3 - q / v ^ 3 = secant q u v * (d * R - D) := by
    rw [← link]
    unfold secant
    field_simp
    ring
  have avg : 3 / 4 * (q / u ^ 3 + q / v ^ 3) = secant q u v * meanSq u v := by
    unfold secant meanSq
    field_simp
    ring
  unfold pairing
  rw [diff, avg]
  ring

private theorem definiteness {R B T d D : ℝ} (hT : 0 < T)
    (h : B ^ 2 < 4 * (R * T)) (nonzero : ¬(d = 0 ∧ D = 0)) :
    0 < R * d ^ 2 + B * D * d + T * D ^ 2 := by
  by_cases hd : d = 0
  · have hD : D ≠ 0 := fun hD => nonzero ⟨hd, hD⟩
    simpa [hd] using mul_pos hT (sq_pos_of_ne_zero hD)
  have pos := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hd)
  apply pos_of_mul_pos_right _ (show 0 ≤ 4 * T by positivity)
  linarith [sq_nonneg (B * d + 2 * T * D)]

private theorem pairing_pos {q a b r u v d D : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hr : 0 < r)
    (hu : 0 < u) (hv : 0 < v)
    (hu₁ : |u - r * a| ≤ 1) (hv₁ : |v - r * b| ≤ 1)
    (hu₂ : 1 ≤ u + r * a) (hv₂ : 1 ≤ v + r * b)
    (link : v ^ 2 - u ^ 2 = d * r ^ 2 - D) (nonzero : ¬(d = 0 ∧ D = 0)) :
    0 < pairing q u v d D (meanSq a b) := by
  have bound := mean_triangle (mul_pos hr ha) (mul_pos hr hb)
    ((mul_right_injective₀ hr.ne').ne hne) hu hv hu₁ hv₁ hu₂ hv₂
  rw [meanSq_scale a b hr ha hb, mul_comm (r ^ 2)] at bound
  rw [factor hu hv _ _ link]
  exact mul_pos (by unfold secant; positivity)
    (definiteness (meanSq_pos ha hb) (by rwa [mul_comm (r ^ 2)]) nonzero)

variable {ι : Type*} [Fintype ι] {q u v D : ι → ℝ}

/-- Two scalar tests on a normalized inverse-cube profile. -/
def Moments (q u D : ι → ℝ) : Prop :=
  (∑ i, q i / u i ^ 3) = 0 ∧ (∑ i, q i / u i ^ 3 * D i) = 0

private theorem sum_zero (hu : Moments q u D) (hv : Moments q v D) (d T : ℝ) :
    ∑ i, pairing (q i) (u i) (v i) d (D i) T = 0 := by
  have eq (i : ι) :
      pairing (q i) (u i) (v i) d (D i) T =
        q i / u i ^ 3 * d - q i / v i ^ 3 * d +
        (q i / u i ^ 3 * D i) * (3 / 4 * d - T) +
        (q i / v i ^ 3 * D i) * (3 / 4 * d + T) := by
    unfold pairing
    ring
  simp_rw [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hu.1, hu.2, hv.1, hv.2, zero_mul, sub_self, add_zero]

/-- Two profiles based at the same label have identical scales and radii
if only that label may carry a negative weight. The hypotheses on each
triple of lengths are ordinary triangle inequalities. -/
theorem profiles [Nontrivial ι] {j : ι} {r : ι → ℝ} {a b : ℝ}
    (hq : ∀ i, i ≠ j → 0 < q i) (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ i, i ≠ j → 0 < r i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (rj : r j = 0) (base : u j = v j)
    (hu₁ : ∀ i, |u i - r i * a| ≤ 1) (hv₁ : ∀ i, |v i - r i * b| ≤ 1)
    (hu₂ : ∀ i, 1 ≤ u i + r i * a) (hv₂ : ∀ i, 1 ≤ v i + r i * b)
    (link : ∀ i, v i ^ 2 - u i ^ 2 = (b ^ 2 - a ^ 2) * r i ^ 2 - D i)
    (mu : Moments q u D) (mv : Moments q v D) : a = b ∧ u = v := by
  have ab : a = b := by
    by_contra ne
    let d := b ^ 2 - a ^ 2
    have hd : d ≠ 0 := sub_ne_zero.mpr
      (fun eq => ne ((sq_eq_sq₀ ha.le hb.le).mp eq.symm))
    have pos (i : ι) (hi : i ≠ j) : 0 < pairing (q i) (u i) (v i) d (D i) (meanSq a b) :=
      pairing_pos (hq i hi) ha hb ne (hr i hi) (hu i) (hv i) (hu₁ i) (hv₁ i)
        (hu₂ i) (hv₂ i) (link i) (fun h => hd h.1)
    obtain ⟨i, hi⟩ := exists_ne j
    have nonneg (k : ι) (_ : k ∈ Finset.univ) :
        0 ≤ pairing (q k) (u k) (v k) d (D k) (meanSq a b) := by
      by_cases hj : k = j
      · have hz : D j = 0 := by
          have eq := link j
          rw [base] at eq
          simpa [rj] using eq.symm
        simp [hj, pairing, base, hz]
      exact (pos k hj).le
    exact (Finset.sum_pos' nonneg ⟨i, Finset.mem_univ i, pos i hi⟩).ne'
      (sum_zero mu mv _ _)
  subst b
  refine ⟨rfl, ?_⟩
  simp only [sub_self, zero_mul] at link
  have eq (i : ι) : pairing (q i) (u i) (v i) 0 (D i) 1 =
      secant (q i) (u i) (v i) * (D i) ^ 2 := by
    have e : v i ^ 2 - u i ^ 2 = 0 * (0 : ℝ) - D i := by simpa using link i
    rw [factor (hu i) (hv i) _ _ e]
    ring
  have s := sum_zero mu mv 0 1
  simp_rw [eq] at s
  have pos (i : ι) (hi : i ≠ j) : 0 < secant (q i) (u i) (v i) := by
    have := hq i hi
    have := hu i
    have := hv i
    unfold secant
    positivity
  have nonneg (i : ι) (_ : i ∈ Finset.univ) :
      0 ≤ secant (q i) (u i) (v i) * D i ^ 2 := by
    by_cases hi : i = j
    · have hz : D j = 0 := by simpa [base] using link j
      simp [hi, hz]
    exact mul_nonneg (pos i hi).le (sq_nonneg _)
  funext i
  by_cases hi : i = j
  · rwa [hi]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp s i (Finset.mem_univ i)
  have hD := (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pos i hi).ne'))
  apply (sq_eq_sq₀ (hu i).le (hv i).le).mp
  linarith [link i]

end
end Max.Hypotheses.PolyMax.Balance
