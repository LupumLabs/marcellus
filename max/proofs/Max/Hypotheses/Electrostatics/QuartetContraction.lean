import Max.Hypotheses.Electrostatics.QuartetPropagation
import Max.Hypotheses.Electrostatics.QuartetTransverse

/-! # Exact propagation by contraction

Compare each sample to a grouped vector. If each branch preserves grouping,
the two discrepancies bound one another by factors tending to zero.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false
noncomputable section

open Filter Topology

variable {δ ι κ : Type*} {l : Filter δ} [Fintype ι] [Fintype κ]
  {X : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)} {Y : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {U : δ → ι → ℂ} {V W : δ → κ → ℂ} {s t : δ → ℂ} {p q : ℂ}

def step (p s : ℂ) (X : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (v : κ → ℂ) (i : ι) : ℂ :=
  branch p (s * X v i)

theorem step_bound (p : ℂ) (X : (κ → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hs : Tendsto s l (𝓝 0)) (hv : Tendsto V l (𝓝 1)) (hw : Tendsto W l (𝓝 1)) :
    ∀ᶠ n in l, ‖step p (s n) X (V n) - step p (s n) X (W n)‖ ≤ ‖V n - W n‖ / 4 := by
  let A := LinearMap.toContinuousLinearMap X
  have small : ∀ᶠ n in l, ∀ i, ‖s n‖ * ‖A‖ *
      ‖secant (branch p) (s n * X (V n) i) (s n * X (W n) i)‖ < 1/4 := by
    apply eventually_all.mpr
    intro i
    have sv := hs.mul (tendsto_pi_nhds.mp (A.continuous.continuousAt.tendsto.comp hv) i)
    have sw := hs.mul (tendsto_pi_nhds.mp (A.continuous.continuousAt.tendsto.comp hw) i)
    rw [zero_mul] at sv sw
    have lim := (hs.norm.mul_const ‖A‖).mul (secant_limit (branch_analytic p) sv sw).norm
    exact lim.eventually_lt_const (by simp)
  filter_upwards [small] with n hn
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let d := secant (branch p) (s n * X (V n) i) (s n * X (W n) i)
  change ‖branch p _ - branch p _‖ ≤ _
  rw [← secant_mul, ← mul_sub, ← Pi.sub_apply, ← map_sub, norm_mul, norm_mul]
  have bound : ‖X (V n - W n) i‖ ≤ ‖A‖ * ‖V n - W n‖ :=
    (norm_le_pi_norm _ _).trans (A.le_opNorm _)
  calc
    _ ≤ ‖s n‖ * (‖A‖ * ‖V n - W n‖) * ‖d‖ := by gcongr
    _ = ‖s n‖ * ‖A‖ * ‖d‖ * ‖V n - W n‖ := by ring
    _ ≤ 1/4 * ‖V n - W n‖ := mul_le_mul_of_nonneg_right (hn i).le (norm_nonneg _)
    _ = _ := by ring

/-- Any nonexpansive comparison fixing the base vector will do. -/
structure Comparison (ι : Type*) [Fintype ι] where
  proj : (ι → ℂ) → ι → ℂ
  base : proj 1 = 1
  bound : ∀ u v, ‖proj u - proj v‖ ≤ ‖u - v‖

private theorem Comparison.limit (P : Comparison ι) (hu : Tendsto U l (𝓝 1)) :
    Tendsto (fun n => P.proj (U n)) l (𝓝 1) := by
  have lip : LipschitzWith 1 P.proj := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa [dist_eq_norm] using P.bound u v
  simpa [P.base, Function.comp_def] using lip.continuous.continuousAt.tendsto.comp hu

private theorem Comparison.error (P : Comparison ι) (u w : ι → ℂ) (hw : P.proj w = w) :
    ‖u - P.proj u‖ ≤ 2 * ‖u - w‖ := by
  have h := P.bound u w
  rw [hw, norm_sub_rev (P.proj u)] at h
  have tri := dist_triangle u w (P.proj u)
  simp only [dist_eq_norm] at tri
  linarith

theorem invariant (P : Comparison ι) (Q : Comparison κ)
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 0))
    (hu : Tendsto U l (𝓝 1)) (hv : Tendsto V l (𝓝 1))
    (law : ∀ᶠ n in l, U n = step p (s n) X (V n) ∧ V n = step q (t n) Y (U n))
    (left : ∀ a v, P.proj (step p a X (Q.proj v)) = step p a X (Q.proj v))
    (right : ∀ a u, Q.proj (step q a Y (P.proj u)) = step q a Y (P.proj u)) :
    ∀ᶠ n in l, U n = P.proj (U n) ∧ V n = Q.proj (V n) := by
  filter_upwards [law, step_bound p X hs hv (Q.limit hv), step_bound q Y ht hu (P.limit hu)]
    with n he hx hy
  rw [← he.1] at hx
  rw [← he.2] at hy
  have a := P.error (U n) _ (left (s n) (V n))
  have b := Q.error (V n) _ (right (t n) (U n))
  constructor <;> apply norm_sub_eq_zero_iff.mp <;>
    linarith [norm_nonneg (U n - P.proj (U n)), norm_nonneg (V n - Q.proj (V n))]

private def fixed (ι : Type*) [Fintype ι] : Comparison ι where
  proj _ := 1
  base := rfl
  bound _ _ := by simp

/-- Two zero profiles force the exact constant solution, even if one scale vanishes. -/
theorem both_zero (hx : X 1 = 0) (hy : Y 1 = 0)
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 0))
    (hu : Tendsto U l (𝓝 1)) (hv : Tendsto V l (𝓝 1))
    (law : ∀ᶠ n in l, U n = step p (s n) X (V n) ∧ V n = step q (t n) Y (U n)) :
    ∀ᶠ n in l, U n = 1 ∧ V n = 1 := by
  apply invariant (fixed ι) (fixed κ) hs ht hu hv law
  · intro a v
    funext i
    simp [fixed, step, hx]
  · intro a u
    funext i
    simp [fixed, step, hy]

private def pick (x : ι → ℂ) (i₀ : ι) (a : ℂ) : ι := by
  classical
  exact if h : ∃ i, x i = a then h.choose else i₀

private theorem pick_eq (x : ι → ℂ) (i₀ i : ι) : x (pick x i₀ (x i)) = x i := by
  classical
  have h : ∃ j, x j = x i := ⟨i, rfl⟩
  rw [pick, dif_pos h]
  exact h.choose_spec

private def grouped (x : ι → ℂ) (i₀ : ι) : Comparison ι where
  proj u := (u ∘ pick x i₀) ∘ x
  base := rfl
  bound u v := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm (u - v) (pick x i₀ (x i))

private theorem grouped_step {x : ι → ℂ} {y : κ → ℂ} (i₀ : ι) (j₀ : κ)
    (hX : ∀ f : ℂ → ℂ, ∃ c : ℂ, X (f ∘ y) = c • x) (p a : ℂ) (v : κ → ℂ) :
    (grouped x i₀).proj (step p a X ((grouped y j₀).proj v)) =
      step p a X ((grouped y j₀).proj v) := by
  obtain ⟨c, hc⟩ := hX (v ∘ pick y j₀)
  funext i
  simp only [grouped, step, Function.comp_apply, hc, Pi.smul_apply, pick_eq]

/-- The finite mixed coefficient suffices for exact grouping of all nearby
solutions along the samples, for arbitrary powers in the branch equations. -/
theorem Ledger.propagate {α : ι → ℂ} {β : κ → ℂ} {i₀ : ι} {j₀ : κ}
    (h : Ledger α β X Y) (card : Fintype.card ι = 4) (card' : Fintype.card κ = 4)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (ax : ∀ v, total β v = 0 → X v i₀ = 0)
    (ay : ∀ u, total α u = 0 → Y u j₀ = 0)
    (hx : X 1 ≠ 0) (hy : Y 1 ≠ 0) (u₇ : seventh α X Y = 0)
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 0))
    (hu : Tendsto U l (𝓝 1)) (hv : Tendsto V l (𝓝 1))
    (law : ∀ᶠ n in l, U n = step p (s n) X (V n) ∧ V n = step q (t n) Y (U n)) :
    ∀ᶠ n in l, (∃ f g : ℂ → ℂ, U n = f ∘ X 1 ∧ V n = g ∘ Y 1) ∧
      (∃ c : ℂ, X (V n) = c • X 1) ∧ ∃ d : ℂ, Y (U n) = d • Y 1 := by
  obtain ⟨left, right⟩ := h.preserve card card' hα hβ ax ay hx hy u₇
  have tail := invariant (grouped (X 1) i₀) (grouped (Y 1) j₀) hs ht hu hv law
    (grouped_step i₀ j₀ left p) (grouped_step j₀ i₀ right q)
  filter_upwards [tail] with n hn
  refine ⟨⟨U n ∘ pick (X 1) i₀, V n ∘ pick (Y 1) j₀, hn.1, hn.2⟩, ?_, ?_⟩
  · rw [hn.2]
    exact left (V n ∘ pick (Y 1) j₀)
  · rw [hn.1]
    exact right (U n ∘ pick (X 1) i₀)

end
end Max.Hypotheses.Electrostatics.Quartet
