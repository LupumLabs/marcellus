import Max.Hypotheses.PolyMax.Circles.Kernel
import Max.Hypotheses.PolyMax.Cauchy.Interpolation

/-! # Extremal profiles with prescribed zeros and multiplicities -/

namespace Max.Hypotheses.PolyMax.Circles

open Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {u : ι → ℝ} {b : ℝ} {s : Finset ℝ} {k : ℝ → ℕ}

private abbrev Row (s : Finset ℝ) (k : ℝ → ℕ) := Σ x : s, Fin (k x)

private def constraints (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (b : ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) (k : ℝ → ℕ) :
    (ι → ℝ) →ₗ[ℝ] (Row s k → ℝ) where
  toFun c r := iteratedDeriv r.2.val (profile u c b) r.1
  map_add' c d := by
    funext r
    have e : profile u (c + d) b = profile u c b + profile u d b := by
      funext x
      simp [profile, add_mul, sum_add_distrib]
    rw [e, iteratedDeriv_add (analytic_profile hu c b (hs _ r.1.2)).contDiffAt
      (analytic_profile hu d b (hs _ r.1.2)).contDiffAt]
    rfl
  map_smul' t c := by
    funext r
    have e : profile u (t • c) b = fun x => t * profile u c b x := by
      funext x
      simp [profile, mul_sum, mul_assoc]
    rw [e, iteratedDeriv_const_mul_field]
    rfl

/-- Arbitrary orders totalling one less than the number of nodes can be
prescribed on the closed interval. Every other order is zero. -/
theorem prescribe_orders (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (hb : 0 < b)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) (size : (∑ x ∈ s, k x) + 1 = Fintype.card ι) :
    ∃ c : ι → ℝ, (∀ i, c i ≠ 0) ∧ Alternating u c ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        analyticOrderAt (profile u c b) x = ↑(if x ∈ s then k x else 0) := by
  let L := constraints hu b hs k
  have less : ¬ Function.Injective L := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sigma] at le
    simp only [Fintype.card_fin] at le
    rw [← sum_subtype s (fun _ => Iff.rfl) k] at le
    omega
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at less
  push Not at less
  obtain ⟨c, van, nz⟩ := less
  have fit (x) (hx : x ∈ s) : ↑(k x) ≤ analyticOrderAt (profile u c b) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_profile hu c b (hs x hx))]
    exact fun j hj => congrFun van ⟨⟨x, hx⟩, ⟨j, hj⟩⟩
  have total : ∑ x ∈ s, k x = Fintype.card ι - 1 := by omega
  have full : ↑(Fintype.card ι - 1 : ℕ) ≤ ∑ x ∈ s, analyticOrderAt (profile u c b) x := by
    rw [← total, Nat.cast_sum]
    exact sum_le_sum fit
  obtain ⟨all, alt⟩ := signs_of_full hu inj hb nz hs full
  refine ⟨c, all, alt, Cauchy.exact_orders hs fit ?_⟩
  rw [total]
  exact profile_order_bound hu inj hb nz

end
end Max.Hypotheses.PolyMax.Circles
