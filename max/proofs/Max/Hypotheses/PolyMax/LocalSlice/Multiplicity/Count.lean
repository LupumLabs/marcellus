import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Residual

/-! # Counting with the squares of vanishing orders

A robust system of `k²` tests on the square bounds the sum of the squared
orders of the two functions at any finite set of common zeros.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Module Finset Filter Topology

set_option autoImplicit false
noncomputable section

/-- The normal-form tests detect all arrays with sufficiently small residual
in two scalar equations. -/
def Detects.{a} (g₁ g₂ : ℝ × ℝ → ℂ) (k : ℕ) : Prop :=
  ∃ (τ : ℝ) (W : Remainder k), 0 < τ ∧ finrank ℂ (Tests W) = k ^ 2 ∧
    ∀ {J : Type a} [Fintype J], ∀ (y : J → ℝ × ℝ), (∀ j, ‖y j‖ ≤ 1) →
      ∀ c : J → ℂ, tests W (moments (atoms y c)) = 0 →
        (∀ M : ℝ, 0 ≤ M → Bound y c M → Bound y (fun j => c j * g₁ (y j)) (τ * M) ∧
          Bound y (fun j => c j * g₂ (y j)) (τ * M)) → moments (atoms y c) = 0

universe a
variable {ι : Type a} {m : ι → ℕ} {z : ι → ℝ × ℝ} {k : ℕ}

private abbrev Data (m : ι → ℕ) := (i : ι) → Tri (m i) → ℂ

private def data (m : ι → ℕ) (z : ι → ℝ × ℝ) (h : ℝ) (g : ℝ × ℝ → ℂ) :
    (Grid m → ℂ) →ₗ[ℂ] Data m where
  toFun c i j := ∑ t, c ⟨i, t⟩ * g (node m z h ⟨i, t⟩) *
    mon j.1.val j.2.val (node m z h ⟨i, t⟩)
  map_add' := by intros; funext i j; simp [add_mul, sum_add_distrib]
  map_smul' := by intros; funext i j; simp [mul_assoc, mul_sum]

private theorem constraints_of_zero {g : ℝ × ℝ → ℂ} {c : Grid m → ℂ} {h : ℝ}
    (zero : data m z h g c = 0) : Constraints m z h g c := by
  intro i u v huv
  let j : Tri (m i) := ⟨⟨u, by omega⟩, ⟨v, by dsimp; omega⟩⟩
  exact congrFun (congrFun zero i) j

variable [Fintype ι]

private theorem slots (m : ι → ℕ) :
    finrank ℂ (Grid m → ℂ) = (∑ i, (m i + 1) ^ 2) + (finrank ℂ (Data m) + finrank ℂ (Data m)) := by
  rw [finrank_pi, Fintype.card_sigma]
  unfold Data
  rw [finrank_pi_fintype, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [finrank_pi, free_slots, two_mul]

theorem count {g₁ g₂ : ℝ × ℝ → ℂ} (detect : Detects.{a} g₁ g₂ k)
    (inj : Function.Injective z) (small : ∀ i, ‖z i‖ < 1)
    (o₁ : ∀ i, Order g₁ (z i) (m i)) (o₂ : ∀ i, Order g₂ (z i) (m i)) :
    ∑ i, (m i + 1) ^ 2 ≤ k ^ 2 := by
  obtain ⟨τ, W, pos, dim, test⟩ := detect
  choose K _ bounds using weight_bound m inj
  obtain ⟨h, hh, unit, a, b, w⟩ : ∃ h : ℝ, 0 < h ∧ (∀ l, ‖node m z h l‖ ≤ 1) ∧
      (∀ c M, Bound (node m z h) c M → Constraints m z h g₁ c →
        Bound (node m z h) (fun l => c l * g₁ (node m z h l)) (τ * M)) ∧
      (∀ c M, Bound (node m z h) c M → Constraints m z h g₂ c →
        Bound (node m z h) (fun l => c l * g₂ (node m z h l)) (τ * M)) ∧
      ∀ l c M, Bound (node m z h) c M → ‖c l‖ * h ^ (2 * m l.1) ≤ K l * M := by
    exact (eventually_mem_nhdsWithin.and ((inside m small).and ((residual inj small o₁ pos).and
      ((residual inj small o₂ pos).and (eventually_all.mpr bounds))))).exists
  let T := ((tests W).comp (moments.comp (atoms (node m z h)))).prod
    ((data m z h g₁).prod (data m z h g₂))
  have injective : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have zero := test _ unit c (congrArg Prod.fst hc) fun M _ bd =>
      ⟨a c M bd (constraints_of_zero (congrArg (fun s => s.2.1) hc)),
       b c M bd (constraints_of_zero (congrArg (fun s => s.2.2) hc))⟩
    have bd : Bound (node m z h) c 0 := by
      intro u v
      change ‖moments (atoms (node m z h) c) u v‖ ≤ 0
      simp [zero]
    funext l
    have le := w l c 0 bd
    rw [mul_zero] at le
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left le (pow_pos hh _))
  have le := LinearMap.finrank_le_finrank_of_injective injective
  rw [slots, finrank_prod, finrank_prod, dim] at le
  omega

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
