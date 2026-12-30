import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Profile

/-! # Integer sites and an entire interval of peak distances -/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Record Transverse Set

set_option autoImplicit false
noncomputable section

def start (M : ℕ) : ℝ := 256 * (M:ℝ)^6

def sites (M : ℕ) : Fin 6 → Space := poles ((M:ℝ)^2 * start M)

structure Configuration (p : Fin 6 → Space) (q : Fin 6 → ℝ) : Prop where
  injective : Function.Injective p
  full : affineSpan ℝ (range p) = ⊤
  integral : ∃ a : Fin 6 → Fin 3 → ℤ, latticeSite ∘ a = p
  unit : ∀ i, |q i| = 1
  neutral : ∑ i, q i = 0

variable {M : ℕ}

theorem start_pos (hm : 1 < M) : 0 < start M := by
  have live := Nat.zero_lt_of_lt hm
  unfold start
  positivity

theorem configuration (hm : 1 < M) : Configuration (sites M) signs := by
  have pos := start_pos hm
  have live := Nat.zero_lt_of_lt hm
  have hr : 0 < (M:ℝ)^2 * start M := by positivity
  refine ⟨injective hr,span hr,?_,signs_abs,signs_sum⟩
  have eq : (M:ℝ)^2 * start M = ((M^2 * (256 * M^6) : ℕ) : ℝ) := by
    unfold start
    push_cast
    rfl
  rw [sites,eq]
  exact integral _

/-- Every peak radius t in [256 M⁶, 256 M⁷] is attained by a
nonisolated singular equilibrium of the same six-site configuration.
The outer square has side length 512 M⁸. -/
theorem interval (hm : 1 < M) {t : ℝ} (ht : t ∈ Icc (start M) (M*start M)) :
    ∃ x, Profile M (sites M) signs x t := by
  have big : 1 < (M:ℝ) := by exact_mod_cast hm
  have pos := start_pos hm
  have mp := one_pos.trans big
  refine profile big (le_trans ?_ ht.1) ?_ ?_
  · unfold start
    have h : (M:ℝ) ≤ M^(6:ℕ) := le_self_pow₀ big.le (by decide)
    linarith
  · rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht.2 mp.le
  · refine le_trans ?_ (pow_le_pow_left₀ pos.le ht.1 4)
    rw [show 128 * ((M:ℝ)^2 * start M)^3 = (start M)^4 / 2 by unfold start; ring]
    linarith [pow_pos pos 4]

theorem Profile.interval {p : Fin 6 → Space} {q : Fin 6 → ℝ} {x : Space}
    {m t r : ℝ} {j : Fin 6} (h : Profile m p q x t) (hit : Radius p q x j r) :
    r ≤ t ∧ t ≤ 8*r := by
  rw [← h.radii j ((h.peaks j).mp hit.1)]
  exact hit.2

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
