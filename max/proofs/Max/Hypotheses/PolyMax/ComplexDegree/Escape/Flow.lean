import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Balance
import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Chart

/-! # Polynomial identities along an arbitrary selection of lifted roots -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

/-- A selection of actual roots along an ultrafilter near parameter zero.
No simplicity or continuity of the selection is assumed. -/
structure Flow {n : ℕ} (p : Fin n → Space) (j : Fin n) (a : Fin n → ℂ)
    (u : Ultrafilter ℂ) (z : ℂ → Lift.Point n) : Prop where
  near : (u : Filter ℂ) ≤ 𝓝[≠] 0
  root : ∀ᶠ t in u, Lift.system p (strengths j a t) (z t) = 0

namespace Flow

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}

/-- Force coefficients, including the inverse distance cubed. -/
def weights (j : Fin n) (a : Fin n → ℂ) (z : ℂ → Lift.Point n) (t : ℂ) (i : Fin n) :=
  strengths j a t i * invDist (z t) i ^ 3

theorem zero (h : Flow p j a u z) : Tendsto (fun t : ℂ => t) u (𝓝 0) :=
  tendsto_id.mono_right (h.near.trans nhdsWithin_le_nhds)

theorem nonzero (h : Flow p j a u z) : ∀ᶠ t : ℂ in u, t ≠ 0 := h.near self_mem_nhdsWithin

theorem coeff_limit (h : Flow p j a u z) (i : Fin n) :
    Tendsto (fun t => coeff a t i) u (𝓝 1) := by
  simpa [coeff] using (h.zero.mul_const (a i - 1)).const_add 1

theorem strength_limit (h : Flow p j a u z) (i : Fin n) :
    Tendsto (fun t => strengths j a t i) u (𝓝 (if i = j then 1 else 0)) := by
  by_cases e : i = j
  · simpa [strengths, e] using h.coeff_limit i
  simpa [strengths, e] using (h.zero.pow 6).mul (h.coeff_limit i)

theorem aux (h : Flow p j a u z) (i : Fin n) :
    ∀ᶠ t in u, invDist (z t) i ^ 2 * quad (pos (z t)) (p i) = 1 := by
  filter_upwards [h.root] with t ht
  exact sub_eq_zero.mp (congrFun ht (.inr i))

theorem balance (h : Flow p j a u z) :
    ∀ᶠ t in u, ∑ i, weights j a z t i • arm p (pos (z t)) i = 0 := by
  filter_upwards [h.root] with t ht
  funext k
  rw [Finset.sum_apply]
  exact congrFun ht (.inl k)

theorem weights_ne (h : Flow p j a u z) : ∀ᶠ t in u, weights j a z t ≠ 0 := by
  filter_upwards [h.aux j, (h.coeff_limit j).eventually_ne one_ne_zero] with t ht hn
  have nz : invDist (z t) j ≠ 0 := by
    intro hz
    rw [hz] at ht
    norm_num at ht
  have nonzero : weights j a z t j ≠ 0 := by
    unfold weights
    exact mul_ne_zero (by simpa [strengths] using hn) (pow_ne_zero _ nz)
  exact fun e => nonzero (congrFun e j)

theorem radial (h : Flow p j a u z) (i : Fin n) :
    ∀ᶠ t in u, weights j a z t i ^ 2 * quad (pos (z t)) (p i) ^ 3 =
      strengths j a t i ^ 2 := by
  filter_upwards [h.aux i] with t ht
  unfold weights
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, mul_assoc, ← mul_pow, ht, one_pow, mul_one]

theorem scaled_balance (h : Flow p j a u z) (b : ℂ → ℂ) :
    ∀ᶠ t in u, (∑ i, (b t • weights j a z t) i) • pos (z t) =
      bary p (b t • weights j a z t) := by
  filter_upwards [h.balance] with t ht
  apply sub_eq_zero.mp
  rw [bary, Finset.sum_smul, ← Finset.sum_sub_distrib]
  simpa only [arm, smul_sub, Pi.smul_apply, smul_eq_mul, smul_zero, Finset.smul_sum, mul_smul]
    using congrArg (fun y : V => b t • y) ht

end Flow

end
end Max.Hypotheses.PolyMax.ComplexDegree
