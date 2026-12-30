import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleApart
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleAnchor
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleRegular
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleTransport
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTriplePlan

/-! # A regular equilibrium with signed transport cost of order δ

The four-edge plan costs exactly δ/4 + 2δ⁴. Even an arbitrary signed
plan with arbitrary residual has cost at least δ/81. The bounds use
the same field, nearest scale and spatial observation throughout.
The separate shifted moment estimates must use this same array to
compare any proposed relative lower bound with the transport cost.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTriple

open Electrostatics Conditioned Resolution.SplitScale RayTripleData RaySignedPlan RayMomentField

set_option autoImplicit false
noncomputable section

variable {δ : ℝ} {l : ℕ}

theorem lower (dp : 0 < δ) (small : δ ≤ 1/8) (u : Fin 8 → ℝ) (T : Plan 8 l)
    (eq : add u T = q δ) :
    δ ≤ 27 * δ * slope (p δ) u 0 + 81 * edges (p δ) T 0 3 :=
  RayTripleTransport.lower (RayTripleApart.distance dp small) dp.le
    (fun j => zero_lt_one.trans_le (RayTripleData.lower δ j)) (RayTripleAnchor.upper small dp)
    u T (by rw [eq]; rfl)

theorem payment (dp : 0 < δ) (small : δ ≤ 1/8) (u : Fin 8 → ℝ) (T : Plan 8 l)
    (eq : add u T = q δ) :
    δ / 81 ≤ slope (p δ) u 0 + edges (p δ) T 0 3 := by
  have hs : 0 ≤ slope (p δ) u 0 := Finset.sum_nonneg fun _ _ => by positivity
  have h := mul_le_mul_of_nonneg_right (show 27 * δ ≤ 81 by linarith) hs
  linarith [lower dp small u T eq]

theorem attainment (dp : 0 < δ) : ∃ (u : Fin 8 → ℝ) (T : Plan 8 4), add u T = q δ ∧
    slope (p δ) u 0 + edges (p δ) T 0 3 = δ/4 + 2*δ^4 := by
  refine ⟨_,_,RayTriplePlan.charges δ,?_⟩
  rw [RayTriplePlan.rest,RayTriplePlan.price dp,add_comm]

theorem physical (dp : 0 < δ) (small : δ ≤ 1/8) :
    Function.Injective (p δ) ∧ (∀ i, q δ i ≠ 0) ∧ (∑ i, q δ i) ≠ 0 ∧
    gap (p δ) 0 = 1 ∧ Nondegenerate (p δ) (q δ) 0 ∧
    ∀ (m : ℕ) (u : Fin 8 → ℝ) (T : Plan 8 m), add u T = q δ →
      δ / 81 ≤ slope (p δ) u 0 + edges (p δ) T 0 3 :=
  ⟨RayTripleApart.distinct dp,active dp,RayTripleApart.total dp,clearance δ,
   RayTripleRegular.regular dp small,fun _ => payment dp small⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTriple
