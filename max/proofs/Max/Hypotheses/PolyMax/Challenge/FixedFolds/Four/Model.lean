import Max.Hypotheses.PolyMax.Parametric.Specialize
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Simple

/-! # Reducing two ratio charts at once -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Polynomial

/-- The equations retained from the two opposite charts. -/
structure Pair (p q s a b t k : ℝ) : Prop where
  nonzero : t ≠ 0
  forward : (eliminant p q s a b t).E = 0
  backward : (eliminant q p s (-b) (-a) t⁻¹).E = 0
  line : (eliminant p q s a b t).L*k + (eliminant p q s a b t).N = 0

structure Model (V : ValuationSubring ℝ) (K : Type) [Field K] where
  σ : V →+* K
  inv : ∀ x : V, σ x ≠ 0 → (x : ℝ)⁻¹ ∈ V
  p : V
  q : V
  s : V
  a : V
  b : V
  mp : σ p = 1
  mq : σ q = 10
  ms : σ s = 61
  ma : σ a = 63
  mb : σ b = 23
  z : K
  pow : z^4 = 5

namespace Model

variable {V : ValuationSubring ℝ} {K : Type} [Field K] [CharP K 97] {t k : ℝ}

def Accepts (M : Model V K) (t k : ℝ) := Pair M.p M.q M.s M.a M.b t k

omit [CharP K 97] in
theorem root {M : Model V K} (h : M.Accepts t k) (ht : t ∈ V) :
    (eliminant M.p M.q M.s M.a M.b ⟨t,ht⟩).E = 0 := by
  apply (show Function.Injective V.subtype from fun _ _ h => Subtype.ext h)
  rw [(preserves V.subtype).E,map_zero]
  exact h.forward

theorem units {M : Model V K} (h : M.Accepts t k) : t ∈ V ∧ t⁻¹ ∈ V := by
  obtain ⟨left,right⟩ := Table.constants M.pow
  rcases V.mem_or_inv_mem t with ht|ht
  · refine ⟨ht,M.inv ⟨t,ht⟩ ?_⟩
    intro eq
    have co := congrArg M.σ (root h ht)
    rw [(preserves M.σ).E,M.mp,M.mq,M.ms,M.ma,M.mb,eq,map_zero] at co
    exact left co
  · refine ⟨?_,ht⟩
    have eq : (eliminant M.q M.p M.s (-M.b) (-M.a) ⟨t⁻¹,ht⟩).E = 0 := by
      apply (show Function.Injective V.subtype from fun _ _ h => Subtype.ext h)
      rw [(preserves V.subtype).E,map_zero,map_neg,map_neg]
      exact h.backward
    have nz : M.σ ⟨t⁻¹,ht⟩ ≠ 0 := by
      intro bad
      have co := congrArg M.σ eq
      rw [(preserves M.σ).E,M.mp,M.mq,M.ms,map_neg,map_neg,M.ma,M.mb,bad,map_zero] at co
      exact right co
    simpa only [inv_inv] using (show (t⁻¹)⁻¹ ∈ V from M.inv ⟨t⁻¹,ht⟩ nz)

theorem sample {M : Model V K} (h : M.Accepts t k) (ht : t ∈ V) :
    ∃ u ∈ samples, M.σ ⟨t,ht⟩ = Digit.val M.z u.t := by
  let T : V := ⟨t,ht⟩
  let Y : V := ⟨t⁻¹,(units h).2⟩
  have mul : T*Y = 1 := Subtype.ext (mul_inv_cancel₀ h.nonzero)
  have eq : (eliminant M.q M.p M.s (-M.b) (-M.a) Y).E = 0 := by
    apply (show Function.Injective V.subtype from fun _ _ h => Subtype.ext h)
    rw [(preserves V.subtype).E,map_zero,map_neg,map_neg]
    exact h.backward
  have f := congrArg M.σ (root h ht)
  have g := congrArg M.σ eq
  rw [(preserves M.σ).E,M.mp,M.mq,M.ms,M.ma,M.mb,map_zero] at f
  rw [(preserves M.σ).E,M.mp,M.mq,M.ms,map_neg,map_neg,M.ma,M.mb,map_zero] at g
  exact Table.extract M.pow (by rw [← map_mul,show (⟨t,ht⟩ : V)*Y = 1 from mul,map_one]) f g

end Model

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
