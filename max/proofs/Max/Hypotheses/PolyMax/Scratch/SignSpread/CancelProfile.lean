import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelAngle

/-! # A shared failure pattern on all rows and all reversals

For each sufficiently high common angle precision the angle test
passes strictly before splitting. Both other physical tests then
fail at any prescribed finite bit depth for all sufficiently large
splits. These three strict inequalities survive nearby motion of
the entire array and the selected tips.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelProfile

open Electrostatics Challenge Set Filter Topology CancelSplit CancelTable StableTip StableTable

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open EventBarrier CancelAngle

variable {n K J : ℕ} {A : P n} {R E : Type*}
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n}

def Strict (J K : ℕ) (j : Fin n) (A : P n) (i : E → Fin n) (y : E → Tip) :=
  ∀ e, tol J < angle (i e) A (y e) ∧ CancelTests.Small K (i e) j A (y e)

variable [Finite E]

theorem both (h : Table A x i y L) (spare : ∀ e, i e ≠ j) :
    ∀ᶠ J : ℕ in atTop, ∀ K : ℕ, ∀ᶠ s in atTop, Strict J K 0 (add A j s) (up i) y := by
  have all := eventually_all.mpr fun e => CancelAngle.large (h.events e)
  filter_upwards [all] with J active
  intro K
  refine eventually_all.mpr fun e => ?_
  have later := CancelTests.large (A := A) (y := y e) (off h e) (spare e) K
  filter_upwards [later] with s fail
  exact ⟨by rw [up,CancelAngle.same]; exact active e,fail⟩

theorem stable (h : Table A x i y L) (p : Strict J K j A i y) :
    ∀ᶠ a : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y), Strict J K j a.1 i a.2.2 := by
  unfold Strict
  apply eventually_all.mpr
  intro e
  have c : Continuous (fun a : P n × (R → Space) × (E → Tip) => (a.1,a.2.2 e)) := by
    fun_prop
  have w := (CancelAngle.cont (A := A) (y := y e) (off h e (i e))).eventually
    (lt_mem_nhds (p e).1)
  exact (c.tendsto (A,x,y)).eventually
    (w.and (CancelTests.stable (A := A) (y := y e) (off h e) (p e).2))

omit [Finite E] in
theorem profile [NeZero n] (h : Table A x i y L) (p : Strict K K j A i y)
    (spare : ∀ e, j ≠ i e) (e : E) :
    ¬FoldModes.Failed A.1 A.2 (i e) K (y e).2.1 0 ∧
      FoldModes.Failed A.1 A.2 (i e) K (y e).2.1 1 ∧
      FoldModes.Failed A.1 A.2 (i e) K (y e).2.1 2 :=
  ⟨passes (h.events e) (p e).1,CancelModes.both (spare e) (p e).2 (h.events e)⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelProfile
