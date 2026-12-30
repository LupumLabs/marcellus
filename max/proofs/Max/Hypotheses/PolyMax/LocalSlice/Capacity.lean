import Max.Hypotheses.PolyMax.LocalSlice.Tolerance
import Max.Hypotheses.PolyMax.LocalSlice.Rank

/-! # Capacity of a transverse analytic slice

The test space may use any linear observations with bounded monomial
moments. It suffices that the two projected series are annihilated after
multiplication by each coordinate monomial.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Filter Topology Module Polynomial

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x v w : Space} {k : ℕ} {p : Series}
  {P : MvPolynomial (Fin 3) ℝ}

/-- The observation annihilates both projected field components and all
their monomial multiples, with bounded mixed moments. -/
def Supported (p : Series) (v w u : Space) (r : ℝ) (L : Observation) : Prop :=
  (∃ M : ℝ, ∀ a b, ‖L (mon a b)‖ ≤ M) ∧
    ∀ a b, Vanishes (shift L a b) p v w u r v ∧ Vanishes (shift L a b) p v w u r w

/-- No more than `k²` independent moment arrays can be supported on this slice. -/
def Capacity.{a} (p : Series) (v w u : Space) (r : ℝ) (k : ℕ) : Prop :=
  ∀ {E : Type a} [AddCommGroup E] [Module ℂ E], ∀ T : E →ₗ[ℂ] Observation,
    Function.Injective (moments.comp T) → (∀ e, Supported p v w u r (T e)) →
      finrank ℂ E ≤ k ^ 2

/-- The sharp dimension bound holds on all sufficiently small rescaled
unit bidisks and all parallel translates of size at most the squared radius. -/
theorem capacity.{a} (h : Principal f x H k) (hp : HasFPowerSeriesAt f p x)
    (pot : PrincipalPotential H k P) (plane : HarmonicForm.Transverse P v w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : Space, ‖u‖ ≤ 1 → Capacity.{a} p v w u r k := by
  obtain ⟨A, B, model⟩ := model h.pos pot plane
  obtain ⟨ε, he, stable⟩ := model.toLeadingPair.stable
  have fst (u : Space) : sample p k v w u 0 v = fun z => value k A z.1 z.2 := by
    funext z
    simp [sample, planePoint, model.fst, (terms h hp).2]
  have snd (u : Space) : sample p k v w u 0 w = fun z => value k B z.1 z.2 := by
    funext z
    simp [sample, planePoint, model.snd, (terms h hp).2]
  filter_upwards [tolerance h hp v w v he, tolerance h hp v w w he] with r left right
  intro u hu E _ _ T inj ok
  apply stable.rank _ inj
  intro e
  obtain ⟨bounded, vanish⟩ := ok e
  refine ⟨bounded, fun M hm bound => ?_⟩
  have shiftBound (a b i j : ℕ) : ‖shift (T e) a b (mon i j)‖ ≤ M := by
    rw [shift_mon]
    exact bound _ _
  constructor
  · intro a b
    have le := left u hu _ M hm (shiftBound a b) (vanish a b).1
    rw [fst, shift_value] at le
    exact le
  · intro a b
    have le := right u hu _ M hm (shiftBound a b) (vanish a b).2
    rw [snd, shift_value] at le
    exact le

end
end Max.Hypotheses.PolyMax.LocalSlice
