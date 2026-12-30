import Max.Hypotheses.PolyMax.Splitting.Motion
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Generic regularity from one moving charge -/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

/-- Only differentiability at the preimage in question is needed. -/
theorem ae_regular_value (f : Space → Space) :
    ∀ᵐ y ∂volume, ∀ x, f x = y → DifferentiableAt ℝ f x →
      Function.Bijective (fderiv ℝ f x) := by
  let C := {x | DifferentiableAt ℝ f x ∧ ¬ Function.Injective (fderiv ℝ f x)}
  have null : volume (f '' C) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ f) volume
      (fun x hx => hx.1.hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_)
    by_contra ne
    exact hx.2 (LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne))))
  refine ae_iff.mpr (measure_mono_null ?_ null)
  intro y hy
  by_contra h
  apply hy
  rintro x rfl hd
  have inj : Function.Injective (fderiv ℝ f x) := by
    by_contra hn
    exact h ⟨x,⟨hd,hn⟩,rfl⟩
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

namespace OneSite

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {j : ι}

/-- For almost every displacement of a nonzero charge, every physical
root is regular. Singular sets and zero total charge are allowed initially. -/
theorem ae_regular (p : ι → Space) (hq : q j ≠ 0) :
    ∀ᵐ h ∂volume, ∀ x, Equilibrium (move p j h) q x → Nondegenerate (move p j h) q x := by
  filter_upwards [ae_regular_value (displacement p q j)] with h good
  intro x hx
  obtain ⟨A,hA⟩ := displacement_derivative hq hx
  have hreg := good x ((equilibrium_iff hq hx.1).mp hx) hA.differentiableAt
  rw [hA.fderiv] at hreg
  have inj : Function.Injective (fderiv ℝ (field (move p j h) q) x) :=
    fun u v e => hreg.1 (congrArg A e)
  exact ⟨hx, inj, LinearMap.injective_iff_surjective.mp inj⟩

theorem eventually_injective (hp : Function.Injective p) (j : ι) :
    ∀ᶠ h in 𝓝 (0 : Space), Function.Injective (move p j h) := by
  suffices ∀ᶠ h in 𝓝 (0 : Space), ∀ i k, i ≠ k → move p j h i ≠ move p j h k from
    this.mono fun _ h _ _ e => by_contra fun ne => h _ _ ne e
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  by_cases e : i = k
  · exact Eventually.of_forall fun _ ne => (ne e).elim
  exact (((continuous_move p j i).continuousAt.ne_iff_eventually_ne
    (continuous_move p j k).continuousAt).mp (by simpa using hp.ne e)).mono fun _ h _ => h

theorem eventually_away {x : Space} (away : ∀ i, x ≠ p i) (j : ι) :
    ∀ᶠ z : Space × Space in 𝓝 (0,x), ∀ i, z.2 ≠ move p j z.1 i :=
  eventually_all.mpr fun i => (continuous_snd.continuousAt.ne_iff_eventually_ne
    ((continuous_move p j i).comp continuous_fst).continuousAt).mp (by simpa using away i)

end OneSite
end
end Max.Hypotheses.PolyMax
