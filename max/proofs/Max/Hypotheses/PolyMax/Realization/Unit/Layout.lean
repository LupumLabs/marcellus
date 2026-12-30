import Max.Hypotheses.PolyMax.Realization.Weighted.Rule
import Max.Hypotheses.PolyMax.Realization.Inversion

/-! # Two independently parametrized circles of unit charges

The second coordinate is shared. Every site is off this common axis,
so the two lists are disjoint even when their angles agree.
-/

namespace Max.Hypotheses.PolyMax.Realization.UnitCharges

open Modes Inversion Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Split (N L M : ℕ) := Fin N ≃ (Fin (2*L) ⊕ Fin (2*M))

variable {N L M : ℕ} (σ : Split N L M)

def join {X : Type*} (u : Fin (2*L) → X) (v : Fin (2*M) → X) : Fin N → X :=
  Sum.elim u v ∘ σ

def side : Fin N → Fin 3 := join σ (fun _ => 0) (fun _ => 2)

def signs : Fin N → ℝ := join σ Fourier.sign Fourier.sign

theorem side_ne (i : Fin N) : side σ i ≠ 1 := by
  unfold side join
  cases e : σ i <;> simp [e]

theorem square (i : Fin N) : signs σ i ^ 2 = 1 := by
  unfold signs join
  cases e : σ i <;> simp [e, Fourier.sign_sq]

theorem nonzero (i : Fin N) : signs σ i ≠ 0 := by
  have := square σ i
  exact fun h => by simp [h] at this

theorem sum_join (u : Fin (2*L) → ℝ) (v : Fin (2*M) → ℝ) :
    ∑ i, join σ u v i = (∑ i, u i) + ∑ i, v i := by
  rw [show ∑ i, join σ u v i = ∑ i, Sum.elim u v i from σ.sum_comp (Sum.elim u v),
    Fintype.sum_sum_type]
  rfl

theorem neutral : ∑ i, signs σ i = 0 := by
  rw [signs, sum_join, Fourier.sign_sum, Fourier.sign_sum, zero_add]

theorem first_count : 2*L ≤ Fintype.card {i // side σ i = 0} := by
  let f : Fin (2*L) → {i // side σ i = 0} :=
    fun i => ⟨σ.symm (.inl i), by simp [side, join]⟩
  simpa using Fintype.card_le_of_injective f
    (fun _ _ h => Sum.inl_injective (σ.symm.injective (congrArg Subtype.val h)))

theorem second_count : 2*M ≤ Fintype.card {i // side σ i = 2} := by
  let f : Fin (2*M) → {i // side σ i = 2} :=
    fun i => ⟨σ.symm (.inr i), by simp [side, join]⟩
  simpa using Fintype.card_le_of_injective f
    (fun _ _ h => Sum.inr_injective (σ.symm.injective (congrArg Subtype.val h)))

structure Placement (σ : Split N L M) (p : Fin N → Space) : Prop where
  inj : Function.Injective p
  unit : ∀ i, ‖p i‖ = 1
  plane : ∀ i, OnPlane 1 (side σ i) (p i)
  away : ∀ i, p i (side σ i) ≠ 0

theorem join_unit {u : Fin (2*L) → Space} {v : Fin (2*M) → Space}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (i) : ‖join σ u v i‖ = 1 := by
  change ‖Sum.elim u v (σ i)‖ = 1
  cases σ i <;> [exact hu _; exact hv _]

theorem join_placement {u : Fin (2*L) → Space} {v : Fin (2*M) → Space}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (fu : ∀ i, OnPlane 1 0 (u i)) (fv : ∀ i, OnPlane 1 2 (v i))
    (iu : Function.Injective u) (iv : Function.Injective v)
    (au : ∀ i, u i 0 ≠ 0) (av : ∀ i, v i 2 ≠ 0) : Placement σ (join σ u v) := by
  have inj : Function.Injective (Sum.elim u v) :=
    iu.sumElim iv fun i j h => au i (by rw [h]; exact fv j _ (by decide) (by decide))
  refine ⟨inj.comp σ.injective, join_unit σ hu hv, ?_, ?_⟩
  · intro i
    simp only [side, join, Function.comp_apply]
    cases σ i <;> [exact fu _; exact fv _]
  · intro i
    simp only [side, join, Function.comp_apply]
    cases σ i <;> [exact au _; exact av _]

variable {σ} {a : ℝ} {p : Fin N → Space}

theorem Placement.invert (u : Placement σ p) (ha : 0 < a) (h1 : a < 1) :
    Placement σ (J a ∘ p) := by
  refine ⟨(J_injective ha h1).comp u.inj, fun i => J_unit ha h1 (u.unit i),
    fun i b hb hc => J_coord_zero ha h1 _ hb (u.plane i b hb hc), ?_⟩
  intro i h
  have zero := J_coord_zero ha h1 _ (side_ne σ i) h
  rw [Function.comp_apply, J_involutive ha h1 (p i)] at zero
  exact u.away i zero

theorem continuous_J {x : Space} (ha : 0 < a) (h1 : a < 1) (unit : ‖x‖ = 1) :
    ContinuousAt (J a) x := by
  have ne : x ≠ a⁻¹ • e := by
    intro h
    rw [h, norm_axis (inv_pos.mpr ha)] at unit
    exact ((one_lt_inv₀ ha).mpr h1).ne' unit
  exact continuousAt_const.inversion continuousAt_const continuousAt_id ne

end
end Max.Hypotheses.PolyMax.Realization.UnitCharges
