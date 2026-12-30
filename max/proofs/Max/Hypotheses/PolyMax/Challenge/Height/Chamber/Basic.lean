import Max.Hypotheses.PolyMax.Challenge.Maximum
import Max.Hypotheses.PolyMax.Challenge.Stability
import Max.Hypotheses.PolyMax.Height.Incidence.Basic

/-! # Chambers of regular configurations in incidence coordinates

Away from collisions, zero charges, zero total charge and singular
equilibria, the full equilibrium count is locally constant.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Chamber

open Electrostatics Height Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {η : Slot n → ℝ}

def positions (η : Slot n → ℝ) (i : Fin n) : Space :=
  WithLp.toLp 2 (fun k => η (i, some k))

def charges (η : Slot n → ℝ) (i : Fin n) : ℝ := η (i, none)

@[simp] theorem parameters_positions (η : Slot n → ℝ) :
    parameters (positions η) (charges η) = η := by
  funext ⟨i,k⟩
  cases k <;> rfl

@[simp] theorem positions_parameters (p : Fin n → Space) (q : Fin n → ℝ) :
    positions (parameters p q) = p := rfl

@[simp] theorem charges_parameters (p : Fin n → Space) (q : Fin n → ℝ) :
    charges (parameters p q) = q := rfl

theorem continuous_positions : Continuous (@positions n) :=
  continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => continuous_apply (i, some k))

theorem continuous_charges : Continuous (@charges n) :=
  continuous_pi fun i => continuous_apply (i, none)

structure Good (η : Slot n → ℝ) : Prop where
  injective : Function.Injective (positions η)
  active : ∀ i, charges η i ≠ 0
  mass : (∑ i, charges η i) ≠ 0
  regular : ∀ x, Equilibrium (positions η) (charges η) x →
    Nondegenerate (positions η) (charges η) x

def Record (η : Slot n → ℝ) : Prop :=
  (equilibria (charges η) (positions η)).encard = maxCount n

theorem Good.hessian (h : Good η) (x : Space)
    (hx : x ∈ equilibria (charges η) (positions η)) :
    HasNondegenerateHessianAt (potential (charges η) (positions η)) x :=
  (mem_nondegenerate_iff.mpr (h.regular x (mem_iff.mp hx))).2

theorem Good.near (h : Good η) :
    ∀ᶠ z in 𝓝 η, Good z ∧ (equilibria (charges z) (positions z)).encard =
      (equilibria (charges η) (positions η)).encard := by
  have inj := eventually_injective_family (g := fun i z => positions z i)
    (fun i => ((continuous_apply i).comp continuous_positions).continuousAt) h.injective
  have active : ∀ᶠ z in 𝓝 η, ∀ i, charges z i ≠ 0 := eventually_all.mpr fun i =>
    ((continuous_apply i).comp continuous_charges).continuousAt.eventually_ne (h.active i)
  have mass : ∀ᶠ z in 𝓝 η, (∑ i, charges z i) ≠ 0 :=
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_charges)).continuousAt
      |>.eventually_ne h.mass
  have near := joint_stability h.injective h.active h.mass h.regular isOpen_univ (subset_univ _)
  have pull := ((continuous_positions.prodMk continuous_charges).tendsto η).eventually near
  have eq (z : Slot n → ℝ) : equilibria (charges z) (positions z) =
      {x | Equilibrium (positions z) (charges z) x} := Set.ext fun _ => mem_iff
  filter_upwards [inj,active,mass,pull] with z hz ha hm good
  refine ⟨⟨hz,ha,hm,good.2.2.2⟩,?_⟩
  rw [eq,eq,← good.1.cast_ncard_eq,← near.self_of_nhds.1.cast_ncard_eq,good.2.1]

theorem Good.eventually (h : Good η) : ∀ᶠ z in 𝓝 η, Good z :=
  h.near.mono fun _ hz => hz.1

theorem Good.stable (h : Good η) : ∀ᶠ z in 𝓝 η, Record z ↔ Record η := by
  filter_upwards [h.near] with z hz
  rw [Record,Record,hz.2]

theorem isOpen_good : IsOpen {η : Slot n → ℝ | Good η} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Good.eventually h

end
end Max.Hypotheses.PolyMax.Challenge.Chamber
