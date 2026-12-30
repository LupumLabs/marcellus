import Max.Hypotheses.PolyMax.Challenge.Height.Chamber.Basic
import Max.Hypotheses.PolyMax.Height.Sampling
import Max.Hypotheses.PolyMax.Realization.Lattice

/-! # Positive dilations of extremal configurations

A single scale factor places a maximizing example in the open unit
cube. Conversely, multiplying every coordinate of a grid point by
the grid denominator produces integers and preserves its full count.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Chamber

open Electrostatics Height Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {η : Slot n → ℝ}

open Realization

@[simp] theorem positions_smul (a : ℝ) (η : Slot n → ℝ) :
    positions (a • η) = a • positions η := rfl

@[simp] theorem charges_smul (a : ℝ) (η : Slot n → ℝ) :
    charges (a • η) = a • charges η := rfl

theorem Good.smul (h : Good η) {a : ℝ} (ha : 0 < a) : Good (a • η) :=
  ⟨(smul_right_injective Space ha.ne').comp h.injective,
    fun i => mul_ne_zero ha.ne' (h.active i),dilate_mass ha.ne' h.mass,
    dilate_regular ha ha.ne' h.regular⟩

theorem Record.smul (r : Record η) {a : ℝ} (ha : 0 < a) : Record (a • η) := by
  have eq (q : Fin n → ℝ) (p : Fin n → Space) :
      equilibria q p = {x | Equilibrium p q x} := Set.ext fun _ => mem_iff
  rw [Record,eq,positions_smul,charges_smul,dilate_equilibria ha ha.ne',
    (smul_right_injective Space ha.ne').encard_image,← eq]
  exact r

theorem exists_record (hn : 0 < n) :
    ∃ η : Slot n → ℝ, ‖η‖ < 1 ∧ Good η ∧ Record η := by
  obtain ⟨C,_,pos,_,mass,size⟩ := maxCount_certified 0 hn
  let η := parameters (sites C) (Challenge.charges C)
  have g : Good η := ⟨pos.injective,pos.active,mass,pos.nondegenerate⟩
  have r : Record η := size
  have den : 0 < ‖η‖ + 1 := by positivity
  have small := inv_pos.mpr den
  refine ⟨_,?_,g.smul small,r.smul small⟩
  rw [norm_smul, Real.norm_of_nonneg small.le,inv_mul_lt_iff₀ den,mul_one]
  exact lt_add_one _

/-- Convert the entire array simultaneously. The same integer bound holds
for every site coordinate and every strength, including negative ones. -/
theorem integer {N : ℕ} {p : Slot n → ℤ} (den : 0 < N) (bd : ∀ i, (p i).natAbs ≤ N)
    (g : Good (Sampling.grid p N)) (r : Record (Sampling.grid p N)) :
    ∃ (q : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ), Function.Injective b ∧
      (∀ i, q i ≠ 0) ∧ (∑ i, q i) ≠ 0 ∧
      (∀ x ∈ equilibria (fun i => (q i : ℝ)) (latticeSite ∘ b),
        HasNondegenerateHessianAt (potential (fun i => (q i : ℝ)) (latticeSite ∘ b)) x) ∧
      (∀ i, (q i).natAbs ≤ N) ∧ (∀ i j, (b i j).natAbs ≤ N) ∧
      (nondegenerateEquilibria (fun i => (q i : ℝ)) (latticeSite ∘ b)).encard = maxCount n := by
  let q (i : Fin n) := p (i,none)
  let b (i : Fin n) (j : Fin 3) := p (i,some j)
  let η : Slot n → ℝ := fun k => (p k : ℝ)
  have pos : 0 < (N : ℝ) := by exact_mod_cast den
  have clear : (N : ℝ) • Sampling.grid p N = η := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Sampling.grid,mul_div_cancel₀ _ pos.ne']
  have good : Good η := clear ▸ g.smul pos
  have record : Record η := clear ▸ r.smul pos
  have full : nondegenerateEquilibria (charges η) (positions η) =
      equilibria (charges η) (positions η) :=
    Set.ext fun x => ⟨fun hx => hx.1,fun hx => ⟨hx,good.hessian x hx⟩⟩
  refine ⟨q,b,fun _ _ eq => good.injective (congrArg latticeSite eq),?_,?_,
    good.hessian,fun i => bd (i,none),fun i j => bd (i,some j),?_⟩
  · exact fun i => Int.cast_ne_zero.mp (show (q i : ℝ) ≠ 0 from good.active i)
  · have mass : (∑ i, (q i : ℝ)) ≠ 0 := good.mass
    exact_mod_cast mass
  exact (congrArg Set.encard full).trans record

end
end Max.Hypotheses.PolyMax.Challenge.Chamber
