import Max.Hypotheses.PolyMax.Challenge.Height.Chamber
import Max.Hypotheses.PolyMax.Challenge.Height.Masses

/-! # Preserving the count on every signing

The spectrum is indexed by masks relative to the given signed charges.
In a common regular neighborhood all counts are unchanged, and the
original strengths retain their signs. Both statements are invariant
under simultaneous positive changes of scale.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Chamber

open Electrostatics Height Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {η : Slot n → ℝ}

def resign (η : Slot n → ℝ) (s : Sheet.Signs n) :=
  parameters (positions η) (Sheet.charges (charges η) s)

def spectrum (η : Slot n → ℝ) (s : Sheet.Signs n) : ℕ∞ :=
  (equilibria (Sheet.charges (charges η) s) (positions η)).encard

def AllGood (η : Slot n → ℝ) : Prop := ∀ s, Good (resign η s)

@[simp] theorem resign_id (η : Slot n → ℝ) : resign η (fun _ => true) = η := by
  simp [resign,show Sheet.charges (charges η) (fun _ => true) = charges η by
    ext i; simp [Sheet.charges,Sheet.polarity]]

@[simp] theorem spectrum_id (η : Slot n → ℝ) :
    spectrum η (fun _ => true) = (equilibria (charges η) (positions η)).encard := by
  change (equilibria (charges (resign η (fun _ => true)))
    (positions (resign η (fun _ => true)))).encard = _
  rw [resign_id]

theorem AllGood.good (h : AllGood η) : Good η := by
  simpa only [resign_id] using h (fun _ => true)

theorem allGood_iff : AllGood η ↔ ∀ r : Fin n → ℝ, (∀ j, |r j| = |charges η j|) →
    Good (parameters (positions η) r) := by
  constructor
  · intro h r same
    obtain ⟨s,rfl⟩ := charges_of_abs same
    exact h s
  intro h s
  apply h
  intro i
  cases hs : s i <;> simp [Sheet.charges,Sheet.polarity,hs]

theorem continuous_resign (s : Sheet.Signs n) :
    Continuous (fun η : Slot n → ℝ => resign η s) := by
  refine continuous_pi fun ⟨i,k⟩ => ?_
  cases k with
  | none => exact continuous_const.mul (continuous_apply (i,none))
  | some k => exact continuous_apply (i,some k)

theorem same_sign_trans {a b c : ℝ} (h : 0 < a*b) (k : 0 < b*c) : 0 < a*c := by
  have joint : 0 < (a*c)*b^2 := by
    rw [show (a*c)*b^2 = (a*b)*(b*c) by ring]
    exact mul_pos h k
  exact pos_of_mul_pos_left joint (sq_nonneg _)

theorem AllGood.near (h : AllGood η) :
    ∀ᶠ z in 𝓝 η, AllGood z ∧ spectrum z = spectrum η ∧
      ∀ i, 0 < charges η i * charges z i := by
  have sheets : ∀ᶠ z in 𝓝 η, ∀ s, Good (resign z s) ∧ spectrum z s = spectrum η s :=
    eventually_all.mpr fun s => ((continuous_resign s).tendsto η).eventually (h s).near
  have signs : ∀ᶠ z in 𝓝 η, ∀ i, 0 < charges η i * charges z i := by
    refine eventually_all.mpr fun i => ?_
    have ct : Continuous (fun z => charges η i * charges z i) :=
      continuous_const.mul ((continuous_apply i).comp continuous_charges)
    exact ct.continuousAt.eventually (lt_mem_nhds (by
      simpa only [sq] using sq_pos_of_ne_zero (h.good.active i)))
  filter_upwards [sheets,signs] with z hz hs
  exact ⟨fun s => (hz s).1,funext fun s => (hz s).2,hs⟩

theorem resign_smul (a : ℝ) (η : Slot n → ℝ) (s : Sheet.Signs n) :
    resign (a • η) s = a • resign η s := by
  funext ⟨i,k⟩
  cases k with
  | none => exact mul_left_comm _ _ _
  | some => rfl

theorem AllGood.smul (h : AllGood η) {a : ℝ} (ha : 0 < a) : AllGood (a • η) := by
  intro s
  rw [resign_smul]
  exact (h s).smul ha

theorem spectrum_smul (η : Slot n → ℝ) {a : ℝ} (ha : 0 < a) :
    spectrum (a • η) = spectrum η := by
  have eq (z : Slot n → ℝ) (s : Sheet.Signs n) : spectrum z s =
      {x | Equilibrium (positions (resign z s)) (charges (resign z s)) x}.encard :=
    congrArg Set.encard (Set.ext fun _ => mem_iff)
  funext s
  rw [eq,eq,resign_smul,positions_smul,charges_smul,Realization.dilate_equilibria ha ha.ne',
    (smul_right_injective Space ha.ne').encard_image]

private theorem same_sign_smul (g : Good η) {a : ℝ} (ha : 0 < a) (i : Fin n) :
    0 < charges η i * charges (a • η) i := by
  rw [charges_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm,← sq]
  exact mul_pos ha (sq_pos_of_ne_zero (g.active i))

theorem AllGood.shrink (h : AllGood η) :
    ∃ z : Slot n → ℝ, ‖z‖ < 1 ∧ AllGood z ∧ spectrum z = spectrum η ∧
      ∀ i, 0 < charges η i * charges z i := by
  have den : 0 < ‖η‖ + 1 := by positivity
  have small := inv_pos.mpr den
  refine ⟨_,?_,h.smul small,spectrum_smul η small,same_sign_smul h.good small⟩
  rw [norm_smul,Real.norm_of_nonneg small.le,inv_mul_lt_iff₀ den,mul_one]
  exact lt_add_one _

theorem integer_all {N : ℕ} {p : Slot n → ℤ} (den : 0 < N) (bd : ∀ i, (p i).natAbs ≤ N)
    (g : AllGood (Sampling.grid p N)) :
    ∃ (q : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      (∀ i, (q i).natAbs ≤ N) ∧ (∀ i j, (b i j).natAbs ≤ N) ∧
      AllGood (parameters (latticeSite ∘ b) (fun i => (q i : ℝ))) ∧
      spectrum (parameters (latticeSite ∘ b) (fun i => (q i : ℝ))) =
        spectrum (Sampling.grid p N) ∧
      ∀ i, 0 < charges (Sampling.grid p N) i * (q i : ℝ) := by
  let η : Slot n → ℝ := fun k => (p k : ℝ)
  have pos : 0 < (N : ℝ) := by exact_mod_cast den
  have clear : (N : ℝ) • Sampling.grid p N = η := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Sampling.grid,mul_div_cancel₀ _ pos.ne']
  refine ⟨fun i => p (i,none),fun i j => p (i,some j),fun i => bd (i,none),
    fun i j => bd (i,some j),?_⟩
  change AllGood (parameters (positions η) (charges η)) ∧
    spectrum (parameters (positions η) (charges η)) = spectrum (Sampling.grid p N) ∧
    ∀ i, 0 < charges (Sampling.grid p N) i * charges η i
  rw [parameters_positions,← clear]
  exact ⟨g.smul pos,spectrum_smul _ pos,same_sign_smul g.good pos⟩

end
end Max.Hypotheses.PolyMax.Challenge.Chamber
