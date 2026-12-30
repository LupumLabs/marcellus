import Max.Hypotheses.PolyMax.Projective.Isolation.Leading
import Max.Hypotheses.PolyMax.Projective.Isolation.Rays
import Max.Hypotheses.PolyMax.Projective.Isolation.Uniform
import Max.Hypotheses.PolyMax.Projective.Moments.Coordinates

/-! # Uniform isolation for ordered moment systems

Restore the same frozen weights at the base tuple while the exponents
range in a compact nonnegative box. Even coalesced and reflected slots
are allowed. A weighted time path synchronizes all orders of vanishing.
Every unit direction has a nonzero leading row, either in the original
system or in its complex conjugate.
-/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Set Topology Metric
open scoped ComplexConjugate ContDiff

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {d w : Fin n → ℝ} {y : Fin b → ℂ}

theorem smooth_thaw (w : Fin n → ℝ) (hn : NoPole d y) (r : Fin b → ℝ) :
    ContDiffAt ℝ ∞ (fun u => thaw d w u y) r := by
  refine contDiffAt_pi.mpr fun j => ?_
  simp only [thaw,div_eq_mul_inv]
  refine contDiffAt_const.mul (ContDiffAt.inv (contDiffAt_prod fun i _ => ?_) ?_)
  · exact contDiffAt_const.rpow (by fun_prop)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn i j)))
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [factor_eq]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hn i j)) _).ne'

namespace Isolation

variable {p : Fin b → ℕ}

private lemma smooth_profile (w : Fin n → ℝ) (hn : NoPole d y) (pos : ∀ i, 0 < p i)
    (i : Fin b ⊕ Fin b) (u : (Fin b → ℂ) × (Fin b → ℝ)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ((Fin b → ℂ) × (Fin b → ℝ)) =>
      family d w y p i z.2 z.1) (0,u) := by
  let E := ℝ × ((Fin b → ℂ) × (Fin b → ℝ))
  let Y (z : E) := move y p z.2.1 z.1
  let R (z : E) := z.2.2
  have dr : ContDiffAt ℝ ∞ R (0,u) := by unfold R; fun_prop
  have dy : ContDiffAt ℝ ∞ Y (0,u) := by
    apply contDiffAt_pi.mpr
    intro j
    have ht : ContDiffAt ℝ ∞ (fun z : E => (z.1 : ℂ)) (0,u) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    have hv : ContDiffAt ℝ ∞ (fun z : E => z.2.1 j) (0,u) := by fun_prop
    exact contDiffAt_const.sub ((ht.pow (p j)).mul hv)
  have h : NoPole d (Y (0,u)) := by simpa only [Y,move_zero pos] using hn
  have sm := smooth_family (D := fun _ => d) contDiffAt_const
    ((smooth_thaw w hn _).comp _ dr) dr dy h
  cases i with
  | inl i => exact contDiffAt_pi.mp sm i
  | inr i =>
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp sm i)

private theorem uniform (hd : Function.Injective d) (nw : ∃ j, w j ≠ 0)
    (hn : NoPole d y) (zero : ∀ i, row d w (y i) = 0) (B : ℝ) :
    ∃ p : Fin b → ℕ, (∀ i, 0 < p i) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ sphere (0 : Fin b → ℂ) 1 ×ˢ Icc (0 : Fin b → ℝ) (fun _ => B),
        0 < t → system d (thaw d w u.2 y) u.2 (move y p u.1 t) ≠ 0 := by
  obtain ⟨l,p,ho,clock⟩ := exists_clock hd nw hn zero
  have pos (i) : 0 < p i := clock.pos (.inl i)
  refine ⟨p,pos,?_⟩
  apply ((isCompact_sphere _ _).prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro u hu
  have unit : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp hu.1
  have ne : u.1 ≠ 0 := norm_ne_zero_iff.mp (unit.symm ▸ one_ne_zero)
  obtain ⟨i,top⟩ := (leading hn ho clock u).2 ne hu.2.1
  have good := nonvanishing _ (smooth_profile w hn pos i u)
    (fun v => (leading hn ho clock v).1 i) top
  filter_upwards [good] with z hz ht eq
  apply hz ht
  simp only [family,eq]
  cases i <;> simp [paired]

end Isolation

open Isolation

/-- Isolation is uniform in bounded nonnegative exponent vectors after
restoring the specified row weights at y. No restrictions are placed on
the relative positions of slots or their complex conjugates. -/
theorem isolation_of_noPole (hd : Function.Injective d) (nw : ∃ j, w j ≠ 0)
    (hn : NoPole d y) (zero : ∀ i, row d w (y i) = 0) (B : ℝ) :
    ∀ᶠ z in 𝓝 y, ∀ r : Fin b → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ B) →
      system d (thaw d w r y) r z = 0 → z = y := by
  obtain ⟨p,pos,hp⟩ := uniform hd nw hn zero B
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [rays pos y hδ] with z hz r hr eq
  by_contra ne
  obtain ⟨t,ht,lt,v,hv,rfl⟩ := hz ne
  exact good (y := t) (by simpa [Real.dist_eq,abs_of_pos ht] using lt) (v,r)
    ⟨mem_sphere_zero_iff_norm.mpr hv,fun i => (hr i).1,fun i => (hr i).2⟩ ht eq

/-- Uniform isolation for upper slots, with arbitrary repetitions. -/
theorem isolation (hd : Function.Injective d) (nw : ∃ j, w j ≠ 0)
    (upper : ∀ i, 0 < (y i).im) (zero : ∀ i, row d w (y i) = 0) (B : ℝ) :
    ∀ᶠ z in 𝓝 y, ∀ r : Fin b → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ B) →
      system d (thaw d w r y) r z = 0 → z = y :=
  isolation_of_noPole hd nw (fun i _ => Moments.form_ne (upper i) _) zero B

end
end Max.Hypotheses.PolyMax.Projective
