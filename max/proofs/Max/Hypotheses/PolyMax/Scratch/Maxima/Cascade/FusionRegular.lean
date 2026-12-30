import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionOuter

/-! # The outer regions account only for old roots

A regular root has at most one continuation. A nonsplit pole has
none, since the remaining field is bounded there. All conclusions
hold on joint neighborhoods in the enlarged parameter space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionRegular

open Electrostatics Challenge FusionData FusionOuter Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {i j : Fin n}

theorem branch (reg : Nondegenerate p q x) (i : Fin n) :
    ∃ f : Data n → Space, ∀ᶠ z in 𝓝 (base p q,x), Hit z.1 i z.2 → f z.1 = z.2 := by
  obtain ⟨f,_,_,_,h⟩ := JetPersistence.persistence_unique_at (F := total i)
    (FusionOuter.smooth reg.1.1 q i) (by rw [initial]; exact reg.1.2)
    (by rw [initial]; exact reg.2)
  exact ⟨f,h.mono fun _ e hit => e.mp (FusionOuter.zero hit)⟩

theorem pole (hp : Function.Injective p) (qj : q j ≠ 0) (ne : j ≠ i) :
    ∀ᶠ z in 𝓝 (base p q,p j), ¬Hit z.1 i z.2 := by
  let G (z : Data n × Space) := rest z.1.1 z.1.2.1 j z.2 + correction i z.1 z.2
  have c : ContinuousAt G (base p q,p j) :=
    ((FusionData.smooth (i := j) (fun k h => hp.ne (Ne.symm h)) q).add
      (smooth_correction (hp.ne ne) q)).continuousAt
  have dist : ContinuousAt (fun z : Data n × Space => ‖z.2-z.1.1 j‖) (base p q,p j) :=
    (continuousAt_snd.sub ((continuous_apply j).continuousAt.comp
      (x := (base p q,p j)) continuousAt_fst.fst)).norm
  have small : ∀ᶠ z in 𝓝 (base p q,p j), ‖z.2-z.1.1 j‖^2*‖G z‖ < |z.1.2.1 j| := by
    have ca : ContinuousAt (fun z : Data n × Space => |z.1.2.1 j|) (base p q,p j) :=
      by fun_prop
    exact ((dist.pow 2).mul c.norm).eventually_lt ca (by simp [base,qj])
  filter_upwards [small] with z lt hit
  have h := FusionOuter.zero hit
  rw [total,divide _ _ j,add_assoc] at h
  have eq : ‖G z‖ = |z.1.2.1 j| / ‖z.2-z.1.1 j‖^3 * ‖z.2-z.1.1 j‖ := by
    unfold G
    rw [eq_neg_of_add_eq_zero_right h,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_div,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (away hit j))
  rw [eq] at lt
  apply lt.ne
  field_simp

theorem outside (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0) (ne : x ≠ p i)
    (notroot : ¬Equilibrium p q x) : ∀ᶠ z in 𝓝 (base p q,x), ¬Hit z.1 i z.2 := by
  by_cases off : ∀ j, x ≠ p j
  · have nz : total i (base p q) x ≠ 0 := by
      rw [initial]
      exact fun e => notroot ⟨off,e⟩
    exact ((FusionOuter.smooth off q i).continuousAt.eventually_ne nz).mono
      fun _ h hit => h (FusionOuter.zero hit)
  push Not at off
  obtain ⟨j,rfl⟩ := off
  exact pole hp (hq j) (fun e => ne (congrArg p e))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionRegular
