import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteKernel

/-! # Generic affine independence at every original equilibrium

Three increments to a fixed receiver cannot share a plane through
zero. All roots are tested, including any singular roots. Nonzero
total mass allows the argument already at four labels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteThree

open Electrostatics Challenge MeasureTheory JointWeakDeletePlane
open JointWeakDeleteTriple
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

theorem avoid (j : Fin n) (i : Fin 3 ↪ Fin n) :
    ∀ᵐ a : Path.P n ∂volume, (∑ k, a.2 k) ≠ 0 → (∀ k, a.2 k ≠ 0) →
      ∀ x, Equilibrium a.1 a.2 x → ∀ e : Space, ‖e‖ = 1 →
        (∀ h, i h ≠ j) → ∃ h, 0 < |RayPruneProjectionAtom.delta a.1 a.2 x e j (i h)| := by
  letI := Folds.volume_haar n
  by_cases miss : ∀ h, i h ≠ j
  · let U := {z : Path.P n × State | (∀ k, z.2.1 ≠ z.1.1 k) ∧
        (∑ k, z.1.2 k) ≠ 0 ∧ z.2.2 ≠ 0}
    have regular := Parametric.ae_regular_joint (F := JointWeakDeleteTriple.test j i)
      (U := U) volume (fun _ hz => smooth j i _ _ hz.1)
        (fun _ hz _ => JointWeakDeleteKernel.rank hz.1 hz.2.1 miss hz.2.2)
    filter_upwards [regular] with a ok net live y root v unit _
    have ne : v.ofLp ≠ 0 := by
      intro zero
      have eq : v = 0 := PiLp.ext fun k => congrFun zero k
      simp [eq] at unit
    by_contra no
    have zero : JointWeakDeleteTriple.test j i (a,y,v.ofLp) = 0 := by
      apply Prod.ext
      · exact (physical a.1 a.2 y).trans root.2
      funext h
      have neg : ¬ 0 < |RayPruneProjectionAtom.delta a.1 a.2 y v j (i h)| :=
        fun pos => no ⟨h,pos⟩
      have hz := not_ne_iff.mp (mt abs_pos.mpr neg)
      rw [projected] at hz
      exact (mul_eq_zero.mp hz).resolve_left (live _)
    exact singular root.1 ne zero (ok (y,v.ofLp) ⟨root.1,net,ne⟩ zero).1
  exact Filter.Eventually.of_forall fun _ _ _ _ _ _ _ bad => (miss bad).elim

theorem generic (n : ℕ) :
    ∀ᵐ a : Path.P n ∂volume, (∑ k, a.2 k) ≠ 0 → (∀ k, a.2 k ≠ 0) → Apart a.1 a.2 0 := by
  have joint : ∀ᵐ a : Path.P n ∂volume, ∀ j (i : Fin 3 ↪ Fin n), (∑ k, a.2 k) ≠ 0 →
      (∀ k, a.2 k ≠ 0) → ∀ x, Equilibrium a.1 a.2 x → ∀ e : Space, ‖e‖ = 1 →
        (∀ h, i h ≠ j) → ∃ h, 0 < |RayPruneProjectionAtom.delta a.1 a.2 x e j (i h)| :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr (avoid j)
  exact joint.mono fun _ ok net live y root v hv j i => ok j i net live y root v hv

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteThree
