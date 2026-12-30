import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRadial

/-! # Regularize one extra root alongside an old regular list

For all sufficiently small positive t, the distinguished observation
stays at exactly its old position, now regular. The remaining regular
observations persist at distinct nearby positions. The distinguished
observation need not have been isolated.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePin

open Electrostatics Topology Filter Challenge
open JointWeakDeleteRadial JointWeakDeletePencil

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

def edit (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) (t : ℝ) :=
  tune p q i x (1+t)⁻¹

theorem close (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :
    Tendsto (edit p q i x) (𝓝[>] 0) (𝓝 (p,q)) := by
  have ct : ContinuousAt (edit p q i x) 0 := by
    apply ContinuousAt.prodMk
    · rw [continuousAt_pi]
      intro k
      by_cases ki : k = i
      · subst k
        simp only [Function.update_self]
        fun_prop (disch := norm_num)
      · simp only [Function.update_of_ne ki]
        exact continuousAt_const
    · rw [continuousAt_pi]
      intro k
      by_cases ki : k = i
      · subst k
        simp only [Function.update_self]
        fun_prop (disch := norm_num)
      · simp only [Function.update_of_ne ki]
        exact continuousAt_const
  have at_zero : edit p q i x 0 = (p,q) := by simp [edit,tune]
  rw [← at_zero]
  exact ct.tendsto.mono_left nhdsWithin_le_nhds

theorem regular (hi : q i ≠ 0) (old : Equilibrium p q x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Nondegenerate (edit p q i x t).1 (edit p q i x t).2 x := by
  have inv := active hi (sub_ne_zero.mpr (old.1 i))
  filter_upwards [avoid (fderiv ℝ (field p q) x) _ inv,self_mem_nhdsWithin] with t good ht
  have pos : 0 < (1+t)⁻¹ := inv_pos.mpr (add_pos zero_lt_one ht)
  refine ⟨⟨safe old.1 i q pos,(field_eq old.1 i q pos).trans old.2⟩,?_⟩
  rw [edit,shift old.1 i q pos,inv_inv,add_sub_cancel_left]
  exact good

theorem simultaneous {J : Type} [Fintype J] {z : J → Space} (hi : q i ≠ 0)
    (old : Equilibrium p q x) (inj : Function.Injective z)
    (reg : ∀ j, Nondegenerate p q (z j)) (sep : ∀ j, z j ≠ x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let A := edit p q i x t
      ∃ y : Option J → Space, y none = x ∧ Function.Injective y ∧
        ∀ k, Nondegenerate A.1 A.2 (y k) := by
  choose f init ct good using fun j => regular_branch (reg j)
  have distinct := eventually_injective_family ct (by simpa only [init] using inj)
  have away : ∀ᶠ A in 𝓝 (p,q), ∀ j, f j A ≠ x :=
    eventually_all.mpr fun j => (ct j).eventually_ne (by rw [init]; exact sep j)
  filter_upwards [regular hi old,(close p q i x).eventually
    (distinct.and (away.and (eventually_all.mpr good)))] with t pinned h
  let A := edit p q i x t
  let y (k : Option J) := k.elim x (fun j => f j A)
  refine ⟨y,rfl,?_,?_⟩
  · rintro (_|a) (_|b) eq
    · rfl
    · exact (h.2.1 b eq.symm).elim
    · exact (h.2.1 a eq).elim
    · exact congrArg some (h.1 eq)
  · rintro (_|a)
    · exact pinned
    exact h.2.2 a

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePin
