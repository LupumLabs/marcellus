import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDeparture

/-! # At most two donors reach the same spatial point at positive times

At a moving zero z for i → j, the vector from z to pᵢ lies in
the span of z−pⱼ and the original field at z. A third distinct
donor through z would give four coplanar sites. The transfer
times are independent and the force level can be arbitrary.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMeeting

open Electrostatics Challenge Conditioned Set Module
open JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointMixedLocus
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x : Space} {t : ℝ}

def vectors (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :
    Fin 2 → Space := ![x - p j, field p q x]

def plane (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  Submodule.span ℝ (range (vectors p q j x))

theorem radial (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :
    x - p j ∈ plane p q j x := Submodule.subset_span ⟨0,rfl⟩

theorem offplane (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :
    plane p q j x ≠ ⊤ := by
  intro eq
  have low := finrank_le_of_span_eq_top (v := vectors p q j x) (R := ℝ) eq
  simp [Space] at low

theorem coplanar (active : q i ≠ 0) (tp : 0 < t)
    (root : Equilibrium p (load q (merge q i j) t) x) :
    p i - p j ∈ plane p q j x := by
  let V := plane p q j x
  have base : field p q x ∈ V := Submodule.subset_span ⟨1,rfl⟩
  have e := root.2
  rw [load,JointMixedImpulse.affine,add_eq_zero_iff_neg_eq] at e
  have force : field p (merge q i j - q) x ∈ V :=
    (V.smul_mem_iff tp.ne').mp (e ▸ V.neg_mem base)
  have eq := JointMixedImpulse.affine p q (merge q i j - q) x 1
  rw [one_smul,add_sub_cancel,one_smul] at eq
  have change := JointWeakDeleteMerge.value p q i j x
  rw [eq,add_sub_cancel_left,RaySignedPair.change] at change
  rw [change] at force
  have hj : RayEuler.force (q i) x (p j) ∈ V := V.smul_mem _ (radial p q j x)
  have hi := V.sub_mem hj force
  rw [sub_sub_cancel,RayEuler.force,WeakSite.source] at hi
  have nz := pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (root.1 i)))
  have inside : x - p i ∈ V := (V.smul_mem_iff (div_ne_zero active nz)).mp hi
  simpa only [sub_sub_sub_cancel_left] using V.sub_mem (radial p q j x) inside

def through (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  (Finset.univ.erase j).filter fun i =>
    ∃ t : ℝ, 0 < t ∧ Equilibrium p (load q (merge q i j) t) x

theorem bound (r : Ready p q) (j : Fin n) (x : Space) : (through p q j x).card ≤ 2 := by
  by_contra! high
  let S := through p q j x
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card S by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact high)
  let d (a) := (f a).val
  have mem (a) : d a ∈ S := (f a).property
  have ne : j ∉ range d := by
    rintro ⟨a,e⟩
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (mem a)).1).1 e
  let e : Fin 4 ↪ Fin n := ⟨Fin.cons j d,Fin.cons_injective_iff.mpr
    ⟨ne,Subtype.val_injective.comp f.injective⟩⟩
  let v (a : Fin 3) := p (e a.succ) - p (e 0)
  have li : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearMap
    exact Matrix.linearIndependent_rows_of_det_ne_zero (r.span e)
  apply offplane p q j x
  apply top_unique
  rw [← li.span_eq_top_of_card_eq_finrank (by simp [Space])]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨t,tp,root⟩ := (Finset.mem_filter.mp (mem a)).2
  simpa [v,e] using coplanar (r.prepared.active (d a)) tp root

theorem position (r : Ready p q) (d : Directed q i j) :
    InjOn Prod.snd (surface p q (merge q i j)) := by
  rw [graph r d]
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ e
  exact congrArg (lift p q (merge q i j)) (show x = y from e)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMeeting
