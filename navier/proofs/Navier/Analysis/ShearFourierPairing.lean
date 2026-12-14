import Navier.Analysis.ShearFourierDuality
import Navier.Analysis.ShearFourierTransport

/-! # Equality of the mild forcing and the full weak form -/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private def Planar (x : Form) : Prop := ∀ l : Wave, x.val l ≠ 0 → l.1 = 0

private theorem on_plane (x y z : Form) (h : (Planar x ∧ Planar y) ∨
    (Planar x ∧ Planar z) ∨ (Planar y ∧ Planar z)) :
    HasSum (planeTerm x y z) (transport x y z) := by
  have hs := transport_summable x y z
  have hz (l m : Wave) (ne : transportTerm x y z l m ≠ 0) : l.1 = 0 ∧ m.1 = 0 := by
    have a : x.val l ≠ 0 := fun he => ne (by simp [transportTerm, he, pair])
    have b : y.val m ≠ 0 := fun he => ne (by simp [transportTerm, he])
    have c : z.val (l+m) ≠ 0 := fun he => ne (by simp [transportTerm, he])
    rcases h with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨u l a, v m b⟩
    · exact ⟨u l a, by simpa [u l a] using v _ c⟩
    · exact ⟨by simpa [u m b] using v _ c, u m b⟩
  have plane := plane_double _ hs.hasSum hz
  change HasSum _ ((∑' p, Function.uncurry (transportTerm x y z) p).re / 2)
  refine ((Complex.hasSum_re plane).div_const 2).congr_fun ?_
  rintro ⟨l,m⟩
  simp [planeTerm, Function.uncurry, transportTerm, waveFreq_plane, real_inner_vec,
    Bmode_apply, Prod.mk_add_mk]

variable {T : ℝ}

private theorem inserted (s : Set.Icc (0 : ℝ) T) (x : Trajectory T) :
    Planar (insert s x) := by
  intro l h
  by_contra ne
  exact h (by simp [insert_apply, ne])

theorem transport_forward (x : Form) (y z : Trajectory T) (s : Set.Icc (0 : ℝ) T) :
    HasSum (dtRow x.val (pressure (B y.val z.val)) s) (transport (insert s y) (insert s z) x) := by
  let F := fun l m => Bmode l m (coeff l y.val s) (coeff m z.val s)
  apply collect x s _ F
  · have h := on_plane _ _ x (.inl ⟨inserted s y, inserted s z⟩)
    exact h.congr_fun fun r => by simp only [planeTerm, insert_apply, if_true, F]
  · intro k
    rw [B_apply]
    exact (B_summable y.val z.val k s).of_norm.hasSum

theorem transport_backward (x : Form) (y z : Trajectory T) (s : Set.Icc (0 : ℝ) T) :
    HasSum (dtRow x.val (pressure (A y.val z.val)) s)
      (transport (insert s y) x (insert s z) + transport x (insert s y) (insert s z)) := by
  let F := fun l m => Amode l m (coeff l y.val s) (coeff m z.val s)
  apply collect x s _ F
  · have h := collect_adjoint x (insert s y) (insert s z)
      (on_plane _ _ _ (.inr (.inl ⟨inserted s y, inserted s z⟩)))
      (on_plane _ _ _ (.inr (.inr ⟨inserted s y, inserted s z⟩)))
    simpa only [insert_apply, if_true, F] using h
  · intro k
    rw [A_apply]
    exact (A_summable y.val z.val k s).of_norm.hasSum

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_forward

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_backward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_backward
