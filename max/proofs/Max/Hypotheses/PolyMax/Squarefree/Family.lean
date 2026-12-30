import Max.Hypotheses.PolyMax.Squarefree.Principal
import Max.Hypotheses.PolyMax.Squarefree.Plane

/-! # A common transverse plane for finitely many principal fields

Choose each of the two vectors off one algebraic exceptional set, by taking
a finite product of certificates. The same plane works at every point.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {f H : Space → Space} {x v w : Space} {k : ℕ}
  {P : MvPolynomial (Fin 3) ℝ}

namespace PrincipalPotential

/-- At a real point the complex directional polynomial gives exactly the
corresponding component of the leading field. -/
theorem directional (h : PrincipalPotential H k P) (y v : Space) :
    HarmonicForm.directional P (fun i => (y i : ℂ)) v = ↑⟪H y, v⟫ := by
  simp only [HarmonicForm.directional, HarmonicForm.eval_lift, h.grad, PiLp.inner_apply,
    Real.inner_apply, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]

theorem transverse_real (h : PrincipalPotential H k P)
    (plane : HarmonicForm.Transverse P v w) {s t : ℝ}
    (dv : ⟪H (s • w + t • v), v⟫ = 0) (dw : ⟪H (s • w + t • v), w⟫ = 0) :
    s = 0 ∧ t = 0 := by
  have e : (fun i => (s : ℂ) * w i + (t : ℂ) * v i) =
      fun i => ((s • w + t • v) i : ℂ) := by ext i; simp
  have eq := plane s t
  dsimp only at eq
  rw [e, h.directional, h.directional, dv, dw, Complex.ofReal_zero] at eq
  simpa using eq rfl rfl

/-- The vectors defining a transverse section are genuinely independent if
the field vanishes at zero, as holds at every principal field of positive order. -/
theorem independent (h : PrincipalPotential H k P) (a : Principal f x H k)
    (plane : HarmonicForm.Transverse P v w) : LinearIndependent ℝ ![v, w] := by
  apply LinearIndependent.pair_iff.mpr
  intro t s eq
  have hz : H 0 = 0 := by simpa [zero_pow a.pos.ne'] using a.hom 0 0
  have dv : ⟪H (s • w + t • v), v⟫ = 0 := by rw [add_comm, eq, hz, inner_zero_left]
  have dw : ⟪H (s • w + t • v), w⟫ = 0 := by rw [add_comm, eq, hz, inner_zero_left]
  exact (h.transverse_real plane dv dw).symm

private theorem avoid (p : ι → MvPolynomial (Fin 3) ℝ) (nz : ∀ i, p i ≠ 0) :
    ∃ v : Space, ∀ i, eval v (p i) ≠ 0 := by
  have hp : ∏ i, p i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => nz i
  obtain ⟨v, hv⟩ : ∃ v, eval v (∏ i, p i) ≠ 0 := by
    by_contra! hz
    exact hp (MvPolynomial.funext fun v => by rw [hz, map_zero])
  rw [map_prod, prod_ne_zero_iff] at hv
  exact ⟨WithLp.toLp 2 v, fun i => hv i (mem_univ i)⟩

/-- All members of a finite nonempty family admit the same plane. -/
theorem common_plane [Nonempty ι] {H : ι → Space → Space} {k : ι → ℕ}
    {x : ι → Space} {P : ι → MvPolynomial (Fin 3) ℝ}
    (a : ∀ i, Principal f (x i) (H i) (k i)) (h : ∀ i, PrincipalPotential (H i) (k i) (P i)) :
    ∃ v w : Space, LinearIndependent ℝ ![v, w] ∧ ∀ i, HarmonicForm.Transverse (P i) v w := by
  obtain ⟨v, hv⟩ := avoid P fun i => (h i).nonzero
  choose d hd ok using fun i =>
    HarmonicForm.transverse_generic (h i).homogeneous (h i).real (hv i)
  obtain ⟨w, hw⟩ := avoid d hd
  have good : ∀ i, HarmonicForm.Transverse (P i) v w := fun i => ok i w (hw i)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨v, w, (h i).independent (a i) (good i), good⟩

end PrincipalPotential
end
end Max.Hypotheses.PolyMax
