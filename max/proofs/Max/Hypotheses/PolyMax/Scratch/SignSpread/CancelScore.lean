import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTube
import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableChart
import Max.Hypotheses.PolyMax.Challenge.Record.Split

/-! # Openness and charge homogeneity of the simultaneous event test

A single strict test controls every choice of the reversed label.
It is homogeneous of degree six under a positive rescaling of all
charges. The strict version is used only to move endpoints within
the same open region. The conclusion uses the original closed
inequalities in the actual event tubes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelScore

open Electrostatics Challenge EventModel EventTube EventBarrier Set Filter Topology

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {x : Space} {B : ℕ} {δ : ℝ}

def accepts (B : ℕ) (a : P n) (y : Space) :=
  (∀ j, y ≠ a.1 j) ∧ ∀ i, 0 < score a.1 a.2 i y (exactInput a.1 y) (tol B)

theorem scale (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (x : Space) (w : Fin n → ℝ) {c : ℝ} (pos : 0 < c) :
    score p (c • q) i x w δ = c^6 * score p q i x w δ := by
  rw [← EventModel.scale]
  simp only [score,defect,mass,EventModel.matrix,EventModel.residual,Pi.smul_apply,smul_eq_mul,
    abs_mul,abs_of_pos pos]
  simp only [mul_assoc,mul_left_comm]

theorem cont (off : ∀ j, x ≠ A.1 j) (i : Fin n) (δ : ℝ) :
    ContinuousAt (fun a : P n × Space =>
      score a.1.1 a.1.2 i a.2 (exactInput a.1.1 a.2) δ) (A,x) := by
  have w (j) : ContinuousAt (fun a : P n × Space => exactInput a.1.1 a.2 j) (A,x) := by
    have d : Continuous (fun a : P n × Space => dist a.2 (a.1.1 j)) := by fun_prop
    exact (d.continuousAt.pow 5).inv₀ (pow_ne_zero _ (dist_ne_zero.mpr (off j)))
  have m : ContinuousAt (fun a : P n × Space =>
      mass a.1.1 a.1.2 i a.2 (exactInput a.1.1 a.2)) (A,x) := by
    unfold mass massTerm r2
    fun_prop
  have r (u) : ContinuousAt (fun a : P n × Space =>
      EventModel.residual a.1.1 a.1.2 i a.2 (exactInput a.1.1 a.2) u) (A,x) := by
    unfold EventModel.residual forceTerm r2
    fun_prop
  have k (u v) : ContinuousAt (fun a : P n × Space =>
      EventModel.matrix a.1.1 a.1.2 i a.2 (exactInput a.1.1 a.2) u v) (A,x) := by
    simp only [EventModel.matrix,Matrix.of_apply,jacTerm,tidal,r2]
    fun_prop
  have d : ContinuousAt (fun a : P n × Space =>
      (EventModel.matrix a.1.1 a.1.2 i a.2 (exactInput a.1.1 a.2)).det) (A,x) := by
    simp only [Matrix.det_fin_three]
    fun_prop
  unfold score defect r2
  fun_prop

theorem opened (B n : ℕ) : IsOpen {a : P n × Space | accepts B a.1 a.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨A,x⟩ ⟨off,h⟩
  have away : ∀ᶠ w : P n × Space in 𝓝 (A,x), ∀ j, w.2 ≠ w.1.1 j :=
    eventually_all.mpr fun j => (continuousAt_snd.ne_iff_eventually_ne
      ((continuous_apply j).comp continuous_fst.fst).continuousAt).mp (off j)
  exact away.and (eventually_all.mpr fun i =>
    (cont (A := A) off i (tol B)).eventually (lt_mem_nhds (h i)))

theorem small (h : accepts B A x) (i : Fin n) (alive : A.2 i ≠ 0) :
    x ∈ tube A.1 A.2 i B :=
  ⟨h.1,EventSize.upper (by unfold tol; positivity) (h.1 i)
    (EventModel.positive _ _ _ _ h.1 alive) (h.2 i)⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelScore
