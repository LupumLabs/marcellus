import Max.Hypotheses.PolyMax.Conditioned.Patches.Basic

/-! # Components of a polynomial test on a ball or shell

The preimage of either patch is bounded in quadratic coordinates.
One factor of degree four handles the entire boundary.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts Parabolic Set MvPolynomial

set_option autoImplicit false
noncomputable section

namespace Patch

private def margin (u : Patch) (c : Chart Space) (y : Space) :=
  match u with
  | .ball x r => (max r 0)^2 - dist y x ^ 2
  | .shell a b => (dist y c.center - a) * (max a b - dist y c.center)

private theorem mem (u : Patch) (c : Chart Space) (y : Space) :
    y ∈ u.region c ↔ 0 < u.margin c y := by
  cases u with
  | ball x r =>
    simp only [region,Metric.mem_ball,margin,sub_pos,
      sq_lt_sq₀ dist_nonneg (le_max_right r 0), lt_max_iff, not_lt.mpr dist_nonneg, or_false]
  | shell a b =>
    simp only [region,mem_setOf_eq,mem_Ioo,margin,mul_pos_iff,sub_pos,sub_neg,lt_max_iff]
    constructor
    · exact fun h => .inl ⟨h.1,.inr h.2⟩
    · rintro (⟨ha,ha'|hb⟩|⟨ha,h⟩)
      · exact (ha.not_ge ha'.le).elim
      · exact ⟨ha,hb⟩
      · exact (ha.not_ge ((le_max_left a b).trans h.le)).elim

private theorem polynomial (u : Patch) (c : Chart Space) :
    Degree 4 (fun z => u.margin c (point c.center z)) := by
  cases u with
  | ball x r =>
    exact ((Degree.const _).mono (Nat.zero_le 4)).sub (Degree.dist_sq c.center x)
  | shell a b =>
    exact ((Degree.radial c.center).sub ((Degree.const a).mono (by decide))).mul
      (((Degree.const (max a b)).mono (Nat.zero_le 2)).sub (Degree.radial c.center))

private theorem compact (u : Patch) (c : Chart Space) :
    IsCompact (closure (point c.center ⁻¹' u.region c)) := by
  have aux : ∃ x R, u.region c ⊆ Metric.closedBall x R := by
    cases u with
    | ball x r => exact ⟨x,r,Metric.ball_subset_closedBall⟩
    | shell _ b => exact ⟨c.center,b,fun _ h => Metric.mem_closedBall.mpr h.2.le⟩
  obtain ⟨x,R,h⟩ := aux
  have k := Parabolic.proper c.center (isCompact_closedBall x R)
  exact k.of_isClosed_subset isClosed_closure (closure_minimal (preimage_mono h) k.isClosed)

theorem count {ι : Type*} [Fintype ι] {D : ℕ} {Q : MvPolynomial (Fin 3) ℝ}
    (u : Patch) (c : Chart Space) {z : ι → Parameter} (deg : Q.totalDegree ≤ D)
    (mem : ∀ i, point c.center (z i) ∈ u.region c) (pass : ∀ i, 0 < eval (z i) Q)
    (sep : Function.Injective fun i => connectedComponentIn
      ((point c.center ⁻¹' u.region c) ∩ {t | 0 < eval t Q}) (z i)) :
    Fintype.card ι ≤ (D+4)^3 := by
  obtain ⟨B,d,h⟩ := u.polynomial c
  have eq : point c.center ⁻¹' u.region c = {t | 0 < eval t B} := by
    ext t
    rw [mem_preimage, Patch.mem, mem_setOf_eq, h t]
  have op : IsOpen (point c.center ⁻¹' u.region c) :=
    eq.symm ▸ isOpen_lt continuous_const B.continuous_eval
  have wall : ∀ t ∈ closure (point c.center ⁻¹' u.region c),
      eval t B ≠ 0 → t ∈ point c.center ⁻¹' u.region c := by
    rw [eq]
    have sub : closure {t | 0 < eval t B} ⊆ {t | 0 ≤ eval t B} :=
      closure_minimal (fun z h => (show 0 < eval z B from h).le) (isClosed_le continuous_const B.continuous_eval)
    exact fun _ ht ne => lt_of_le_of_ne (sub ht) ne.symm
  have pos : ∀ t ∈ point c.center ⁻¹' u.region c, 0 < eval t B := by rw [eq]; exact fun _ h => h
  simpa only [Fintype.card_fin] using bounded_component_bound deg d (by omega) op
    (u.compact c) subset_closure wall pos (y := z) mem pass sep

end Patch

end
end Max.Hypotheses.PolyMax.Conditioned
