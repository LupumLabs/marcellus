import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDetector

/-! # Counting positive components in a spacetime patch

A degree-six boundary factor handles the two end times and a ball
or radial shell. No event time is selected in making the cover.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPrism

open MvPolynomial Conditioned Packing.Charts Parabolic JointMixedForm JointMixedDetector Set

set_option autoImplicit false
noncomputable section

private theorem base (u : Patch) (c : Chart Space) :
    ∃ B : MvPolynomial (Fin 3) ℝ, B.totalDegree ≤ 4 ∧
      ∀ z, point c.center z ∈ u.region c ↔ 0 < eval z B := by
  cases u with
  | ball x r =>
    obtain ⟨B,d,h⟩ := ((Degree.const ((max r 0)^2)).mono (Nat.zero_le 4)).sub
      (Degree.dist_sq c.center x)
    refine ⟨B,d,fun z => ?_⟩
    rw [h,sub_pos,sq_lt_sq₀ dist_nonneg (le_max_right r 0),lt_max_iff,
      or_iff_left (not_lt.mpr dist_nonneg)]
    exact Metric.mem_ball
  | shell a b =>
    obtain ⟨B,d,h⟩ := ((Degree.radial c.center).sub ((Degree.const a).mono (by decide))).mul
      (((Degree.const (max a b)).mono (Nat.zero_le 2)).sub (Degree.radial c.center))
    refine ⟨B,d,fun z => ?_⟩
    simp only [h, Patch.region, mem_setOf_eq, mem_Ioo, mul_pos_iff, sub_pos, sub_neg, lt_max_iff]
    constructor
    · exact fun s => .inl ⟨s.1,.inr s.2⟩
    · rintro (⟨ha,ha'|hb⟩|⟨ha,hb⟩)
      · exact (ha.not_ge ha'.le).elim
      · exact ⟨ha,hb⟩
      · exact (ha.not_ge ((le_max_left a b).trans hb.le)).elim

private theorem bottom (u : Patch) (c : Chart Space) :
    IsCompact (closure (point c.center ⁻¹' u.region c)) := by
  have cover : ∃ x R, u.region c ⊆ Metric.closedBall x R := by
    cases u with
    | ball x r => exact ⟨x,r,Metric.ball_subset_closedBall⟩
    | shell _ b => exact ⟨c.center,b,fun _ h => Metric.mem_closedBall.mpr h.2.le⟩
  obtain ⟨x,R,h⟩ := cover
  have k := Parabolic.proper c.center (isCompact_closedBall x R)
  exact k.of_isClosed_subset isClosed_closure (closure_minimal (preimage_mono h) k.isClosed)

def prism (u : Patch) (c : Chart Space) : Set Params :=
  {a | a none ∈ Ioo (0:ℝ) 1 ∧ position c a ∈ u.region c}

/-- A compact enclosure of the open patch and a polynomial which
is positive on the patch and zero on the rest of the enclosure. -/
theorem enclosure (u : Patch) (c : Chart Space) :
    ∃ (W : Set Params) (wall : MvPolynomial Coord ℝ),
      wall.totalDegree ≤ 6 ∧ IsOpen (prism u c) ∧ IsCompact W ∧ prism u c ⊆ W ∧
      (∀ a ∈ W, eval a wall ≠ 0 → a ∈ prism u c) ∧
      ∀ a ∈ prism u c, 0 < eval a wall := by
  obtain ⟨B,d,h⟩ := base u c
  let U := point c.center ⁻¹' u.region c
  let W := pack '' (Icc (0:ℝ) 1 ×ˢ closure U)
  have cp : Continuous pack := by
    apply continuous_pi
    intro k
    cases k with
    | none => exact continuous_fst
    | some j => exact (continuous_apply j).comp continuous_snd
  have k : IsCompact W := (isCompact_Icc.prod (bottom u c)).image cp
  have sub : prism u c ⊆ W := by
    intro a ha
    exact ⟨(a none,space a),⟨⟨ha.1.1.le,ha.1.2.le⟩,subset_closure ha.2⟩,
      funext fun i => by cases i <;> rfl⟩
  have eq : prism u c = {a : Params | a none ∈ Ioo (0:ℝ) 1} ∩
      {a | 0 < eval a (rename some B)} := by
    ext a
    simp only [prism, position, mem_setOf_eq, h, mem_inter_iff, eval_rename, space]
  have op : IsOpen (prism u c) := by
    rw [eq]
    exact (isOpen_Ioo.preimage (continuous_apply none)).inter
      (isOpen_lt continuous_const (rename some B).continuous_eval)
  let t : MvPolynomial Coord ℝ := X none
  let wall := t * (1 - t) * rename some B
  have dw : wall.totalDegree ≤ 6 := by
    have dt : t.totalDegree ≤ 1 := (totalDegree_X _).le
    have ds : (1-t).totalDegree ≤ 1 := (totalDegree_sub ..).trans (max_le (by simp) dt)
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add dt ds)) ((totalDegree_rename_le ..).trans d))
  have ev (a : Params) : eval a wall = a none * (1 - a none) * eval (space a) B := by
    simp only [wall,t,map_mul,map_sub,map_one,eval_X,eval_rename,space]
  have pos (a) (ha : a ∈ prism u c) : 0 < eval a wall := by
    rw [ev]
    exact mul_pos (mul_pos ha.1.1 (sub_pos.mpr ha.1.2)) ((h _).mp ha.2)
  have lim : closure U ⊆ {z | 0 ≤ eval z B} :=
    closure_minimal (fun z hz => ((h z).mp hz).le) (isClosed_le continuous_const B.continuous_eval)
  have edge (a) (ha : a ∈ W) (ne : eval a wall ≠ 0) : a ∈ prism u c := by
    obtain ⟨⟨s,z⟩,⟨hs,hz⟩,rfl⟩ := ha
    rw [ev] at ne
    change s * (1 - s) * eval z B ≠ 0 at ne
    have ns := left_ne_zero_of_mul ne
    exact ⟨⟨lt_of_le_of_ne hs.1 (left_ne_zero_of_mul ns).symm,
      lt_of_le_of_ne hs.2 (sub_ne_zero.mp (right_ne_zero_of_mul ns)).symm⟩,
      (h z).mpr (lt_of_le_of_ne (lim hz) (right_ne_zero_of_mul ne).symm)⟩
  exact ⟨W,wall,dw,op,k,sub,edge,pos⟩

theorem count {ι : Type*} [Fintype ι] {D : ℕ} {R : MvPolynomial Coord ℝ}
    (u : Patch) (c : Chart Space) {z : ι → Params} (deg : R.totalDegree ≤ D)
    (inside : ∀ i, z i ∈ prism u c) (pass : ∀ i, 0 < eval (z i) R)
    (sep : Function.Injective fun i => connectedComponentIn
      (prism u c ∩ {a | 0 < eval a R}) (z i)) :
    Fintype.card ι ≤ (D+6)^4 := by
  obtain ⟨W,wall,dw,op,k,sub,edge,pos⟩ := enclosure u c
  simpa only [Coord, Fintype.card_option, Fintype.card_fin] using
    bounded_component_bound deg dw (by omega) op k sub edge pos (y := z) inside pass sep

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPrism
