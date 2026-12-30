import Max.Hypotheses.PolyMax.Offplane.Split.Check
import Max.Hypotheses.PolyMax.Offplane.Split.Stable

/-! # Opposite maxima persist with moving marks

The positions and charges can all vary. Perturbations of the positions
must lie in the same plane. A transverse vector for the moved negative
line is chosen continuously. Every original strict side sign, including
those of the two maxima, persists. No separation from axial positive sites
is assumed and no sign is prescribed for such sites after motion.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Robust

open Check Stable Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v e X Y : Space}

/-- An unnormalized projection perpendicular to a moving displacement. -/
def project (e w : Space) := ‖w‖ ^ 2 • e - ⟪e,w⟫ • w

theorem perpendicular (e w : Space) : ⟪project e w,w⟫ = 0 := by
  rw [project, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, mul_comm, sub_self]

theorem tangent (h : ⟪v,e⟫ = 0) {w : Space} (hw : ⟪v,w⟫ = 0) :
    ⟪v,project e w⟫ = 0 := by
  simp [project, inner_sub_right, real_inner_smul_right, h, hw]

def preserves (a b : ℝ) : Prop := (0 < a → 0 < b) ∧ (a < 0 → b < 0)

theorem keep {Z : Type*} [TopologicalSpace Z] {z : Z} {f : Z → ℝ}
    (hf : ContinuousAt f z) {a t : ℝ} (eq : f z = t * a) (ht : 0 < t) :
    ∀ᶠ y in 𝓝 z, preserves a (f y) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h : f z < 0 := eq.trans_lt (mul_neg_of_pos_of_neg ht ha)
    exact (hf.eventually (gt_mem_nhds h)).mono fun _ h' =>
      ⟨fun h => (ha.not_ge h.le).elim, fun _ => h'⟩
  · exact Eventually.of_forall fun _ => by simp [preserves, ha]
  have h : 0 < f z := (mul_pos ht ha).trans_eq eq.symm
  exact (hf.eventually (lt_mem_nhds h)).mono fun _ h' =>
    ⟨fun _ => h', fun h => (ha.not_ge h.le).elim⟩

/-- The strict side signs of every continuous family of observations persist. -/
theorem moving (h : SplitPair p q k l v e X Y) {g : Data n → Space}
    (hg : ContinuousAt g (p,q)) :
    ∀ᶠ d : Data n in 𝓝 (p,q), preserves ⟪e,g (p,q) - p k⟫
      ⟪project e (d.1 l - d.1 k),g d - d.1 k⟫ := by
  have ne := sub_ne_zero.mpr (h.inj.ne h.distinct.symm)
  apply keep (t := ‖p l - p k‖ ^ 2)
  · simp [project, h.perpendicular, real_inner_smul_left]
  · exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne)
  unfold project
  fun_prop

/-- Openness relative to the plane. In particular, either marked position may vary. -/
theorem persist (h : SplitPair p q k l v e X Y) :
    ∀ᶠ d : Data n in 𝓝 (p,q), (∀ i, ⟪v,d.1 i⟫ = 0) →
      ∃ e' X' Y', SplitPair d.1 d.2 k l v e' X' Y' ∧
        ∀ j, preserves ⟪e,p j - p k⟫ ⟪e',d.1 j - d.1 k⟫ := by
  obtain ⟨f,hf,cf,left,_⟩ := branch h.unit h.level h.left
  obtain ⟨g,hg,cg,right,_⟩ := branch h.unit h.level h.right
  have pos (i : Fin n) : ContinuousAt (fun d : Data n => d.1 i) (p,q) := by fun_prop
  have wt (i : Fin n) : ContinuousAt (fun d : Data n => d.2 i) (p,q) := by fun_prop
  have labels := eventually_injective_family pos h.inj
  have keepq := eventually_all.mpr fun i => keep (wt i) (a := q i) (one_mul _).symm one_pos
  have side := eventually_all.mpr fun i => moving h (pos i)
  filter_upwards [labels, keepq, side, left, right, moving h cf, moving h cg]
    with d inj signs same a b first second plane
  let e' := project e (d.1 l - d.1 k)
  have up : 0 < ⟪e', f d - d.1 k⟫ := first.1 (by rw [hf]; exact h.above)
  have dn : ⟪e', g d - d.1 k⟫ < 0 := second.2 (by rw [hg]; exact h.below)
  refine ⟨e', f d, g d, ?_, same⟩
  refine ⟨inj, h.distinct, (signs k).2 h.first, (signs l).2 h.second,
    fun i ik il => (signs i).1 (h.rest i ik il), h.unit, plane, ?_, perpendicular _ _,
    ?_, up, dn, a plane, b plane⟩
  · apply tangent h.tangent
    rw [inner_sub_right, plane, plane, sub_zero]
  exact fun eq => by simp [eq] at up

end
end Max.Hypotheses.PolyMax.Offplane.Split.Robust
