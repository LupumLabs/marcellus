import Max.Hypotheses.PolyMax.Scratch.Diagonal.Patch

/-! # The obstruction persists arbitrarily close to a regular root

On a sufficiently small punctured ball, the physical field is both
small and nonzero. Every two observations there see different field
values, and all entries of the cleared determinant are uniformly close
to one common nonzero constant. The sign obstruction still holds on
a finite sample in that ball. Thus exact inertia and approximation are
different issues even with a fixed diagonal sign.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchRoot

open Filter Topology Finset Coordinates PatchAnalytic Electrostatics
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] {p : I → Space}
  {q : I → ℝ} {x : Space} {ε : ℝ}

theorem continuous (q : I → ℝ) (hx : ∀ i, x ≠ p i) :
    ContinuousAt (fun z : Space × Space => full p q z.1 z.2) (x,x) := by
  let A (z : Space × Space) := assemble p q (fun _ => Secant.slope) z.1 z.2
  have h : ContinuousAt A (x,x) := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    apply tendsto_finsetSum
    intro k _
    apply ContinuousAt.mul continuousAt_const
    change ContinuousAt (fun z : Space × Space =>
      entry Secant.slope (z.1-p k) (z.2-p k) i j) (x,x)
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (hx k))
    unfold entry Secant.mean Secant.slope
    fun_prop (disch := positivity)
  have d := continuous_id.matrix_det.continuousAt (x := A (x,x)) |>.comp (f := A) h
  have w : ContinuousAt (fun z : Space × Space => Partial.weight p univ z.1 z.2) (x,x) := by
    apply tendsto_finsetProd
    intro i _
    exact ((continuousAt_fst.sub continuousAt_const).norm.add
      (continuousAt_snd.sub continuousAt_const).norm).tendsto
  exact w.mul d

theorem live (root : Nondegenerate p q x) : full p q x x ≠ 0 := by
  rw [full,true_det]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ?_) (Secant.regular root)
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (root.1.1 i))
  exact (add_pos h h).ne'

theorem inject {y z : Roots.Domain p} (h : Barrier.joint p q y z ≠ 0)
    (eq : field p q y.val = field p q z.val) : y = z := by
  have nz := right_ne_zero_of_mul h
  have ker : (Secant.B p q y.val z.val).toLinearMap.ker = ⊥ := by
    by_contra ne
    exact nz (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ne)
  have clear : Secant.B p q y.val z.val (y.val-z.val) = 0 := by
    rw [Secant.secant y.property z.property,eq,sub_self]
  exact Subtype.ext (sub_eq_zero.mp (LinearMap.ker_eq_bot.mp ker (clear.trans (map_zero _).symm)))

theorem rectangle {K : Space → Space → ℝ} (nz : K x x ≠ 0)
    (h : ContinuousAt (fun a : Space × Space => K a.1 a.2) (x,x)) (pos : 0 < ε) :
    ∃ L ∈ 𝓝 x, ∀ y ∈ L, ∀ z ∈ L, 0 < K y z * K x x ∧
      |K y z - K x x| < ε * |K x x| := by
  let m := K x x
  have near : ∀ᶠ a : Space × Space in 𝓝 (x,x),
      0 < K a.1 a.2 * m ∧ |K a.1 a.2 - m| < ε*|m| := by
    have a : 0 < m*m := by rw [← sq]; exact sq_pos_of_ne_zero nz
    have b : |m-m| < ε*|m| := by rw [sub_self,abs_zero]; exact mul_pos pos (abs_pos.mpr nz)
    exact ((h.mul continuousAt_const).eventually (lt_mem_nhds a)).and
      ((h.sub continuousAt_const).abs.eventually (gt_mem_nhds b))
  obtain ⟨L,hL,R,hR,ok⟩ := mem_nhds_prod_iff.mp near
  exact ⟨L ∩ R,inter_mem hL hR,fun y hy z hz =>
    ok (show (y,z) ∈ L ×ˢ R from ⟨hy.1,hz.2⟩)⟩

theorem patch (root : Nondegenerate p q x) (pos : 0 < ε) :
    ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧
      (∀ y ∈ U, dist y x < ε ∧ 0 < ‖field p q y‖ ∧ ‖field p q y‖ < ε) ∧
      ∀ y ∈ U, ∀ z ∈ U, 0 < full p q y z * full p q x x ∧
        |full p q y z - full p q x x| < ε * |full p q x x| := by
  obtain ⟨L,hL,ok⟩ := rectangle (K := full p q) (live root) (continuous q root.1.1) pos
  have small : ∀ᶠ y in 𝓝 x, ‖field p q y‖ < ε :=
    (hasStrictFDerivAt_field (q := q) root.1.1).continuousAt.norm.eventually
      (gt_mem_nhds (by change ‖field p q x‖ < ε; rw [root.1.2,norm_zero]; exact pos))
  have both : ∀ᶠ y in 𝓝 x, dist y x < ε ∧ y ∈ L :=
    (show ∀ᶠ y in 𝓝 x, dist y x < ε from Metric.ball_mem_nhds x pos).and
      (eventually_mem_set.mpr hL)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp ((small.and root.isolated).and both)
  have openU : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  have dense := (Set.countable_singleton x).dense_compl ℝ
  refine ⟨Metric.ball x r ∩ {x}ᶜ,openU.inter isClosed_singleton.isOpen_compl,
    dense.inter_open_nonempty _ openU ⟨x,Metric.mem_ball_self hr⟩,?_,?_⟩
  · intro y hy
    obtain ⟨⟨sy,iso⟩,dy,_⟩ := ball hy.1
    have ne : y ≠ x := hy.2
    exact ⟨dy,norm_pos_iff.mpr (fun eq => ne (iso eq)),sy⟩
  intro y hy z hz
  exact ok y (ball hy.1).2.2 z (ball hz.1).2.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchRoot
