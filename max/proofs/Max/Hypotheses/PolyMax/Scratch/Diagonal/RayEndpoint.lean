import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTail

/-! # A transverse terminal position is unique

Every sufficiently small sphere in the shifted coordinates has at most
two points on the target line in the chart. Two spatial limits of the
same initial component would force infinitely many distinct visits to
one such sphere, since time is injective.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEndpoint

open Electrostatics RayChart RayEnd RayTransverse RayCapacity Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {v : unitInterval → Space} {a : locus p q v} {x y c : Space} {s t : unitInterval}
  {e : OpenPartialHomeomorph Space Space} {L : Space →L[ℝ] ℝ}

theorem finite (h : Line v c) (form : ∀ y, e y = shift p q c L y)
    (d u : ℝ) (cen : e x = d • c) :
    {b : locus p q v | point b ∈ e.source ∧ dist (e (point b)) (e x) = u}.Finite := by
  classical
  let T := {b : locus p q v | point b ∈ e.source ∧ dist (e (point b)) (e x) = u}
  choose r val using fun b : T => coordinate h b.val L
  have size (b : T) : |r b - d| * ‖c‖ = u := by
    have gap := b.property.2
    rw [form,val,cen,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs] at gap
    exact gap
  let side (b : T) := decide (d ≤ r b)
  apply Finite.of_injective side
  intro i j eq
  have iff : d ≤ r i ↔ d ≤ r j := by simpa [side] using eq
  have ab := mul_right_cancel₀ (norm_ne_zero_iff.mpr h.live) ((size i).trans (size j).symm)
  have equal : r i = r j := by
    by_cases le : d ≤ r i
    · rw [abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonneg (sub_nonneg.mpr (iff.mp le))] at ab
      linarith only [ab]
    rw [abs_of_neg (sub_neg.mpr (not_le.mp le)),
      abs_of_neg (sub_neg.mpr (not_le.mp (iff.not.mp le)))] at ab
    linarith only [ab]
  apply Subtype.ext
  apply same h
  apply e.injOn i.property.1 j.property.1
  rw [form,form,val,val,equal]

theorem unique (h : Line v c) (zero : time a = 0) (trans : Transverse p q c x)
    (first : Reaches a t x) (second : Reaches a s y) : x = y := by
  have eq := RayTerminal.unique h.cont zero first second
  subst s
  obtain ⟨L,E,base,form⟩ := RayTransverse.chart first.1.1 trans
  obtain ⟨r,pos,incl,ok⟩ := window base
  let F (z : unitInterval × Space) :=
    max (dist (v z.1 + L z.2 • c) (E x)) (dist z.2 x-r)
  have cv := h.cont
  have ct : Continuous F := by unfold F; fun_prop
  have lo : F (t,x) = 0 := by
    simp only [F,form x,shift,first.2.1,dist_self,zero_sub,max_eq_left (neg_nonpos.mpr pos.le)]
  by_contra ne
  have hi : 0 < F (t,y) := by
    by_contra! bad
    have low : dist (E y) (E x) ≤ 0 := by
      rw [form y,shift,second.2.1]
      exact (le_max_left _ _).trans bad
    have close : dist y x ≤ r := sub_nonpos.mp ((le_max_right _ _).trans bad)
    exact ne (E.injOn (incl _ close) base (dist_le_zero.mp low)).symm
  obtain ⟨u,⟨test,lt⟩,gt⟩ :=
    ((ok.and ((gt_mem_nhds hi).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨b,vb⟩ := h.direct t
  have center : E x = (b + L x) • c := by rw [form,shift,first.2.1,vb,add_smul]
  refine RayTail.infinite h.cont zero first second ct (lo.trans_lt gt) lt
    ((finite h form _ u center).subset ?_)
  intro z hz
  refine test (point z) ?_
  rw [RayTransverse.gauge,form (point z),shift,(reg z).value]
  exact hz.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEndpoint
