import Max.Hypotheses.PolyMax.Scratch.SignSpread.Polar

/-! # The polar curves intersect exactly at the original equilibria

A point of a polar curve away from the original zero set determines
its label. Indeed two labels would place that point on their common
site line, which is avoided on each entire strength line. Thus the
distinct columns of the fold count have disjoint spatial supports.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.PolarIntersection

open Set Electrostatics Challenge Prepared Polar FoldWindow

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x : Space} {s t : unitInterval}

theorem parallel (h : x ∈ locus p q i) (nz : field p q x ≠ 0) :
    ∃ a : ℝ, x - p i = a • field p q x := by
  have e := eq_neg_of_add_eq_zero_left h.2
  rw [ray,smul_smul,← neg_smul] at e
  let c := -(increment p q i x * (dist x (p i)^3)⁻¹)
  have ne : c ≠ 0 := by
    intro z
    exact nz (e.trans (by change c • _ = _; rw [z,zero_smul]))
  exact ⟨c⁻¹,by rw [e]; exact (inv_smul_smul₀ ne _).symm⟩

theorem meet (data : Prepared.Data p q) (ij : i ≠ j)
    (a : x ∈ locus p q i) (b : x ∈ locus p q j) : Equilibrium p q x := by
  refine ⟨a.1,?_⟩
  by_contra nz
  obtain ⟨c,hc⟩ := parallel a nz
  obtain ⟨d,hd⟩ := parallel b nz
  have diff : p j - p i = (c-d) • field p q x := by
    rw [sub_smul,← hc,← hd]
    abel
  have ne : c-d ≠ 0 := by
    intro e
    rw [e,zero_smul] at diff
    exact ij (data.inj (sub_eq_zero.mp diff).symm)
  have id : AxisAvoid.point p i j (c/(c-d)) = x := by
    rw [AxisAvoid.point,diff,smul_smul,div_mul_cancel₀ _ ne,← hc,add_sub_cancel]
  have root := (characterize (u := increment p q i x)).mpr ⟨a,rfl⟩
  apply data.clear i j (c/(c-d)) (increment p q i x)
  rw [id]
  simpa only [line,Generic.sites] using root

theorem intersection (data : Prepared.Data p q) (ij : i ≠ j) :
    locus p q i ∩ locus p q j = equilibria q p := by
  ext y
  rw [mem_inter_iff,mem_iff]
  exact ⟨fun h => meet data ij h.1 h.2,fun h => ⟨(original h i).1,(original h j).1⟩⟩

theorem labels (data : Prepared.Data p q) (a : Event p q i s x) (b : Event p q j t x) :
    i = j ∧ s = t := by
  have left := level.mp a.1
  have right := level.mp b.1
  have eq : i = j := Classical.byContradiction fun ne =>
    Polar.nonzero data a (meet data ne left.1 right.1).2
  subst j
  exact ⟨rfl,Polar.injective (data.active i) (left.2.symm.trans right.2)⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.PolarIntersection
