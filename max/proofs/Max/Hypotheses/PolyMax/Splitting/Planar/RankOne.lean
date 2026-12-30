import Max.Hypotheses.PolyMax.Splitting.Planar.RankOne.Chart
import Max.Hypotheses.PolyMax.Splitting.Planar.RankOne.Branch
import Max.Hypotheses.PolyMax.WeightGeneric.Span.Outside

/-! # Pairs of equilibria confined to the site plane

At an isolated root of the restriction to the plane, suppose the
field derivative has rank at least one there. For almost every strength
direction its field complements a nonzero column of the derivative.
Solving the two planar equations for this strength parameter and one
spatial coordinate gives a curve. Each side of it attains every small
positive absolute parameter. The two signs can coincide.
-/

namespace Max.Hypotheses.PolyMax.Strength

open Electrostatics Filter Topology Set MeasureTheory AffineSubspace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q e : Fin n → ℝ} {x : Space}


namespace RankOne

private theorem outside_line (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    {u : Space} (nu : u ≠ 0) : ∃ w ∈ vectorSpan ℝ (range p), w ∉ ℝ ∙ u := by
  by_contra! sub
  have small := Submodule.finrank_mono (show vectorSpan ℝ (range p) ≤ ℝ ∙ u from fun a => sub a)
  rw [dim,finrank_span_singleton nu] at small
  omega

private theorem ae_transverse (off : ∀ i, x ≠ p i) (mem : x ∈ affineSpan ℝ (range p))
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2) {u : Space} (nu : u ≠ 0) :
    ∀ᵐ e ∂volume, field p e x ∉ ℝ ∙ u := by
  let S := (ℝ ∙ u).comap (Intrinsic.strengthMap p x)
  have proper : S ≠ ⊤ := by
    obtain ⟨i⟩ := nonempty mem
    obtain ⟨w,hw,ne⟩ := outside_line dim nu
    obtain ⟨e,rfl⟩ := Intrinsic.direction_le_range i off hw
    intro eq
    exact ne (show e ∈ S by rw [eq]; exact Submodule.mem_top)
  exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume S proper)

private theorem transverse_eq {u w : Space} (hw : w ∉ ℝ ∙ u)
    {z z' : ℝ × ℝ × ℝ} (eq : point x u w z = point x u w z') : z.1 = z'.1 := by
  apply sub_eq_zero.mp
  apply transverse_zero hw (a := z.2.2 - z'.2.2)
  rw [sub_smul,sub_smul,← add_sub_add_comm,add_left_cancel eq,sub_self]

end RankOne

open RankOne

/-- Generic perturbations give two distinct points for each small
absolute change. Only isolation within the site plane is required. -/
theorem ae_paired_in_plane (hx : Equilibrium p q x) (mem : x ∈ affineSpan ℝ (range p))
    (iso : ∀ᶠ z in 𝓝 x, Equilibrium p q z → z ∈ affineSpan ℝ (range p) → z = x)
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (nz : ∃ u ∈ vectorSpan ℝ (range p), fderiv ℝ (field p q) x u ≠ 0) :
    ∀ᵐ e ∂volume, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      OneSite.Opposite.Pair (fun h z => Equilibrium p (q + h) z ∧
        z ∈ affineSpan ℝ (range p)) U e t := by
  obtain ⟨u,hu,nu⟩ := nz
  obtain ⟨w,hw,ind⟩ := outside_line dim (show u ≠ 0 by intro eq; simp [eq] at nu)
  filter_upwards [ae_transverse hx.1 mem dim nu] with e he
  intro U hU
  let y := point x u w
  let P := fun z : ℝ × ℝ × ℝ =>
    y z ∈ U ∧ Equilibrium p (q + z.2.1 • e) (y z) ∧ y z ∈ affineSpan ℝ (range p)
  have lim : Tendsto y (𝓝 0) (𝓝 x) := by
    have cont : Continuous (point x u w) := by unfold point; fun_prop
    simpa using cont.tendsto 0
  have off : ∀ᶠ a in 𝓝 x, ∀ i, a ≠ p i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (hx.1 i)
  have near : ∀ᶠ z in 𝓝 0, test p q e x u w z = 0 → P z ∧ (z.2.1 = 0 → z.1 = 0) := by
    filter_upwards [lim hU,lim.eventually off,lim.eventually iso] with z hz offz isoz eq
    have hv := Submodule.add_mem _ (Submodule.smul_mem _ z.2.2 hu)
      (Submodule.smul_mem _ z.1 hw)
    have plane : y z ∈ affineSpan ℝ (range p) := by
      rw [← direction_affineSpan] at hv
      simpa only [y,point,vadd_eq_add,add_comm] using vadd_mem_of_mem_direction hv mem
    have root : Equilibrium p (q + z.2.1 • e) (y z) := by
      refine ⟨offz,projection_zero (PlaneTarget.field_mem mem _ hv) ?_⟩
      rw [add_strength]
      exact eq
    refine ⟨⟨hz,root,plane⟩,fun hs => ?_⟩
    have same := isoz (by simpa [hs] using root) plane
    exact transverse_eq ind (same.trans (point_zero x u w).symm)
  have zero : test p q e x u w 0 = 0 := by simp [test,hx.2]
  filter_upwards [two_sides (smooth hx.1 q e u w) zero
    (regular hx.1 mem dim hu nu he w) near] with t ht
  obtain ⟨⟨a,ha,ta,ua,pa⟩,⟨b,hb,tb,ub,pb⟩⟩ := ht
  exact ⟨y a,ua,y b,ub,fun eq => (hb.trans ha).ne (transverse_eq ind eq).symm,
    ⟨_,ta,pa⟩,⟨_,tb,pb⟩⟩

end
end Max.Hypotheses.PolyMax.Strength
