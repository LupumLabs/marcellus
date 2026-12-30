import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcGeometry
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcKernel
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

/-! # When the circle tangent admits a genuine transverse chart

For a nonzero derivative the trace-free spectral alternative yields
a chart around any unit kernel vector. At an observer on the source
circle both the normal and the radius vector are killed, which forces
the entire derivative to vanish. For four live noncollinear sites
this is the only obstruction at a balanced observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcChart

open Electrostatics Conditioned BranchArcFrame BranchArcKernel BranchArcGeometry
open BranchCone BranchChartLine BranchChartPlane BranchEigen BranchSpectrum
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c w e z : Space} {R : ℝ}

theorem axis (C : Param p q x e L M) (kill : fderiv ℝ (field p q) x z = 0) :
    z = ⟪e,z⟫ • e := by
  have h := C.inv.left z
  rw [kill,map_zero,perp] at h
  exact sub_eq_zero.mp h.symm

theorem chart (root : Equilibrium p q x) (live : ∃ i, q i ≠ 0) (unit : ‖e‖ = 1)
    (kill : fderiv ℝ (field p q) x e = 0) (strong : fderiv ℝ (field p q) x ≠ 0) :
    ∃ L : ℕ, Nonempty (Param p q x e L L) := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (2 * slope p q x / ‖fderiv ℝ (field p q) x‖)
    (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (norm_pos_iff.mpr strong)] at hL
  obtain ⟨u,eigen,gain⟩ := (alternative root.1 q L).resolve_left hL.not_ge
  obtain ⟨C⟩ := obtain_param live root eigen gain (le_refl L)
  have eq := axis C kill
  have ne : ⟪u,e⟫ ≠ 0 := by
    intro same
    rw [same,zero_smul] at eq
    simp [eq] at unit
  refine ⟨L,obtain_param live root ⟨unit,0,by rwa [zero_smul]⟩ ?_ (le_refl L)⟩
  intro z hz
  apply gain z
  have rel : ⟪⟪u,e⟫ • u,z⟫ = 0 := by rwa [← eq]
  rw [real_inner_smul_left] at rel
  exact (mul_eq_zero.mp rel).resolve_left ne

theorem singular (ring : BranchCircleSites.Ring p c w R) (rp : 0 < R)
    (root : Equilibrium p q x) (live : ∃ i, q i ≠ 0) (zero : ∑ i, weight p q x i = 0)
    (node : Node c w x R) : fderiv ℝ (field p q) x = 0 := by
  have normal : fderiv ℝ (field p q) x w = 0 := by
    refine kernel root zero (a := 0) fun i => ?_
    rw [rate,(geometry ring i x).1,node.2,zero_div]
  have radius : fderiv ℝ (field p q) x (x-c) = 0 := by
    refine kernel root zero (a := 1/2) fun i => ?_
    have pos := dist_pos.mpr (root.1 i)
    rw [rate,div_eq_div_iff (by positivity) (by norm_num)]
    have h := (geometry ring i x).2
    rw [node.1] at h
    linarith
  by_contra strong
  obtain ⟨L,⟨C⟩⟩ := chart root live ring.unit normal strong
  have eq := axis C radius
  rw [node.2,zero_smul] at eq
  exact rp.ne (by rw [← node.1,eq,norm_zero])

theorem available {p : Fin 4 → Space} {q : Fin 4 → ℝ}
    (ring : BranchCircleSites.Ring p c w R) (rp : 0 < R)
    (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0)
    (line : ¬Collinear ℝ (Set.range p)) (live : ∀ i, q i ≠ 0)
    (clean : ¬Node c w x R) :
    ∃ (e v : Space) (a b : ℝ) (L : ℕ), Frame p x e v a b ∧
      a = 2*⟪w,x-c⟫ / Real.sqrt (disc c w x R) ∧
      b = (2*⟪w,x-c⟫^2-(‖x-c‖^2-R^2)) / disc c w x R ∧ Nonempty (Param p q x e L L) := by
  obtain ⟨e,v,a,b,h,ha,hb⟩ := frame ring rp clean
  obtain ⟨L,H⟩ := chart root ⟨0,live 0⟩ h.unit (tangent h root zero)
    (nonzero h root zero line live)
  exact ⟨e,v,a,b,L,h,ha,hb,H⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcChart
