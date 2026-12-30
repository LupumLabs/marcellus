import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayHigh
import Max.Hypotheses.PolyMax.SignSpread.Window

/-! # Continuation when the target moves

The regular inverse images of a fixed field form a local homeomorphism over
any continuous target path. Time is one-to-one on each component and the
determinant has constant sign there. The path may cross zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayChart

open Electrostatics Level Set Filter Topology SignSpread
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}

def locus (p : Fin n → Space) (q : Fin n → ℝ) (v : unitInterval → Space) :=
  {z : unitInterval × Space | Regular p q (v z.1) z.2}

def time (z : locus p q v) := z.val.1

def point (z : locus p q v) := z.val.2

def volume (z : locus p q v) := (fderiv ℝ (field p q) (point z)).det

theorem reg (z : locus p q v) : Regular p q (v (time z)) (point z) := z.property

theorem cont : Continuous (time (p := p) (q := q) (v := v)) := continuous_subtype_val.fst

theorem spatial : Continuous (point (p := p) (q := q) (v := v)) := continuous_subtype_val.snd

theorem open_time (cv : Continuous v) : IsOpenMap (time (p := p) (q := q) (v := v)) := by
  intro S h
  obtain ⟨U,op,rfl⟩ := isOpen_induced_iff.mp h
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨g,base,cg,persist⟩ := LevelBranch.branch (reg z)
  let a (s) := (p,q,v s)
  have ca : Continuous a := continuous_const.prodMk (continuous_const.prodMk cv)
  have localMap : ContinuousAt (fun s => (s,g (a s))) (time z) :=
    continuousAt_id.prodMk_nhds (cg.comp (f := a) ca.continuousAt)
  have mem : (time z,g (a (time z))) ∈ U := by rw [show g (a (time z)) = _ from base]; exact hz
  change ∀ᶠ s in 𝓝 (time z), _
  filter_upwards [localMap.eventually (op.mem_nhds mem),
    (ca.continuousAt (x := time z)).eventually persist] with s hs ok
  exact ⟨⟨(s,g (a s)),ok.1⟩,hs,rfl⟩

theorem chart (cv : Continuous v) :
    IsLocalHomeomorph (time (p := p) (q := q) (v := v)) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  let u := ContinuousLinearMap.isUnit_iff_bijective.mpr (reg z).bij
  let e := ContinuousLinearEquiv.ofUnit u.unit
  have diff : HasStrictFDerivAt (field p q) (e : Space →L[ℝ] Space) (point z) := by
    rw [show (e : Space →L[ℝ] Space) = _ from u.unit_spec,fderiv_field (reg z).off]
    exact hasStrictFDerivAt_field (reg z).off
  let E := diff.toOpenPartialHomeomorph (field p q)
  have op : IsOpen (point ⁻¹' E.source : Set (locus p q v)) := E.open_source.preimage spatial
  refine ⟨_,op.mem_nhds diff.mem_toOpenPartialHomeomorph_source,
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (cont.comp continuous_subtype_val) (injOn_iff_injective.mp ?_)
      ((open_time cv).comp op.isOpenMap_subtype_val)⟩
  intro a ha b hb eq
  refine Subtype.ext (Prod.ext eq (E.injOn ha hb ?_))
  exact (reg a).value.trans ((congrArg v eq).trans (reg b).value.symm)

theorem sign_cont : Continuous (volume (p := p) (q := q) (v := v)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have f : ContDiffAt ℝ 1 (field p q) (point z) := by
    apply ContDiffAt.sum
    intro i _
    have ne := (reg z).off i
    exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const ne).pow 3)
      (pow_ne_zero _ (dist_ne_zero.mpr ne))).smul (contDiffAt_id.sub contDiffAt_const)
  exact ContinuousLinearMap.continuous_det.continuousAt.comp
    ((f.continuousAt_fderiv one_ne_zero).comp spatial.continuousAt)

theorem live (z : locus p q v) : volume z ≠ 0 := (det_ne_iff_bijective _).mpr (reg z).bij

theorem orientation {a b : locus p q v} (h : b ∈ connectedComponent a) :
    0 < volume a * volume b := by
  have ct : Continuous (fun z : locus p q v => volume a * volume z) :=
    continuous_const.mul sign_cont
  by_contra! bad
  obtain ⟨z,_,zero⟩ := isPreconnected_connectedComponent.intermediate_value h
    mem_connectedComponent ct.continuousOn
    (show (0:ℝ) ∈ Icc (volume a * volume b) (volume a * volume a) from
      ⟨bad,mul_self_nonneg _⟩)
  exact mul_ne_zero (live a) (live z) zero

theorem same_start (cv : Continuous v) {a b z : locus p q v}
    (h : time a = time b) (az : z ∈ connectedComponent a) (bz : z ∈ connectedComponent b) :
    a = b := by
  have eq := (connectedComponent_eq az).trans (connectedComponent_eq bz).symm
  exact SignSpread.Sheet.injective (chart cv) a mem_connectedComponent
    (eq.symm ▸ mem_connectedComponent) h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayChart
