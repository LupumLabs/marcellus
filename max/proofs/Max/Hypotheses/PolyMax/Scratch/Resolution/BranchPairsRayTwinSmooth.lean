import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinOld
import Max.Hypotheses.PolyMax.Cascade.FusionOuter

/-! # A regular scaled extension at the insertion time

Use the rationalized inverse-cube difference from the fusion
calculus. Unlike the singular quotient at t=0, this expression
depends smoothly on scale and on the full observation vector.
The value there agrees with the linear-plus-pole model.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSmooth

open Electrostatics Cascade Cascade.Scale Challenge Challenge.Record Filter Topology

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}

def extended (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c t : ℝ) (z : Space) :=
  (∑ i, q i • FusionOuter.change (s-p i) (-z) t) + force a c z

theorem smooth_atom {y : Space} (ne : y ≠ 0) (z : Space) :
    ContDiffAt ℝ 1 (fun u : ℝ × Space => FusionOuter.change y (-u.2) u.1) (0,z) := by
  let b : ℝ × Space := (0,z)
  have Y : ContDiffAt ℝ 1 (fun _ : ℝ × Space => y) b := contDiffAt_const
  have m : ContDiffAt ℝ 1 (fun u : ℝ × Space => -u.2) b := by fun_prop
  have e : ContDiffAt ℝ 1 (fun u : ℝ × Space => u.1) b := by fun_prop
  have r := Y.norm ℝ ne
  have u := (Y.sub (e.smul m)).norm ℝ (by simpa [b] using ne)
  have d := ((contDiffAt_const (c := (2:ℝ)) |>.mul (Y.inner ℝ m)).sub
    (e.mul (m.inner ℝ m))).div (r.add u) (by
      have h := norm_pos_iff.mpr ne
      exact (add_pos h (by simpa [b] using h)).ne')
  exact ((d.mul (((r.pow 2).add (r.mul u)).add (u.pow 2))).div
    ((r.pow 3).mul (u.pow 3)) (by simp [b,ne])).smul Y |>.sub
      ((contDiffAt_const.div (u.pow 3) (by simp [b,ne])).smul m)

theorem smooth (off : ∀ i, s ≠ p i) (q : Fin n → ℝ) (ne : z ≠ a) (c : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (extended p q s a c)) (0,z) := by
  have atom : ContDiffAt ℝ 1 (fun u : ℝ × Space => force a c u.2) (0,z) :=
    ((force_smooth c ne).comp analyticAt_snd).contDiffAt
  exact (ContDiffAt.sum fun i _ =>
    (contDiffAt_const (c := q i)).smul (smooth_atom (sub_ne_zero.mpr (off i)) z)).add atom

theorem same (root : Equilibrium p q s) (tp : 0 < t) (a : Space) (c : ℝ)
    (away : ∀ i, point s t z ≠ p i) :
    extended p q s a c t z = scaled p q s a c t z := by
  have eq : t⁻¹ • field p q (point s t z) =
      t⁻¹ • (field p q (point s t z)-field p q s) := by rw [root.2,sub_zero]
  rw [extended,scaled,eq,field,field,← Finset.sum_sub_distrib,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : s-p i-t • (-z) = point s t z-p i := by rw [smul_neg,point]; abel
  rw [← FusionOuter.diff tp.ne' (sub_ne_zero.mpr (root.1 i))
    (by rw [e]; exact sub_ne_zero.mpr (away i)),radial,e,radial,zero_smul,sub_zero,weight,
    weight,dist_eq_norm,dist_eq_norm,smul_comm (q i) t⁻¹,smul_sub,smul_smul,smul_smul]
  simp [div_eq_mul_inv]

theorem value (root : Equilibrium p q s) (ne : z ≠ a) (c : ℝ) :
    extended p q s a c 0 z = model (Limit.linear p q s) a c z := by
  have pos : Tendsto (fun t : ℝ => (t,z)) (𝓝[>] 0) (𝓝 (0,z)) :=
    (tendsto_id.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have one := (smooth root.1 q ne c).continuousAt.tendsto.comp pos
  refine tendsto_nhds_unique (f := fun t => extended p q s a c t z) one
    ((Limit.value root z a c).congr' ?_)
  have loc : Tendsto (fun t => (t,z)) (𝓝[>] 0) (Limit.near z) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin,loc.eventually (Limit.regular ne root.1)] with t ht ok
  exact (same root ht a c ok.2).symm

theorem derivative (root : Equilibrium p q s) (ne : z ≠ a) (c : ℝ) :
    fderiv ℝ (extended p q s a c 0) z = Limit.slope (Limit.linear p q s) a c z := by
  have eq : extended p q s a c 0 =ᶠ[𝓝 z] model (Limit.linear p q s) a c := by
    filter_upwards [isOpen_ne.mem_nhds ne] with y hy
    exact value root hy c
  exact eq.fderiv_eq.trans ((Limit.linear p q s).hasFDerivAt.add
    (force_smooth c ne).differentiableAt.hasFDerivAt).fderiv

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSmooth
