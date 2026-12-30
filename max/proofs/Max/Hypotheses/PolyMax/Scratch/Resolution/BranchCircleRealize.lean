import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleContact

/-! # Realizing a linearized circle motion by exact circles

Normalize the moving normal and orthogonally project the site
offsets into its moving plane. The radial equation ensures that the
last normalization to a common radius preserves all prescribed
velocities, including the individual angular velocities.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRealize

open Electrostatics BranchCircleContact Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def adjust (R : ℝ → ℝ) (v : ℝ → Space) (s : ℝ) := (R s / ‖v s‖) • v s

theorem keep {R : ℝ → ℝ} {v : ℝ → Space} {r : ℝ} {w : Space}
    (dR : HasDerivAt R r 0) (dv : HasDerivAt v w 0) (pos : 0 < R 0)
    (init : ‖v 0‖ = R 0) (tan : ⟪v 0,w⟫ = R 0*r) :
    adjust R v 0 = v 0 ∧ HasDerivAt (adjust R v) w 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ‖adjust R v t‖ = R t := by
  have vp := init.symm ▸ pos
  have dn : HasDerivAt (fun t => ‖v t‖) r 0 := by
    have d := dv.norm_sq.sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq pos.le,tan,init] at d
    rwa [show 2*(R 0*r)/(2*R 0) = r by field_simp] at d
  refine ⟨by rw [adjust,init,div_self pos.ne',one_smul],?_,?_⟩
  · have d := (dR.div dn vp.ne').smul dv
    simpa only [Pi.div_apply,init,div_self pos.ne',one_smul,mul_comm r,sub_self,zero_div,zero_smul,
      add_zero] using! d
  filter_upwards [dR.continuousAt.eventually (lt_mem_nhds pos),
    dn.continuousAt.eventually (lt_mem_nhds vp)] with t ht vt
  rw [adjust,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ht vt),div_mul_cancel₀ _ vt.ne']

variable {N : ℕ} {p f : Fin N → Space} {c e : Space} {R : ℝ}

theorem realize (h : BranchCircleSites.Ring p c e R) (pos : 0 < R)
    (tan : Tangent p c e R f) :
    ∃ (z : ℝ → Fin N → Space) (d v : ℝ → Space) (r : ℝ → ℝ),
      z 0 = p ∧ HasDerivAt z f 0 ∧ d 0 = c ∧ v 0 = e ∧ r 0 = R ∧
      DifferentiableAt ℝ d 0 ∧ DifferentiableAt ℝ v 0 ∧ DifferentiableAt ℝ r 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), BranchCircleSites.Ring (z t) (d t) (v t) (r t)) := by
  obtain ⟨a,b,k,orth,tans⟩ := tan
  let d := fun t : ℝ => c+t • a
  let r := fun t : ℝ => R+t*k
  let n := fun t : ℝ => e+t • b
  let v := adjust (fun _ => 1) n
  have dn : HasDerivAt n b 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add e
  have dd : HasDerivAt d a 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add c
  have dr : HasDerivAt r k 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const k).const_add R
  obtain ⟨v0,dv,unit⟩ := keep (hasDerivAt_const (0:ℝ) (1:ℝ)) dn zero_lt_one
    (by simp [n,h.unit]) (by simp [n,orth])
  change v 0 = n 0 at v0
  simp only [n,zero_smul,add_zero] at v0
  let y := fun i (t : ℝ) => (p i-c)+t • (f i-a)
  let u := fun i t => y i t - ⟪v t,y i t⟫ • v t
  let z := fun t i => d t + adjust r (u i) t
  have u0 (i) : u i 0 = p i-c := by simp [u,y,v0,h.plane]
  have du (i) : HasDerivAt (u i) (f i-a) 0 := by
    have dy : HasDerivAt (y i) (f i-a) 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (f i-a)).const_add (p i-c)
    have step := dy.sub ((dv.inner ℝ dy).smul dv)
    change HasDerivAt v b 0 at dv
    simpa only [show adjust (fun _ => 1) n 0 = e from v0,
      show y i 0 = p i-c by simp [y],h.plane,(tans i).1,zero_smul,add_zero,sub_zero] using! step
  have move (i) := keep dr (du i) (by simpa [r] using pos)
    (by simp [u0,h.radius,r]) (by simpa [u0,r] using (tans i).2)
  refine ⟨z,d,v,r,?_,?_,by simp [d],v0,by simp [r],
    dd.differentiableAt,dv.differentiableAt,dr.differentiableAt,?_⟩
  · funext i
    unfold z
    rw [(move i).1,u0]
    simp [d]
  · apply hasDerivAt_pi.mpr
    intro i
    simpa only [add_sub_cancel] using! dd.add (move i).2.1
  filter_upwards [unit,eventually_all.mpr (fun i => (move i).2.2)] with t ht hmove
  change ‖v t‖ = 1 at ht
  refine ⟨ht,?_,?_⟩
  · intro i
    simp [z,adjust,u,real_inner_smul_right,inner_sub_right,ht]
  intro i
  simpa [z] using hmove i

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRealize
