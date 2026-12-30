import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSmooth
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinHill

/-! # One derivative box for every cluster and selected reversal

The scale of the transverse gap is paid for by the pair in the
cluster alone. Bounding the time derivative against that contribution
will keep both transverse eigenvalues away from zero along each path.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBox

open TwinJet TwinShape TwinLayout TwinModel ReplaySites Filter Topology Set TwinHill

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {g : Fin m} {j : Fin k} {r δ ε : ℝ}

def gap (k : ℕ) (g : Fin m) (u : ℝ) := 3*mass k g/radius u^5

structure Safe (g : Fin m) (j : Fin k) (x : TwinJet.Box) : Prop where
  left : 0 < 1+x.2.2
  near : Near g (atRow g x)
  smooth : ContDiffAt ℝ 2 (turn g j) x
  early : turn g j x < 1/2
  curved : rate (rate (turn g j)) x < 0
  slow : |rate (turn g j) x| < (label j-atRow g x)^2 * gap k g x.2.2

theorem around (g : Fin m) (j : Fin k) : ∀ᶠ x in 𝓝 (0,0,0), Safe g j x := by
  have st : ContinuousAt (atRow g) (0,0,0) := by unfold atRow location; fun_prop
  have l : ∀ᶠ x : TwinJet.Box in 𝓝 (0,0,0), 0 < 1+x.2.2 :=
    (show ContinuousAt (fun x : TwinJet.Box => 1+x.2.2) (0,0,0) by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have p : Near g (atRow g (0,0,0)) := by rw [position]; unfold Near; constructor <;> linarith
  have near : ∀ᶠ x in 𝓝 (0,0,0), Near g (atRow g x) :=
    st.eventually (Ioo_mem_nhds p.1 p.2)
  have sm := TwinSmooth.origin g j
  have a := sm.continuousAt.eventually (gt_mem_nhds
    (show turn g j (0,0,0) < 1/2 by rw [at_zero]; norm_num [level]))
  have b := (TwinJet.continuous sm).2.eventually (gt_mem_nhds
    (show rate (rate (turn g j)) (0,0,0) < 0 by
      rw [bend]
      exact neg_neg_of_pos (mul_pos (weight_pos g j) (by norm_num))))
  have e : ContinuousAt (fun x : TwinJet.Box =>
      (label j-atRow g x)^2 * gap k g x.2.2) (0,0,0) := by
    unfold atRow location gap radius
    fun_prop (disch := norm_num)
  have d := (TwinJet.continuous sm).1.abs.eventually_lt e (by
    rw [tangent,position,abs_zero]
    have h : 0 < label j-center g := by linarith [right j,nonpos g]
    have ph := pos k g
    unfold gap radius
    positivity)
  filter_upwards [l,near,sm.eventually (by simp),a,b,d] with x hl hn hs ha hb hd
  exact ⟨hl,hn,hs,ha,hb,hd⟩

def Uniform (m k : ℕ) (r : ℝ) : Prop :=
  ∀ (g : Fin m) (j : Fin k) (δ ε u : ℝ), |δ| ≤ r → |ε| ≤ r → u ∈ Icc (-r) r →
    Safe g j (δ,ε,u)

theorem uniform (m k : ℕ) : ∃ r > 0, Uniform m k r := by
  have all : ∀ᶠ x in 𝓝 (0,0,0), ∀ (g : Fin m) (j : Fin k), Safe g j x :=
    eventually_all.mpr fun g => eventually_all.mpr (around g)
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp all
  refine ⟨r,hr,fun g j δ ε u hd he hu => h (x := (δ,ε,u)) ?_ g j⟩
  simpa [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
    using And.intro (abs_le.mp hd) (And.intro (abs_le.mp he) hu)

theorem chart (p : Uniform m k r) (hd : |δ| ≤ r) (he : |ε| ≤ r)
    (g : Fin m) (j : Fin k) : Bend (slice (turn g j) δ ε) r := by
  have h := fun u hu => (p g j δ ε u hd he hu).smooth
  refine ⟨fun u hu => (both (h u hu)).1.continuousAt.continuousWithinAt,?_⟩
  have c : ContinuousOn (deriv (slice (turn g j) δ ε)) (Icc (-r) r) :=
    fun u hu => (both (h u hu)).2.continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) c
  rw [interior_Icc]
  intro u hu
  exact (p g j δ ε u hd he (Ioo_subset_Icc_self hu)).curved

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBox
