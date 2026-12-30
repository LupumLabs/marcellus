import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixChart

/-! # Five ordered roots in one chart

The six tests use strict signs, so the conclusion persists on an
open set of unrestricted arrays. The five roots all belong to
the same physical configuration and are separated by their heights.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixCount

open Electrostatics BranchArcSystem BranchSixPattern BranchSixChart
open BranchCircleInverse BranchCirclePath BranchCircleCone BranchChart Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

variable {L : ℕ} {C : Model L} (D : Chart C)
  {h ρ : ℝ} {a : Data 6}

theorem five {f : ℝ → ℝ} (pos : 0<h) (ct : ContinuousOn f (Icc (-(3*h)) (3*h)))
    (sign : Pattern f h) :
    ∃ z : Fin 5 → ℝ, StrictMono z ∧ ∀ i, z i ∈ Icc (-(3*h)) (3*h) ∧ f (z i) = 0 := by
  obtain ⟨a,b,c,d,e,g⟩ := sign
  obtain ⟨s,hs,es⟩ := intermediate_value_Ioo (by linarith : -(3*h) ≤ -(2*h))
    (ct.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨a,b⟩
  obtain ⟨t,ht,et⟩ := intermediate_value_Ioo' (by linarith : -(2*h) ≤ -h)
    (ct.mono (Icc_subset_Icc (by linarith) (by linarith))) ⟨c,b⟩
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo (by linarith : -h ≤ h)
    (ct.mono (Icc_subset_Icc (by linarith) (by linarith))) ⟨c,d⟩
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' (by linarith : h ≤ 2*h)
    (ct.mono (Icc_subset_Icc (by linarith) (by linarith))) ⟨e,d⟩
  obtain ⟨w,hw,ew⟩ := intermediate_value_Ioo (by linarith : 2*h ≤ 3*h)
    (ct.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨e,g⟩
  let z : Fin 5 → ℝ := ![s,t,u,v,w]
  have inc : StrictMono z := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hs.2.trans ht.1
    · exact ht.2.trans hu.1
    · exact hu.2.trans hv.1
    exact hv.2.trans hw.1
  refine ⟨z,inc,fun i => ⟨⟨hs.1.le.trans (inc.monotone (Fin.zero_le i)),
    (inc.monotone (Fin.le_last i)).trans hw.2.le⟩,?_⟩⟩
  fin_cases i
  · exact es
  · exact et
  · exact eu
  · exact ev
  exact ew

theorem lower (pos : 0<h) (good : ∀ z ∈ Icc (-(3*h)) (3*h), Good D ρ a z)
    (sign : Pattern (fun z => response D (a,z)) h) :
    5 ≤ (roots a 0 ρ).encard := by
  have ct : ContinuousOn (fun z => response D (a,z)) (Icc (-(3*h)) (3*h)) := by
    intro z hz
    exact ((good _ hz).smooth.comp (f := fun t => (a,t))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨z,inc,eq⟩ := five pos ct sign
  let f := fun i => path D (a,z i)
  have hit (i) : f i ∈ roots a 0 ρ ∧ height 0 Z (f i) = z i :=
    (good _ (eq i).1).physical (eq i).2
  have inj : Function.Injective f :=
    fun i j he => inc.injective ((hit i).2.symm.trans ((congrArg _ he).trans (hit j).2))
  have maps : MapsTo f univ (roots a 0 ρ) := fun i _ => (hit i).1
  simpa using encard_le_encard_of_injOn maps inj.injOn

theorem persist (pos : 0<h) (good : ∀ z ∈ Icc (-(3*h)) (3*h), Good D ρ a z)
    (sign : Pattern (fun z => response D (a,z)) h) :
    ∀ᶠ b in 𝓝 a, Pattern (fun z => response D (b,z)) h := by
  have ct (z) (lo : -(3*h) ≤ z) (hi : z ≤ 3*h) :
      ContinuousAt (fun b => response D (b,z)) a :=
    (good z ⟨lo,hi⟩).smooth.comp (f := fun b => (b,z))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  obtain ⟨i,j,k,l,m,n⟩ := sign
  exact ((ct (-(3*h)) le_rfl (by linarith)).eventually (gt_mem_nhds i)).and
    (((ct (-(2*h)) (by linarith) (by linarith)).eventually (lt_mem_nhds j)).and
      (((ct (-h) (by linarith) (by linarith)).eventually (gt_mem_nhds k)).and
        (((ct h (by linarith) (by linarith)).eventually (lt_mem_nhds l)).and
          (((ct (2*h) (by linarith) (by linarith)).eventually (gt_mem_nhds m)).and
            ((ct (3*h) (by linarith) le_rfl).eventually (lt_mem_nhds n))))))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixCount
