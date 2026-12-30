import Max.Hypotheses.PolyMax.ComplexDegree.Rational
import Max.Hypotheses.PolyMax.ComplexDegree.Scaling
import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Dense
import Max.Hypotheses.PolyMax.Challenge.Path.Ray

/-! # Simultaneous integer representatives of regular counts and full complex fibers -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open Gluing

variable {n k h : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem sites_near (p : Fin n → Space) :
    ∃ᶠ a in 𝓝 p, General a ∧ GeneralPosition a ∧
      ∃ (s : ℝ) (x : Fin n → Fin 3 → ℤ), 0 < s ∧ latticeSite ∘ x = s • a := by
  rw [← frequently_frequently_nhds]
  refine (ComplexDegree.near p).mono fun v hv => ?_
  refine ((GeneralPosition.frequently_rational v).and_eventually
    (open_general.mem_nhds hv)).mono ?_
  rintro a ⟨⟨gp,b,eb⟩,gen⟩
  obtain ⟨s,z,pos,eq⟩ := clear_denominators (Function.uncurry b)
  refine ⟨gen,gp,s,Function.curry z,Nat.cast_pos.mpr pos,?_⟩
  ext i j
  change (z (i,j) : ℝ) = (s:ℝ) * a i j
  rw [eq,Function.uncurry_apply_pair,eb]

private theorem strengths_near (gp : General p) (j : Fin n) (q : Fin n → ℝ) (h : ℕ) :
    ∃ᶠ w in 𝓝 q, DistinctSums h w ∧
      ∃ (t : ℝ) (u : Fin n → ℤ), 0 < t ∧ (fun i => (u i : ℝ)) = t • w ∧
        Full p (fun i => (u i : ℂ)) := by
  rw [← frequently_frequently_nhds]
  refine (DistinctSums.frequently_rational q h).mono ?_
  rintro r ⟨d,b,rfl⟩
  have keep : ∀ᶠ v in 𝓝 (fun i => (b i : ℝ)), DistinctSums h v := by
    exact eventually_injective_family
      (g := fun k : Fin n → Fin (h+1) => fun r : Fin n → ℝ => ∑ i, (k i).val * r i)
      (fun _ => by apply Continuous.continuousAt; fun_prop) d
  refine ((rational_near gp j b).and_eventually keep).mono ?_
  rintro w ⟨⟨full,v,rfl⟩,sums⟩
  obtain ⟨t,u,pos,eq⟩ := clear_denominators v
  refine ⟨sums,t,u,Nat.cast_pos.mpr pos,funext eq,?_⟩
  have e : (fun i => (u i : ℂ)) = ((t:ℝ):ℂ) • (fun i => ((v i:ℝ):ℂ)) := by
    funext i
    simpa using congrArg Complex.ofReal (eq i)
  rw [e]
  exact full.smul (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne'))

/-- The full complex degree can be imposed throughout any stable real count,
with arbitrary bounded integer relations excluded. -/
theorem certify (hn : 0 < n) (r : Path.RegularCount (p,q) k)
    (dip : ∑ i, q i • p i ≠ 0) (h : ℕ) :
    ∃ C : Certificate n k, Exact h C ∧ General (sites C) ∧
      Full (sites C) (fun i => (charges C i : ℂ)) := by
  have keep : ∀ᶠ z in 𝓝 (p,q), Path.RegularCount z k ∧
      ∑ i, z.2 i • z.1 i ≠ 0 :=
    r.near.and ((show Continuous (fun z : Path.P n => ∑ i, z.2 i • z.1 i) by fun_prop).continuousAt.eventually_ne dip)
  have first : Tendsto (fun a => (a,q)) (𝓝 p) (𝓝 (p,q)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  obtain ⟨a,⟨gen,gp,s,x,hs,ex⟩,near⟩ := ((sites_near p).and_eventually
    (first.eventually (eventually_eventually_nhds.mpr keep))).exists
  have full : General (latticeSite ∘ x) := ex.symm ▸ gen.smul hs.ne'
  have second : Tendsto (fun b => (a,b)) (𝓝 q) (𝓝 (a,q)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨b,⟨sums,t,u,ht,eu,generic⟩,ok,pair⟩ := ((strengths_near full ⟨0,hn⟩ q h).and_eventually
    (second.eventually near)).exists
  have pos := RegularPosition.of_regular ok.inj ok.active gp pair ok.reg
  have reg : RegularPosition (latticeSite ∘ x) (fun i => (u i : ℝ)) := by
    rw [ex,eu]; exact pos.smul hs ht
  have sum : DistinctSums h (fun i => (u i : ℝ)) := by rw [eu]; exact sums.smul ht.ne'
  have step : Path.RegularCount (latticeSite ∘ x,fun i => (u i : ℝ)) k := by
    rw [ex,eu]; exact ok.scale hs ht.ne'
  have card : {y | Equilibrium (latticeSite ∘ x) (fun i => (u i : ℝ)) y}.encard = k := by
    rw [show {y | Equilibrium (latticeSite ∘ x) (fun i => (u i : ℝ)) y} =
      equilibria (fun i => (u i : ℝ)) (latticeSite ∘ x) from Set.ext fun _ => mem_iff.symm]
    exact step.count
  obtain ⟨C,valid,ec,ew⟩ := certify_at hn reg sum step.mass
    (Set.encard_ne_top_iff.mp (by rw [card]; simp)) (by rw [ncard,card,ENat.toNat_coe])
  refine ⟨C,valid,?_,?_⟩
  · rwa [sites,ec]
  simpa only [sites,charges,ec,ew,Complex.ofReal_intCast] using generic

end
end Max.Hypotheses.PolyMax.Challenge.Sheets
