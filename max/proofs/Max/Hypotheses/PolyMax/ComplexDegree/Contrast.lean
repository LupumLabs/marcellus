import Max.Hypotheses.PolyMax.ComplexDegree.SiteLower
import Max.Hypotheses.PolyMax.ComplexDegree.Grid
import Max.Hypotheses.PolyMax.Annulus.Dominant

/-! # Exponential simple fibers and linear physical counts at the same strengths -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics

variable {n B : ℕ} {p : Fin n → Space}

private theorem scale (hp : Function.Injective p) :
    ∃ M : ℝ, 4 ≤ M ∧ (n:ℝ) ≤ M ∧
      (∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) ∧
      (∀ i j, dist (p i) (p j) ≤ M) := by
  let f (ij : Fin n × Fin n) := max (dist (p ij.1) (p ij.2)) (4 / dist (p ij.1) (p ij.2))
  obtain ⟨R,hR⟩ := (Set.finite_range f).bddAbove
  have le (i j) : f (i,j) ≤ max (max 4 (n:ℝ)) R :=
    le_trans (hR (Set.mem_range_self _)) (le_max_right ..)
  refine ⟨max (max 4 (n:ℝ)) R,(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),
    ?_,fun i j => (le_max_left ..).trans (le i j)⟩
  intro i j ne
  exact (div_le_iff₀ (dist_pos.mpr (hp.ne ne))).mp ((le_max_right ..).trans (le i j))

private theorem initial (h : Bounded (Lift.system p) B) :
    ∃ q : Fin n → ℕ, (∀ i, 0 < q i) ∧ (fun i => (q i : ℂ)) ∈ h.good := by
  let f (k : ℕ) : ℂ := ↑(k+1)
  have inj : Function.Injective f := by
    intro i j e
    simpa [f] using e
  obtain ⟨a,ha,mem⟩ := product (S := fun _ => Set.range f) h
    (fun _ => Set.infinite_range_of_injective inj)
  choose m eq using mem
  refine ⟨fun i => m i + 1,fun _ => Nat.succ_pos _,?_⟩
  exact (funext eq).symm ▸ ha

/-- For arbitrary fixed distinct sites, positive integer strengths can
attain the maximal simple complex count while every real signing has
exactly n−1 equilibria. The dominant charge can be arbitrarily large. -/
theorem contrast (hp : Function.Injective p) (o : Fin n)
    (h : Bounded (Lift.system p) B) (L : ℕ) :
    ∃ q : Fin n → ℕ, L ≤ q o ∧ (∀ i, 0 < q i) ∧ (fun i => (q i : ℂ)) ∈ h.good ∧
      (n-1) * (4 * 2^(n-1)) ≤ (h.fiber (fun i => (q i : ℂ))).card ∧
      ∀ w : Fin n → ℝ, (∀ i, |w i| = q i) →
        {x | Equilibrium p w x}.encard = ((n-1:ℕ) : ℕ∞) ∧
        ∀ x, Equilibrium p w x → Nondegenerate p w x := by
  obtain ⟨M,big,size,sep,diam⟩ := scale hp
  obtain ⟨a,pos,ha⟩ := initial h
  have avoid : Tendsto (fun k : ℕ => (k:ℂ)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Nat.cast_injective (R := ℂ)).tendsto_cofinite
  have large : ∀ᶠ k : ℕ in atTop, ∀ i, M^24 * a i ≤ (k:ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨k,hk,pk,weak,good⟩ := ((eventually_ge_atTop L).and ((eventually_gt_atTop 0).and
    (large.and (avoid.eventually (update h ha o))))).exists
  let q := Function.update a o k
  have active (i) : 0 < q i := by
    by_cases e : i = o <;> simp [q,e,pk,pos]
  have peak : (fun i => (q i : ℂ)) ∈ h.good := by
    convert good using 1
    ext i : 1
    by_cases e : i = o <;> simp [q,e]
  refine ⟨q,by simpa [q] using hk,active,peak,site_lower hp h peak,?_⟩
  intro w hw
  have nz (i) : w i ≠ 0 := abs_pos.mp (by rw [hw]; exact_mod_cast active i)
  have dom : Dominant p w o M := by
    refine ⟨big,size,sep,diam,nz o,?_⟩
    intro i ne
    simpa only [hw,q,Function.update_self,Function.update_of_ne ne] using weak i
  exact ⟨by simpa [nz] using dominant_count dom,fun x hx => dominant_regular dom hx⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
