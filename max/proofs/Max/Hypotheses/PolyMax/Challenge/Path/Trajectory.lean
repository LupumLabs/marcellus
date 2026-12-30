import Max.Hypotheses.PolyMax.Challenge.Path.Rational

/-! # One integer trajectory with a full-count certificate at every step -/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Set Filter Topology Realization Gluing

set_option autoImplicit false

variable {n k l : ℕ} {q : Fin n → ℝ} {a b : Fin n → Space} {K : ℕ → ℕ}

/-- Sites at integer time j are base + j times velocity. -/
structure Trajectory (n : ℕ) where
  base : Fin n → Fin 3 → ℤ
  velocity : Fin n → Fin 3 → ℤ
  weights : Fin n → ℤ

def progression (A B : Fin n → Fin 3 → ℤ) (j : ℕ) (i : Fin n) (u : Fin 3) : ℤ :=
  A i u + j * B i u

def Trajectory.sites (S : Trajectory n) (j : ℕ) (i : Fin n) (u : Fin 3) : ℤ :=
  progression S.base S.velocity j i u

def Trajectory.Certified (S : Trajectory n) (h : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, ∃ C : Certificate n (K j), Exact h C ∧ C.sites = S.sites j ∧ C.charges = S.weights

theorem Trajectory.Certified.visit {S : Trajectory n} {h : ℕ} (ok : S.Certified h K)
    (walk : Walk n k l K) {m : ℕ} (lo : l ≤ m) (hi : m ≤ k) (parity : (m+1)%2 = n%2) :
    ∃ j, ∃ C : Certificate n m, Exact h C ∧ C.sites = S.sites j ∧ C.charges = S.weights := by
  obtain ⟨j,rfl⟩ := walk.visit lo hi parity
  exact ⟨j,ok j⟩

theorem common_unit (ra : RationalSites a) (rb : RationalSites b) :
    ∃ (s : ℝ) (A B : Fin n → Fin 3 → ℤ), 0 < s ∧
      latticeSite ∘ B = s • b ∧
      ∀ j : ℕ, latticeSite ∘ progression A B j = s • (a + (j:ℝ) • b) := by
  obtain ⟨u,hu⟩ := ra
  obtain ⟨v,hv⟩ := rb
  let f (e : Bool × Fin n × Fin 3) := if e.1 then u e.2.1 e.2.2 else v e.2.1 e.2.2
  obtain ⟨s,z,pos,eq⟩ := clear_denominators f
  refine ⟨s,fun i r => z (true,i,r),fun i r => z (false,i,r),Nat.cast_pos.mpr pos,?_,fun j => ?_⟩
  · ext i r
    change (z (false,i,r) : ℝ) = (s:ℝ) * b i r
    rw [eq]
    simp [f,hv]
  ext i r
  change ((z (true,i,r) + (j:ℤ)*z (false,i,r) : ℤ) : ℝ) =
    (s:ℝ) * (a i r + (j:ℝ)*b i r)
  push_cast
  rw [eq,eq]
  simp only [f,ite_true,Bool.false_eq_true,ite_false,hu,hv]
  ring

private theorem at_step {h : ℕ} {x : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
    (gp : RegularPosition (latticeSite ∘ x) (fun i => (u i : ℝ)))
    (sums : DistinctSums h (fun i => (u i : ℝ)))
    (step : RegularCount (latticeSite ∘ x,fun i => (u i : ℝ)) k) :
    ∃ C : Certificate n k, Exact h C ∧ C.sites = x ∧ C.charges = u := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => step.mass (by subst n; simp)
  have card : {y | Equilibrium (latticeSite ∘ x) (fun i => (u i : ℝ)) y}.encard = k := by
    rw [show {y | Equilibrium (latticeSite ∘ x) (fun i => (u i : ℝ)) y} =
      equilibria (fun i => (u i : ℝ)) (latticeSite ∘ x) from Set.ext fun _ => mem_iff.symm]
    exact step.count
  exact certify_at hn gp sums step.mass (Set.encard_ne_top_iff.mp (by rw [card]; simp))
    (by rw [ncard,card,ENat.toNat_coe])

/-- The charge scale is specified by the caller. In particular one can
leave the integer strengths unchanged. -/
theorem Ray.integer_at {h : ℕ} (r : Ray q a b K l) (sums : DistinctSums h q)
    {u : Fin n → ℤ} {t : ℝ} (pos : 0 < t) (weight : (fun i => (u i : ℝ)) = t • q) :
    ∃ S : Trajectory n, S.weights = u ∧ S.Certified h K := by
  obtain ⟨p,v,g,rp,rv,_,gp⟩ := r.rational_sites
  obtain ⟨s,A,B,hs,_,eq⟩ := common_unit rp rv
  refine ⟨⟨A,B,u⟩,rfl,fun j => at_step (x := progression A B j) ?_ ?_ ?_⟩
  · rw [eq,weight]
    exact (gp j).smul hs pos
  · rw [weight]
    exact sums.smul pos.ne'
  · rw [eq,weight]
    exact (g.samples j).scale hs pos.ne'

theorem Ray.integer (r : Ray q a b K l) (h : ℕ) :
    ∃ S : Trajectory n, S.Certified h K ∧ (∀ i, 0 < q i * (S.weights i : ℝ)) ∧
      0 < (∑ i, q i) * (∑ i, (S.weights i : ℝ)) := by
  have sign : ∀ᶠ w in 𝓝 q, ∀ i, 0 < q i * w i := eventually_all.mpr fun i =>
    (continuous_const.mul (continuous_apply i)).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr (r.limit.active i)))
  have mass : ∀ᶠ w in 𝓝 q, 0 < (∑ i, q i) * (∑ i, w i) :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr r.limit.mass))
  obtain ⟨w,⟨run,dist,u,eq⟩,sg,net⟩ := ((r.rational_charges h).and_eventually (sign.and mass)).exists
  obtain ⟨t,z,ht,hz⟩ := clear_denominators u
  have pos : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have same : (fun i => (z i : ℝ)) = (t:ℝ) • w := by
    rw [← eq]
    exact funext hz
  obtain ⟨S,hw,ok⟩ := run.integer_at dist pos same
  refine ⟨S,ok,fun i => ?_,?_⟩
  · rw [hw,congrFun same i,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    exact mul_pos pos (sg i)
  · rw [hw,same]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    rw [mul_left_comm]
    exact mul_pos pos net

end Max.Hypotheses.PolyMax.Challenge.Path
