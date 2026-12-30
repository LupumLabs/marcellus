import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Data

/-! # Sharp local growth from fixed rational Coulomb sites

An isolated order-k zero can split into exactly k² regular equilibria,
all in one plane, in a fixed spatial neighborhood. The sites stay fixed.
Only their signed strengths vary, polynomially in one real parameter.
The limiting grid after rescaling can be prescribed.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics LocalSlice.Sharp Filter Topology Polynomial

set_option autoImplicit false

/-- Prescribe the same k distinct rescaled coordinates on the two axes.
The unperturbed field has just one zero in the ball, of order k and with
no real zero direction in its leading field. In every smaller fixed ball
all sufficiently small positive parameters give the complete grid of
regular roots. No conclusion is made outside the ball. -/
theorem coulomb_sharp_grid {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (inj : Function.Injective a) :
    ∃ (p : Fin (4*k+4) → Space) (q : ℝ → Fin (4*k+4) → ℝ)
      (y : ℝ → Fin k × Fin k → Space) (H : Space → Space) (β δ : ℝ),
      Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧ (∀ i j, ∃ r : ℚ, p i j = (r : ℝ)) ∧
      (∀ i, q 0 i ≠ 0) ∧ (∀ s, ∑ i, q s i = 0) ∧ Continuous q ∧
      (∀ i, ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ ∀ s, q s i = Q.eval s) ∧
      Principal (field p (q 0)) 0 H k ∧ (∀ u, u ≠ 0 → H u ≠ 0) ∧ 0 < β ∧
      (∀ u v : ℝ, H !₂[u,0,v] = !₂[-(u^k),0,-(β*v^k)]) ∧
      0 < δ ∧ (∀ u ∈ Metric.ball (0 : Space) δ, Equilibrium p (q 0) u ↔ u = 0) ∧
      (∀ i, Tendsto (fun s => s⁻¹ • y s i) (𝓝[>] (0 : ℝ)) (𝓝 !₂[a i.1,0,a i.2])) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ i, 0 < q s i * q 0 i) ∧
        Exact p (q s) ε (y s) := by
  obtain ⟨P,β,deg,lead,pos,nz,roots,reg⟩ := regular_grid inj
  obtain ⟨R⟩ := rule k pos
  obtain ⟨principal,ne,eq,iso⟩ := R.principal hk (by omega) nz
  obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp iso
  obtain ⟨y,r,hr,lim,all⟩ := R.cluster deg lead nz
    (fun v hv => by obtain ⟨i,j,h⟩ := roots v hv; exact ⟨(i,j),h⟩)
    (grid_injective inj) (fun _ => rfl) (fun i => reg i.1 i.2)
  refine ⟨R.p, R.charge P, y, Rule.leading β k, β, min d r, R.inj, R.unit, R.rational,
    by rw [R.charge_zero lead]; exact R.nonzero, R.mass P, R.charge_continuous P,
    R.polynomial P, by rw [R.charge_zero lead]; exact principal, ne, pos, Rule.leading_flat β k,
    lt_min hd hr, ?_, lim, fun ε he le => ?_⟩
  · rw [R.charge_zero lead]
    intro u hu
    exact ⟨near (Metric.ball_subset_ball (min_le_left d r) hu), fun e => e.symm ▸ eq⟩
  · filter_upwards [all ε he (le.trans (min_le_right d r)), R.signs lead]
      with s ⟨hi,good,complete⟩ signs
    exact ⟨signs,hi,fun i => (good i).1,fun i => (good i).2.1,fun i => (good i).2.2,complete⟩

/-- Arbitrarily small nonzero changes in the strengths of a fixed
configuration realize the quadratic count in any sufficiently small
prescribed ball. Every equilibrium there is regular and coplanar. -/
theorem coulomb_sharp_local_cluster {k : ℕ} (hk : 0 < k) :
    ∃ (p : Fin (4*k+4) → Space) (q : Fin (4*k+4) → ℝ) (H : Space → Space) (δ : ℝ),
      Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧ (∀ i j, ∃ r : ℚ, p i j = (r : ℝ)) ∧
      (∀ i, q i ≠ 0) ∧ (∑ i, q i = 0) ∧ Principal (field p q) 0 H k ∧
      (∀ u, u ≠ 0 → H u ≠ 0) ∧ 0 < δ ∧
      (∀ u ∈ Metric.ball (0 : Space) δ, Equilibrium p q u ↔ u = 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ η : ℝ, 0 < η →
        ∃ q' : Fin (4*k+4) → ℝ, 0 < dist q' q ∧ dist q' q < η ∧
          (∀ i, 0 < q' i * q i) ∧ (∑ i, q' i = 0) ∧
          {u ∈ Metric.ball (0 : Space) ε | Equilibrium p q' u}.ncard = k^2 ∧
          ∃ y : Fin k × Fin k → Space, Exact p q' ε y := by
  let a (i : Fin k) := (i.val : ℝ) + 1
  have inj : Function.Injective a := fun _ _ e => Fin.ext (Nat.cast_injective (add_right_cancel e))
  obtain ⟨p,q,y,H,_,δ,hp,unit,rat,hq,mass,cont,_,principal,ne,_,_,pos,iso,lim,all⟩ :=
    coulomb_sharp_grid hk inj
  refine ⟨p,q 0,H,δ,hp,unit,rat,hq,mass 0,principal,ne,pos,iso,fun ε he le η hη => ?_⟩
  let j : Fin k × Fin k := (⟨0,hk⟩,⟨0,hk⟩)
  have nz : (!₂[a j.1,0,a j.2] : Space) ≠ 0 := by
    intro h
    simpa [a,j] using congrArg (fun u : Space => u 0) h
  have near : ∀ᶠ s in 𝓝[>] (0 : ℝ), q s ∈ Metric.ball (q 0) η :=
    (cont.continuousAt.eventually (Metric.ball_mem_nhds _ hη)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,⟨signs,grid⟩,close,move⟩ := ((all ε he le).and
    (near.and ((lim j).eventually_ne nz))).exists
  refine ⟨q s,dist_pos.mpr ?_,close,signs,mass s,grid.ncard,y s,grid⟩
  intro same
  have ht := (grid.regular j).1
  rw [same] at ht
  have hz := (iso _ (Metric.ball_subset_ball le (grid.near j))).mp ht
  exact move (by rw [hz, smul_zero])

end Max.Hypotheses.PolyMax
