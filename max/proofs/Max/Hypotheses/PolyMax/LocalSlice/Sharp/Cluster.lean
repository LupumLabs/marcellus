import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Branch
import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Far

/-! # Exhaustion of a fixed neighborhood by regular branches -/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Filter Topology Polynomial

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ} {J : Type*}

namespace Rule

variable (R : Rule k n β) {P : ℝ[X]} {x : J → V}

private theorem bounded_exhaustion (deg : P.natDegree = k)
    (roots : ∀ v, model β P v = 0 → ∃ i, v = x i)
    {g : J → ℝ → V} (unique : ∀ i, ∀ᶠ z : ℝ × V in 𝓝 (0,x i),
      R.grad P z.1 z.2 = 0 → g i z.1 = z.2) (M : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v ∈ Metric.closedBall (0 : V) M, s ≠ 0 →
      field R.p (R.charge P s) (point s v) = 0 → ∃ i, g i s = v := by
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro v _
  have local_unique : ∀ᶠ z : ℝ × V in 𝓝 (0,v), R.grad P z.1 z.2 = 0 → ∃ i, g i z.1 = z.2 := by
    by_cases h : model β P v = 0
    · obtain ⟨i,rfl⟩ := roots v h
      exact (unique i).mono fun _ hg hz => ⟨i,hg hz⟩
    have ne : Function.uncurry (R.grad P) (0,v) ≠ 0 := by
      rw [Function.uncurry, R.grad_zero deg]
      exact h
    exact ((R.grad_smooth P v).continuousAt.eventually_ne ne).mono fun _ hn hz => (hn hz).elim
  filter_upwards [local_unique, R.compare P v] with z hu hc hs hz
  rw [hc hs, smul_eq_zero] at hz
  exact hu (pack.map_eq_zero_iff.mp (hz.resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hs))))

variable [Finite J]

theorem cluster (deg : P.natDegree = k) (lead : P.coeff k = 1)
    (nz : ∀ x, model β (X^k) x = 0 → x = 0)
    (roots : ∀ v, model β P v = 0 → ∃ i, v = x i) (inj : Function.Injective x)
    (flat : ∀ i, x i 1 = 0)
    (reg : ∀ i, model β P (x i) = 0 ∧ Function.Bijective (fderiv ℝ (model β P) (x i))) :
    ∃ (y : ℝ → J → Space) (δ : ℝ), 0 < δ ∧
      (∀ i, Tendsto (fun s => s⁻¹ • y s i) (𝓝[>] (0 : ℝ)) (𝓝 (pack (x i)))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ᶠ s in 𝓝[>] (0 : ℝ), Function.Injective (y s) ∧
        (∀ i, y s i ∈ Metric.ball (0 : Space) ε ∧ y s i 1 = 0 ∧
          Nondegenerate R.p (R.charge P s) (y s i)) ∧
        ∀ u ∈ Metric.ball (0 : Space) ε, Equilibrium R.p (R.charge P s) u → ∃ i, y s i = u := by
  choose g base cont unique good using fun i =>
    R.branch deg (flat i) (reg i).1 (reg i).2
  obtain ⟨δ,M,pos,bounded⟩ := R.bounded P lead nz
  have all := R.bounded_exhaustion deg roots unique M
  let y (s : ℝ) (i : J) := point s (g i s)
  have near (i) : Tendsto (fun s => (s,g i s)) (𝓝 (0 : ℝ)) (𝓝 (0,x i)) := by
    rw [← base]
    exact continuousAt_id.prodMk_nhds (cont i)
  have distinct := eventually_injective_family cont (by simpa only [base] using inj)
  refine ⟨y, δ, pos, fun i => ?_, fun ε he hd => ?_⟩
  · have h : Tendsto (fun s => pack (g i s)) (𝓝 (0 : ℝ)) (𝓝 (pack (x i))) := by
      rw [← base]
      exact pack.continuous.continuousAt.tendsto.comp (cont i).tendsto
    apply (h.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (inv_smul_smul₀ (show 0 < s from hs).ne' _).symm
  have close (i) : ∀ᶠ s in 𝓝 (0 : ℝ), y s i ∈ Metric.ball (0 : Space) ε :=
    ((point_tendsto _).comp (near i)).eventually (Metric.ball_mem_nhds _ he)
  filter_upwards [eventually_all.mpr good, (eventually_all.mpr close).filter_mono nhdsWithin_le_nhds,
    all.filter_mono nhdsWithin_le_nhds, distinct.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hg hb hu hi hs
  change 0 < s at hs
  refine ⟨(point_injective hs.ne').comp hi, fun i => ⟨hb i, ?_, (hg i).2⟩, fun u hm zero => ?_⟩
  · change s * g i s 1 = 0
    rw [(hg i).1, mul_zero]
  obtain ⟨v,hv,rfl⟩ := bounded s hs u (Metric.ball_subset_ball hd hm) zero.2
  obtain ⟨i,hi⟩ := hu v hv hs.ne' zero.2
  exact ⟨i,congrArg (point s) hi⟩

end Rule
end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
