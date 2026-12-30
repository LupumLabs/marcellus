import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Basic

/-! # Projective limits of vector and scalar functions -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Escape

variable {ι E : Type} {u : Ultrafilter ι} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ProperSpace E]

/-- A nonzero vector along an ultrafilter can be normalized to
converge to a nonzero limit. -/
theorem direction {f : ι → E} (nz : ∀ᶠ t in u, f t ≠ 0) :
    ∃ (r : ι → ℂ) (x : E), x ≠ 0 ∧ Tendsto (fun t => r t • f t) u (𝓝 x) := by
  let r (t : ι) := (‖f t‖ : ℂ)⁻¹
  let g (t : ι) := r t • f t
  have unit : ∀ᶠ t in u, ‖g t‖ = 1 := by
    filter_upwards [nz] with t ht
    simp [g, r, norm_smul, ht]
  have sub : ((u.map g : Ultrafilter E) : Filter E) ≤ 𝓟 (Metric.closedBall 0 1) := by
    apply le_principal_iff.mpr
    change ∀ᶠ t in u, g t ∈ Metric.closedBall 0 1
    simpa [Metric.mem_closedBall] using unit.mono (fun _ h => h.le)
  obtain ⟨x,_,h⟩ := (isCompact_closedBall (0 : E) 1).ultrafilter_le_nhds (u.map g) sub
  have lim : Tendsto g u (𝓝 x) := h
  refine ⟨r,x,?_,lim⟩
  have sz : ‖x‖ = 1 := tendsto_nhds_unique lim.norm (tendsto_const_nhds.congr' (unit.mono fun _ h => h.symm))
  exact norm_ne_zero_iff.mp (sz.trans_ne one_ne_zero)

/-- Homogenization by one extra coordinate. -/
theorem compactify (u : Ultrafilter ι) (f : ι → E) :
    ∃ (r : ι → ℂ) (x : E) (d : ℂ), (x ≠ 0 ∨ d ≠ 0) ∧
      Tendsto (fun t => r t • f t) u (𝓝 x) ∧ Tendsto r u (𝓝 d) := by
  have nz : ∀ᶠ t in u, (f t,(1 : ℂ)) ≠ 0 := Eventually.of_forall fun _ => by simp
  obtain ⟨r,⟨x,d⟩,ne,lim⟩ := direction nz
  refine ⟨r,x,d,?_,lim.fst_nhds,?_⟩
  · contrapose! ne
    rw [ne.1,ne.2]
    rfl
  · simpa using lim.snd_nhds

omit [ProperSpace E] in
theorem rescale {r : ι → ℂ} {f : ι → E} {x : E} {d : ℂ}
    (lim : Tendsto (fun t => r t • f t) u (𝓝 x)) (hr : Tendsto r u (𝓝 d))
    (nz : d ≠ 0) : Tendsto f u (𝓝 (d⁻¹ • x)) := by
  apply ((hr.inv₀ nz).smul lim).congr'
  filter_upwards [hr.eventually_ne nz] with t ht
  exact inv_smul_smul₀ ht _

theorem power_limit {f : ι → ℂ} {a : ℂ} {k : ℕ} (pos : 0 < k)
    (lim : Tendsto (fun t => f t ^ k) u (𝓝 a)) :
    ∃ z : ℂ, Tendsto f u (𝓝 z) ∧ z^k = a := by
  obtain ⟨r,x,d,ne,scaled,hr⟩ := compactify u f
  have nz : d ≠ 0 := by
    intro zero
    have eq : x^k = d^k * a := by
      apply tendsto_nhds_unique (scaled.pow k)
      exact ((hr.pow k).mul lim).congr' (Eventually.of_forall fun t => (mul_pow _ _ _).symm)
    rw [zero,zero_pow pos.ne',zero_mul] at eq
    exact (ne.resolve_right (not_not.mpr zero)) (eq_zero_of_pow_eq_zero eq)
  have hf := rescale scaled hr nz
  exact ⟨_,hf,tendsto_nhds_unique (hf.pow k) lim⟩

end Escape

end
end Max.Hypotheses.PolyMax.ComplexDegree
