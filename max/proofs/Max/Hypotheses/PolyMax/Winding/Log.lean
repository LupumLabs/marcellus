import Max.Hypotheses.PolyMax.Splitting.Winding

/-! # Local logarithms at finite punctures and at infinity

A single branch has to work on a whole punctured ball, or on the
complement of a compact set. Continuity at the puncture is unnecessary.
-/

namespace Max.Hypotheses.PolyMax.Winding

open Filter Topology Metric

set_option autoImplicit false
noncomputable section

def HasLog (l : Filter ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, ∀ᶠ z in l, ContinuousAt h z ∧ Complex.exp (h z) = f z

namespace HasLog

variable {l : Filter ℂ} {f g : ℂ → ℂ} {c : ℂ}

theorem congr (hf : HasLog l f) (eq : f =ᶠ[l] g) : HasLog l g := by
  obtain ⟨h, hh⟩ := hf
  refine ⟨h, ?_⟩
  filter_upwards [hh, eq] with z a b
  exact ⟨a.1,a.2.trans b⟩

theorem mul (hf : HasLog l f) (hg : HasLog l g) :
    HasLog l (fun z => f z * g z) := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨k, hk⟩ := hg
  refine ⟨fun z => h z + k z, ?_⟩
  filter_upwards [hh,hk] with z a b
  exact ⟨a.1.add b.1, by rw [Complex.exp_add, a.2, b.2]⟩

theorem div (hf : HasLog l f) (hg : HasLog l g) :
    HasLog l (fun z => f z / g z) := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨k, hk⟩ := hg
  refine ⟨fun z => h z - k z, ?_⟩
  filter_upwards [hh,hk] with z a b
  exact ⟨a.1.sub b.1, by rw [Complex.exp_sub, a.2, b.2]⟩

theorem of_slit (hc : c ≠ 0) (cont : ∀ᶠ z in l, ContinuousAt f z)
    (slit : ∀ᶠ z in l, f z / c ∈ Complex.slitPlane) : HasLog l f := by
  refine ⟨fun z => Complex.log c + Complex.log (f z / c), ?_⟩
  filter_upwards [cont,slit] with z h s
  refine ⟨continuousAt_const.add ((continuousAt_clog s).comp
    (f := fun z => f z / c) (h.div_const c)), ?_⟩
  rw [Complex.exp_add, Complex.exp_log hc, Complex.exp_log (Complex.slitPlane_ne_zero s)]
  exact mul_div_cancel₀ _ hc

theorem of_limit (hc : c ≠ 0) (cont : ∀ᶠ z in l, ContinuousAt f z)
    (lim : Tendsto f l (𝓝 c)) : HasLog l f := by
  apply of_slit hc cont
  exact (lim.div_const c).eventually (Complex.isOpen_slitPlane.eventually_mem
    (by rw [div_self hc]; exact Complex.one_mem_slitPlane))

theorem of_continuousAt {x : ℂ} (h : ContinuousAt f x) (nz : f x ≠ 0)
    (cont : ∀ᶠ z in 𝓝 x, ContinuousAt f z) : HasLog (𝓝[≠] x) f :=
  of_limit nz (cont.filter_mono nhdsWithin_le_nhds) (h.tendsto.mono_left nhdsWithin_le_nhds)

theorem ne_zero (hf : HasLog l f) : ∀ᶠ z in l, f z ≠ 0 := by
  obtain ⟨h, hh⟩ := hf
  filter_upwards [hh] with z a
  rw [← a.2]
  exact Complex.exp_ne_zero _

end HasLog

end
end Max.Hypotheses.PolyMax.Winding
