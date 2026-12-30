import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Scale

/-! # Stability of the equation after rescaling

For a moving observation in scaled coordinates, the field derivative,
its determinant and the sum of the weights converge to explicit model
values. A regular zero of the model therefore gives actual equilibria at
every sufficiently small positive scale with any prescribed open tests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Limit

open Electrostatics Challenge Filter Topology Offplane Scale
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}

abbrev near (z : Space) : Filter (ℝ × Space) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z

def linear (p : Fin n → Space) (q : Fin n → ℝ) (s : Space) :=
  fderiv ℝ (field p q) s

def slope (L : Space →L[ℝ] Space) (a : Space) (c : ℝ) (z : Space) :=
  L + fderiv ℝ (force a c) z

def weightSum (W : ℝ) (a : Space) (c : ℝ) (z : Space) := W + c / dist z a ^ 3

theorem positive (z : Space) : ∀ᶠ d in near z, 0 < d.1 :=
  tendsto_fst.eventually (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)

theorem location (s z : Space) :
    Tendsto (fun d => point s d.1 d.2) (near z) (𝓝 s) := by
  have h : Tendsto Prod.fst (near z) (𝓝 (0 : ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa [point] using! (h.smul tendsto_snd).const_add s

theorem regular (h : z ≠ a) (away : ∀ i, s ≠ p i) :
    ∀ᶠ d in near z, d.2 ≠ a ∧ ∀ i, point s d.1 d.2 ≠ p i :=
  (tendsto_snd.eventually (isOpen_ne.mem_nhds h)).and
    (eventually_all.mpr fun i => (location s z).eventually (isOpen_ne.mem_nhds (away i)))

theorem value (root : Equilibrium p q s) (z a : Space) (c : ℝ) :
    Tendsto (fun t => scaled p q s a c t z) (𝓝[>] 0)
      (𝓝 (model (linear p q s) a c z)) := by
  have l : HasDerivAt (fun t => point s t z) z 0 := by
    simpa [point] using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add s
  have d : DifferentiableAt ℝ (field p q) (point s 0 z) := by
    simpa [point] using (analyticAt_field root.1 q).differentiableAt
  have h := (d.hasFDerivAt.comp_hasDerivAt (0 : ℝ) l).tendsto_slope_zero_right
  simpa [scaled, point, model, linear, root.2, Function.comp_def] using!
    h.add_const (force a c z)

theorem deriv (ht : 0 < t) (h : z ≠ a) (away : ∀ i, point s t z ≠ p i)
    (q : Fin n → ℝ) (c : ℝ) :
    HasFDerivAt (scaled p q s a c t) (slope (linear p q (point s t z)) a c z) z :=
  (derivative ht.ne' (analyticAt_field away q).differentiableAt).add
    (force_smooth c h).differentiableAt.hasFDerivAt

theorem limits (h : z ≠ a) (away : ∀ i, s ≠ p i) (q : Fin n → ℝ) (c : ℝ) :
    Tendsto (fun d => fderiv ℝ (scaled p q s a c d.1) d.2) (near z)
      (𝓝 (slope (linear p q s) a c z)) := by
  have main := (analyticAt_field away q).fderiv.continuousAt.tendsto.comp (location s z)
  have atom := (force_smooth c h).fderiv.continuousAt.tendsto.comp
    (tendsto_snd : Tendsto Prod.snd (near z) _)
  apply (main.add atom).congr'
  filter_upwards [positive z, regular h away] with d ht hd
  exact (deriv ht hd.1 hd.2 q c).fderiv.symm

theorem det (h : z ≠ a) (away : ∀ i, s ≠ p i) (q : Fin n → ℝ) (c : ℝ) :
    Tendsto (fun d => (linear (Scale.insert p s a d.1) (load q c d.1)
      (point s d.1 d.2)).det) (near z) (𝓝 (slope (linear p q s) a c z).det) := by
  apply ((ContinuousLinearMap.continuous_det.tendsto _).comp (limits h away q c)).congr'
  filter_upwards [positive z, regular h away] with d ht hd
  exact congrArg ContinuousLinearMap.det (physical_deriv ht hd.1 hd.2 q c)

theorem weights (h : z ≠ a) (away : ∀ i, s ≠ p i) (q : Fin n → ℝ) (c : ℝ) :
    Tendsto (fun d => mass (Scale.insert p s a d.1) (load q c d.1)
      (point s d.1 d.2)) (near z) (𝓝 (weightSum (mass p q s) a c z)) := by
  have main : Tendsto (fun d => mass p q (point s d.1 d.2)) (near z) (𝓝 (mass p q s)) :=
    (Split.Stable.mass_cont q away).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (location s z))
  have atom : ContinuousAt (fun u => c / dist u a ^ 3) z := by
    fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr h))
  apply (main.add (atom.tendsto.comp tendsto_snd)).congr'
  exact (positive z).mono fun d ht => (mass_eq ht p q s a d.2 c).symm

theorem bijective {L : Space →L[ℝ] Space} (h : L.det ≠ 0) : Function.Bijective L := by
  have inj : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- The root need not be the only one. The extra condition may involve any of
the physical data at positive scale and any chosen neighborhood of the root. -/
theorem persist (root : Equilibrium p q s) (h : z ≠ a)
    (hit : model (linear p q s) a c z = 0)
    (nd : (slope (linear p q s) a c z).det ≠ 0)
    {P : ℝ → Space → Prop} (want : ∀ᶠ d in near z, P d.1 d.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w, P t w ∧
      Equilibrium (Scale.insert p s a t) (load q c t) (point s t w) := by
  have hv := value root z a c
  rw [hit] at hv
  have diff : ∀ᶠ d in near z, DifferentiableAt ℝ (scaled p q s a c d.1) d.2 := by
    filter_upwards [positive z, regular h root.1] with d ht hd
    exact (deriv ht hd.1 hd.2 q c).differentiableAt
  have test := (positive z).and ((regular h root.1).and want)
  filter_upwards [PlaneTarget.persists (F := scaled p q s a c)
    (P := fun t w => 0 < t ∧ (w ≠ a ∧ ∀ i, point s t w ≠ p i) ∧ P t w)
    (bijective nd)
    hv diff (limits h root.1 q c) test] with t good
  obtain ⟨w,⟨ht,⟨ha,hw⟩,ok⟩,zero⟩ := good
  refine ⟨w,ok,off ht ha hw,?_⟩
  rw [scaled_eq ht p q s a c] at zero
  exact (smul_eq_zero.mp zero).resolve_left (inv_ne_zero ht.ne')

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Limit
