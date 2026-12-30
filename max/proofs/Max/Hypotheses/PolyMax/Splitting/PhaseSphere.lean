import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # A continuous logarithm on the two-sphere

Lift on each hemisphere, matching at one equatorial point. Uniqueness of the
lift on the connected equator gives a global phase.
-/

namespace Max.Hypotheses.PolyMax.Phase

open Filter Topology Metric Set
open scoped Real

set_option autoImplicit false
noncomputable section

private def cap (a : ℝ) (z : ℂ) : Space :=
  WithLp.toLp 2 ![z.re, z.im, a * Real.sqrt (1 - ‖z‖^2)]

private theorem cap_continuous (a : ℝ) : Continuous (cap a) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem cap_ne {a : ℝ} (ha : a ≠ 0) (z : ℂ) : cap a z ≠ 0 := by
  intro h
  have hz : z = 0 := by
    apply Complex.ext
    · exact congrArg (fun x : Space => x 0) h
    · exact congrArg (fun x : Space => x 1) h
  subst z
  have e : a * Real.sqrt (1 - ‖(0 : ℂ)‖^2) = 0 := congrArg (fun x : Space => x 2) h
  exact ha (by simpa using e)

private theorem cap_boundary {z : ℂ} (hz : z ∈ sphere 0 1) :
    cap 1 z = cap (-1) z := by simp [cap,mem_sphere_zero_iff_norm.mp hz]

private abbrev S := sphere (0 : Space) 1

private def flat (x : S) : ℂ := (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I

private theorem flat_continuous : Continuous flat := by
  unfold flat
  fun_prop

private theorem flat_sq (x : S) : 1 - ‖flat x‖^2 = x.val 2 ^ 2 := by
  have e := EuclideanSpace.real_norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property, Fin.sum_univ_three] at e
  simp [flat,Complex.sq_norm,Complex.normSq_apply]
  linarith

private theorem recover (x : S) (a : ℝ) (ha : a * |x.val 2| = x.val 2) :
    cap a (flat x) = x.val := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [cap,flat]
  · simp [cap,flat]
  · change a * Real.sqrt (1 - ‖flat x‖^2) = x.val 2
    rw [flat_sq, Real.sqrt_sq_eq_abs, ha]

private theorem log_cap {g : Space → ℂ} (cg : Continuous g) (ng : ∀ z, z ≠ 0 → g z ≠ 0)
    {a : ℝ} (ha : a ≠ 0) :
    ∃ l : ℂ → ℂ, Continuous l ∧ ∀ z, Complex.exp (l z) = g (cap a z) := by
  letI : ContractibleSpace (Set.univ : Set ℂ) :=
    (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
  have sc : IsSimplyConnected (Set.univ : Set ℂ) := by unfold IsSimplyConnected; infer_instance
  obtain ⟨l,cl,hl⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc isOpen_univ
    (cg.comp (cap_continuous a)).continuousOn (by
      rintro ⟨z,_,hz⟩
      exact ng _ (cap_ne ha z) hz)
  exact ⟨l,continuousOn_univ.mp cl, fun z => hl (mem_univ z)⟩

private theorem sphere_log {g : Space → ℂ} (cg : Continuous g) (ng : ∀ z, z ≠ 0 → g z ≠ 0) :
    ∃ l : S → ℂ, Continuous l ∧ ∀ z, Complex.exp (l z) = g z.val := by
  obtain ⟨l,cl,hl⟩ := log_cap cg ng (a := 1) one_ne_zero
  obtain ⟨r,cr,hr⟩ := log_cap cg ng (a := -1) (by norm_num)
  let m (z) := r z + (l 1 - r 1)
  have cm : Continuous m := cr.add continuous_const
  have hm (z) : Complex.exp (m z) = g (cap (-1) z) := by
    have one : (1 : ℂ) ∈ sphere 0 1 := by simp
    have nz := ng _ (cap_ne (a := -1) (by norm_num) 1)
    unfold m
    rw [Complex.exp_add, Complex.exp_sub, hl, hr, hr, cap_boundary one, div_self nz, mul_one]
  have agree : EqOn l m (sphere (0 : ℂ) 1) := by
    have con := isPreconnected_sphere (E := ℂ) (by simp [Complex.rank_real_complex]) 0 1
    refine Complex.isCoveringMap_exp.eqOn_of_comp_eqOn con cl.continuousOn cm.continuousOn
      (fun z hz => Subtype.ext ?_) (a := 1) (by simp) (by simp [m])
    change Complex.exp (l z) = Complex.exp (m z)
    rw [hl,hm,cap_boundary hz]
  refine ⟨fun x => if 0 ≤ x.val 2 then l (flat x) else m (flat x), ?_, fun x => ?_⟩
  · refine (cl.comp flat_continuous).if_le (cm.comp flat_continuous)
      continuous_const (by fun_prop) fun x hx => agree ?_
    apply mem_sphere_zero_iff_norm.mpr
    have h := flat_sq x
    rw [← hx] at h
    nlinarith [norm_nonneg (flat x)]
  · dsimp only
    split
    · next h => rw [hl,recover x 1 (by rw [one_mul,abs_of_nonneg h])]
    · next h => rw [hm,recover x (-1) (by rw [abs_of_neg (lt_of_not_ge h)]; ring)]

private theorem max_phase {g : Space → ℂ} (cg : Continuous g) (ng : ∀ z, z ≠ 0 → g z ≠ 0) :
    ∃ x : S, ∃ c : ℂ, c ≠ 0 ∧ (c * g x.val).im = 0 ∧
      ∀ᶠ y in 𝓝 x, (c * g y.val).im ≤ 0 := by
  obtain ⟨l,cl,hl⟩ := sphere_log cg ng
  have compact : IsCompact S := isCompact_sphere _ _
  have nonempty : S.Nonempty := by
    refine ⟨EuclideanSpace.single 0 1,mem_sphere_zero_iff_norm.mpr ?_⟩
    simp
  letI : Nonempty S := nonempty.to_subtype
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  obtain ⟨x,_,mx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := S))
    (Complex.continuous_im.comp cl).continuousOn
  refine ⟨x,Complex.exp (-l x),Complex.exp_ne_zero _,?_,?_⟩
  · rw [← hl, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, Complex.one_im]
  · have near : ∀ᶠ y in 𝓝 x, -π < (-l x + l y).im :=
      ((Complex.continuous_im.comp (continuous_const.add cl)).continuousAt).eventually
        (lt_mem_nhds (by simp [Real.pi_pos] : -π < (-l x + l x).im))
    filter_upwards [near] with y hy
    rw [← hl, ← Complex.exp_add, Complex.exp_im]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ hy.le
    rw [Complex.add_im, Complex.neg_im]
    have h : (l y).im ≤ (l x).im := mx (mem_univ y)
    linarith

/-- A nonvanishing homogeneous complex-valued function on punctured space
locally stays in a closed half-plane and touches its boundary. -/
theorem exists_halfplane {g : Space → ℂ} (cg : Continuous g) (ng : ∀ z, z ≠ 0 → g z ≠ 0)
    {k : ℕ} (hom : ∀ (r : ℝ) x, g (r • x) = r ^ k • g x) :
    ∃ x : Space, ∃ c : ℂ, c ≠ 0 ∧ (c * g x).im = 0 ∧
      ∀ᶠ y in 𝓝 x, (c * g y).im ≤ 0 := by
  obtain ⟨x,c,hc,h0,hm⟩ := max_phase cg ng
  refine ⟨x.val,c,hc,h0,?_⟩
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have pos : 0 < ‖x.val‖ := hx.symm ▸ zero_lt_one
  let n (y : Space) := ‖y‖⁻¹ • y
  have cn : ContinuousAt n x.val :=
    (continuousAt_id.norm.inv₀ pos.ne').smul continuousAt_id
  have tx : Tendsto n (𝓝 x.val) (𝓝 x.val) := by
    simpa only [show n x.val = x.val by simp [n,hx]] using cn.tendsto
  rw [nhds_subtype] at hm
  obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp hm
  filter_upwards [tx.eventually hu, continuous_norm.continuousAt.eventually (lt_mem_nhds pos)]
    with y hy hp
  have mem : n y ∈ S := mem_sphere_zero_iff_norm.mpr (by
    simp only [n, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne'])
  have h : (c * g (n y)).im ≤ 0 := sub (show (⟨n y,mem⟩ : S) ∈ Subtype.val ⁻¹' U from hy)
  rw [show n y = ‖y‖⁻¹ • y from rfl, hom, mul_smul_comm, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
  exact nonpos_of_mul_nonpos_right h (pow_pos (inv_pos.mpr hp) _)

end
end Max.Hypotheses.PolyMax.Phase
