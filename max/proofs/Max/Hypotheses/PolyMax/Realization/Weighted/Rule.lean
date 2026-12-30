import Max.Hypotheses.PolyMax.Realization.Weighted
import Max.Hypotheses.PolyMax.Realization.Inversion.Sphere
import Max.Hypotheses.PolyMax.Realization.FourierMoments

/-! # A moving circle rule from alternating unit charges

The virtual strengths include the conformal factor of the inversion.
The physical strengths at the inverted sites are exactly the alternating
signs. The source rule may itself depend smoothly on the cluster scale.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted

open Inversion Modes EuclideanGeometry Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D L N : ℕ} {j : Fin 3} {a : ℝ}

def virtual (a : ℝ) (v : Fin (2*L) → Space) (i : Fin (2*L)) :=
  Fourier.sign i * hJ a (J a (v i))

private theorem hJ_inverted (ha : 0 < a) (h1 : a < 1) {v : Space} (unit : ‖v‖ = 1) :
    hJ a (J a v) = dist v (a • e) / radius a := by
  have ne : v ≠ a⁻¹ • e := by
    intro eq
    rw [eq, norm_axis (inv_pos.mpr ha)] at unit
    exact ((one_lt_inv₀ ha).mpr h1).ne' unit
  have hr := radius_pos ha h1
  have hd := dist_ne_zero.mpr ne
  calc
    _ = (hJ a v)⁻¹ := by
      rw [hJ, J, dist_inversion_center, hJ]
      field_simp
    _ = _ := by rw [← hK_eq_hJ ha unit, hK, inv_div]

theorem hJ_weight (ha : 0 < a) (h1 : a < 1) (j : Fin 3) {v : Space} (unit : ‖v‖ = 1) :
    hJ a (J a v) = weight a (coord 1 j v) := by
  rw [hJ_inverted ha h1 unit, weight, radius, ← Real.sqrt_sq (dist_nonneg (x := v) (y := a • e))]
  congr 2
  rw [dist_eq_norm, norm_sub_sq_real, unit, norm_axis ha, real_inner_smul_right]
  simp [e, coord, EuclideanSpace.inner_single_right]
  ring

theorem virtual_smooth (ha : 0 < a) (h1 : a < 1) {v : ℝ → Fin (2*L) → Space}
    (unit : ∀ s i, ‖v s i‖ = 1) (smooth : ContDiffAt ℝ 2 v 0) :
    ContDiffAt ℝ 2 (fun s => virtual a (v s)) 0 := by
  apply contDiffAt_pi.mpr
  intro i
  have ne : v 0 i ≠ a • e := by
    intro eq
    have hn := unit 0 i
    rw [eq, norm_axis ha] at hn
    exact h1.ne hn
  simp only [virtual, hJ_inverted ha h1 (unit _ _)]
  exact contDiffAt_const.mul ((((contDiffAt_apply ℝ Space i _).comp _ smooth).dist ℝ
    contDiffAt_const ne).div_const _)

private def target (D : ℕ) (j : Fin 3) (u : Fin N → Space) (w : Fin N → ℝ) : Data D :=
  data D (coord 1 j ∘ u) w

private theorem target_smooth {q : ℝ → Fin N → ℝ} (smooth : ContDiffAt ℝ 2 q 0)
    (D : ℕ) (j : Fin 3) (u : Fin N → Space) :
    ContDiffAt ℝ 2 (fun s => target D j u (q s)) 0 := by
  apply ContDiffAt.prodMk
  · exact ContDiffAt.sum fun i _ => (contDiffAt_apply ℝ ℝ i _).comp _ smooth
  · apply contDiffAt_pi.mpr
    intro m
    change ContDiffAt ℝ 2 (fun s => ∑ i, (q s i : ℂ) * coord 1 j (u i) ^ (m.val+1)) 0
    apply ContDiffAt.sum
    intro i _
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_apply ℝ ℝ i _).comp _ smooth)).mul contDiffAt_const

private theorem transfer (ha : 0 < a) (h1 : a < 1) (ne : (1:Fin 3) ≠ j)
    {u : Fin N → Space} (unit : ∀ i, ‖u i‖ = 1) (flat : ∀ i, OnPlane 1 j (u i))
    {p : Fin (2*L) → ℂ} (up : ∀ i, ‖p i‖ = 1) {w : Fin N → ℝ}
    (moments : data D p (charges a p) = target D j u w)
    (x : Space) (k : ℕ) (hk : k ≤ D) :
    ∑ i, virtual a (polar 1 j ∘ p) i * ⟪x,polar 1 j (p i)⟫^k =
      ∑ i, w i * ⟪x,u i⟫^k := by
  refine moments_of_fourier (p := polar 1 j ∘ p) (w := virtual a (polar 1 j ∘ p)) ne
    (fun i => polar_unit ne (up i)) (fun _ => polar_plane _ _ _) unit flat ?_ x k hk
  intro n hn
  have val (i) : virtual a (polar 1 j ∘ p) i = charges a p i := by
    rw [virtual, Function.comp_apply, hJ_weight ha h1 j (polar_unit ne (up i)), coord_polar ne]
    rfl
  simp only [val, Function.comp_apply, coord_polar ne]
  cases n with
  | zero =>
    have eq : (∑ i, charges a p i) = ∑ i, w i := congrArg Prod.fst moments
    simp only [pow_zero, mul_one, ← Complex.ofReal_sum, eq]
  | succ n => exact congrFun (congrArg Prod.snd moments) (⟨n,by omega⟩ : Fin D)

/-- A local moment inverse with an additional sitewise constraint. -/
def Realizable (D L : ℕ) (a : ℝ) (P : ℂ → Prop) : Prop :=
  ∃ p : Data D → Fin (2*L) → ℂ, (∀ z j, ‖p z j‖ = 1) ∧
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 2 p z ∧ Function.Injective (p z) ∧
      (∀ j, (p z j).im ≠ 0) ∧ (∀ j, P (p z j)) ∧
      (∑ j, Fourier.sign j * weight a (p z j)) = z.1 ∧
      ∀ m : Fin D, ∑ j, ((Fourier.sign j * weight a (p z j) : ℝ) : ℂ) *
        p z j ^ (m.val+1) = z.2 m

theorem realizable_zero (h : D+1 < L) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Realizable D L a (fun _ => True) := by
  filter_upwards [realize h] with a fitted
  obtain ⟨p,up,loc⟩ := fitted
  refine ⟨p,up,?_⟩
  filter_upwards [loc] with z h
  exact ⟨h.1,h.2.1,h.2.2.1,fun _ => trivial,h.2.2.2⟩

/-- Match a smoothly varying rule on a circle up to a common small
positive factor, retaining any additional geometric constraint. -/
theorem rule_of_realizable {P : ℂ → Prop} (ha : 0 < a) (h1 : a < 1)
    (fitted : Realizable D L a P) (ne : (1:Fin 3) ≠ j)
    {u : Fin N → Space} (unit : ∀ i, ‖u i‖ = 1) (flat : ∀ i, OnPlane 1 j (u i))
    {q : ℝ → Fin N → ℝ} (smooth : ContDiffAt ℝ 2 q 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ v : ℝ → Fin (2*L) → Space,
      (∀ s i, ‖v s i‖ = 1) ∧ (∀ s i, OnPlane 1 j (v s i)) ∧
      ContDiffAt ℝ 2 v 0 ∧ ContDiffAt ℝ 2 (fun s => virtual a (v s)) 0 ∧
      ∀ᶠ s in 𝓝 0, Function.Injective (v s) ∧ (∀ i, v s i j ≠ 0) ∧
        (∀ i, P (coord 1 j (v s i))) ∧
        ∀ x : Space, ∀ k ≤ D, ∑ i, virtual a (v s) i * ⟪x,v s i⟫^k =
          δ * ∑ i, q s i * ⟪x,u i⟫^k := by
  obtain ⟨p,up,loc⟩ := fitted
  let Z (δ s : ℝ) := target D j u (δ • q s)
  have near : Tendsto (fun δ => Z δ 0) (𝓝[>] 0) (𝓝 0) := by
    have c := ((target_smooth (q := fun δ : ℝ => δ • q 0) (by fun_prop) D j u).continuousAt)
    have zero : target D j u ((0:ℝ) • q 0) = 0 := by ext <;> simp [target, data]
    exact (show Tendsto (fun δ => Z δ 0) (𝓝 0) (𝓝 0) from by
      simpa only [zero] using c.tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨U,hU,openU,base⟩ := mem_nhds_iff.mp loc
  filter_upwards [near.eventually (openU.mem_nhds base)] with δ hd
  have cz : ContDiffAt ℝ 2 (Z δ) 0 :=
    target_smooth (q := fun s => δ • q s) ((contDiffAt_const (c := δ)).smul smooth) D j u
  let v (s : ℝ) := polar 1 j ∘ p (Z δ s)
  have uv (s i) : ‖v s i‖ = 1 := polar_unit ne (up _ _)
  have cv : ContDiffAt ℝ 2 v 0 := by
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiff_polar _ _).contDiffAt.comp _
      ((contDiffAt_apply ℝ ℂ i _).comp _ ((hU hd).1.comp _ cz))
  refine ⟨v, uv, fun _ _ => polar_plane _ _ _, cv, virtual_smooth ha h1 uv cv, ?_⟩
  filter_upwards [cz.continuousAt.eventually (openU.mem_nhds hd)] with s hs
  obtain ⟨_,inj,nz,good,mom,high⟩ := hU hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i k eq
    apply inj
    simpa only [v, Function.comp_apply, coord_polar ne] using congrArg (coord 1 j) eq
  · intro i
    simpa [v, polar, Ne.symm ne] using nz i
  · simpa only [v, Function.comp_apply, coord_polar ne] using good
  · intro x k hk
    have info : data D (p (Z δ s)) (charges a (p (Z δ s))) = Z δ s :=
      Prod.ext mom (funext high)
    have eq := transfer (show 0 < a from ha) h1 ne unit flat (up (Z δ s))
      (w := δ • q s) info x k hk
    simpa only [v, Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum] using eq

/-- Near zero, no extra geometric constraint is needed. -/
theorem rule (h : D+1 < L) (ne : (1:Fin 3) ≠ j)
    {u : Fin N → Space} (unit : ∀ i, ‖u i‖ = 1) (flat : ∀ i, OnPlane 1 j (u i))
    {q : ℝ → Fin N → ℝ} (smooth : ContDiffAt ℝ 2 q 0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ v : ℝ → Fin (2*L) → Space,
      (∀ s i, ‖v s i‖ = 1) ∧ (∀ s i, OnPlane 1 j (v s i)) ∧
      ContDiffAt ℝ 2 v 0 ∧ ContDiffAt ℝ 2 (fun s => virtual a (v s)) 0 ∧
      ∀ᶠ s in 𝓝 0, Function.Injective (v s) ∧ (∀ i, v s i j ≠ 0) ∧
        ∀ x : Space, ∀ k ≤ D, ∑ i, virtual a (v s) i * ⟪x,v s i⟫^k =
          δ * ∑ i, q s i * ⟪x,u i⟫^k := by
  filter_upwards [realizable_zero h, self_mem_nhdsWithin, eventually_lt_nhds (zero_lt_one' ℝ)
    |>.filter_mono nhdsWithin_le_nhds] with a fitted ha h1
  simpa only [show (∀ _ : Fin (2*L), True) ↔ True from iff_of_true (fun _ => trivial) trivial,
    true_and] using
    rule_of_realizable (show 0 < a from ha) h1 fitted ne unit flat smooth

end
end Max.Hypotheses.PolyMax.Realization.Weighted
