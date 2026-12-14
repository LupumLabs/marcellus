import Navier.Stokes3Analytic.Mild
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Tannery

/-! Local mild solution on a closed interval by Banach's fixed point theorem.

The Duhamel term is bilinear at the level of coefficient paths, which yields the Lipschitz
constant `2 M J`. The forcing integral and the free heat evolution are continuous paths in the
scaled representation. The mild map is a strict contraction of the closed ball of radius `M`
in `C([0, δ], Seq)` cut out by the class predicates. Uniqueness holds in the ball by the
contraction, and among all continuous mild solutions by restarting the contraction estimate on
short intervals. -/

namespace Navier.Stokes3Analytic.Local

open Set MeasureTheory Filter Topology Bilinear Mild

/-! ### Coefficient algebra -/

theorem normRho_sub_le {ρ : ℝ} {L : Lengths} {z w : Coeff} (hz : InX ρ L z) (hw : InX ρ L w) :
    normRho ρ L (z - w) ≤ normRho ρ L z + normRho ρ L w := by
  rw [normRho, normRho, normRho, ← Summable.tsum_add hz hw]
  refine Summable.tsum_le_tsum (fun l => ?_) (hz.sub hw) (Summable.add hz hw)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos ρ L l).le

theorem normRho_sub_comm (ρ : ℝ) (L : Lengths) (z w : Coeff) :
    normRho ρ L (z - w) = normRho ρ L (w - z) := by
  simp only [normRho, Pi.sub_apply, norm_sub_rev]

theorem normRho_zero (ρ : ℝ) (L : Lengths) : normRho ρ L 0 = 0 := by simp [normRho]

theorem ofSeq_sub (ρ : ℝ) (L : Lengths) (y y' : Seq) :
    ofSeq ρ L (y - y') = ofSeq ρ L y - ofSeq ρ L y' := by
  funext l
  simp [ofSeq, smul_sub]

theorem ofSeq_add (ρ : ℝ) (L : Lengths) (y y' : Seq) :
    ofSeq ρ L (y + y') = ofSeq ρ L y + ofSeq ρ L y' := by
  funext l
  simp [ofSeq, smul_add]

theorem normRho_ofSeq (ρ : ℝ) (L : Lengths) (y : Seq) : normRho ρ L (ofSeq ρ L y) = ‖y‖ := by
  rw [← norm_toSeq (inX_ofSeq ρ L y), toSeq_ofSeq]

theorem IsReal.add {a b : Coeff} (ha : IsReal a) (hb : IsReal b) : IsReal (a + b) := fun l i => by
  simp only [Pi.add_apply, PiLp.add_apply, ha l i, hb l i, map_add]

theorem IsReal.sub {a b : Coeff} (ha : IsReal a) (hb : IsReal b) : IsReal (a - b) := fun l i => by
  simp only [Pi.sub_apply, PiLp.sub_apply, ha l i, hb l i, map_sub]

theorem MeanZero.add {a b : Coeff} (ha : MeanZero a) (hb : MeanZero b) : MeanZero (a + b) := by
  simp only [MeanZero, Pi.add_apply, show a 0 = 0 from ha, show b 0 = 0 from hb, add_zero]

theorem MeanZero.sub {a b : Coeff} (ha : MeanZero a) (hb : MeanZero b) : MeanZero (a - b) := by
  simp only [MeanZero, Pi.sub_apply, show a 0 = 0 from ha, show b 0 = 0 from hb, sub_zero]

theorem Solenoidal.add {L : Lengths} {a b : Coeff} (ha : Solenoidal L a)
    (hb : Solenoidal L b) : Solenoidal L (a + b) := fun l => by
  simp only [Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib, ha l, hb l, add_zero]

/-! ### Bilinearity of `B` and of the Duhamel term -/

theorem term_sub_left (L : Lengths) (a a' b : Coeff) (l m : Mode) :
    term L a b l m - term L a' b l m = term L (a - a') b l m := by
  simp only [term, Pi.sub_apply, dot_sub, sub_smul, smul_sub]

theorem term_sub_right (L : Lengths) (a b b' : Coeff) (l m : Mode) :
    term L a b l m - term L a b' l m = term L a (b - b') l m := by
  simp only [term, Pi.sub_apply, smul_sub]

theorem summable_term {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a b : Coeff}
    (sa : Solenoidal L a) (fa : InX ρ L a) (fb : InX ρ L b) (l : Mode) :
    Summable fun m => term L a b l m :=
  (norm_B_le_output sa b l (shift_sum_le radius fa fb l).1).1.of_norm

/-- Additivity of `B` in its first argument, coefficientwise. -/
theorem B_sub_left {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a a' b : Coeff}
    (sa : Solenoidal L a) (sa' : Solenoidal L a') (fa : InX ρ L a) (fa' : InX ρ L a')
    (fb : InX ρ L b) (l : Mode) : B L a b l - B L a' b l = B L (a - a') b l := by
  rw [B, B, ← leray_sub, convolve, convolve, ← Summable.tsum_sub (summable_term radius sa fa fb l)
    (summable_term radius sa' fa' fb l)]
  exact congrArg (leray L l) (tsum_congr fun m => term_sub_left L a a' b l m)

/-- Additivity of `B` in its second argument, coefficientwise. -/
theorem B_sub_right {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a b b' : Coeff}
    (sa : Solenoidal L a) (fa : InX ρ L a) (fb : InX ρ L b) (fb' : InX ρ L b') (l : Mode) :
    B L a b l - B L a b' l = B L a (b - b') l := by
  rw [B, B, ← leray_sub, convolve, convolve, ← Summable.tsum_sub (summable_term radius sa fa fb l)
    (summable_term radius sa fa fb' l)]
  exact congrArg (leray L l) (tsum_congr fun m => term_sub_right L a b b' l m)

/-- `B a b - B a' b' = B (a - a') b + B a' (b - b')`, coefficientwise. -/
theorem B_split {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a a' b b' : Coeff}
    (sa : Solenoidal L a) (sa' : Solenoidal L a') (fa : InX ρ L a) (fa' : InX ρ L a')
    (fb : InX ρ L b) (fb' : InX ρ L b') (l : Mode) :
    B L a b l - B L a' b' l = B L (a - a') b l + B L a' (b - b') l := by
  rw [← B_sub_left radius sa sa' fa fa' fb, ← B_sub_right radius sa' fa' fb fb']
  abel

theorem PathIn.sub {ρ δ : ℝ} {L : Lengths} {a a' : ℝ → Coeff} (pa : PathIn ρ L δ a)
    (pa' : PathIn ρ L δ a') : PathIn ρ L δ (a - a') := by
  obtain ⟨y, cy, ey⟩ := pa
  obtain ⟨y', cy', ey'⟩ := pa'
  exact ⟨y - y', cy.sub cy', fun s hs => by rw [Pi.sub_apply, Pi.sub_apply, ofSeq_sub, ey s hs,
    ey' s hs]⟩

theorem PathIn.add {ρ δ : ℝ} {L : Lengths} {a a' : ℝ → Coeff} (pa : PathIn ρ L δ a)
    (pa' : PathIn ρ L δ a') : PathIn ρ L δ (a + a') := by
  obtain ⟨y, cy, ey⟩ := pa
  obtain ⟨y', cy', ey'⟩ := pa'
  exact ⟨y + y', cy.add cy', fun s hs => by rw [Pi.add_apply, Pi.add_apply, ofSeq_add, ey s hs,
    ey' s hs]⟩

theorem PathIn.mono {ρ δ δ' : ℝ} {L : Lengths} {a : ℝ → Coeff} (pa : PathIn ρ L δ a)
    (order : δ' ≤ δ) : PathIn ρ L δ' a := by
  obtain ⟨y, cy, ey⟩ := pa
  exact ⟨y, cy.mono (Icc_subset_Icc le_rfl order), fun s hs => ey s ⟨hs.1, hs.2.trans order⟩⟩

/-- Admissibility of the left difference path `(a - a', b)`. -/
theorem Admissible.subLeft {ρ δ A Bb A' Bb' : ℝ} {L : Lengths} {a b a' b' : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (adm' : Admissible ρ L δ A' Bb' a' b') :
    Admissible ρ L δ (A + A') Bb (a - a') b where
  radius := adm.radius
  path_a := PathIn.sub adm.path_a adm'.path_a
  path_b := adm.path_b
  solenoidal s hs := Mild.Solenoidal.sub (adm.solenoidal s hs) (adm'.solenoidal s hs)
  bound_a s hs := (normRho_sub_le (adm.inX_a hs) (adm'.inX_a hs)).trans
    (add_le_add (adm.bound_a s hs) (adm'.bound_a s hs))
  bound_b := adm.bound_b

/-- Admissibility of the right difference path `(a', b - b')`. -/
theorem Admissible.subRight {ρ δ A Bb A' Bb' : ℝ} {L : Lengths} {a b a' b' : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (adm' : Admissible ρ L δ A' Bb' a' b') :
    Admissible ρ L δ A' (Bb + Bb') a' (b - b') where
  radius := adm.radius
  path_a := adm'.path_a
  path_b := PathIn.sub adm.path_b adm'.path_b
  solenoidal := adm'.solenoidal
  bound_a := adm'.bound_a
  bound_b s hs := (normRho_sub_le (adm.inX_b hs) (adm'.inX_b hs)).trans
    (add_le_add (adm.bound_b s hs) (adm'.bound_b s hs))

/-- Duhamel-level bilinearity:
`D(a, b) - D(a', b') = D(a - a', b) + D(a', b - b')` on `[0, δ]`. -/
theorem duhamel_sub {nu ρ δ A Bb A' Bb' : ℝ} {L : Lengths} {a b a' b' : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (adm' : Admissible ρ L δ A' Bb' a' b') (viscous : 0 < nu)
    {t : ℝ} (ht : t ∈ Icc 0 δ) :
    duhamel nu L a b t - duhamel nu L a' b' t =
      duhamel nu L (a - a') b t + duhamel nu L a' (b - b') t := by
  funext l
  change duhamel nu L a b t l - duhamel nu L a' b' t l =
    duhamel nu L (a - a') b t l + duhamel nu L a' (b - b') t l
  unfold duhamel
  rw [← intervalIntegral.integral_sub (adm.intervalIntegrable_duhamel viscous ht l)
      (adm'.intervalIntegrable_duhamel viscous ht l),
    ← intervalIntegral.integral_add ((Admissible.subLeft adm adm').intervalIntegrable_duhamel viscous ht l)
      ((Admissible.subRight adm adm').intervalIntegrable_duhamel viscous ht l)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
  rw [← smul_sub, ← smul_add, B_split adm.radius (adm.solenoidal s hs') (adm'.solenoidal s hs')
    (adm.inX_a hs') (adm'.inX_a hs') (adm.inX_b hs') (adm'.inX_b hs') l]
  rfl

/-- The Lipschitz bound of the Duhamel map: if `w`, `z` are bounded by `M` and
`normRho (w s - z s) ≤ D` on `[0, δ]`, then
`normRho (D(w, w) t - D(z, z) t) ≤ 2 M J_δ D`. -/
theorem duhamel_lipschitz {nu ρ δ M D : ℝ} {L : Lengths} {w z : ℝ → Coeff}
    (viscous : 0 < nu) (adm_w : Admissible ρ L δ M M w w) (adm_z : Admissible ρ L δ M M z z)
    (close : ∀ s ∈ Icc 0 δ, normRho ρ L (w s - z s) ≤ D) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    normRho ρ L (duhamel nu L w w t - duhamel nu L z z t) ≤ 2 * M * J nu δ * D := by
  have left : Admissible ρ L δ D M (w - z) w :=
    { Admissible.subLeft adm_w adm_z with bound_a := close }
  have right : Admissible ρ L δ M D z (w - z) :=
    { Admissible.subRight adm_w adm_z with bound_b := close }
  rw [duhamel_sub adm_w adm_z viscous ht]
  refine (normRho_add_le (left.duhamel_bound viscous ht).1
    (right.duhamel_bound viscous ht).1).trans ?_
  have := add_le_add (left.duhamel_bound_J viscous ht) (right.duhamel_bound_J viscous ht)
  linarith

/-! ### Lifting coefficient fields to `Seq` -/

/-- The scaled representation of a coefficient field, `0` outside the class. -/
noncomputable def lift (ρ : ℝ) (L : Lengths) (z : Coeff) : Seq := by
  classical exact if h : InX ρ L z then toSeq ρ L z h else 0

theorem lift_eq {ρ : ℝ} {L : Lengths} {z : Coeff} (h : InX ρ L z) :
    lift ρ L z = toSeq ρ L z h := by
  classical exact dif_pos h

theorem lift_ofSeq (ρ : ℝ) (L : Lengths) (y : Seq) : lift ρ L (ofSeq ρ L y) = y := by
  rw [lift_eq (inX_ofSeq ρ L y), toSeq_ofSeq]

theorem ofSeq_lift {ρ : ℝ} {L : Lengths} {z : Coeff} (h : InX ρ L z) :
    ofSeq ρ L (lift ρ L z) = z := by
  rw [lift_eq h, ofSeq_scale]

theorem dist_lift {ρ : ℝ} {L : Lengths} {z w : Coeff} (hz : InX ρ L z) (hw : InX ρ L w) :
    dist (lift ρ L z) (lift ρ L w) = normRho ρ L (z - w) := by
  rw [lift_eq hz, lift_eq hw, dist_toSeq]

theorem norm_lift {ρ : ℝ} {L : Lengths} {z : Coeff} (h : InX ρ L z) :
    ‖lift ρ L z‖ = normRho ρ L z := by
  rw [lift_eq h, norm_toSeq]

theorem lift_mem_classSet {ρ : ℝ} {L : Lengths} {z : Coeff} (h : InX ρ L z) (real : IsReal z)
    (mean : MeanZero z) (solenoidal : Solenoidal L z) : lift ρ L z ∈ classSet L := by
  rw [lift_eq h]
  exact ⟨(isReal_scale_iff ρ L z).mpr real, (meanZero_scale_iff ρ L z).mpr mean,
    (solenoidal_scale_iff ρ L z).mpr solenoidal⟩

/-- A path is continuous exactly through its lift. -/
theorem pathIn_of_lift {ρ δ : ℝ} {L : Lengths} {c : ℝ → Coeff}
    (member : ∀ t ∈ Icc 0 δ, InX ρ L (c t))
    (cont : ContinuousOn (fun t => lift ρ L (c t)) (Icc 0 δ)) : PathIn ρ L δ c :=
  ⟨_, cont, fun t ht => (ofSeq_lift (member t ht)).symm⟩

theorem PathIn.continuousOn_lift {ρ δ : ℝ} {L : Lengths} {c : ℝ → Coeff}
    (pc : PathIn ρ L δ c) : ContinuousOn (fun t => lift ρ L (c t)) (Icc 0 δ) := by
  obtain ⟨y, cy, ey⟩ := pc
  exact cy.congr fun t ht => by rw [ey t ht, lift_ofSeq]

theorem PathIn.continuousOn_coeff {ρ δ : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (pg : PathIn ρ L δ g) (l : Mode) : ContinuousOn (fun s => g s l) (Icc 0 δ) := by
  obtain ⟨y, cy, ey⟩ := pg
  have : ContinuousOn (fun s => ofSeq ρ L (y s) l) (Icc 0 δ) :=
    (continuous_const.smul
      (lp.evalCLM ℂ (fun _ : Mode => EuclideanSpace ℂ (Fin 3)) 1 l).continuous).comp_continuousOn cy
  exact this.congr fun s hs => by rw [ey s hs]

/-! ### Weighted bounds for coefficientwise integrals -/

theorem inX_of_norm_le {ρ : ℝ} {L : Lengths} {v z : Coeff} (fz : InX ρ L z)
    (le : ∀ l, ‖v l‖ ≤ ‖z l‖) : InX ρ L v ∧ normRho ρ L v ≤ normRho ρ L z := by
  have term : ∀ l, weight ρ L l * ‖v l‖ ≤ weight ρ L l * ‖z l‖ := fun l =>
    mul_le_mul_of_nonneg_left (le l) (weight_pos ρ L l).le
  have member : InX ρ L v := fz.of_nonneg_of_le (term_nonneg ρ L v) term
  exact ⟨member, Summable.tsum_le_tsum term member fz⟩

theorem norm_heat_smul_le {nu τ : ℝ} (viscous : 0 ≤ nu) (time : 0 ≤ τ) (L : Lengths) (l : Mode)
    (v : EuclideanSpace ℂ (Fin 3)) : ‖(heat nu τ L l : ℂ) • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos nu τ L l).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (heat_le_one viscous time L l)

/-- If the weighted norm of the integrand is at most `K` on `[α, β]`, the coefficientwise
integral has weighted norm at most `(β - α) K`. Partial sums commute with the integral. -/
theorem weighted_integral_le {ρ : ℝ} {L : Lengths} {α β K : ℝ} (order : α ≤ β)
    {f : Mode → ℝ → EuclideanSpace ℂ (Fin 3)} (cont : ∀ l, ContinuousOn (f l) (Icc α β))
    (bound : ∀ s ∈ Icc α β, InX ρ L (fun l => f l s) ∧ normRho ρ L (fun l => f l s) ≤ K) :
    InX ρ L (fun l => ∫ s in α..β, f l s) ∧
      normRho ρ L (fun l => ∫ s in α..β, f l s) ≤ (β - α) * K := by
  set F : Mode → ℝ → ℝ := fun l s => weight ρ L l * ‖f l s‖ with F_def
  have F_nonneg : ∀ l s, 0 ≤ F l s := fun l s =>
    mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)
  have Fcont : ∀ l, ContinuousOn (F l) (Icc α β) := fun l => continuousOn_const.mul (cont l).norm
  have Fint : ∀ l, IntervalIntegrable (F l) volume α β := fun l => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le order]
    exact Fcont l
  have norm_le : ∀ l, weight ρ L l * ‖∫ s in α..β, f l s‖ ≤ ∫ s in α..β, F l s := fun l => by
    rw [F_def, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm order)
      (weight_pos ρ L l).le
  have finite : ∀ S : Finset Mode, ∑ l ∈ S, ∫ s in α..β, F l s ≤ (β - α) * K := fun S => by
    rw [← intervalIntegral.integral_finsetSum fun l _ => Fint l]
    have constant : ∫ _ in α..β, K = (β - α) * K := by simp
    rw [← constant]
    refine intervalIntegral.integral_mono_on order ?_ intervalIntegrable_const fun s hs => ?_
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le order]
      exact continuousOn_finsetSum S fun l _ => Fcont l
    · exact (((bound s hs).1.sum_le_tsum S fun l _ => F_nonneg l s)).trans (bound s hs).2
  have integral_nonneg : 0 ≤ fun l => ∫ s in α..β, F l s := fun l =>
    intervalIntegral.integral_nonneg order fun s _ => F_nonneg l s
  have summable := summable_of_sum_le integral_nonneg finite
  have total := Real.tsum_le_of_sum_le integral_nonneg finite
  have member : InX ρ L (fun l => ∫ s in α..β, f l s) :=
    summable.of_nonneg_of_le (fun l => mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)) norm_le
  exact ⟨member, (Summable.tsum_le_tsum norm_le member summable).trans total⟩

/-! ### The forcing term -/

/-- Coefficientwise forcing integral `∫_0^t S(t - s) g(s) ds`. -/
noncomputable def forcing (nu : ℝ) (L : Lengths) (g : ℝ → Coeff) (t : ℝ) : Coeff :=
  fun l => ∫ s in (0 : ℝ)..t, (heat nu (t - s) L l : ℂ) • g s l

/-- Hypotheses on the forcing path. -/
structure ForcingPath (ρ : ℝ) (L : Lengths) (δ G : ℝ) (g : ℝ → Coeff) : Prop where
  path : PathIn ρ L δ g
  real : ∀ s ∈ Icc 0 δ, IsReal (g s)
  mean : ∀ s ∈ Icc 0 δ, MeanZero (g s)
  solenoidal : ∀ s ∈ Icc 0 δ, Solenoidal L (g s)
  bound : ∀ s ∈ Icc 0 δ, normRho ρ L (g s) ≤ G

theorem continuous_heat_time (nu : ℝ) (L : Lengths) (l : Mode) :
    Continuous fun x => heat nu x L l := by
  unfold heat
  fun_prop

theorem ForcingPath.integrable {nu ρ δ G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) {t : ℝ} (ht : t ∈ Icc 0 δ) (l : Mode) :
    IntervalIntegrable (fun s => (heat nu (t - s) L l : ℂ) • g s l) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  exact (Complex.continuous_ofReal.comp (continuous_heat nu L l t)).continuousOn.smul
    ((PathIn.continuousOn_coeff fg.path l).mono (Icc_subset_Icc le_rfl ht.2))

/-- The forcing bound `normRho (forcing t) ≤ t G`. -/
theorem ForcingPath.forcing_bound {nu ρ δ G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) (viscous : 0 ≤ nu) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    InX ρ L (forcing nu L g t) ∧ normRho ρ L (forcing nu L g t) ≤ t * G := by
  have := weighted_integral_le (ρ := ρ) (L := L) (K := G) ht.1
    (f := fun l s => (heat nu (t - s) L l : ℂ) • g s l)
    (fun l => (Complex.continuous_ofReal.comp (continuous_heat nu L l t)).continuousOn.smul
      ((PathIn.continuousOn_coeff fg.path l).mono (Icc_subset_Icc le_rfl ht.2))) fun s hs => by
      have hs' : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
      obtain ⟨member, le⟩ := inX_of_norm_le (fg.path.inX hs') fun l =>
        norm_heat_smul_le viscous (sub_nonneg.mpr hs.2) L l (g s l)
      exact ⟨member, le.trans (fg.bound s hs')⟩
  rw [sub_zero] at this
  exact this

theorem ForcingPath.forcing_isReal {nu ρ δ G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) {t : ℝ} (ht : t ∈ Icc 0 δ) : IsReal (forcing nu L g t) :=
  fun l i => by
    have coordinate : ∀ l, forcing nu L g t l i =
        ∫ s in (0 : ℝ)..t, ((heat nu (t - s) L l : ℂ) • g s l) i := fun l => by
      have := (EuclideanSpace.proj (𝕜 := ℂ) i).intervalIntegral_comp_comm (fg.integrable (nu := nu) ht l)
      simpa [forcing] using this.symm
    rw [coordinate, coordinate, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [PiLp.smul_apply, smul_eq_mul, heat_neg, fg.real s hs' l i, map_mul,
      Complex.conj_ofReal]

theorem ForcingPath.forcing_meanZero {nu ρ δ G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) {t : ℝ} (ht : t ∈ Icc 0 δ) : MeanZero (forcing nu L g t) := by
  change ∫ s in (0 : ℝ)..t, (heat nu (t - s) L 0 : ℂ) • g s 0 = 0
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : EuclideanSpace ℂ (Fin 3))) fun s hs => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le ht.1] at hs
  simp only [show g s 0 = 0 from fg.mean s ⟨hs.1, hs.2.trans ht.2⟩, smul_zero]

theorem ForcingPath.forcing_solenoidal {nu ρ δ G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    Solenoidal L (forcing nu L g t) := fun l => by
  change dot L l (forcing nu L g t l) = 0
  rw [dot_eq_inner, ← innerSL_apply_apply, forcing,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (fg.integrable ht l),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun s hs => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le ht.1] at hs
  simp only
  rw [innerSL_apply_apply, inner_smul_right, ← dot_eq_inner,
    show dot L l (g s l) = 0 from fg.solenoidal s ⟨hs.1, hs.2.trans ht.2⟩ l, mul_zero]

/-- The forcing integral in the reversed variable `x = t - s`. -/
theorem forcing_eq (nu : ℝ) (L : Lengths) (g : ℝ → Coeff) (t : ℝ) (l : Mode) :
    forcing nu L g t l = ∫ x in (0 : ℝ)..t, (heat nu x L l : ℂ) • g (t - x) l := by
  have := intervalIntegral.integral_comp_sub_left
    (fun x => (heat nu x L l : ℂ) • g (t - x) l) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at this
  exact this

theorem ForcingPath.reversed_cont {ρ δ G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) (nu : ℝ) {c α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ c) (hc : c ≤ δ)
    (l : Mode) : ContinuousOn (fun x => (heat nu x L l : ℂ) • g (c - x) l) (Icc α β) :=
  (Complex.continuous_ofReal.comp (continuous_heat_time nu L l)).continuousOn.smul
    ((PathIn.continuousOn_coeff fg.path l).comp (continuousOn_const.sub continuousOn_id)
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)

/-- Increment of the forcing term: for `0 ≤ t' ≤ t ≤ δ` and
`normRho (g (t - x) - g (t' - x)) ≤ E` on `[0, t']`,
`normRho (forcing t - forcing t') ≤ (t - t') G + t' E`. -/
theorem ForcingPath.forcing_sub_le {nu ρ δ G E : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) (viscous : 0 ≤ nu) {t' t : ℝ} (ht' : 0 ≤ t') (order : t' ≤ t)
    (ht : t ≤ δ) (close : ∀ x ∈ Icc 0 t', normRho ρ L (g (t - x) - g (t' - x)) ≤ E) :
    normRho ρ L (forcing nu L g t - forcing nu L g t') ≤ (t - t') * G + t' * E := by
  set P : Coeff := fun l => ∫ x in t'..t, (heat nu x L l : ℂ) • g (t - x) l with P_def
  set Q : Coeff := fun l => ∫ x in (0 : ℝ)..t',
    (heat nu x L l : ℂ) • (g (t - x) l - g (t' - x) l) with Q_def
  have split : forcing nu L g t - forcing nu L g t' = P + Q := by
    funext l
    have whole : IntervalIntegrable (fun x => (heat nu x L l : ℂ) • g (t - x) l) volume 0 t' :=
      by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht']
        exact fg.reversed_cont nu le_rfl order ht l
    have rest : IntervalIntegrable (fun x => (heat nu x L l : ℂ) • g (t - x) l) volume t' t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le order]
      exact fg.reversed_cont nu ht' le_rfl ht l
    have earlier : IntervalIntegrable (fun x => (heat nu x L l : ℂ) • g (t' - x) l) volume 0 t' :=
      by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht']
        exact fg.reversed_cont nu le_rfl le_rfl (order.trans ht) l
    rw [Pi.sub_apply, forcing_eq, forcing_eq, Pi.add_apply, P_def, Q_def,
      ← intervalIntegral.integral_add_adjacent_intervals whole rest]
    simp only [smul_sub]
    rw [intervalIntegral.integral_sub whole earlier]
    abel
  have bP := weighted_integral_le (ρ := ρ) (L := L) (K := G) order
    (f := fun l x => (heat nu x L l : ℂ) • g (t - x) l) (fun l => fg.reversed_cont nu ht' le_rfl ht l)
    fun x hx => by
      have hx' : t - x ∈ Icc 0 δ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨member, le⟩ := inX_of_norm_le (fg.path.inX hx') fun l =>
        norm_heat_smul_le viscous (ht'.trans hx.1) L l (g (t - x) l)
      exact ⟨member, le.trans (fg.bound _ hx')⟩
  have bQ := weighted_integral_le (ρ := ρ) (L := L) (K := E) ht'
    (f := fun l x => (heat nu x L l : ℂ) • (g (t - x) l - g (t' - x) l))
    (fun l => by
      simp only [smul_sub]
      exact (fg.reversed_cont nu le_rfl order ht l).sub
        (fg.reversed_cont nu le_rfl le_rfl (order.trans ht) l))
    fun x hx => by
      have hx1 : t - x ∈ Icc 0 δ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hx2 : t' - x ∈ Icc 0 δ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨member, le⟩ := inX_of_norm_le ((fg.path.inX hx1).sub (fg.path.inX hx2)) fun l =>
        norm_heat_smul_le viscous hx.1 L l ((g (t - x) - g (t' - x)) l)
      exact ⟨member, le.trans (close x hx)⟩
  rw [split]
  refine (normRho_add_le bP.1 bQ.1).trans ?_
  have := add_le_add bP.2 bQ.2
  simpa only [sub_zero] using this

theorem small_fraction {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) : ε / (4 * (y + 1)) * y ≤ ε / 4 := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The forcing term is a continuous path in the scaled representation. Uniform continuity of
`g` on the compact interval controls the shifted difference. -/
theorem ForcingPath.forcing_path {nu ρ δ G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (fg : ForcingPath ρ L δ G g) (viscous : 0 ≤ nu) (hG : 0 ≤ G) (hδ : 0 ≤ δ) :
    PathIn ρ L δ (forcing nu L g) := by
  obtain ⟨y, cy, ey⟩ := fg.path
  have uniform := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous cy)
  have member : ∀ t ∈ Icc 0 δ, InX ρ L (forcing nu L g t) := fun t ht =>
    (fg.forcing_bound viscous ht).1
  have ordered : ∀ ε > 0, ∃ η > 0, ∀ t' ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, t' ≤ t → t - t' < η →
      normRho ρ L (forcing nu L g t - forcing nu L g t') < ε := by
    intro ε hε
    obtain ⟨η1, hη1, uc⟩ := uniform (ε / (4 * (δ + 1))) (by positivity)
    refine ⟨min η1 (ε / (4 * (G + 1))), lt_min hη1 (by positivity), ?_⟩
    intro t' ht' t ht order near
    have close : ∀ x ∈ Icc 0 t', normRho ρ L (g (t - x) - g (t' - x)) ≤ ε / (4 * (δ + 1)) := by
      intro x hx
      have hx1 : t - x ∈ Icc 0 δ := ⟨by linarith [hx.2], by linarith [hx.1, ht.2]⟩
      have hx2 : t' - x ∈ Icc 0 δ := ⟨by linarith [hx.2], by linarith [hx.1, ht'.2]⟩
      rw [ey _ hx1, ey _ hx2, normRho_ofSeq_sub]
      refine (uc _ hx1 _ hx2 ?_).le
      rw [Real.dist_eq, show t - x - (t' - x) = t - t' by ring, abs_of_nonneg (by linarith)]
      exact near.trans_le (min_le_left _ _)
    refine (fg.forcing_sub_le viscous ht'.1 order ht.2 close).trans_lt ?_
    have first : (t - t') * G ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (near.le.trans (min_le_right _ _)) hG).trans
        (small_fraction hε hG)
    have second : t' * (ε / (4 * (δ + 1))) ≤ ε / 4 := by
      have := small_fraction hε hδ
      have : t' * (ε / (4 * (δ + 1))) ≤ δ * (ε / (4 * (δ + 1))) :=
        mul_le_mul_of_nonneg_right ht'.2 (by positivity)
      linarith
    linarith
  refine pathIn_of_lift member ?_
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  obtain ⟨η, hη, bound⟩ := ordered ε hε
  refine ⟨η, hη, fun t ht near => ?_⟩
  rw [Real.dist_eq] at near
  rw [dist_lift (member t ht) (member t0 ht0)]
  rcases le_total t0 t with order | order
  · exact bound t0 ht0 t ht order (by rwa [abs_of_nonneg (by linarith)] at near)
  · rw [normRho_sub_comm]
    exact bound t ht t0 ht0 order (by rw [abs_of_nonpos (by linarith)] at near; linarith)

/-! ### The free term -/

/-- Free heat evolution `S(t) u0`. -/
noncomputable def free (nu : ℝ) (L : Lengths) (u0 : Coeff) (t : ℝ) : Coeff := S nu t L u0

/-- Strong continuity of `t ↦ S(t) u0` on `[0, δ]`, by dominated convergence of the weighted
sum (Tannery's theorem) with dominating sequence `2 w_l |u0 l|`. -/
theorem free_path {nu ρ δ : ℝ} {L : Lengths} {u0 : Coeff} (viscous : 0 ≤ nu)
    (finite : InX ρ L u0) : PathIn ρ L δ (free nu L u0) := by
  have member : ∀ t ∈ Icc 0 δ, InX ρ L (free nu L u0 t) := fun t ht =>
    (normRho_S_le viscous ht.1 finite).1
  refine pathIn_of_lift member fun t0 ht0 => ?_
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  set f : ℝ → Mode → ℝ := fun t l => weight ρ L l * ‖S nu t L u0 l - S nu t0 L u0 l‖ with f_def
  have termwise : ∀ l, Tendsto (f · l) (𝓝[Icc 0 δ] t0) (𝓝 0) := fun l => by
    have cont : Continuous (f · l) := by
      simp only [f_def, S]
      have := continuous_heat_time nu L l
      fun_prop
    have := (cont.tendsto t0).mono_left (nhdsWithin_le_nhds (s := Icc 0 δ))
    simpa [f_def] using this
  have dominated : ∀ᶠ t in 𝓝[Icc 0 δ] t0, ∀ l, ‖f t l‖ ≤ 2 * (weight ρ L l * ‖u0 l‖) := by
    filter_upwards [self_mem_nhdsWithin] with t ht l
    have nonneg : 0 ≤ f t l := mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)
    rw [Real.norm_of_nonneg nonneg, f_def]
    have a := norm_heat_smul_le viscous ht.1 L l (u0 l)
    have b := norm_heat_smul_le viscous ht0.1 L l (u0 l)
    have c := norm_sub_le (S nu t L u0 l) (S nu t0 L u0 l)
    have w := (weight_pos ρ L l).le
    simp only [S] at a b c ⊢
    nlinarith
  have limit := tendsto_tsum_of_dominated_convergence (finite.mul_left 2) termwise dominated
  simp only [tsum_zero] at limit
  refine limit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [dist_lift (member t ht) (member t0 ht0)]
  rfl

/-! ### The mild map and Banach's fixed point -/

/-- The mild map `S(t) u0 + ∫_0^t S(t - s) g(s) ds - ∫_0^t S(t - s) B(u, u) ds` for
`u_t = ν Δu - B(u, u) + g`. -/
noncomputable def mild (nu : ℝ) (L : Lengths) (u0 : Coeff) (g u : ℝ → Coeff) (t : ℝ) : Coeff :=
  free nu L u0 t + forcing nu L g t - duhamel nu L u u t

theorem mild_sub (nu : ℝ) (L : Lengths) (u0 : Coeff) (g u v : ℝ → Coeff) (t : ℝ) :
    mild nu L u0 g u t - mild nu L u0 g v t = duhamel nu L v v t - duhamel nu L u u t := by
  unfold mild
  abel

theorem zero_mem_classSet (L : Lengths) : (0 : Seq) ∈ classSet L := by
  refine ⟨fun l i => ?_, ?_, fun l => ?_⟩ <;> simp [MeanZero]

theorem ofSeq_class (ρ : ℝ) (L : Lengths) {v : Seq} (hv : v ∈ classSet L) :
    IsReal (ofSeq ρ L v) ∧ MeanZero (ofSeq ρ L v) ∧ Solenoidal L (ofSeq ρ L v) := by
  obtain ⟨real, mean, sol⟩ := hv
  rw [← scale_ofSeq ρ L v] at real mean sol
  exact ⟨(isReal_scale_iff ρ L _).mp real, (meanZero_scale_iff ρ L _).mp mean,
    (solenoidal_scale_iff ρ L _).mp sol⟩

/-- Data of the local problem, with (C4) stated at `J = J nu δ`. -/
structure Problem where
  nu : ℝ
  ρ : ℝ
  δ : ℝ
  M : ℝ
  G : ℝ
  L : Lengths
  u0 : Coeff
  g : ℝ → Coeff
  viscous : 0 < nu
  radius : 0 ≤ ρ
  length : 0 < δ
  finite : InX ρ L u0
  real : IsReal u0
  mean : MeanZero u0
  solenoidal : Solenoidal L u0
  source : ForcingPath ρ L δ G g
  selfMap : normRho ρ L u0 + δ * G + J nu δ * M ^ 2 ≤ M
  contraction : 2 * M * J nu δ < 1

namespace Problem

variable (p : Problem)

theorem G_nonneg : 0 ≤ p.G :=
  (normRho_nonneg _ _ _).trans (p.source.bound 0 ⟨le_rfl, p.length.le⟩)

theorem J_nonneg : 0 ≤ J p.nu p.δ := Real.sqrt_nonneg _

theorem M_nonneg : 0 ≤ p.M := by
  have := normRho_nonneg p.ρ p.L p.u0
  have := mul_nonneg p.length.le p.G_nonneg
  have := mul_nonneg p.J_nonneg (sq_nonneg p.M)
  linarith [p.selfMap]

/-- The closed ball of radius `M` in `C([0, δ], Seq)` cut out by the class predicates. -/
abbrev Ball := {y : C(Icc (0 : ℝ) p.δ, Seq) // ∀ t, y t ∈ classSet p.L ∧ ‖y t‖ ≤ p.M}

instance : CompleteSpace p.Ball := by
  have closed : IsClosed {y : C(Icc (0 : ℝ) p.δ, Seq) | ∀ t, y t ∈ classSet p.L ∧ ‖y t‖ ≤ p.M} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun t => ((isClosed_classSet p.L).inter
      (isClosed_le continuous_norm continuous_const)).preimage (continuous_eval_const t)
  exact closed.isComplete.completeSpace_coe

instance : Nonempty p.Ball :=
  ⟨⟨0, fun _ => ⟨zero_mem_classSet p.L, by simpa using p.M_nonneg⟩⟩⟩

/-- The coefficient path of a ball element, clamped outside `[0, δ]`. -/
noncomputable def coeffs (y : p.Ball) : ℝ → Coeff :=
  fun s => ofSeq p.ρ p.L (y.1 (projIcc 0 p.δ p.length.le s))

theorem coeffs_path (y : p.Ball) : PathIn p.ρ p.L p.δ (p.coeffs y) :=
  ⟨fun s => y.1 (projIcc 0 p.δ p.length.le s),
    (y.1.continuous.comp continuous_projIcc).continuousOn, fun _ _ => rfl⟩

theorem coeffs_class (y : p.Ball) (s : ℝ) :
    IsReal (p.coeffs y s) ∧ MeanZero (p.coeffs y s) ∧ Solenoidal p.L (p.coeffs y s) ∧
      normRho p.ρ p.L (p.coeffs y s) ≤ p.M := by
  obtain ⟨member, bound⟩ := y.2 (projIcc 0 p.δ p.length.le s)
  obtain ⟨real, mean, sol⟩ := ofSeq_class p.ρ p.L member
  exact ⟨real, mean, sol, (normRho_ofSeq _ _ _).trans_le bound⟩

theorem coeffs_admissible (y : p.Ball) :
    Admissible p.ρ p.L p.δ p.M p.M (p.coeffs y) (p.coeffs y) where
  radius := p.radius
  path_a := p.coeffs_path y
  path_b := p.coeffs_path y
  solenoidal s _ := (p.coeffs_class y s).2.2.1
  bound_a s _ := (p.coeffs_class y s).2.2.2
  bound_b s _ := (p.coeffs_class y s).2.2.2

/-- The mild image of an admissible real path is a path in the class with norm at most `M`
(report L4: `‖u0‖ + δ G + J M² ≤ M`). -/
theorem mild_facts {u : ℝ → Coeff} (adm : Admissible p.ρ p.L p.δ p.M p.M u u)
    (real : ∀ s ∈ Icc 0 p.δ, IsReal (u s)) :
    PathIn p.ρ p.L p.δ (mild p.nu p.L p.u0 p.g u) ∧ ∀ t ∈ Icc 0 p.δ,
      InX p.ρ p.L (mild p.nu p.L p.u0 p.g u t) ∧ IsReal (mild p.nu p.L p.u0 p.g u t) ∧
      MeanZero (mild p.nu p.L p.u0 p.g u t) ∧ Solenoidal p.L (mild p.nu p.L p.u0 p.g u t) ∧
      normRho p.ρ p.L (mild p.nu p.L p.u0 p.g u t) ≤ p.M := by
  have fp := free_path (δ := p.δ) (L := p.L) p.viscous.le p.finite
  have gp := p.source.forcing_path (nu := p.nu) p.viscous.le p.G_nonneg p.length.le
  have dp := adm.duhamel_path p.viscous
  refine ⟨PathIn.sub (PathIn.add fp gp) dp, fun t ht => ?_⟩
  obtain ⟨fS, nS⟩ := normRho_S_le p.viscous.le ht.1 p.finite
  obtain ⟨fF, nF⟩ := p.source.forcing_bound (nu := p.nu) p.viscous.le ht
  have fD := (adm.duhamel_bound p.viscous ht).1
  have nD := adm.duhamel_bound_J p.viscous ht
  have fSF : InX p.ρ p.L (free p.nu p.L p.u0 t + forcing p.nu p.L p.g t) := fS.add fF
  refine ⟨fSF.sub fD,
    IsReal.sub (IsReal.add (S_isReal _ _ _ p.real) (p.source.forcing_isReal ht))
      (adm.duhamel_isReal p.viscous real real ht),
    MeanZero.sub (MeanZero.add (S_meanZero _ _ _ p.mean) (p.source.forcing_meanZero ht))
      (duhamel_meanZero _ _ _ _ _),
    Solenoidal.sub (Solenoidal.add (S_solenoidal _ _ _ p.solenoidal)
      (p.source.forcing_solenoidal ht)) (adm.duhamel_solenoidal p.viscous ht), ?_⟩
  have total : normRho p.ρ p.L (mild p.nu p.L p.u0 p.g u t) ≤
      normRho p.ρ p.L p.u0 + t * p.G + J p.nu p.δ * p.M * p.M :=
    (normRho_sub_le fSF fD).trans (add_le_add ((normRho_add_le fS fF).trans (add_le_add nS nF)) nD)
  have := mul_le_mul_of_nonneg_right ht.2 p.G_nonneg
  nlinarith [p.selfMap]

/-- The mild map on the ball. -/
noncomputable def next (y : p.Ball) : p.Ball :=
  ⟨⟨fun t => lift p.ρ p.L (mild p.nu p.L p.u0 p.g (p.coeffs y) (t : ℝ)),
    continuousOn_iff_continuous_restrict.mp (PathIn.continuousOn_lift
      (p.mild_facts (p.coeffs_admissible y) fun s _ => (p.coeffs_class y s).1).1)⟩, fun t => by
    obtain ⟨member, real, mean, sol, bound⟩ :=
      (p.mild_facts (p.coeffs_admissible y) fun s _ => (p.coeffs_class y s).1).2 t t.2
    exact ⟨lift_mem_classSet member real mean sol, (norm_lift member).trans_le bound⟩⟩

/-- Report L5: `dist (Φ y) (Φ y') ≤ 2 M J dist y y'`. -/
theorem next_dist (y y' : p.Ball) :
    dist (p.next y) (p.next y') ≤ 2 * p.M * J p.nu p.δ * dist y y' := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  have K : 0 ≤ 2 * p.M * J p.nu p.δ := mul_nonneg (mul_nonneg (by norm_num) p.M_nonneg) p.J_nonneg
  refine (ContinuousMap.dist_le (mul_nonneg K dist_nonneg)).mpr fun t => ?_
  have h := (p.mild_facts (p.coeffs_admissible y) fun s _ => (p.coeffs_class y s).1).2 t t.2
  have h' := (p.mild_facts (p.coeffs_admissible y') fun s _ => (p.coeffs_class y' s).1).2 t t.2
  change dist (lift p.ρ p.L (mild p.nu p.L p.u0 p.g (p.coeffs y) t))
    (lift p.ρ p.L (mild p.nu p.L p.u0 p.g (p.coeffs y') t)) ≤ _
  rw [dist_lift h.1 h'.1, mild_sub]
  refine duhamel_lipschitz p.viscous (p.coeffs_admissible y') (p.coeffs_admissible y)
    (fun s _ => ?_) t.2
  show normRho p.ρ p.L (ofSeq p.ρ p.L _ - ofSeq p.ρ p.L _) ≤ _
  rw [normRho_ofSeq_sub, dist_comm]
  exact ContinuousMap.dist_apply_le_dist _

/-- The mild map is a strict contraction with constant `2 M J < 1`. -/
theorem contracting :
    ContractingWith ⟨2 * p.M * J p.nu p.δ,
      mul_nonneg (mul_nonneg (by norm_num) p.M_nonneg) p.J_nonneg⟩ p.next := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun y y' => p.next_dist y y'⟩
  exact NNReal.coe_lt_coe.mp p.contraction

/-- The fixed point as a coefficient path. -/
noncomputable def solution : ℝ → Coeff := p.coeffs (p.contracting.fixedPoint p.next)

theorem solution_spec : PathIn p.ρ p.L p.δ p.solution ∧ ∀ t ∈ Icc 0 p.δ,
    IsReal (p.solution t) ∧ MeanZero (p.solution t) ∧ Solenoidal p.L (p.solution t) ∧
      normRho p.ρ p.L (p.solution t) ≤ p.M ∧
      p.solution t = mild p.nu p.L p.u0 p.g p.solution t := by
  set y := p.contracting.fixedPoint p.next with y_def
  have fixed : p.next y = y := p.contracting.fixedPoint_isFixedPt
  refine ⟨p.coeffs_path y, fun t ht => ⟨(p.coeffs_class y t).1, (p.coeffs_class y t).2.1,
    (p.coeffs_class y t).2.2.1, (p.coeffs_class y t).2.2.2, ?_⟩⟩
  have facts := (p.mild_facts (p.coeffs_admissible y) fun s _ => (p.coeffs_class y s).1).2 t ht
  have value := congrArg (fun z : p.Ball => z.1 ⟨t, ht⟩) fixed
  show ofSeq p.ρ p.L (y.1 (projIcc 0 p.δ p.length.le t)) = mild p.nu p.L p.u0 p.g (p.coeffs y) t
  rw [projIcc_of_mem _ ht, ← value]
  exact ofSeq_lift facts.1

end Problem

/-- Local existence (report L4, L5 and Banach): under (C4) with `J nu δ ≤ Jd`, the mild
equation has a solution on `[0, δ]` that is a continuous path into `Seq`, real, mean-zero,
solenoidal and bounded by `M`. -/
theorem local_existence {nu ρ δ M G K0 Jd : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ) (finite : InX ρ L u0)
    (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ K0) (source : ForcingPath ρ L δ G g) (kernel : J nu δ ≤ Jd)
    (selfMap : K0 + δ * G + Jd * M ^ 2 ≤ M) (contraction : 2 * M * Jd < 1) :
    ∃ u : ℝ → Coeff, PathIn ρ L δ u ∧ ∀ t ∈ Icc 0 δ,
      IsReal (u t) ∧ MeanZero (u t) ∧ Solenoidal L (u t) ∧ normRho ρ L (u t) ≤ M ∧
        u t = mild nu L u0 g u t := by
  have G_nonneg : 0 ≤ G := (normRho_nonneg _ _ _).trans (source.bound 0 ⟨le_rfl, length.le⟩)
  have J_nonneg : 0 ≤ J nu δ := Real.sqrt_nonneg _
  have M_nonneg : 0 ≤ M := by
    have := normRho_nonneg ρ L u0
    have := mul_nonneg length.le G_nonneg
    have := mul_nonneg (J_nonneg.trans kernel) (sq_nonneg M)
    linarith
  have selfMap' : normRho ρ L u0 + δ * G + J nu δ * M ^ 2 ≤ M := by
    have := mul_le_mul_of_nonneg_right kernel (sq_nonneg M)
    linarith
  have contraction' : 2 * M * J nu δ < 1 := by
    have := mul_le_mul_of_nonneg_left kernel (by linarith : 0 ≤ 2 * M)
    linarith
  let p : Problem := ⟨nu, ρ, δ, M, G, L, u0, g, viscous, radius, length, finite, real, mean,
    solenoidal, source, selfMap', contraction'⟩
  exact ⟨p.solution, p.solution_spec⟩

/-! ### Uniqueness -/

theorem B_zero_left (L : Lengths) (b : Coeff) (l : Mode) : B L 0 b l = 0 := by
  simp [B, convolve, term, dot, leray]

theorem B_zero_right (L : Lengths) (a : Coeff) (l : Mode) : B L a 0 l = 0 := by
  simp [B, convolve, term, leray]

theorem duhamel_zero (nu : ℝ) (L : Lengths) (a b : ℝ → Coeff) : duhamel nu L a b 0 = 0 := by
  funext l
  simp [duhamel]

theorem J_mono {nu s t : ℝ} (viscous : 0 < nu) (order : s ≤ t) : J nu s ≤ J nu t :=
  Real.sqrt_le_sqrt (by gcongr)

/-- If `B (x s) (y s)` vanishes on `[0, a]`, the Duhamel term at `t ∈ [a, δ]` is bounded by
`J_(t - a) A B`. -/
theorem Admissible.duhamel_late {nu ρ δ A Bb a : ℝ} {L : Lengths} {x y : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb x y) (viscous : 0 < nu) (ha : 0 ≤ a) {t : ℝ} (hat : a ≤ t)
    (htδ : t ≤ δ) (vanish : ∀ s ∈ Icc 0 a, ∀ l, B L (x s) (y s) l = 0) :
    normRho ρ L (duhamel nu L x y t) ≤ J nu (t - a) * A * Bb := by
  have tail : duhamel nu L x y t =
      fun l => ∫ s in a..t, (heat nu (t - s) L l : ℂ) • B L (x s) (y s) l := by
    funext l
    have whole := adm.intervalIntegrable_duhamel viscous ⟨ha.trans hat, htδ⟩ l
    have first := whole.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc le_rfl hat)
    have second := whole.mono_set (by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc ha le_rfl)
    have zero : ∫ s in (0 : ℝ)..a, (heat nu (t - s) L l : ℂ) • B L (x s) (y s) l = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : EuclideanSpace ℂ (Fin 3)))
        fun s hs => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le ha] at hs
      simp only [vanish s hs l, smul_zero]
    change ∫ s in (0 : ℝ)..t, _ = _
    rw [← intervalIntegral.integral_add_adjacent_intervals first second, zero, zero_add]
  have kernel := intervalIntegrable_kernel viscous (sub_nonneg.mpr hat) t
  rw [sub_sub_cancel] at kernel
  obtain ⟨-, -, sum⟩ := adm.piece_bound ha hat htδ (c := fun l s => heat nu (t - s) L l)
    (fun l => continuous_heat nu L l t) (fun l s => (heat_pos _ _ L l).le) kernel
    fun l s hs => heat_kernel_bound viscous L l hs.2
  have value : ∫ s in a..t, (2 * Real.exp 1 * nu * (t - s)) ^ (-1/2 : ℝ) = J nu (t - a) := by
    have := integral_kernel viscous (sub_nonneg.mpr hat) t
    rw [sub_sub_cancel] at this
    exact this
  rw [value, ← mul_assoc] at sum
  rw [tail]
  exact sum

/-- Lipschitz bound after a common initial segment: if `w = z` on `[0, a]`, then
`normRho (D(w, w) t - D(z, z) t) ≤ 2 M J_(t - a) D` for `t ∈ [a, δ]`. -/
theorem duhamel_lipschitz_late {nu ρ δ M D a : ℝ} {L : Lengths} {w z : ℝ → Coeff}
    (viscous : 0 < nu) (adm_w : Admissible ρ L δ M M w w) (adm_z : Admissible ρ L δ M M z z)
    (close : ∀ s ∈ Icc 0 δ, normRho ρ L (w s - z s) ≤ D) (agree : ∀ s ∈ Icc 0 a, w s = z s)
    (ha : 0 ≤ a) {t : ℝ} (hat : a ≤ t) (htδ : t ≤ δ) :
    normRho ρ L (duhamel nu L w w t - duhamel nu L z z t) ≤ 2 * M * J nu (t - a) * D := by
  have left : Admissible ρ L δ D M (w - z) w :=
    { Admissible.subLeft adm_w adm_z with bound_a := close }
  have right : Admissible ρ L δ M D z (w - z) :=
    { Admissible.subRight adm_w adm_z with bound_b := close }
  have ht : t ∈ Icc 0 δ := ⟨ha.trans hat, htδ⟩
  have zero : ∀ s ∈ Icc 0 a, (w - z) s = 0 := fun s hs => by rw [Pi.sub_apply, agree s hs, sub_self]
  have bl := Admissible.duhamel_late left viscous ha hat htδ fun s hs l => by
    rw [zero s hs, B_zero_left]
  have br := Admissible.duhamel_late right viscous ha hat htδ fun s hs l => by
    rw [zero s hs, B_zero_right]
  rw [duhamel_sub adm_w adm_z viscous ht]
  refine (normRho_add_le (left.duhamel_bound viscous ht).1
    (right.duhamel_bound viscous ht).1).trans ?_
  linarith

/-- Restart estimate: two mild solutions on `[0, δ]` with common bound `M` that agree on
`[0, a]` agree on `[0, δ]` when `2 M J_(δ - a) < 1`. -/
theorem unique_step {nu ρ δ M a : ℝ} {L : Lengths} {u0 : Coeff} {g u v : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (pu : PathIn ρ L δ u) (pv : PathIn ρ L δ v)
    (su : ∀ s ∈ Icc 0 δ, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 δ, Solenoidal L (v s))
    (bu : ∀ s ∈ Icc 0 δ, normRho ρ L (u s) ≤ M) (bv : ∀ s ∈ Icc 0 δ, normRho ρ L (v s) ≤ M)
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) (ev : ∀ t ∈ Icc 0 δ, v t = mild nu L u0 g v t)
    (ha : 0 ≤ a) (had : a ≤ δ) (agree : ∀ s ∈ Icc 0 a, u s = v s)
    (small : 2 * M * J nu (δ - a) < 1) : ∀ t ∈ Icc 0 δ, u t = v t := by
  intro t ht
  have M_nonneg : 0 ≤ M := (normRho_nonneg ρ L _).trans (bu a ⟨ha, had⟩)
  have adm_u : Admissible ρ L δ M M u u := ⟨radius, pu, pu, su, bu, bu⟩
  have adm_v : Admissible ρ L δ M M v v := ⟨radius, pv, pv, sv, bv, bv⟩
  let yu : C(Icc (0 : ℝ) δ, Seq) :=
    ⟨fun s => lift ρ L (u s), continuousOn_iff_continuous_restrict.mp (PathIn.continuousOn_lift pu)⟩
  let yv : C(Icc (0 : ℝ) δ, Seq) :=
    ⟨fun s => lift ρ L (v s), continuousOn_iff_continuous_restrict.mp (PathIn.continuousOn_lift pv)⟩
  set D := dist yu yv with D_def
  have D_nonneg : 0 ≤ D := dist_nonneg
  set K := 2 * M * J nu (δ - a) with K_def
  have K_nonneg : 0 ≤ K := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have close : ∀ s ∈ Icc 0 δ, normRho ρ L (v s - u s) ≤ D := fun s hs => by
    rw [normRho_sub_comm, ← dist_lift (pu.inX hs) (pv.inX hs)]
    exact ContinuousMap.dist_apply_le_dist (f := yu) (g := yv) ⟨s, hs⟩
  have each : ∀ s ∈ Icc 0 δ, normRho ρ L (u s - v s) ≤ K * D := by
    intro s hs
    rcases le_total s a with early | late
    · rw [agree s ⟨hs.1, early⟩, sub_self, normRho_zero]
      exact mul_nonneg K_nonneg D_nonneg
    · rw [eu s hs, ev s hs, mild_sub]
      refine (duhamel_lipschitz_late viscous adm_v adm_u close (fun r hr => (agree r hr).symm) ha
        late hs.2).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (J_mono viscous (by linarith [hs.2])) (by linarith)) D_nonneg
  have whole : D ≤ K * D := (ContinuousMap.dist_le (mul_nonneg K_nonneg D_nonneg)).mpr fun s => by
    change dist (lift ρ L (u s)) (lift ρ L (v s)) ≤ _
    rw [dist_lift (pu.inX s.2) (pv.inX s.2)]
    exact each s s.2
  have D_zero : D ≤ 0 := by nlinarith
  have vanish : normRho ρ L (u t - v t) = 0 :=
    le_antisymm ((each t ht).trans (mul_nonpos_of_nonneg_of_nonpos K_nonneg D_zero))
      (normRho_nonneg ρ L _)
  exact sub_eq_zero.mp ((normRho_eq_zero_iff ((pu.inX ht).sub (pv.inX ht))).mp vanish)

theorem agree_zero {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u v : ℝ → Coeff} (hδ : 0 ≤ δ)
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) (ev : ∀ t ∈ Icc 0 δ, v t = mild nu L u0 g v t) :
    u 0 = v 0 := by
  have := mild_sub nu L u0 g u v 0
  rw [← eu 0 ⟨le_rfl, hδ⟩, ← ev 0 ⟨le_rfl, hδ⟩, duhamel_zero, duhamel_zero, sub_self] at this
  exact sub_eq_zero.mp this

/-- Uniqueness in the ball: two mild solutions on `[0, δ]` bounded by `M` with
`2 M J_δ < 1` coincide. -/
theorem unique_in_ball {nu ρ δ M : ℝ} {L : Lengths} {u0 : Coeff} {g u v : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (pu : PathIn ρ L δ u) (pv : PathIn ρ L δ v)
    (su : ∀ s ∈ Icc 0 δ, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 δ, Solenoidal L (v s))
    (bu : ∀ s ∈ Icc 0 δ, normRho ρ L (u s) ≤ M) (bv : ∀ s ∈ Icc 0 δ, normRho ρ L (v s) ≤ M)
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) (ev : ∀ t ∈ Icc 0 δ, v t = mild nu L u0 g v t)
    (small : 2 * M * J nu δ < 1) : ∀ t ∈ Icc 0 δ, u t = v t := by
  intro t ht
  have hδ : 0 ≤ δ := ht.1.trans ht.2
  refine unique_step viscous radius pu pv su sv bu bv eu ev le_rfl hδ (fun s hs => ?_)
    (by rwa [sub_zero]) t ht
  rw [le_antisymm hs.2 hs.1]
  exact agree_zero hδ eu ev

/-- Chaining the restart estimate over steps of length `η` with `2 M J_η < 1`. -/
theorem unique_chain {nu ρ T M η : ℝ} {L : Lengths} {u0 : Coeff} {g u v : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (bu : ∀ s ∈ Icc 0 T, normRho ρ L (u s) ≤ M) (bv : ∀ s ∈ Icc 0 T, normRho ρ L (v s) ≤ M)
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t) (ev : ∀ t ∈ Icc 0 T, v t = mild nu L u0 g v t)
    (hη : 0 < η) (small : 2 * M * J nu η < 1) : ∀ t ∈ Icc 0 T, u t = v t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have M_nonneg : 0 ≤ M := (normRho_nonneg ρ L _).trans (bu 0 ⟨le_rfl, hT⟩)
  have inside : ∀ {b : ℝ}, b ≤ T → ∀ s ∈ Icc 0 b, s ∈ Icc 0 T := fun h s hs => ⟨hs.1, hs.2.trans h⟩
  have claim : ∀ n : ℕ, ∀ s ∈ Icc 0 (min (n * η) T), u s = v s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [Nat.cast_zero, zero_mul, min_eq_left hT] at hs
      rw [le_antisymm hs.2 hs.1]
      exact agree_zero hT eu ev
    | succ n ih =>
      have hb : min (((n + 1 : ℕ) : ℝ) * η) T ≤ T := min_le_right _ _
      have ha : 0 ≤ min ((n : ℝ) * η) T := le_min (by positivity) hT
      have hab : min ((n : ℝ) * η) T ≤ min (((n + 1 : ℕ) : ℝ) * η) T :=
        min_le_min (by push_cast; linarith) le_rfl
      have gap : min (((n + 1 : ℕ) : ℝ) * η) T - min ((n : ℝ) * η) T ≤ η := by
        have : min (((n + 1 : ℕ) : ℝ) * η) T ≤ min ((n : ℝ) * η) T + η := by
          rw [← min_add_add_right]
          exact min_le_min (by push_cast; linarith) (by linarith)
        linarith
      have small' : 2 * M * J nu (min (((n + 1 : ℕ) : ℝ) * η) T - min ((n : ℝ) * η) T) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (J_mono viscous gap) (by linarith)) small
      exact unique_step viscous radius (PathIn.mono pu hb) (PathIn.mono pv hb)
        (fun s hs => su s (inside hb s hs)) (fun s hs => sv s (inside hb s hs))
        (fun s hs => bu s (inside hb s hs)) (fun s hs => bv s (inside hb s hs))
        (fun s hs => eu s (inside hb s hs)) (fun s hs => ev s (inside hb s hs)) ha hab ih small'
  obtain ⟨n, hn⟩ := exists_nat_ge (T / η)
  have cover : T ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn
  exact claim n t (by rwa [min_eq_right cover])

/-- Ambient uniqueness: two continuous solenoidal mild solutions on `[0, T]` coincide. No bound
is assumed; one is taken from compactness and the restart length is `e ν / (8 (M + 1)²)`. -/
theorem unique_ambient {nu ρ T : ℝ} {L : Lengths} {u0 : Coeff} {g u v : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (ev : ∀ t ∈ Icc 0 T, v t = mild nu L u0 g v t) : ∀ t ∈ Icc 0 T, u t = v t := by
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn (PathIn.continuousOn_lift pu)
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn (PathIn.continuousOn_lift pv)
  set M := max (max Cu Cv) 0 with M_def
  have M_nonneg : 0 ≤ M := le_max_right _ _
  have bu : ∀ s ∈ Icc 0 T, normRho ρ L (u s) ≤ M := fun s hs => by
    rw [← norm_lift (pu.inX hs)]
    exact (hCu s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have bv : ∀ s ∈ Icc 0 T, normRho ρ L (v s) ≤ M := fun s hs => by
    rw [← norm_lift (pv.inX hs)]
    exact (hCv s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  set η := Real.exp 1 * nu / (8 * (M + 1) ^ 2) with η_def
  have hη : 0 < η := by positivity
  have Jη : J nu η = 1 / (2 * (M + 1)) := by
    unfold J
    have : M + 1 ≠ 0 := by linarith
    rw [show 2 * η / (Real.exp 1 * nu) = (1 / (2 * (M + 1))) ^ 2 by
      rw [η_def]
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  have small : 2 * M * J nu η < 1 := by
    rw [Jη, mul_one_div, div_lt_one (by positivity)]
    linarith
  exact unique_chain viscous radius pu pv su sv bu bv eu ev hη small

/-! ### The fixture -/

/-- A constant forcing in the class with norm at most `G` is a forcing path. -/
theorem ForcingPath.const {ρ δ G : ℝ} {L : Lengths} {g0 : Coeff} (finite : InX ρ L g0)
    (real : IsReal g0) (mean : MeanZero g0) (solenoidal : Solenoidal L g0)
    (bound : normRho ρ L g0 ≤ G) : ForcingPath ρ L δ G fun _ => g0 where
  path := ⟨fun _ => lift ρ L g0, continuousOn_const, fun _ _ => (ofSeq_lift finite).symm⟩
  real _ _ := real
  mean _ _ := mean
  solenoidal _ _ := solenoidal
  bound _ _ := bound

/-- The fixture's (C4) arithmetic: `ν = 1/20`, `δ = 1/500`, `M = 2`, `G = 453/250`,
`K0 = 1`, `Jd = J ν δ < 1/5`. -/
theorem fixture_constants :
    J (1/20) (1/500) < 1/5 ∧
      (1 : ℝ) + 1/500 * (453/250) + J (1/20) (1/500) * 2 ^ 2 ≤ 1 + 453/125000 + 4/5 ∧
      (1 + 453/125000 + 4/5 : ℝ) = 225453/125000 ∧ (225453/125000 : ℝ) < 2 ∧
      2 * 2 * J (1/20) (1/500) < 4/5 ∧ (4/5 : ℝ) < 1 := by
  have small : J (1/20) (1/500) < 1/5 := by
    rw [J_fixture]
    exact J_fixture_lt_one_fifth
  refine ⟨small, by linarith, by norm_num, by norm_num, by linarith, by norm_num⟩

/-- Local existence for the fixture constants on `[0, 1/500]` with `M = 2`. -/
theorem local_existence_fixture {ρ : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) :
    ∃ u : ℝ → Coeff, PathIn ρ L (1/500) u ∧ ∀ t ∈ Icc 0 (1/500 : ℝ),
      IsReal (u t) ∧ MeanZero (u t) ∧ Solenoidal L (u t) ∧ normRho ρ L (u t) ≤ 2 ∧
        u t = mild (1/20) L u0 g u t := by
  obtain ⟨_, selfMap, sum, below, contraction, one⟩ := fixture_constants
  exact local_existence (by norm_num) radius (by norm_num) finite real mean solenoidal initial
    source le_rfl (by linarith) (by linarith)

end Navier.Stokes3Analytic.Local

/-- info: 'Navier.Stokes3Analytic.Local.B_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.B_split

/-- info: 'Navier.Stokes3Analytic.Local.B_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.B_sub_left

/-- info: 'Navier.Stokes3Analytic.Local.B_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.B_sub_right

/-- info: 'Navier.Stokes3Analytic.Local.duhamel_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.duhamel_sub

/-- info: 'Navier.Stokes3Analytic.Local.duhamel_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.duhamel_lipschitz

/-- info: 'Navier.Stokes3Analytic.Local.weighted_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.weighted_integral_le

/-- info: 'Navier.Stokes3Analytic.Local.ForcingPath.forcing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.ForcingPath.forcing_bound

/-- info: 'Navier.Stokes3Analytic.Local.ForcingPath.forcing_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.ForcingPath.forcing_path

/-- info: 'Navier.Stokes3Analytic.Local.free_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.free_path

/-- info: 'Navier.Stokes3Analytic.Local.Problem.contracting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.Problem.contracting

/-- info: 'Navier.Stokes3Analytic.Local.local_existence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.local_existence

/-- info: 'Navier.Stokes3Analytic.Local.unique_in_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.unique_in_ball

/-- info: 'Navier.Stokes3Analytic.Local.unique_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.unique_ambient

/-- info: 'Navier.Stokes3Analytic.Local.fixture_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.fixture_constants

/-- info: 'Navier.Stokes3Analytic.Local.local_existence_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Local.local_existence_fixture
