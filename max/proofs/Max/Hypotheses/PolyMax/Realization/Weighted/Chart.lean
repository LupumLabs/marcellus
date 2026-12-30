import Max.Hypotheses.PolyMax.Realization.Weighted.Kernel
import Max.Hypotheses.PolyMax.Realization.Weighted.Solve

/-! # The limiting map of the divided system -/

namespace Max.Hypotheses.PolyMax.Realization.Weighted

open Complex Filter Finset Topology

set_option autoImplicit false
noncomputable section

variable {D L : ℕ}

private def limit (D : ℕ) : Data D →L[ℝ] Data D :=
  let lift := (ContinuousLinearMap.inr ℝ ℝ _).comp (extend D)
  let leading := (read (D+1) 0 (D+1) 0).comp lift
  (Kernel.residual (D+1) 0 • leading).prod (ContinuousLinearMap.snd ℝ _ _)

private theorem limit_injective (D : ℕ) : Function.Injective (limit D) := by
  apply (LinearMap.ker_eq_bot (f := (limit D).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x eq
  have low : x.2 = 0 := congrArg Prod.snd eq
  have high : Kernel.residual (D+1) 0 * read (D+1) 0 (D+1) 0 (0,extend D x) = 0 :=
    congrArg Prod.fst eq
  rw [top low] at high
  have nz := mul_ne_zero (pow_ne_zero (D+1) (by norm_num : (-1:ℝ) ≠ 0)) two_ne_zero
  exact Prod.ext ((mul_eq_zero.mp ((mul_eq_zero.mp high).resolve_left
    (Kernel.residual_ne _))).resolve_left nz) low

private theorem divided_zero {p : Fin (2*L) → ℂ} (unit : ∀ i, ‖p i‖ = 1)
    {x : Data D} (h : Fourier.moments (D+1) p = extend D x) :
    divided D 0 p = limit D x := by
  have eq : charges 0 p = Fourier.sign := by ext i; simp [charges, weight]
  have info : data (D+1) p Fourier.sign = (0,extend D x) :=
    Prod.ext (Fourier.sign_sum L) h
  rw [divided, eq]
  apply Prod.ext
  · change (∑ i, Fourier.sign i * remainder D 0 (p i)) =
      Kernel.residual (D+1) 0 * read (D+1) 0 (D+1) 0 (0,extend D x)
    rw [← info, read_eval unit Fourier.sign 0 (D+1) 0 (by omega), Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [remainder, zero_mul, pow_zero, one_re]
    ring
  · change Fourier.moments D p = x.2
    funext m
    exact (congrFun h m.castSucc).trans (extend_low x m)

private theorem divided_smooth (D : ℕ) (p : Fin (2*L) → ℂ) :
    ContDiffAt ℝ 2 (fun v : ℝ × (Fin (2*L) → ℂ) => divided D v.1 v.2) (0,p) := by
  let E := ℝ × (Fin (2*L) → ℂ)
  have base (i : Fin (2*L)) :
      ContDiffAt ℝ 2 (fun v : E => (v.2 i).re) (0,p) :=
    reCLM.contDiff.contDiffAt.comp (0,p) ((contDiffAt_apply ℝ ℂ i _).comp _ contDiffAt_snd)
  have ch (i : Fin (2*L)) :
      ContDiffAt ℝ 2 (fun v : E => charges v.1 v.2 i) (0,p) := by
    apply contDiffAt_const.mul
    apply ContDiffAt.div _ _ (by simp)
    · exact ((contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_fst).mul (base i))).add
        (contDiffAt_fst.pow 2)).sqrt (by simp)
    · exact (contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt (by simp)
  have rem (i : Fin (2*L)) :
      ContDiffAt ℝ 2 (fun v : E => remainder D v.1 (v.2 i)) (0,p) := by
    have lin : ContDiffAt ℝ 2 (fun v : E => v.1 - 2*(v.2 i).re) (0,p) :=
      contDiffAt_fst.sub (contDiffAt_const.mul (base i))
    have arg := contDiffAt_fst.mul lin
    exact (lin.pow (D+1)).mul (ContDiffAt.comp (g := Kernel.residual (D+1)) _
      (by simpa using (Kernel.analytic_residual (D+1)).contDiffAt (n := 2)) arg)
  apply ContDiffAt.prodMk
  · exact ContDiffAt.sum fun i _ => (ch i).mul (rem i)
  · apply contDiffAt_pi.mpr
    intro m
    simp only [data]
    apply ContDiffAt.sum
    intro i _
    exact (ofRealCLM.contDiff.contDiffAt.comp _ (ch i)).mul
      (((contDiffAt_apply ℝ ℂ i _).comp _ contDiffAt_snd).pow (m.val+1))

/-- Invert the divided moment map locally in the parameter and all
outputs at once, including the otherwise missing mass direction. -/
theorem chart (h : D+1 < L) :
    ∃ p : ℝ × Data D → Fin (2*L) → ℂ, (∀ z j, ‖p z j‖ = 1) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),(0:Data D)), ContDiffAt ℝ 2 p z ∧ Function.Injective (p z) ∧
        (∀ j, (p z j).im ≠ 0) ∧ divided D z.1 (p z) = z.2 := by
  obtain ⟨u,hu,avoid⟩ := Fourier.exists_rotation L
  obtain ⟨q,zero,unit,localQ⟩ := Fourier.realize h hu
  let r (x : Data D) := q (extend D x)
  have loc : ∀ᶠ x in 𝓝 (0:Data D), ContDiffAt ℝ 2 r x ∧ Function.Injective (r x) ∧
      divided D 0 (r x) = limit D x := by
    have near : Tendsto (extend D) (𝓝 0) (𝓝 0) := by simpa using (extend D).continuous.tendsto 0
    filter_upwards [near.eventually localQ] with x hx
    exact ⟨hx.1.comp x (extend D).contDiff.contDiffAt, hx.2.1, divided_zero (unit _)
      (funext hx.2.2)⟩
  have cr := loc.self_of_nhds.1
  let F (z : ℝ × Data D) := divided D z.1 (r z.2)
  have cf : ContDiffAt ℝ 2 F (0,0) :=
    (divided_smooth D (r 0)).comp (f := fun z : ℝ × Data D => (z.1,r z.2)) (0,0)
      (contDiffAt_fst.prodMk (cr.comp (f := @Prod.snd ℝ (Data D)) (0,0) contDiffAt_snd))
  obtain ⟨g,g0,cg,right⟩ := solve cf (limit_injective D) (loc.mono fun _ e => e.2.2)
  have near : Tendsto g (𝓝 (0,0)) (𝓝 0) := by simpa only [g0] using cg.continuousAt.tendsto
  have nz : ∀ᶠ x in 𝓝 (0:Data D), ∀ j, (r x j).im ≠ 0 := by
    apply eventually_all.mpr
    intro j
    have c : ContinuousAt (fun x => (r x j).im) 0 :=
      Complex.continuous_im.continuousAt.comp ((continuous_apply j).continuousAt.comp cr.continuousAt)
    apply c.eventually_ne
    simpa [r, zero] using (avoid j).2
  refine ⟨r ∘ g, fun z j => unit _ j, ?_⟩
  filter_upwards [near.eventually loc, cg.eventually (by simp), near.eventually nz, right]
    with z hq cd hn inv
  exact ⟨hq.1.comp _ cd, hq.2.1, hn, inv⟩

end
end Max.Hypotheses.PolyMax.Realization.Weighted
