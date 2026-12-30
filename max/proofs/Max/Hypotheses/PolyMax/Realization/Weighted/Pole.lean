import Max.Hypotheses.PolyMax.Realization.Weighted.Pole.Chart
import Max.Hypotheses.PolyMax.Realization.Weighted.Rule

/-! # Weighted moment realization near the pole

The limiting polygon avoids the real axis. Its fixed positive clearance
persists jointly in the pole parameter and the normalized data. Only
after establishing this uniformity do we restore the common weight.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted

open Complex Topology Filter Finset

set_option autoImplicit false
noncomputable section

variable {D L : ℕ}

namespace Pole

private theorem clearance (h : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : Fin (2*L), c < |(node j).im| := by
  have ne : (univ : Finset (Fin (2*L))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i, _, least⟩ := exists_min_image univ (fun j : Fin (2*L) => |(node j).im|) ne
  have pos := abs_pos.mpr (imag i)
  exact ⟨_, half_pos pos, fun j => (half_lt_self pos).trans_le (least j (mem_univ _))⟩

private theorem chart (h : D < L) :
    ∃ c : ℝ, 0 < c ∧ ∃ p : ℝ × Data D → Fin (2*L) → ℂ, (∀ z j, ‖p z j‖ = 1) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),(0:Data D)), ContDiffAt ℝ 2 p z ∧ Function.Injective (p z) ∧
        (∀ j, c < |(p z j).im|) ∧ output D (1+z.1) (p z) = z.2 := by
  obtain ⟨g,zero,cd,good⟩ := solve_pole h
  obtain ⟨c,pos,away⟩ := clearance (L := L) (by omega)
  let p := deform (L := L) ∘ g
  have base (j) : p (0,0) j = node j := by rw [show p (0,0) = deform (g (0,0)) from rfl,
    zero, deform_zero]
  have smooth : ContDiffAt ℝ 2 p (0,0) := (deform_smooth D L).contDiffAt.comp _ cd
  have cont (i : Fin (2*L)) : ContinuousAt (fun z => p z i) (0,0) :=
    (continuous_apply i).continuousAt.comp smooth.continuousAt
  have nz : ∀ᶠ z in 𝓝 ((0:ℝ),(0:Data D)), ∀ i, c < |(p z i).im| := by
    refine eventually_all.mpr fun i => ?_
    exact (Complex.continuous_im.continuousAt.comp (cont i)).abs.eventually
      (lt_mem_nhds (by simpa only [Function.comp_apply, base] using away i))
  have sep (i j : Fin (2*L)) : ∀ᶠ z in 𝓝 ((0:ℝ),(0:Data D)), p z i = p z j → i = j := by
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ _ => eq
    have ne : p (0,0) i ≠ p (0,0) j := by rw [base, base]; exact (injective L).ne eq
    exact (((cont i).sub (cont j)).eventually_ne (sub_ne_zero.mpr ne)).mono
      fun _ e a => (e (sub_eq_zero.mpr a)).elim
  refine ⟨c,pos,p,fun _ _ => point_norm _ _,?_⟩
  filter_upwards [smooth.eventually (by simp), eventually_all.mpr fun i => eventually_all.mpr
    (sep i), nz, good] with z hf hi hn eq
  exact ⟨hf,fun i j e => hi i j e,hn,eq⟩

private theorem restore {a : ℝ} (ha : 0 < a) (h1 : a < 1) {p : Fin (2*L) → ℂ}
    {x : Data D} (info : output D a p = Real.sqrt (1-a^2) • x) :
    data D p (charges a p) = x := by
  let r := Real.sqrt (1-a^2)
  have ne : r ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith : 0 < 1-a^2)).ne'
  have eq : r • data D p (charges a p) = output D a p := by
    apply Prod.ext
    · change r * (∑ i, charges a p i) = ∑ i, Fourier.sign i * gain a (p i)
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change r * (Fourier.sign i * (gain a (p i) / r)) = _
      rw [mul_left_comm, mul_div_cancel₀ _ ne]
    · funext m
      change r • (∑ i, (charges a p i : ℂ) * p i ^ (m.val+1)) =
        ∑ i, ((Fourier.sign i * gain a (p i) : ℝ) : ℂ) * p i ^ (m.val+1)
      rw [Complex.real_smul, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← ofReal_mul]
      change (↑(r * (Fourier.sign i * (gain a (p i) / r))) : ℂ) * _ = _
      rw [mul_left_comm r, mul_div_cancel₀ _ ne]
  have cancel := congrArg (fun y : Data D => r⁻¹ • y) (eq.trans info)
  change r⁻¹ • (r • data D p (charges a p)) = r⁻¹ • (r • x) at cancel
  rwa [inv_smul_smul₀ ne, inv_smul_smul₀ ne] at cancel

end Pole

/-- With just the first L−1 positive modes, the distance from the real
axis stays bounded below as the inversion center approaches the sphere. -/
theorem realizable_one (h : D < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝[<] (1:ℝ), Realizable D L a (fun z => c ≤ |z.im|) := by
  obtain ⟨c,pos,p,unit,near⟩ := Pole.chart h
  have sub : Tendsto (fun a : ℝ => a-1) (𝓝[<] 1) (𝓝 0) := by
    have ct : Continuous (fun a : ℝ => a-1) := by fun_prop
    exact (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa using ct.tendsto 1).mono_left
      nhdsWithin_le_nhds
  refine ⟨c,pos,?_⟩
  filter_upwards [sub.eventually near.curry_nhds, self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with a loc h1 ha
  let r := Real.sqrt (1-a^2)
  let f (x : Data D) := (a-1,r • x)
  have ct : Tendsto (fun x : Data D => r • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : Data D => r • x) by fun_prop).tendsto 0
  refine ⟨p ∘ f,fun _ => unit _,?_⟩
  filter_upwards [ct.eventually loc] with x hx
  obtain ⟨smooth,inj,bounds,eq⟩ := hx
  have hf : ContDiffAt ℝ 2 f x := by unfold f; fun_prop
  change Pole.output D (1+(a-1)) (p (f x)) = r • x at eq
  rw [show 1+(a-1)=a by ring] at eq
  have info := Pole.restore ha (show a < 1 from h1) eq
  exact ⟨smooth.comp x hf,inj,fun j => abs_pos.mp (pos.trans (bounds j)),
    fun j => (bounds j).le,congrArg Prod.fst info,congrFun (congrArg Prod.snd info)⟩

end
end Max.Hypotheses.PolyMax.Realization.Weighted
