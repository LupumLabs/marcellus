import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBranch
import Max.Hypotheses.PolyMax.Discrete.Dilation
import Max.Hypotheses.PolyMax.Discriminant.Pole

/-! # One more inverse image at a nonzero target

Collapse the sites by t > 0, maintaining their strengths. A finite array of
regular zeros persists at the small target t² Q u before collapse. Scaled by t
it gives the same number of inverse images at Q u after collapse. At unit
distance along u a further inverse image persists from the monopole of
nonzero net strength Q. Its field determinant has sign opposite to Q.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelEscape

open Electrostatics Level Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {u x c : Space} {t : ℝ}

theorem collapsed (p : Fin n → Space) (net : (∑ i, q i) ≠ 0) (hu : ‖u‖ = 1) :
    Regular ((0 : ℝ) • p) q ((∑ i, q i) • u) u ∧
    (fderiv ℝ (field ((0 : ℝ) • p) q) u).det = -2 * (∑ i, q i)^3 := by
  have off (i) : u ≠ ((0 : ℝ) • p) i := by
    simp [show u ≠ 0 from norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)]
  have eq : (fderiv ℝ (field ((0 : ℝ) • p) q) u).det = -2 * (∑ i, q i)^3 := by
    rw [fderiv_field off,Discriminant.collapsed_det p q hu]
  refine ⟨⟨off,?_,(det_ne_iff_bijective _).mp ?_⟩,eq⟩
  · simp [field,weight,hu,Finset.sum_smul]
  rw [eq]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 net)

theorem outer (p : Fin n → Space) (net : (∑ i, q i) ≠ 0) (hu : ‖u‖ = 1) :
    ∃ g : ℝ → Space, g 0 = u ∧ ContinuousAt g 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      Regular (t • p) q ((∑ i, q i) • u) (g t) ∧
      (∑ i, q i) * (fderiv ℝ (field (t • p) q) (g t)).det < 0 := by
  let a (t : ℝ) := (t • p,q,(∑ i, q i) • u)
  have ct : ContinuousAt a 0 :=
    (continuousAt_id.smul continuousAt_const).prodMk continuousAt_const
  obtain ⟨h,det⟩ := collapsed p net hu
  obtain ⟨g,base,cont,reg⟩ := LevelBranch.branch h
  refine ⟨g ∘ a,base,cont.comp (f := a) ct,?_⟩
  filter_upwards [ct.eventually reg] with t ht
  refine ⟨ht.1,?_⟩
  have pos := ht.2
  rw [det] at pos
  apply neg_of_mul_neg_right _ (sq_pos_of_ne_zero net).le
  simp only [a,Function.comp_apply] at pos ⊢
  linarith only [pos]

theorem scale (ht : 0 < t) (h : Regular p q (t^2 • c) x) :
    Regular (t • p) q c (t • x) ∧
      (fderiv ℝ (field p q) x).det = (t^3)^3 * (fderiv ℝ (field (t • p) q) (t • x)).det := by
  have off (i) : t • x ≠ (t • p) i := (smul_right_injective Space ht.ne').ne (h.off i)
  have eq : (fderiv ℝ (field p q) x).det =
      (t^3)^3 * (fderiv ℝ (field (t • p) q) (t • x)).det := by
    rw [fderiv_field off,fderiv_field h.off,← unscale_jacobian p q x ht]
    change LinearMap.det ((t^3) • (jacobian (t • p) q (t • x)).toLinearMap) = _
    rw [LinearMap.det_smul,show Module.finrank ℝ Space = 3 by simp [Space]]
  refine ⟨⟨off,?_,(det_ne_iff_bijective _).mp ?_⟩,eq⟩
  · have a := field_dilate p q x ht 1
    rwa [one_smul,h.value,one_div,inv_smul_smul₀ (pow_ne_zero _ ht.ne')] at a
  have nz := (det_ne_iff_bijective _).mpr h.bij
  rw [eq] at nz
  exact right_ne_zero_of_mul nz

variable {J : Type*} [Finite J] {z : J → Space}

theorem inside (c : Space) (s : Sample p q 0 z) :
    ∃ g : ℝ → J → Space, g 0 = z ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Sample (t • p) q c (t • g t) ∧
        ∀ j, 0 < (fderiv ℝ (field p q) (z j)).det *
          (fderiv ℝ (field (t • p) q) (t • g t j)).det := by
  let a (t : ℝ) := (p,q,t^2 • c)
  have ct : Tendsto a (𝓝 0) (𝓝 (p,q,0)) := by
    have continuous : Continuous a := by unfold a; fun_prop
    simpa [a] using continuous.continuousAt (x := 0) |>.tendsto
  choose g base cont good using fun j => LevelBranch.branch (s.reg j)
  have inj := eventually_injective_family cont (by simpa only [base] using s.inj)
  refine ⟨fun t j => g j (a t),?_,continuousAt_pi.mpr (fun j => ?_),?_⟩
  · exact funext fun j => by simp [a,base]
  · simpa [ContinuousAt,Function.comp_def,a] using (cont j).tendsto.comp ct
  have near := ct.eventually (inj.and (eventually_all.mpr good))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht pos
  have pt : 0 < t := pos
  refine ⟨⟨(smul_right_injective Space pt.ne').comp ht.1,
    fun j => (scale pt (c := c) (ht.2 j).1).1⟩,?_⟩
  intro j
  have vol := (scale pt (c := c) (ht.2 j).1).2
  have sign := (ht.2 j).2
  simp only [a] at sign vol
  rw [vol,mul_left_comm] at sign
  exact pos_of_mul_pos_right sign (by positivity)

def join (x : Space) (z : J → Space) : Option J → Space
  | none => x
  | some j => z j

theorem more (net : (∑ i, q i) ≠ 0) (hu : ‖u‖ = 1) (s : Sample p q 0 z) :
    ∃ g : ℝ → Space, ∃ f : ℝ → J → Space, g 0 = u ∧ ContinuousAt g 0 ∧
      f 0 = z ∧ ContinuousAt f 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Sample (t • p) q ((∑ i, q i) • u) (join (g t) (t • f t)) ∧
        (∑ i, q i) * (fderiv ℝ (field (t • p) q) (g t)).det < 0 ∧
        ∀ j, 0 < (fderiv ℝ (field p q) (z j)).det *
          (fderiv ℝ (field (t • p) q) (t • f t j)).det := by
  obtain ⟨g,bg,cg,out⟩ := outer p net hu
  obtain ⟨f,bf,cf,inn⟩ := inside ((∑ i, q i) • u) s
  have sep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, g t ≠ (t • f t) j := by
    refine eventually_all.mpr fun j => ?_
    have ct : ContinuousAt (fun t => (t • f t) j) 0 :=
      continuousAt_id.smul (continuousAt_pi.mp cf j)
    apply (cg.ne_iff_eventually_ne ct).mp
    simp [bg,show u ≠ 0 from norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)]
  refine ⟨g,f,bg,cg,bf,cf,?_⟩
  filter_upwards [(out.and sep).filter_mono nhdsWithin_le_nhds,inn] with t h k
  refine ⟨⟨?_,?_⟩,h.1.2,k.2⟩
  · rintro (_|i) (_|j) eq
    · rfl
    · exact (h.2 j eq).elim
    · exact (h.2 i eq.symm).elim
    exact congrArg some (k.1.inj eq)
  rintro (_|i)
  · exact h.1.1
  exact k.1.reg i

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelEscape
