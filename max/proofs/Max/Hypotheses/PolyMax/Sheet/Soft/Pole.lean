import Max.Hypotheses.PolyMax.Sheet.Soft.Local

/-! # One new simple zero at each former pole

Write x = pᵢ + t³ v. The rescaled self term is smooth through t = 0
with limit qᵢ v. When this is the distinguished site, the correction
has an extra factor t⁴ after cancellation.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Soft

open Electrostatics Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {t : ℝ}

namespace Pole

private def central (t : ℝ) (v : Space) := 1 + t^4 * ‖v‖^2

private def point (p : Fin n → Space) (i : Fin n) (t : ℝ) (v : Space) :=
  p i + t^3 • v

private def correction (p : Fin n → Space) (j i : Fin n) (t : ℝ) (v : Space) :=
  if j = i then t^4 * ‖v‖^2 / Real.sqrt (central t v) ^ 3
  else t * ‖point p i t v - p j‖^2 / Real.sqrt (square p t (point p i t v) j) ^ 3

private def profile (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) (t : ℝ) (v : Space) :=
  (q i / Real.sqrt (central t v) ^ 3) • v +
    (∑ k ∈ univ.erase i, (q k / Real.sqrt (square p t (point p i t v) k) ^ 3) •
      (point p i t v - p k)) -
    correction p j i t v • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private theorem center (ht : 0 < t) (p : Fin n → Space) (i : Fin n) (v : Space) :
    Real.sqrt (square p t (point p i t v) i) = t * Real.sqrt (central t v) := by
  have eq : square p t (point p i t v) i = t^2 * central t v := by
    rw [square,dist_eq_norm,point,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (pow_nonneg ht.le _),central]
    ring
  rw [eq,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le]

private theorem adjust (ht : 0 < t) (p : Fin n → Space) (j i : Fin n) (v : Space) :
    correction p j i t v =
      t * ‖point p i t v - p j‖ ^ 2 / Real.sqrt (square p t (point p i t v) j) ^ 3 := by
  unfold correction
  split
  · subst j
    rw [center ht,point,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le _)]
    have pos : 0 < central t v := by unfold central; positivity
    field_simp
  rfl

private theorem scale (ht : 0 < t) (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n)
    (v : Space) : profile p q j i t v = soft p q j t (p i + t^3 • v) := by
  change _ = soft p q j t (point p i t v)
  rw [profile,soft,← add_sum_erase _ _ (mem_univ i),adjust ht,center ht]
  congr 2
  rw [point,add_sub_cancel_left,smul_smul]
  congr 1
  have pos : 0 < central t v := by unfold central; positivity
  field_simp

private theorem smooth (hp : Function.Injective p) (q : Fin n → ℝ) (j i : Fin n) (v : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (profile p q j i)) (0,v) := by
  let z : ℝ × Space := (0,v)
  have pnt : ContDiffAt ℝ 1 (Function.uncurry (point p i)) z :=
    contDiffAt_const.add ((contDiffAt_fst.pow 3).smul contDiffAt_snd)
  have norm : ContDiffAt ℝ 1 (fun u : ℝ × Space => u.1 ^ 4 * ‖u.2‖ ^ 2) z :=
    (contDiffAt_fst.pow 4).mul (contDiffAt_snd.norm_sq ℝ)
  have cen : ContDiffAt ℝ 1 (Function.uncurry central) z := contDiffAt_const.add norm
  have pos : 0 < central z.1 z.2 := by simp [z,central]
  have sq (k : Fin n) : ContDiffAt ℝ 1
      (fun u : ℝ × Space => square p u.1 (point p i u.1 u.2) k) z :=
    (smooth_square p k).comp z (f := fun u : ℝ × Space => (u.1,point p i u.1 u.2))
      (contDiffAt_fst.prodMk pnt)
  have nz (k : Fin n) (ne : k ≠ i) : 0 < square p z.1 (point p i z.1 z.2) k := by
    simpa [square,point,z] using sq_pos_of_ne_zero (dist_ne_zero.mpr (hp.ne ne.symm))
  have corr : ContDiffAt ℝ 1 (Function.uncurry (correction p j i)) z := by
    unfold Function.uncurry correction
    by_cases ne : j = i
    · simp only [if_pos ne]
      exact quotient norm cen pos
    simp only [if_neg ne]
    have num : ContDiffAt ℝ 1
        (fun u : ℝ × Space => u.1 * ‖point p i u.1 u.2 - p j‖^2) z :=
      contDiffAt_fst.mul ((pnt.sub contDiffAt_const).norm_sq ℝ)
    exact quotient num (sq j) (nz j ne)
  have term (k : Fin n) (hk : k ∈ univ.erase i) : ContDiffAt ℝ 1
      (fun u : ℝ × Space => (q k / Real.sqrt (square p u.1 (point p i u.1 u.2) k) ^ 3) •
        (point p i u.1 u.2 - p k)) z :=
    (quotient (f := fun _ => q k) contDiffAt_const (sq k)
      (nz k (mem_erase.mp hk).1)).smul (pnt.sub contDiffAt_const)
  have main := quotient (f := fun _ => q i) contDiffAt_const cen pos
  exact ((main.smul contDiffAt_snd).add (ContDiffAt.sum term)).sub
    (corr.smul contDiffAt_const)

private theorem model (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) :
    profile p q j i 0 = (fun v => q i • v + field p q (p i)) := by
  funext v
  rw [profile,field,← add_sum_erase _ _ (mem_univ i)]
  simp [central,point,correction,square,Real.sqrt_sq dist_nonneg,weight]

/-- The branch extends continuously to the pole, even for i = j. -/
theorem branch (hp : Function.Injective p) (j i : Fin n) (hq : q i ≠ 0) :
    ∃ g : ℝ → Space, g 0 = p i ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Simple (soft p q j t) (g t) := by
  let v := (q i)⁻¹ • (-field p q (p i))
  have zero : profile p q j i 0 v = 0 := by
    rw [model]
    simp [v,smul_inv_smul₀ hq]
  have reg : Function.Bijective (fderiv ℝ (profile p q j i 0) v) := by
    rw [model]
    have d := ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul (q i)).add_const (field p q (p i))
    rw [show (fun v => q i • v + field p q (p i)) =
      (fun v => (q i • (id : Space → Space)) v + field p q (p i)) from rfl,d.fderiv]
    exact MulAction.bijective₀ hq
  obtain ⟨g,_,cont,roots⟩ := JetPersistence.persistence_at (smooth hp q j i v) zero reg
  refine ⟨fun t => p i + t^3 • g t,by simp,
    continuousAt_const.add ((continuousAt_id.pow 3).smul cont),?_⟩
  filter_upwards [roots.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t root (ht : 0 < t)
  exact Simple.transfer (u := p i) (r := t^3) (G := profile p q j i t) (v := g t) root
    one_ne_zero (fun y => by rw [one_smul,scale ht]) (differentiable p q j ht.ne' _)

end Pole
end
end Max.Hypotheses.PolyMax.Sheet.Soft
