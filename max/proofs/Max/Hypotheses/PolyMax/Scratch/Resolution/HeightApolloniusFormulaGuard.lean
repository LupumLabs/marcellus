import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaExtend

/-! # Retaining the original equations in a sheet reduction

A fixed sign cell is locally defined by the cleared square equations
at every observation off the sources with live denominators. The
neighborhood may depend on the observation. No law is assumed on
any open set.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaGuard

open HeightApolloniusFormula HeightApolloniusFormulaExtend HeightApolloniusOrientation
open HeightApolloniusRestriction Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {n b d : ℕ} {p : Fin n → Space} {r : Fin b → Space} {x : Space}
  {F : Frame n b d} {σ : Set (Fin n)}

def defect (F : Frame n b d) (p : Fin n → Space) (i : Fin n) (t : Space) :=
  (read t (F.den i))^2 * dist t (p i)^2 - (read t (F.num i) * mass F i t)^2

theorem law : Law F p x ↔ ∀ i, defect F p i x = 0 := by
  simp only [Law,defect,sub_eq_zero,mul_pow]

theorem squared (u : Space) : Built r 2 (fun t => dist t u ^ 2) := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  exact HeightApolloniusFormula.sum univ fun j _ => (translated u j).power 2

theorem degree (F : Frame n b d) (p : Fin n → Space) (i : Fin n) :
    Built F.ref (6*d+2*b+2) (defect F p i) := by
  have mask : Built F.ref b (mass F i) :=
    (HeightApolloniusFormula.prod (F.mask i) (F := fun j y => dist y (F.ref j))
      (fun j _ => Built.radius j)).raise (by simpa using card_le_univ (F.mask i))
  have a := ((poly (r := F.ref) (F.right i)).power 2).mul (squared (p i))
  have b := ((poly (F.left i)).mul mask).power 2
  exact (a.raise (by omega)).sub (b.raise (by omega))

theorem continuous (P : Pol) : Continuous (fun t => read t P) := by
  let r : Fin 0 → Space := Fin.elim0
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (HeightApolloniusFormulaDiff.diff (r := r) (poly (le_refl P.totalDegree))
    (fun i => Fin.elim0 i)).continuousAt

theorem fixed_sign (h : Cell F p σ x) : ∀ᶠ y in 𝓝 x, label F y = σ := by
  have each (i : Fin n) :
      ∀ᶠ y in 𝓝 x, (0 < read y (selector F i)) ↔ 0 < read x (selector F i) := by
    have nz := (positive h.2.2.2 h.2.1 h.1 i).1
    have ct := (continuous (selector F i)).continuousAt (x := x)
    rcases lt_or_gt_of_ne nz with neg|pos
    · exact (ct.eventually (gt_mem_nhds neg)).mono fun _ low =>
        iff_of_false (not_lt.mpr low.le) (not_lt.mpr neg.le)
    exact (ct.eventually (lt_mem_nhds pos)).mono fun _ high => iff_of_true high pos
  filter_upwards [eventually_all.mpr each] with y eq
  exact (Set.ext fun i => eq i : label F y = label F x).trans h.2.2.1

theorem localize (h : Cell F p σ x) :
    ∀ᶠ y in 𝓝 x, (∀ i, defect F p i y = 0) → Cell F p σ y := by
  have den : ∀ᶠ y in 𝓝 x, Live F y :=
    eventually_all.mpr fun i => (continuous (F.den i)).continuousAt.eventually_ne (h.2.1 i)
  filter_upwards [HeightApolloniusFormulaDiff.near h.1,den,fixed_sign h] with y off ok eq z
  exact ⟨off,ok,eq,law.mpr z⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaGuard
