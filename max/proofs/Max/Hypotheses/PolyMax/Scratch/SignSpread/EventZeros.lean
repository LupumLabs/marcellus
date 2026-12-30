import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventPhysical

/-! # The spatial test detects singular equilibria exactly

The test concerns the entire real line of increments. A reversal event
is one of these zeros with a restricted increment. Simplicity on the
full line implies spatial isolation, even if the time is unspecified.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventZeros

open Finset Filter Topology Electrostatics Challenge Prepared Polar EventModel EventPhysical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x : Space} {t : unitInterval}

def Vanishing (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Prop :=
  (∀ j, x ≠ p j) ∧ (∀ a, residual p q i x (exactInput p x) a = 0) ∧
    (matrix p q i x (exactInput p x)).det = 0

theorem singular (off : ∀ j, x ≠ p j) :
    (matrix p q i x (exactInput p x)).det = 0 ↔
      ¬ Function.Bijective (fderiv ℝ (field p (adjusted p q i x)) x) := by
  have d := dist_ne_zero.mpr (off i)
  rw [matrix_eq off,Matrix.det_smul,mul_eq_zero,or_iff_right (by unfold r2; positivity),
    coeff,LinearMap.det_toMatrix,LinearMap.det_eq_zero_iff_ker_ne_bot,Ne,
    LinearMap.ker_eq_bot]
  let f := (fderiv ℝ (field p (adjusted p q i x)) x).toLinearMap
  exact not_congr ⟨fun h => ⟨h,(LinearMap.injective_iff_surjective (f := f)).mp h⟩,fun h => h.1⟩

theorem characterize :
    Vanishing p q i x ↔
      Equilibrium (line p q i (increment p q i x)).1 (line p q i (increment p q i x)).2 x ∧
      ¬ Nondegenerate (line p q i (increment p q i x)).1
        (line p q i (increment p q i x)).2 x := by
  have sites : (line p q i (increment p q i x)).1 = p := Generic.sites _ _ _
  rw [sites]
  change _ ↔ Equilibrium p (adjusted p q i x) x ∧ ¬ Nondegenerate p (adjusted p q i x) x
  constructor
  · rintro ⟨off,eq,bad⟩
    have d : r2 x (p i) ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr (off i))
    refine ⟨⟨off,?_⟩,fun h => (singular off).mp bad h.2⟩
    ext a
    have r := eq a
    rw [force off,mul_eq_zero,or_iff_right d] at r
    exact r
  rintro ⟨h,bad⟩
  refine ⟨h.1,?_,(singular h.1).mpr fun bij => bad ⟨h,bij⟩⟩
  intro a
  rw [force h.1,h.2,PiLp.zero_apply,mul_zero]

theorem event : FoldWindow.Event p q i t x ↔
    Vanishing p q i x ∧ increment p q i x = Prepared.time q i t := by
  rw [characterize]
  constructor
  · intro h
    have eq := (level.mp h.1).2
    exact ⟨by rw [eq,Prepared.path]; exact h,eq⟩
  rintro ⟨h,eq⟩
  rw [eq,Prepared.path] at h
  exact h

theorem isolated (data : Prepared.Data p q) (h : Vanishing p q i x) :
    ∀ᶠ y in 𝓝 x, Vanishing p q i y → y = x := by
  obtain ⟨root,bad⟩ := characterize.mp h
  obtain ⟨v,hv⟩ := Folds.not_regular (data := line p q i (increment p q i x)) root bad
  have c : ContinuousAt (fun y => (increment p q i y,y)) x :=
    (PolarRegular.stationary hv).1.continuousAt.prodMk_nhds continuousAt_id
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have iso := (data.simple i _).isolated sm root
  filter_upwards [c.eventually iso] with y hy e
  exact congrArg Prod.snd (hy (characterize.mp e).1 (characterize.mp e).2)

theorem exact_zero (off : ∀ j, x ≠ p j) (live : q i ≠ 0) :
    defect p q i x (exactInput p x) = 0 ↔ Vanishing p q i x := by
  have d := dist_pos.mpr (off i)
  have m := positive p q i x off live
  have a : 0 < r2 x (p i)^5 * mass p q i x (exactInput p x)^4 := by
    unfold r2
    positivity
  rw [defect,add_eq_zero_iff_of_nonneg (mul_nonneg a.le
    (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _),mul_eq_zero,or_iff_right a.ne',
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Vanishing,forall_const,mem_univ,sq_eq_zero_iff]
  exact (and_iff_right off).symm

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventZeros
