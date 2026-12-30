import Max.Hypotheses.PolyMax.SignSpread.FoldCriterion
import Max.Hypotheses.PolyMax.SignSpread.FoldInjective
import Max.Hypotheses.PolyMax.SignSpread.ArcWitness

/-! # Intrinsic fold certificates on a moving-strength line

One simple critical kernel suffices for every kernel at the demanded
strength. Sliding the initial strength leaves each actual event
unchanged and permits the initial charge to be zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackOrdinary

open SignSpread Challenge Folds Electrostatics
open SignSpread.ArcWitness SignSpread.Prepared SignSpread.FoldOrdinary
open SignSpread.FoldHeight SignSpread.FoldDetRate
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v w : Space} {u : ℝ}

theorem every (crit : Critical (line p q i u) x v) (good : Fold (line p q i) u x v)
    (other : Critical (line p q i u) x w) : Fold (line p q i) u x w := by
  obtain ⟨one,project,bend⟩ := (FoldCriterion.iff crit).mp good
  have ker : jacobian p (line p q i u).2 x w = 0 := by
    simpa only [line,Generic.sites] using other.ker
  obtain ⟨c,eq⟩ := one w ker
  have nz : c ≠ 0 := fun e => other.ne (by rw [eq,e,zero_smul])
  apply (FoldCriterion.iff other).mpr
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨t,rfl⟩ := one z hz
    exact ⟨t/c,by rw [smul_smul,div_mul_cancel₀ t nz]⟩
  · rw [radial,real_inner_smul_left]
    exact mul_ne_zero nz project
  rw [cubic,map_smul,map_smul,_root_.smul_apply,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right]
  exact mul_ne_zero nz (mul_ne_zero nz (mul_ne_zero nz bend))

theorem facts (ord : Ordinary p q i x) :
    EventZeros.Vanishing p q i x ∧ FoldInjective.Regular p q i x := by
  obtain ⟨u,v,crit,good⟩ := ord
  have eq := (Polar.characterize.mp crit.root).2
  constructor
  · rw [EventZeros.characterize,eq]
    refine ⟨crit.root,fun h => crit.ne ?_⟩
    have inj := h.2.1
    rw [fderiv_field crit.root.1] at inj
    exact inj (crit.ker.trans (map_zero _).symm)
  rw [FoldInjective.Regular,FoldSection.height,eq]
  exact fun _ h => every crit good h

def shift (q : Fin n → ℝ) (i : Fin n) := q + Pi.single i (1-q i)

theorem active (q : Fin n → ℝ) (i : Fin n) : shift q i i ≠ 0 := by
  simp [shift]

theorem rebase (ord : Ordinary p q i x) : Ordinary p (shift q i) i x := by
  obtain ⟨u,v,crit,good⟩ := ord
  let t := u - (1-q i)
  have same : line p (shift q i) i t = line p q i u := by
    apply Prod.ext
    · exact (Generic.sites ..).trans (Generic.sites ..).symm
    ext j
    by_cases e : j = i
    · subst j
      simp [line,shift,Generic.axis,t]
      ring
    simp [line,shift,Generic.axis,Pi.single_eq_of_ne e]
  have c : Critical (line p (shift q i) i t) x v := same.symm ▸ crit
  exact ⟨t,v,c,(FoldCriterion.iff c).mpr (by rw [same]; exact (FoldCriterion.iff crit).mp good)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackOrdinary
