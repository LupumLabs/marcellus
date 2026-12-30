import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinLocal
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinChange
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSeparate

/-! # The exact physical graph on the entire pole-free region

Each selected column changes just one entry in the original vector of
positive strengths. The first component of the field is proportional
to time minus the rescaled graph. The two other components vanish. The
differential has the prescribed diagonal form also off the root set.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinField

open Electrostatics TwinSites TwinLayout TwinRows TwinAway TwinModel TwinBlock ReplaySites
open TwinLocal TwinChange TwinTriple TwinWindow TwinSeparate

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {δ ε u : ℝ} {g : Fin m} {j : Fin k}

def along (g : Fin m) (δ u : ℝ) := point (location g δ u)

def path (m : ℕ) (j : Fin k) (δ ε : ℝ) :=
  Transport.move (charges m k δ ε) (key m j)

def factor (g : Fin m) (j : Fin k) (δ u : ℝ) := 2 / rangeTo g j δ u ^ 2

theorem regroup (m k : ℕ) (δ ε s : ℝ) :
    data (sites m k δ) (charges m k δ ε) s =
      farData k s ε + ∑ h : Fin m, cluster k h s δ := by
  rw [data,← (idx m k).sum_comp,Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [sites,charges,Function.comp_apply,Equiv.symm_apply_apply,site,button,strength]
  rfl

theorem baseline (a : Room g δ u) (k : ℕ) (ε : ℝ) :
    Form (data (sites m k δ) (charges m k δ ε) (location g δ u))
      (TwinModel.start k g (δ,ε,u)) (total m k (location g δ u) δ) := by
  rw [regroup,← sum_force a]
  simpa only [zero_add] using
    (distant k ε (near_right a.near)).add (group a k)

theorem actual (a : Room g δ u) (j : Fin k) (ε : ℝ) (t : unitInterval) :
    Form (field (sites m k δ) (path m j δ ε t) (along g δ u),
      fun v => jacobian (sites m k δ) (path m j δ ε t) (along g δ u) v)
      (factor g j δ u * ((t:ℝ)-graph g j δ ε u)) (total m k (location g δ u) δ) := by
  have pos := far a.near j
  have ch := (baseline a k ε).add (rightward (sub_pos.mp pos) (-2*(t:ℝ)))
  rw [add_zero] at ch
  rw [← sources,along,path]
  change Form (data _ _ _) _ _
  rw [TwinChange.update _ _ _ _ (unit j m δ ε),mark]
  convert ch using 1
  unfold factor rangeTo graph TwinJet.slice turn atRow
  field_simp
  ring

theorem root (a : Room g δ u) {t : unitInterval} (e : (t:ℝ) = graph g j δ ε u) :
    Equilibrium (sites m k δ) (path m j δ ε t) (along g δ u) := by
  refine ⟨a.off k,?_⟩
  have f := (actual a j ε t).value
  rw [e,sub_self,mul_zero,ReplaySites.zero] at f
  exact f

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinField
