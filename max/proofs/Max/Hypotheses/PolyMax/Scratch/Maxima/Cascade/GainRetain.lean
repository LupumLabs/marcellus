import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainLift
import Max.Hypotheses.PolyMax.Persistence

/-! # All selected regular roots outside the insertion survive

At scale zero the field is unchanged but the new site blocks the
chosen root. Keep only the other roots, separated from a fixed
neighborhood in which all the new roots will be found.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainRetain

open Electrostatics Challenge Filter Topology Set Scale Limit
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a : Space} {c : ℝ}
  {J : Type*} [Finite J] {z : J → Space}

private def path (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c t : ℝ) :=
  (Scale.insert p s a t,load q c t)

private theorem continuous (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c : ℝ) :
    Continuous (path p q s a c) := by
  refine continuous_prodMk.mpr ⟨continuous_pi fun i => ?_,continuous_pi fun i => ?_⟩
  · cases i using Fin.cases with
    | zero => simp only [Scale.insert,Fin.cons_zero,point]; fun_prop
    | succ i => exact continuous_const
  cases i using Fin.cases with
  | zero => simp only [load,Fin.cons_zero]; fun_prop
  | succ i => exact continuous_const

private theorem old {x : Space} (hx : Nondegenerate p q x) (ne : x ≠ s) (a : Space) (c : ℝ) :
    Nondegenerate (Scale.insert p s a 0) (load q c 0) x := by
  refine ⟨⟨?_,by rw [field_zero,hx.1.2]⟩,by rw [field_zero]; exact hx.2⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa [Scale.insert,point] using ne
  | succ i => exact hx.1.1 i

theorem keep (inj : Function.Injective z) (reg : ∀ i, Nondegenerate p q (z i))
    (avoid : ∀ i, z i ≠ s) :
    ∃ U ∈ 𝓝 s, ∀ a c, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y : J → Space, Function.Injective y ∧
      ∀ i, y i ∉ U ∧ Nondegenerate (Scale.insert p s a t) (load q c t) (y i) := by
  let U := {x | ∀ i, dist x s < dist x (z i)}
  have near : U ∈ 𝓝 s := by
    refine eventually_all.mpr fun i => ?_
    exact (continuousAt_id.dist continuousAt_const).eventually_lt
      (continuousAt_id.dist continuousAt_const)
      (by simpa using dist_pos.mpr (avoid i).symm)
  refine ⟨U,near,?_⟩
  intro a c
  choose g base cont good using fun i => regular_branch (old (reg i) (avoid i) a c)
  have ib : Function.Injective (fun i => g i (path p q s a c 0)) := by
    simpa [path,base] using inj
  have outside (i) : ∀ᶠ C in 𝓝 (path p q s a c 0), g i C ∉ U := by
    have hit := ((cont i).dist (continuousAt_const (y := z i))).eventually_lt
      ((cont i).dist (continuousAt_const (y := s))) (by
        simpa [base] using dist_pos.mpr (avoid i))
    exact hit.mono fun _ h mem => h.asymm (mem i)
  have loc := ((continuous p q s a c).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [loc.eventually (eventually_injective_family cont ib),
    loc.eventually (eventually_all.mpr outside),loc.eventually (eventually_all.mpr good)]
      with t ht out ok
  exact ⟨_,ht,fun i => ⟨out i,ok i⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainRetain
