import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryInsert

/-! # Dense tuples of positive regular equilibria by adding sites

Start with any nonempty array of distinct positive sites. After
adding m more positive sites one can obtain a tuple of m regular
equilibria in every nonempty open subset of spatial m-tuples.
The original labeled array remains unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryDensity

open Electrostatics Filter Topology HeightApolloniusBinaryPlacement HeightApolloniusBinaryInsert

set_option autoImplicit false
noncomputable section

variable {k m : ℕ} {a : Fin k → Space} {b : Fin k → ℝ}

def Occurs (a : Fin k → Space) (b : Fin k → ℝ) (z : Fin m → Space) :=
  ∃ (p : Fin (k+m) → Space) (q : Fin (k+m) → ℝ),
    (∀ i, p (i.castAdd m) = a i ∧ q (i.castAdd m) = b i) ∧
    Function.Injective p ∧ (∀ i, 0 < q i) ∧ ∀ j, Nondegenerate p q (z j)

theorem tuple (kp : 0 < k) (inj : Function.Injective a) (pos : ∀ i, 0 < b i)
    (z : Fin m → Space) : ∃ᶠ w in 𝓝 z, Occurs a b w := by
  induction m with
  | zero =>
    exact frequently_iff.mpr fun h => ⟨z,mem_of_mem_nhds h,a,b,fun _ => ⟨rfl,rfl⟩,
      inj,pos,fun j => Fin.elim0 j⟩
  | succ m ih =>
    rw [frequently_iff]
    intro U hU
    obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp hU
    have tail : ∀ᶠ y : Fin m → Space in 𝓝 (Fin.tail z), Fin.cons (z 0) y ∈ W := by
      have ct : Continuous (fun y : Fin m → Space => (Fin.cons (z 0) y : Fin (m+1) → Space)) :=
        continuous_const.finCons continuous_id
      exact ct.continuousAt.eventually (op.eventually_mem (by simpa using mem))
    obtain ⟨y,⟨p,q,fixed,hp,hq,reg⟩,inside⟩ := ((ih (Fin.tail z)).and_eventually tail).exists
    have head : ∀ᶠ x in 𝓝 (z 0), Fin.cons x y ∈ W :=
      (continuousAt_id.finCons continuousAt_const).eventually (op.eventually_mem inside)
    have active : ∃ i, q i ≠ 0 := ⟨⟨0,by omega⟩,(hq _).ne'⟩
    obtain ⟨x,⟨off,nz⟩,hit⟩ := ((targets hp active (z 0)).and_eventually head).exists
    have near : ∀ᶠ w in 𝓝 y, Fin.cons x w ∈ W :=
      (continuousAt_const.finCons continuousAt_id).eventually (op.eventually_mem hit)
    obtain ⟨p',q',w,old,distinct,positive,ok,first,rest⟩ := install hp hq off nz reg near
    refine ⟨Fin.cons x w,sub ok,p',q',?_,distinct,positive,?_⟩
    · intro i
      exact ⟨(old (i.castAdd m)).1.trans (fixed i).1,(old (i.castAdd m)).2.trans (fixed i).2⟩
    · simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro first rest

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryDensity
