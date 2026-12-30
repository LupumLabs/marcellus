import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleData

/-! # Two dominant saddles on opposite sides with four distinct sources

The two observation points and the negative sites are explicit. The second
positive position is produced by the local inverse theorem. The S matrices
are negative definite at both equilibria, whereas both physical Hessians
are indefinite. Thus the dominance relaxation cannot exclude opposite pairs
with only two positive sources. S1 for this number of sources remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleSaddle

open Jet SmallDipole SmallDipoleMove SmallDipoleData
set_option autoImplicit false
noncomputable section

/-- Criticality, strict dominance and both signs of the physical Hessian. -/
def Saddle (J : One) : Prop :=
  Dominant J ∧ (∃ u, quad u (hess J.2) < 0) ∧ ∃ v, 0 < quad v (hess J.2)

private theorem saddle {J : One} (zero : J.1 = 0) (neg : Neg J.2)
    (pos : ∃ v, 0 < quad v (hess J.2)) : Saddle J := by
  have ht : tr J.2 < 0 := by
    simpa [tr_apply,quad_apply] using add_neg (neg (1,0) (by simp)) (neg (0,1) (by simp))
  rw [← trace_hess] at ht
  refine ⟨⟨zero,neg⟩,?_,pos⟩
  rw [tr_apply] at ht
  rcases lt_or_ge (hess J.2).1 0 with h | h
  · exact ⟨(1,0),by simpa [quad_apply]⟩
  exact ⟨(0,1),by simp [quad_apply]; linarith⟩

theorem saddles {J : Two} (g : grad J = 0) (h : J ∈ region) :
    Saddle J.1 ∧ Saddle J.2 := by
  obtain ⟨ha,hb,hu,hv⟩ := h
  constructor
  · apply saddle (congrArg Prod.fst g) ha
    exact ⟨(0,1),by simpa [quad_apply,hess] using hu⟩
  apply saddle (congrArg Prod.snd g) hb
  exact ⟨(1,0),by simpa [quad_apply,hess] using hv⟩

/-- Signs, incidence, and dominant saddle conditions on a fixed four-site family. -/
structure Pair (p : Fin 4 → V) (q : Fin 4 → ℝ) : Prop where
  inj : Function.Injective p
  negative : q 0 < 0 ∧ q 1 < 0
  positive : 0 < q 2 ∧ 0 < q 3
  off : ∀ i, p i ≠ x ∧ p i ≠ y
  axis : dot n (p 1 - p 0) = 0
  marked : 0 < dot n (x - p 0) ∧ dot n (y - p 0) < 0
  sides : dot n (p 2 - p 0) < 0 ∧ 0 < dot n (p 3 - p 0)
  left : Saddle (load p x q)
  right : Saddle (load p y q)

/-- Two ordinary positive charges suffice for opposite dominant critical points. -/
theorem pair : ∃ (p : Fin 4 → V) (q : Fin 4 → ℝ), Pair p q := by
  obtain ⟨ab,axis,up,dn,low,neg,high⟩ := geometry
  obtain ⟨ax,ay,bx,by',cx,cy⟩ := away
  obtain ⟨d,q,dx,dy,upper,q₀,q₁,q₂,q₃,g,h⟩ :=
    realize bx by' independent balance neg axis high open_region mem
  obtain ⟨l,r⟩ := saddles g h
  refine ⟨points a b c d,q,?_,⟨q₀,q₁⟩,⟨q₂,q₃⟩,?_,axis,⟨up,dn⟩,⟨low,upper⟩,l,r⟩
  · have ac : a ≠ c := by intro eq; simp [← eq,dot] at low
    have ad : a ≠ d := by rintro rfl; simp [dot] at upper
    have bc : b ≠ c := fun eq => low.ne (by rwa [← eq])
    have bd : b ≠ d := fun eq => upper.ne (by rw [← eq,axis])
    have cd : c ≠ d := fun eq => low.not_ge (eq.symm ▸ upper.le)
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp_all only [points,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
        Fin.reduceFinMk,Fin.isValue,
        Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  intro i
  fin_cases i
  exacts [⟨ax,ay⟩,⟨bx,by'⟩,⟨cx,cy⟩,⟨dx,dy⟩]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleSaddle
