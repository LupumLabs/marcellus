import Max.Hypotheses.PolyMax.Challenge.Fixed.Record
import Max.Hypotheses.PolyMax.Challenge.Gluing.Sample

/-! # Substituting one fixed charge vector into another

The matching mass is the only constraint on the inner strengths.
At zero scale the outer dipole is unchanged. This keeps the combined
configuration admissible even when its total charge vanishes.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Gluing

set_option autoImplicit false
noncomputable section

variable {n m k l N : ℕ} {p : Fin (n+1) → Space} {b : Fin m → Space}
  {q : Fin (n+1) → ℝ} {r : Fin m → ℝ}

theorem substitute (A : Realizes p q k) (B : Realizes b r l)
    (mass : ∑ i, r i = q 0) (e : Fin N ≃ Fin n ⊕ Fin m) :
    ∃ a, Realizes a (charge q r ∘ e) (k+l) := by
  letI : NeZero m := ⟨B.toAdmissible.size.ne'⟩
  have far : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, charge q r i ≠ 0 ∨
      ∑ i, charge q r i • place p b t i ≠ 0 := by
    rcases A.far with h | h
    · exact Eventually.of_forall fun _ => .inl ((charge_total mass).trans_ne h)
    have ct : Continuous (fun t => ∑ i, charge q r i • place p b t i) :=
      continuous_finsetSum _ fun i _ => continuous_const.smul (place_smooth p b i).continuous
    exact (ct.continuousAt.eventually_ne ((dipole_zero p b mass).trans_ne h)).mono
      fun _ nz => .inr nz
  obtain ⟨t,⟨inj,reg,fin,count⟩,ok⟩ := ((exact_count A.inj A.active B.inj B.active
    mass A.far A.reg B.reg).and (far.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨good,eq⟩ := relabel e reg
  refine ⟨place p b t ∘ e,⟨inj.comp e.injective,fun i => charge_active A.active B.active (e i),
    ok.imp (fun h => (e.sum_comp _).trans_ne h)
      (fun h => (e.sum_comp (fun i => charge q r i • place p b t i)).trans_ne h)⟩,good,?_⟩
  rw [show equilibria (charge q r ∘ e) (place p b t ∘ e) =
        {x | Equilibrium (place p b t ∘ e) (charge q r ∘ e) x} from Set.ext fun _ => mem_iff,
    eq,← fin.cast_ncard_eq,count,A.size_eq,B.size_eq]

theorem record_substitute (hq : ∀ i, q i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (mass : ∑ i, r i = q 0) (e : Fin N ≃ Fin n ⊕ Fin m) :
    record q + record r ≤ record (charge q r ∘ e) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun zero => by
    subst m
    exact hq 0 (by simpa using mass.symm)
  obtain ⟨_,A,_⟩ := maximum (Nat.succ_pos _) hq
  obtain ⟨_,B,_⟩ := maximum hm hr
  obtain ⟨_,C⟩ := substitute A B mass e
  exact C.upper

/-- One compensating site suffices to enforce neutrality without losing
any of the original record. -/
theorem neutral_extension (hr : ∀ i, r i ≠ 0) (net : ∑ i, r i ≠ 0) :
    ∃ u : Fin (m+1) → ℝ, (∀ i, u i ≠ 0) ∧ (∑ i, u i) = 0 ∧ record r ≤ record u := by
  let w := ∑ i, r i
  let q : Fin 2 → ℝ := ![w,-w]
  have hq : ∀ i, q i ≠ 0 := by intro i; fin_cases i <;> simp [q,w,net]
  have eq : ∑ i, r i = q 0 := rfl
  let e : Fin (m+1) ≃ Fin 1 ⊕ Fin m := finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  refine ⟨charge q r ∘ e,fun i => charge_active hq hr (e i),?_,
    (Nat.le_add_left _ _).trans (record_substitute hq hr eq e)⟩
  simp only [Function.comp_apply,e.sum_comp (charge q r),charge_total eq]
  simp [q, Fin.sum_univ_two]

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
