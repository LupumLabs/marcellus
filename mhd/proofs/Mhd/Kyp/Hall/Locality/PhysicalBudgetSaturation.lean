import Mhd.Kyp.Hall.Locality.PhysicalBudget
import Mhd.Kyp.Hall.Locality.RateClassification

/-!
# A support bound for the unrestricted rate sets

There are only ⌊m/2⌋ distinct live squared frequencies. Interpolating
the four entries separately preserves their exact finite-rate tests.
The differentiated entries cost one final site.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Mhd.HallCycle Sampled Mhd.Kyp.Hall.Locality.CosineExchange Physical.Affine

variable {m R : ℕ}

private theorem truncate_design (hm : 3 ≤ m) (hr : 2*(m/2)-1 ≤ R)
    (D : Design m) :
    ∃ E : Design R, ∀ i, E.first (gap (m := m) i) = D.first (gap (m := m) i) ∧
                         E.second (gap (m := m) i) = D.second (gap (m := m) i) := by
  let y := gap (m := m)
  have hy : Function.Injective y := by
    intro i j he
    apply node_injective m
    unfold y gap at he
    linarith only [he]
  let interp (p : Polynomial ℝ) := Lagrange.interpolate Finset.univ y (fun i => p.eval (y i))
  have hd (p : Polynomial ℝ) : 2*(interp p).natDegree+1 ≤ R := by
    by_cases h : interp p = 0
    · rw [h,Polynomial.natDegree_zero]; omega
    have e := (Polynomial.natDegree_lt_iff_degree_lt h).mpr
      (Lagrange.degree_interpolate_lt (fun i => p.eval (y i)) hy.injOn)
    rw [Finset.card_univ,Fintype.card_fin] at e
    omega
  have he (p : Polynomial ℝ) (i) : (interp p).eval (gap (m := m) i) = p.eval (gap (m := m) i) :=
    Lagrange.eval_interpolate_at_node _ hy.injOn (Finset.mem_univ i)
  refine ⟨⟨interp D.u,interp D.p,interp D.w,interp D.v,Or.inr (hd D.u),
    by have := hd D.p; omega,by have := hd D.w; omega,Or.inr (hd D.v)⟩,fun i => ?_⟩
  simp only [Design.first,Design.second,he,and_self]

/-- Even optimizing over all contrasts and dropping the storage window
cannot improve on this homogeneous support bound. -/
theorem local_weak_saturation (hm : 3 ≤ m) (hr : 2*(m/2)-1 ≤ R) :
    localWeakRates m R = weakRates m := by
  ext l
  constructor
  · rintro ⟨hl,inst,B,_,hs,hw⟩
    exact ⟨hl,inst,0,B,hs,hw⟩
  intro h
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨B,hb,hp⟩ := homogeneous_of_first hm h.1 ((weak_iff_first hm h.1).mp h)
  have hd : Radius m B := fun i j hij => by simp only [distance] at hij; omega
  obtain ⟨D,hD⟩ := (weak_rate_iff hm h.1).mp
    (show l ∈ localWeakRates m m from ⟨h.1,inferInstance,B,hd,hb.symmetric,hp⟩)
  obtain ⟨E,hE⟩ := truncate_design hm hr D
  apply (weak_rate_iff hm h.1).mpr
  refine ⟨E,fun i => ?_⟩
  rw [Design.Covers,(hE i).1,(hE i).2]
  exact hD i

theorem local_strict_saturation (hm : 3 ≤ m) (hr : 2*(m/2)-1 ≤ R) :
    localStrictRates m R = strictRates m := by
  have hn : (localWeakRates m R).Nonempty := by rw [local_weak_saturation hm hr]; exact weak_nonempty hm
  have hs := (Physical.Affine.strict_iff hm).mpr ((Physical.Affine.weak_iff hm).mp hn)
  rw [local_strict_interval hm hs,local_weak_saturation hm hr,strict_interval hm]

end
end Mhd.Kyp.Hall.Model.Cycle
