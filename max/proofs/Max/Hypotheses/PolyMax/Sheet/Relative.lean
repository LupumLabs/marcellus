import Max.Hypotheses.PolyMax.Sheet.Relative.Vertical

/-! # Simple roots of the relative signed-distance system

Subtract the tangent lift of a candidate kernel vector's spatial part.
The remainder has zero spatial projection, norm row and ratio rows,
so the triangular equations force it to vanish. What remains is a
kernel vector of the softened physical derivative.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Signs n} {t : ℝ} {x : Space}

/-- The spatial derivative only needs to be injective. The positive
softening parameter makes all ratio rows nonsingular. -/
theorem injective (ht : 0 < t) (hs : s j = true)
    (root : Soft.soft p (charges q s) j t x = 0)
    (regular : Function.Injective (fderiv ℝ (Soft.soft p (charges q s) j t) x)) :
    Function.Injective (fderiv ℝ (system p q j t) (lift p j t s x)) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  let u := project j w
  let B := fderiv ℝ (lift p j t s) x
  have vanish : w - B u = 0 := by
    refine vertical (p := p) (q := q) (s := s) (x := x) ht ?_ ?_ ?_
    · rw [map_sub,show project j (B u) = u from project_tangent ht p j s x u]
      exact sub_self _
    · unfold B
      rw [map_sub,hw,tangent ht hs root]
      change (0 : ℝ) - 0 = 0
      exact sub_self _
    · intro i
      unfold B
      rw [map_sub,hw,tangent ht hs root]
      change (0 : ℝ) - 0 = 0
      exact sub_self _
  have eq := tangent ht hs root u
  rw [show fderiv ℝ (lift p j t s) x u = w from (sub_eq_zero.mp vanish).symm,hw] at eq
  have scaled := embed_injective j (eq.symm.trans (map_zero (embed j)).symm)
  have du := (smul_eq_zero_iff_right (pow_ne_zero 3 (radial_pos ht p x j).ne')).mp scaled
  have zero : u = 0 := regular (du.trans (map_zero _).symm)
  rw [sub_eq_zero.mp vanish,zero,map_zero]

/-- A simple root on any sheet with positive anchor sign lifts to a
simple root of the same polynomial system. See also `recover` for joint
injectivity over positions and sign choices. -/
theorem simple (ht : 0 < t) (hs : s j = true)
    (root : Soft.soft p (charges q s) j t x = 0)
    (regular : Function.Bijective (fderiv ℝ (Soft.soft p (charges q s) j t) x)) :
    system p q j t (lift p j t s x) = 0 ∧
      Function.Bijective (fderiv ℝ (system p q j t) (lift p j t s x)) := by
  have inj := injective ht hs root regular.1
  have rank : Module.finrank ℝ (Point j) = Module.finrank ℝ (Spatial ⊕ Ratio j → ℝ) := by
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Module.finrank_pi,Fintype.card_sum]
  exact ⟨system_zero ht hs root,inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj⟩

end
end Max.Hypotheses.PolyMax.Sheet.Relative
