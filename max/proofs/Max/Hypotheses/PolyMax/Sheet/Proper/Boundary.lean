import Max.Hypotheses.PolyMax.Sheet.Proper.Homogeneous

/-! # No real zeros on either projective boundary -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ} {t : ℝ}
  {z : Domain j}

private theorem spatial (zero : homogeneous p q j t z = 0) :
    z.1.1 * z.1.2 none = ∑ k, z.1.2 (some k) ^ 2 :=
  sub_eq_zero.mp (congrFun zero (.inl none))

/-- Only the norm coordinate can survive at spatial infinity. -/
private theorem infinite (nx : z.1 ≠ 0) (zero : homogeneous p q j t z = 0)
    (inf : z.1.1 = 0) : z.1.2 none ≠ 0 ∧ ∀ k, z.1.2 (some k) = 0 := by
  have sum : ∑ k, z.1.2 (some k) ^ 2 = 0 := by rw [← spatial zero,inf,zero_mul]
  have pos := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z.1.2 (some k)))).mp sum
  have eq (k) : z.1.2 (some k) = 0 := sq_eq_zero_iff.mp (pos k (mem_univ k))
  refine ⟨fun h => nx (Prod.ext inf ?_),eq⟩
  apply funext
  rintro (_ | k)
  · exact h
  · exact eq k

private theorem radial_ne (ht : 0 < t) (nx : z.1 ≠ 0)
    (zero : homogeneous p q j t z = 0) (i : Fin n) : radial p t z i ≠ 0 := by
  by_cases inf : z.1.1 = 0
  · obtain ⟨nz,eq⟩ := infinite nx zero inf
    simpa [radial,inf,eq] using nz
  have id : z.1.1 * radial p t z i =
      (∑ k, (z.1.2 (some k) - z.1.1 * p i k)^2) + (z.1.1 * t)^2 := by
    rw [radial,mul_sub,mul_add,spatial zero]
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
    ring
  have pos : 0 < z.1.1 * radial p t z i := id.symm ▸
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero inf ht.ne'))
  exact right_ne_zero_of_mul pos.ne'

/-- The ratio equations control the second block even when the first
escapes. The tilt then eliminates the remaining spatial direction. -/
theorem boundary (ht : 0 < t) (z : Domain j) (nx : z.1 ≠ 0) (ny : z.2 ≠ 0)
    (zero : homogeneous p q j t z = 0) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
  have b : z.2.1 ≠ 0 := by
    intro h
    apply ny
    refine Prod.ext h (funext fun i => ?_)
    have eq : z.2.2 i ^ 2 * radial p t z i.val = z.2.1^2 * radial p t z j :=
      sub_eq_zero.mp (congrFun zero (.inr i))
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_right (radial_ne ht nx zero i.val))
  refine ⟨fun inf => ?_,b⟩
  obtain ⟨nz,eq⟩ := infinite nx zero inf
  have force := congrFun zero (.inl (some 0))
  simp [homogeneous,radial,inf,eq,nz,b,ht.ne'] at force

end
end Max.Hypotheses.PolyMax.Sheet.Proper
