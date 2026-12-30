import Max.Hypotheses.PolyMax.Sheet.Monic.Homogeneous

/-! # No real escape in either homogeneous block

At spatial infinity the three position coordinates vanish. If the
remaining norm coordinate also vanished, the monic equations would
force every reference coordinate to vanish with it. Thus every
cleared factor is nonzero and the tilt survives.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {E : Finset (Fin n)}
    {p : Fin n → Space} {q : Fin n → ℝ} {t : ℝ} {z : Domain j E}

private theorem norm_row (zero : homogeneous p q j E t z = 0) :
    z.1.1 * z.1.2 (.inl none) = ∑ k, z.1.2 (.inl (some k)) ^ 2 :=
  sub_eq_zero.mp (congrFun zero (.inl (.inl none)))

private theorem infinity (nx : z.1 ≠ 0) (zero : homogeneous p q j E t z = 0)
    (inf : z.1.1 = 0) : z.1.2 (.inl none) ≠ 0 ∧ ∀ k, z.1.2 (.inl (some k)) = 0 := by
  have sum : ∑ k, z.1.2 (.inl (some k)) ^ 2 = 0 := by rw [← norm_row zero,inf,zero_mul]
  have pos := (sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg (z.1.2 (.inl (some k))))).mp sum
  have eq (k) : z.1.2 (.inl (some k)) = 0 := sq_eq_zero_iff.mp (pos k (mem_univ k))
  refine ⟨fun h => nx (Prod.ext inf ?_),eq⟩
  apply funext
  rintro ((_ | k) | i)
  · exact h
  · exact eq k
  have ref : z.1.2 (.inr i)^2 = radial p t z i.val.val * radial p t z j :=
    sub_eq_zero.mp (congrFun zero (.inl (.inr i)))
  exact sq_eq_zero_iff.mp (by simpa [radial,h,eq,inf] using ref)

private theorem radial_ne (ht : 0 < t) (nx : z.1 ≠ 0)
    (zero : homogeneous p q j E t z = 0) (i : Fin n) : radial p t z i ≠ 0 := by
  by_cases inf : z.1.1 = 0
  · obtain ⟨nz,eq⟩ := infinity nx zero inf
    simpa [radial,inf,eq] using nz
  have id : z.1.1 * radial p t z i =
      (∑ k, (z.1.2 (.inl (some k)) - z.1.1 * p i k)^2) + (z.1.1 * t)^2 := by
    rw [radial,mul_sub,mul_add,norm_row zero]
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
    ring
  have pos : 0 < z.1.1 * radial p t z i := id.symm ▸
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero inf ht.ne'))
  exact right_ne_zero_of_mul pos.ne'

/-- A nonzero representative in each block must lie in the affine chart. -/
theorem boundary (ht : 0 < t) (z : Domain j E) (nx : z.1 ≠ 0) (ny : z.2 ≠ 0)
    (zero : homogeneous p q j E t z = 0) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
  have b : z.2.1 ≠ 0 := by
    intro h
    apply ny
    refine Prod.ext h (funext fun i => ?_)
    have eq : z.2.2 i ^ 2 * radial p t z i.val.val = z.2.1^2 * radial p t z j :=
      sub_eq_zero.mp (congrFun zero (.inr i))
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_right (radial_ne ht nx zero _))
  refine ⟨fun inf => ?_,b⟩
  obtain ⟨nz,eq⟩ := infinity nx zero inf
  have prod : hProduct p t z ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => radial_ne ht nx zero _
  have force := congrFun zero (.inl (.inl (some 0)))
  simp [homogeneous,radial,inf,eq,nz,b,prod,ht.ne'] at force

end
end Max.Hypotheses.PolyMax.Sheet.Monic
