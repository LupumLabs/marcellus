import Max.Arithmetic.DyadicDepth
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.GroupTheory.Index

/-!. Reflection of the two axes gives an integral bound on the
cokernel of the sum of the two shifts. -/

namespace Max.Arithmetic.DyadicReflection

open DyadicExchange Module Submodule Matrix

set_option autoImplicit false

noncomputable section

section Index

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- A cover modulo K and a subgroup of relations give an index divisibility. -/
private theorem cover (A D : AddSubgroup X) (H K : AddSubgroup Y) (f : X →+ Y)
    (hD : D ≤ A) (hK : K ≤ H) (hs : H ≤ A.map f ⊔ K) (hr : D ≤ K.comap f) :
    K.relIndex H * A.index ∣ D.index := by
  have hd : K.relIndex H ∣ K.relIndex (A.map f) := by
    rw [← AddSubgroup.relIndex_sup_right (A.map f) K, ← AddSubgroup.relIndex_mul_relIndex _ _ _ hK hs]
    exact dvd_mul_right _ _
  rw [← AddSubgroup.relIndex_comap] at hd
  rw [← AddSubgroup.relIndex_mul_index hD]
  exact mul_dvd_mul_right (hd.trans (AddSubgroup.relIndex_dvd_of_le_left A hr)) _

variable [Free ℤ X] [Module.Finite ℤ X]

/-- The usual change of lattice formula also holds for singular maps.
In that case the target quotient is infinite. -/
theorem index_map (A : Submodule ℤ X) (f : X →ₗ[ℤ] X) :
    (A.map f).toAddSubgroup.index = A.toAddSubgroup.index * (LinearMap.det f).natAbs := by
  change (A.toAddSubgroup.map f.toAddMonoidHom).index = _
  by_cases hd : LinearMap.det f = 0
  · have hz : f.toAddMonoidHom.range.index = 0 := by
      let d := f.toAddMonoidHom.range.index
      let g := ((d : ℤ) • (LinearMap.id : X →ₗ[ℤ] X)).codRestrict f.range (fun x => by
        change (d : ℤ) • x ∈ f.range
        rw [natCast_zsmul]
        exact f.toAddMonoidHom.range.nsmul_index_mem x)
      obtain ⟨u, hu⟩ := Module.projective_lifting_property f.rangeRestrict g
        (LinearMap.range_eq_top.mp f.range_rangeRestrict)
      have he : f.comp u = (d : ℤ) • (LinearMap.id : X →ₗ[ℤ] X) := by
        exact congrArg (fun l => f.range.subtype.comp l) hu
      have hh := congrArg LinearMap.det he
      rw [LinearMap.det_comp, hd, zero_mul, LinearMap.det_smul, LinearMap.det_id, mul_one] at hh
      by_contra hn
      exact pow_ne_zero _ (show (d : ℤ) ≠ 0 by exact_mod_cast hn) hh.symm
    rw [AddSubgroup.index_map, hz, hd]
    simp
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp
    (by_contra fun h => hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
  rw [AddSubgroup.index_map_of_injective _ (show Function.Injective f.toAddMonoidHom from hi)]
  exact congrArg (_ * ·) (natAbs_det_equiv f.range (LinearEquiv.ofInjective f hi)).symm

private theorem relative (H : Submodule ℤ X) (F : X →ₗ[ℤ] X)
    (h : H.map F ≤ H) (hn : Nat.card (X ⧸ H) ≠ 0) :
    (H.map F).toAddSubgroup.relIndex H.toAddSubgroup = (LinearMap.det F).natAbs := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < H.toAddSubgroup.index from Nat.pos_of_ne_zero hn)
  rw [AddSubgroup.relIndex_mul_index (show (H.map F).toAddSubgroup ≤ H.toAddSubgroup from h),
    index_map, mul_comm]

private def reflect (X : Type) [AddCommGroup X] : (X × X) →ₗ[ℤ] (X × X) :=
  let a := LinearMap.fst ℤ X X
  let b := LinearMap.snd ℤ X X
  (a + b).prod (a - b)

private theorem reflect_det :
    (LinearMap.det (reflect X)).natAbs = 2 ^ finrank ℤ X := by
  have hs : (reflect X).comp (reflect X) = (2 : ℤ) • (LinearMap.id : X × X →ₗ[ℤ] X × X) := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (x + y + (x - y), x + y - (x - y)) = (2 : ℤ) • (x, y)
    rw [two_smul]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  have hd := congrArg LinearMap.det hs
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_prod,
    pow_add] at hd
  apply Nat.pow_left_injective (n := 2) (by decide)
  simpa only [sq, Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl] using congrArg Int.natAbs hd

end Index

section Pairs

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Free ℤ X] [Module.Finite ℤ X] [Free ℤ Y] [Module.Finite ℤ Y]

/-- The pairs (e + tf, e - tf) are relations. Their index in the
ambient product retains one factor of two for each coordinate. -/
private theorem reflection_dvd (A E : Submodule ℤ X) (H : Submodule ℤ Y)
    (t : X →ₗ[ℤ] X) (F : Y →ₗ[ℤ] Y) (L R : X →ₗ[ℤ] Y)
    (hn : Nat.card (Y ⧸ H) ≠ 0) (hf : H.map F ≤ H)
    (he : E ≤ A) (ht : E.map t ≤ A)
    (hs : H ≤ A.map L ⊔ H.map F)
    (hev : E ≤ (H.map F).comap (L - R))
    (hod : E.map t ≤ (H.map F).comap (L + R)) :
    (LinearMap.det F).natAbs * (Nat.card (X ⧸ A) * Nat.card (X ⧸ A)) ∣
      (Nat.card (X ⧸ E) * (Nat.card (X ⧸ E) * (LinearMap.det t).natAbs)) * 2 ^ finrank ℤ X := by
  let D := (E.prod (E.map t)).map (reflect X)
  let f := L.coprod (-R)
  let K := H.map F
  have hD : D ≤ A.prod A := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨A.add_mem (he hx) (ht hy), A.sub_mem (he hx) (ht hy)⟩
  have hker : D ≤ K.comap f := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change L (x + y) + -R (x - y) ∈ K
    rw [map_add, map_sub, show L x + L y + -(R x - R y) = L x - R x + (L y + R y) by abel]
    exact K.add_mem (hev hx) (hod hy)
  have hsurj : H.toAddSubgroup ≤
      (A.prod A).toAddSubgroup.map f.toAddMonoidHom ⊔ K.toAddSubgroup := by
    intro u hu
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp (hs hu)
    refine AddSubgroup.mem_sup.mpr ⟨_, ⟨(x, 0), ⟨hx, A.zero_mem⟩, ?_⟩, y, hy, rfl⟩
    change L x + -R 0 = L x
    rw [map_zero, neg_zero, add_zero]
  have h := cover (A.prod A).toAddSubgroup D.toAddSubgroup H.toAddSubgroup
    K.toAddSubgroup f.toAddMonoidHom hD hf hsurj hker
  have hp (U V : Submodule ℤ X) :
      (U.prod V).toAddSubgroup.index = U.toAddSubgroup.index * V.toAddSubgroup.index :=
    AddSubgroup.index_prod U.toAddSubgroup V.toAddSubgroup
  unfold D K at h
  rw [relative H F hf hn, hp, index_map, hp, index_map, reflect_det] at h
  exact h

end Pairs

section Axes

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Modulo the sum of the shifts, each step on the second axis
is the negative of a step on the first axis. -/
private theorem move (H : Submodule ℤ Y) (F : Y →ₗ[ℤ] Y) (b : ℕ → ℕ → ℕ → Y)
    (hb : ∀ x y z, b x y z ∈ H)
    (hF : ∀ x y z, F (b x y z) = b (x+1) y z + b x (y+1) z) (x y z : ℕ) :
    (H.map F).mkQ (b x y z) = (-1 : ℤ)^y • (H.map F).mkQ (b (x+y) 0 z) := by
  induction y generalizing x with
  | zero => simp
  | succ y ih =>
    have h : (H.map F).mkQ (b (x+1) y z + b x (y+1) z) = 0 := by
      exact (Quotient.mk_eq_zero _).mpr ⟨_, hb x y z, hF x y z⟩
    rw [map_add, add_comm, add_eq_zero_iff_eq_neg] at h
    rw [h, ih, pow_succ', mul_smul, neg_one_smul, show x+1+y = x+y.succ by omega]

variable [Free ℤ X] [Module.Finite ℤ X] [Free ℤ Y] [Module.Finite ℤ Y]

private theorem axes_dvd (A E : Submodule ℤ X) (H : Submodule ℤ Y)
    (c : ℕ → ℕ → X) (b : ℕ → ℕ → ℕ → Y)
    (t : X →ₗ[ℤ] X) (F : Y →ₗ[ℤ] Y) (L R : X →ₗ[ℤ] Y)
    (hA : A = span ℤ (Set.range fun p : ℕ × ℕ => c p.1 p.2))
    (hE : E = span ℤ (Set.range fun p : ℕ × ℕ => c (2*p.1) p.2))
    (hH : H = span ℤ (Set.range fun p : ℕ × ℕ × ℕ => b p.1 p.2.1 p.2.2))
    (hfull : Nat.card (Y ⧸ H) ≠ 0)
    (ht : ∀ x z, t (c x z) = c (x+1) z)
    (hF : ∀ x y z, F (b x y z) = b (x+1) y z + b x (y+1) z)
    (hL : ∀ x z, L (c x z) = b x 0 z)
    (hR : ∀ x z, R (c x z) = b 0 x z) :
    (LinearMap.det F).natAbs * (Nat.card (X ⧸ A) * Nat.card (X ⧸ A)) ∣
      (Nat.card (X ⧸ E) * (Nat.card (X ⧸ E) * (LinearMap.det t).natAbs)) * 2 ^ finrank ℤ X := by
  have hc (x z : ℕ) : c x z ∈ A := hA.symm ▸ subset_span ⟨(x, z), rfl⟩
  have hb (x y z : ℕ) : b x y z ∈ H := hH.symm ▸ subset_span ⟨(x, y, z), rfl⟩
  have hm := move H F b hb hF
  apply reflection_dvd A E H t F L R hfull
  · rw [map_le_iff_le_comap]
    conv_lhs => rw [hH]
    rw [span_le, Set.range_subset_iff]
    rintro ⟨x, y, z⟩
    change F (b x y z) ∈ H
    rw [hF]
    exact H.add_mem (hb _ _ _) (hb _ _ _)
  · rw [hE, span_le, Set.range_subset_iff]
    exact fun _ => hc _ _
  · rw [map_le_iff_le_comap, hE, span_le, Set.range_subset_iff]
    rintro ⟨x, z⟩
    change t (c (2*x) z) ∈ A
    rw [ht]
    exact hc _ _
  · conv_lhs => rw [hH]
    rw [span_le, Set.range_subset_iff]
    rintro ⟨x, y, z⟩
    let u := (-1 : ℤ)^y • b (x+y) 0 z
    have hu : u ∈ A.map L := (A.map L).smul_mem _ ⟨_, hc _ _, hL _ _⟩
    have hv : b x y z - u ∈ H.map F := by
      apply (Submodule.Quotient.eq _).mp
      change (H.map F).mkQ _ = (H.map F).mkQ u
      unfold u
      rw [hm, map_smul]
    exact Submodule.mem_sup.mpr ⟨u, hu, _, hv, add_sub_cancel _ _⟩
  · rw [hE, span_le, Set.range_subset_iff]
    rintro ⟨x, z⟩
    change L (c (2*x) z) - R (c (2*x) z) ∈ H.map F
    rw [hL, hR, ← Submodule.Quotient.eq]
    simpa [pow_mul] using (hm 0 (2*x) z).symm
  · rw [map_le_iff_le_comap, hE, span_le, Set.range_subset_iff]
    rintro ⟨x, z⟩
    change L (t (c (2*x) z)) + R (t (c (2*x) z)) ∈ H.map F
    rw [ht, hL, hR, ← Quotient.mk_eq_zero]
    change (H.map F).mkQ (_ + _) = 0
    rw [map_add, hm 0 (2*x+1) z]
    simp [pow_succ, pow_mul]

end Axes

private theorem depth_natAbs (d : ℤ) : depth (d.natAbs : ℤ) = depth d := by
  rw [depth_eq, depth_eq]
  exact (Int.natCast_emultiplicity 2 d.natAbs).trans (Int.emultiplicity_natAbs 2 d)

/-- Bound the determinant of the shift sum by the even-column index
relative to the full column lattice. Only the bivariate lattice needs
a full-rank hypothesis. -/
theorem bound {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A E : Submodule ℤ (I → ℤ)) (H : Submodule ℤ (J → ℤ))
    (c : ℕ → ℕ → I → ℤ) (b : ℕ → ℕ → ℕ → J → ℤ)
    (t : Matrix I I ℤ) (F : Matrix J J ℤ)
    (L R : (I → ℤ) →ₗ[ℤ] (J → ℤ))
    (hA : A = span ℤ (Set.range fun p : ℕ × ℕ => c p.1 p.2))
    (hE : E = span ℤ (Set.range fun p : ℕ × ℕ => c (2*p.1) p.2))
    (hH : H = span ℤ (Set.range fun p : ℕ × ℕ × ℕ => b p.1 p.2.1 p.2.2))
    (hfull : Nat.card ((J → ℤ) ⧸ H) ≠ 0)
    (ht : ∀ x z, t *ᵥ c x z = c (x+1) z)
    (hF : ∀ x y z, F *ᵥ b x y z = b (x+1) y z + b x (y+1) z)
    (hL : ∀ x z, L (c x z) = b x 0 z)
    (hR : ∀ x z, R (c x z) = b 0 x z)
    (hodd : Odd t.det) :
    depth F.det + 2 * depth (Nat.card ((I → ℤ) ⧸ A) : ℤ) ≤
      Fintype.card I + 2 * depth (Nat.card ((I → ℤ) ⧸ E) : ℤ) := by
  have hd := axes_dvd A E H c b t.toLin' F.toLin' L R hA hE hH hfull ht hF hL hR
  rw [LinearMap.det_toLin', LinearMap.det_toLin', finrank_pi] at hd
  have hv := depth_le_iff.mpr (fun _ h => dvd_trans h (Nat.cast_dvd_cast (α := ℤ) hd))
  have hp : depth ((2 : ℤ) ^ Fintype.card I) = Fintype.card I := by
    rw [depth_eq, emultiplicity_pow_self (by decide) Int.prime_two.not_unit]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, depth_mul, depth_natAbs, hp,
    (depth_zero_iff _).mpr hodd, add_zero] at hv
  rw [two_mul, two_mul, add_comm (Fintype.card I : ℕ∞)]
  exact hv

end

end Max.Arithmetic.DyadicReflection
