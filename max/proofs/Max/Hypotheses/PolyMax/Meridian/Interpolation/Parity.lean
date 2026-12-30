import Max.Hypotheses.PolyMax.Meridian.Interpolation.Normalize
import Max.Hypotheses.PolyMax.Meridian.Signs.Gap

/-! # The exact signs of the interpolating vector

The parity law for a meridian configuration reads directly on a
prescription. Matching these parities is necessary and sufficient for
any ordered sign pattern, with the first strength fixing its scale.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

open Electrostatics Orders Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] (F : Family ι) {n : ℕ}
  {a q s : Fin (n+1) → ℝ}

/-- Prescribed axial order in an open interval. -/
def gapOrder (u v : ℝ) : ℕ :=
  ∑ i, if (F.target i).z.im = 0 ∧ (F.target i).z.re ∈ Set.Ioo u v
    then (F.target i).order else 0

variable {F}

theorem Realizes.gapOrder_eq (h : F.Realizes a q) (size : n = F.cost)
    (inj : Function.Injective a) (inside : ∀ j, a j ∈ F.domain)
    (S : Orders a q) (i : Fin n) :
    S.gapOrder i = F.gapOrder (a i.castSucc) (a i.succ) := by
  classical
  let z := fun j => (F.target j).z
  let gap := fun x : ℂ => x.im = 0 ∧ x.re ∈ Set.Ioo (a i.castSucc) (a i.succ)
  have gap_eq : S.roots.filter gap = (univ.filter fun j => gap (z j)).image z := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨mem,hx⟩
      obtain ⟨j,hj⟩ := (h.roots _).mp ((S.mem_iff x).mp mem)
      have eq : z j = x := by
        change representative (embed x) = z j at hj
        rw [← hj,representative_embed,abs_of_nonneg hx.1.ge]
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hx⟩,eq⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(S.mem_iff _).mpr ((h.roots _).mpr ⟨j,(F.target j).embed_mem⟩),
        (mem_filter.mp hj).2⟩
  have ord := (F.exhaust (congrArg Nat.succ size) inj inside h.prescribed h.nonzero S).2.1
  change ∑ x ∈ S.roots.filter gap, S.order x = _
  rw [gap_eq,sum_image F.distinct.injOn,gapOrder,← sum_filter]
  exact sum_congr rfl fun j _ => ord ⟨j,⟨0,(F.target j).copies_pos⟩⟩

theorem Realizes.gap_sign (h : F.Realizes a q) (size : n = F.cost)
    (mono : StrictMono a) (inside : ∀ j, a j ∈ F.domain) (i : Fin n) :
    q i.castSucc * q i.succ * (-1 : ℝ)^(F.gapOrder (a i.castSucc) (a i.succ)) < 0 := by
  obtain ⟨S⟩ := exists_orders mono.injective h.nonzero
  rw [← h.gapOrder_eq size mono.injective inside S]
  exact S.gap_sign mono h.nonzero i

/-- The signs at one endpoint determine the signs throughout the array. -/
private theorem agree (a s q : Fin (n+1) → ℝ) (F : Family ι)
    (start : 0 < q 0 * s 0)
    (actual : ∀ i : Fin n, q i.castSucc * q i.succ *
      (-1 : ℝ)^(F.gapOrder (a i.castSucc) (a i.succ)) < 0)
    (desired : ∀ i : Fin n, s i.castSucc * s i.succ *
      (-1 : ℝ)^(F.gapOrder (a i.castSucc) (a i.succ)) < 0) :
    ∀ j, 0 < q j * s j := by
  intro j
  induction j using Fin.induction with
  | zero => exact start
  | succ i ih =>
    have pos := mul_pos_of_neg_of_neg (actual i) (desired i)
    rw [mul_mul_mul_comm,← sq,← pow_mul,mul_comm _ 2,pow_mul,neg_sq,one_pow,one_pow,mul_one,
      mul_mul_mul_comm] at pos
    exact pos_of_mul_pos_right pos ih.le

variable (F)

/-- A sign template need only match the prescribed gap parities. -/
theorem solve_signs (size : n = F.cost) (mono : StrictMono a)
    (inside : ∀ j, a j ∈ F.domain) (nz : ∀ j, s j ≠ 0)
    (desired : ∀ i : Fin n, s i.castSucc * s i.succ *
      (-1 : ℝ)^(F.gapOrder (a i.castSucc) (a i.succ)) < 0) :
    ∃ q : Fin (n+1) → ℝ, q 0 = s 0 ∧ (∀ j, 0 < q j * s j) ∧ F.Realizes a q ∧
      ∀ p, F.Prescribed a p → p 0 = s 0 → p = q := by
  obtain ⟨q,eq,h,uniq⟩ := F.solve_at (congrArg Nat.succ size) mono.injective inside 0 (nz 0)
  exact ⟨q,eq,agree a s q F (by rw [eq]; exact mul_self_pos.mpr (nz 0))
    (h.gap_sign size mono inside) desired,h,uniq⟩

/-- Characterization of all compatible ordered sign templates. -/
theorem signs_iff (size : n = F.cost) (mono : StrictMono a)
    (inside : ∀ j, a j ∈ F.domain) (nz : ∀ j, s j ≠ 0) :
    (∃ q, F.Realizes a q ∧ ∀ j, 0 < q j * s j) ↔
    ∀ i : Fin n, s i.castSucc * s i.succ *
      (-1 : ℝ)^(F.gapOrder (a i.castSucc) (a i.succ)) < 0 := by
  constructor
  · rintro ⟨q,h,pos⟩ i
    have b := mul_neg_of_pos_of_neg (mul_pos (pos i.castSucc) (pos i.succ))
      (h.gap_sign size mono inside i)
    rw [mul_mul_mul_comm (q i.castSucc),mul_mul_mul_comm,← sq] at b
    exact neg_of_mul_neg_right b (sq_nonneg _)
  · intro desired
    obtain ⟨q,_,pos,h,_⟩ := F.solve_signs size mono inside nz desired
    exact ⟨q,h,pos⟩

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation.Family
