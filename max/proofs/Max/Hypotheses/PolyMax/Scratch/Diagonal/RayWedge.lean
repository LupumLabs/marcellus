import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySelect

/-! # A two-row expansion with bounded coefficients

Apply the determinant identity to sums of scalar differentials.
The same pair of scalar observations pays for the full wedge. Repeated
indices, singular differential pairs and the zero determinant are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayWedge

open RaySurface RayAtlas RayIntegral RayVolume RayRatio Finset
set_option autoImplicit false
noncomputable section

variable {ι κ : Type} [Fintype ι] {B : ℝ} {a : Plane} {f : Plane → Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

abbrev Row := Plane →L[ℝ] ℝ

theorem identity (L : Plane →L[ℝ] Plane) (d : ι → Row) (A : ι → Plane)
    (eq : ∀ v, L v = ∑ i, d i v • A i) :
    L.det = ∑ j : ι × ι, (A j.1).1 * (A j.2).2 * ((d j.1).prod (d j.2)).det := by
  rw [jac,eq,eq,Fintype.sum_prod_type]
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    sum_mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [jac]
  simp only [ContinuousLinearMap.prod_apply]
  ring

theorem select [Nonempty ι] (L : Plane →L[ℝ] Plane) (d : ι → Row) (A : ι → Plane)
    (eq : ∀ v, L v = ∑ i, d i v • A i) (cap : ∀ i, ‖A i‖ ≤ B) :
    ∃ i j, |L.det| ≤ ((Fintype.card ι : ℝ)*B)^2 * |((d i).prod (d j)).det| := by
  let cost (j : ι × ι) := |((d j.1).prod (d j.2)).det|
  obtain ⟨k,_,hi⟩ := exists_max_image univ cost univ_nonempty
  refine ⟨k.1,k.2,?_⟩
  rw [identity L d A eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : ι × ι, B*B * cost k)
  · apply sum_le_sum
    intro j _
    have a : |(A j.1).1| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le _).trans (cap _)
    have b : |(A j.2).2| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (norm_snd_le _).trans (cap _)
    have nn := (norm_nonneg _).trans (cap j.1)
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul a b (abs_nonneg _) nn) (hi j (mem_univ _))
      (abs_nonneg _) (mul_nonneg nn nn)
  rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by unfold cost; ring)

def pairs (T : κ → Frac) (u : κ × κ) : Test := (T u.1,T u.2)

def row (r : Frac) (f : Plane → Space) (a : Plane) : Row :=
  (fderiv ℝ (read r) (f a)).comp (fderiv ℝ f a)

theorem pay [Nonempty ι] (hf : ContDiffAt ℝ 1 f a)
    (T : κ → Frac) (k : ι → κ) (A : ι → Plane) (ok : ∀ i, Valid (T (k i)) (f a))
    (cap : ∀ i, ‖A i‖ ≤ B) (eq : ∀ v, fderiv ℝ (bearing p q ∘ f) a v =
      ∑ i, row (T (k i)) f a v • A i) :
    RaySelect.Pays (pairs T) (((Fintype.card ι : ℝ)*B)^2) p q f a := by
  obtain ⟨i,j,h⟩ := select _ (fun i => row (T (k i)) f a) A eq cap
  refine ⟨(k i,k j),⟨ok i,ok j⟩,?_⟩
  have d (u) := ((RayRatio.smooth (ok u).1).differentiableAt one_ne_zero).hasFDerivAt.comp a
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have same : fderiv ℝ (probe (pairs T (k i,k j)) ∘ f) a =
      (row (T (k i)) f a).prod (row (T (k j)) f a) := ((d i).prodMk (d j)).fderiv
  rwa [same]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayWedge
