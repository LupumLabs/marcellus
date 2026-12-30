import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRefuge
import Mathlib.Data.Set.Card

/-! # A positive penalty with few exceptional slices

On the perturbed boundary the spatial critical equations reduce the
high powers of the spatial variables. The boundary equation itself
then reduces the same power of time. No genericity hypothesis on
the original polynomial or the time function is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePenalty

open JointSliceRefuge MvPolynomial Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem enumerate {α : Type*} {b : ℕ} (S : Set α)
    (bound : ∀ T : Finset α, (T : Set α) ⊆ S → T.card ≤ b) :
    ∃ T : Finset α, T.card ≤ b ∧ (T : Set α) = S := by
  have finite : S.Finite := by
    by_contra inf
    obtain ⟨T,sub,eq⟩ := Set.Infinite.exists_subset_card_eq inf (b+1)
    have := bound T sub
    omega
  exact ⟨finite.toFinset,bound _ finite.coe_toFinset.le,finite.coe_toFinset⟩

variable {σ : Type*} {p : MvPolynomial σ ℝ} {D : ℕ}

theorem sub_le (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [show p - q = p + C (-1:ℝ) * q by simp [sub_eq_add_neg]]
  exact (totalDegree_add ..).trans (max_le_max le_rfl
    ((totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add])))

variable [Fintype σ]

def penalty (σ : Type*) [Fintype σ] (D : ℕ) : MvPolynomial σ ℝ :=
  1 + ∑ j, X j ^ (2*D+2)

def cut (p : MvPolynomial σ ℝ) (D : ℕ) (ε : ℝ) :=
  p - C ε * penalty σ D

theorem positive (x : σ → ℝ) (D : ℕ) : 0 < eval x (penalty σ D) := by
  simp only [penalty,map_add,map_one,map_sum,map_pow,eval_X]
  refine add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => ?_)
  rw [show 2*D+2 = (D+1)*2 by omega,pow_mul]
  exact sq_nonneg _

theorem inside {ε : ℝ} (he : 0 < ε) {x : σ → ℝ} (hx : 0 ≤ eval x (cut p D ε)) :
    0 < eval x p := by
  rw [cut,map_sub,map_mul,eval_C,sub_nonneg] at hx
  exact (mul_pos he (positive x D)).trans_le hx

theorem degree (deg : p.totalDegree ≤ D) (ε : ℝ) :
    (cut p D ε).totalDegree ≤ 2*D+2 := by
  refine (sub_le ..).trans (max_le (by omega) ((totalDegree_mul ..).trans ?_))
  rw [totalDegree_C,zero_add,penalty]
  exact (totalDegree_add ..).trans (max_le (by simp)
    (totalDegree_finsetSum_le fun _ _ => by simp))

private theorem partial_deg (deg : p.totalDegree ≤ D) (i : σ) : (pderiv i p).totalDegree ≤ D := by
  rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans (le_trans ?_ ((le_totalDegree hs).trans deg))
  rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype s _ (by simp)]
  exact sum_le_sum fun j _ => tsub_le_self

private def reduce (p : MvPolynomial σ ℝ) (D : ℕ) (ε : ℝ) (j : σ) :=
  X j * (C (ε * (((2*D+1:ℕ):ℝ)+1))⁻¹ * pderiv j p)

private theorem spatial {ε : ℝ} (he : 0 < ε) (x : σ → ℝ) (j : σ)
    (hz : eval x (pderiv j (cut p D ε)) = 0) :
    x j ^ (2*D+2) = eval x (reduce p D ε j) := by
  have diff : pderiv j (penalty σ D) =
      (((2*D+1:ℕ):MvPolynomial σ ℝ)+1) * X j ^ (2*D+1) := by
    rw [penalty,map_add,map_sum,sum_eq_single j]
    · simp
      ring
    · intro k _ nk
      simp [pderiv_X_of_ne nk]
    · simp
  rw [cut,map_sub,pderiv_C_mul,diff] at hz
  simp only [map_sub,map_mul,eval_C,map_add,map_natCast,map_one,map_pow,eval_X] at hz
  rw [reduce,map_mul,eval_X,map_mul,eval_C,sub_eq_zero.mp hz,← mul_assoc ε,
    inv_mul_cancel_left₀ (by positivity),pow_succ']

private theorem count (deg : p.totalDegree ≤ D) {ε : ℝ} (he : 0 < ε) (i : σ)
    (T : Finset (σ → ℝ)) (bad : ∀ x ∈ T, ¬ Regular (cut p D ε) i x) :
    T.card ≤ (2*D+2) ^ Fintype.card σ := by
  let r := reduce p D ε
  let s := C ε⁻¹ * p - 1 - ∑ j ∈ univ.erase i, r j
  have dr (j) : (r j).totalDegree ≤ 2*D+1 := by
    refine (totalDegree_mul ..).trans ((add_le_add le_rfl (totalDegree_mul ..)).trans ?_)
    rw [totalDegree_C,totalDegree_X]
    have := partial_deg deg j
    omega
  rw [← Fintype.card_coe]
  apply power_system_bound (x := fun z : T => z.val) Subtype.val_injective
    (f := fun j => if j = i then s else r j)
  · intro j
    split
    · apply Nat.lt_succ_of_le
      refine (sub_le ..).trans (max_le ((sub_le ..).trans (max_le ?_ (by simp)))
        (totalDegree_finsetSum_le fun k _ => dr k))
      exact (totalDegree_mul ..).trans (by rw [totalDegree_C]; omega)
    exact Nat.lt_succ_of_le (dr j)
  intro z j
  let x := z.val
  have h := bad x z.property
  simp only [Regular,not_or,not_not,not_exists] at h
  have red (k) (ne : k ≠ i) : x k ^ (2*D+2) = eval x (r k) :=
    spatial he x k (by by_contra hn; exact h.2 k ⟨ne,hn⟩)
  split
  · subst j
    have eq := h.1
    rw [cut,map_sub,map_mul,eval_C,penalty,map_add,map_one,map_sum] at eq
    dsimp only [s]
    rw [map_sub,map_sub,map_mul,eval_C,sub_eq_zero.mp eq,inv_mul_cancel_left₀ he.ne',
      map_one,map_sum,← sum_erase_add _ (fun j => eval x (X j ^ (2*D+2))) (mem_univ i)]
    simp only [map_pow,eval_X]
    rw [sum_congr (s₂ := univ.erase i) rfl (fun k hk => red k (mem_erase.mp hk).1)]
    change x i ^ (2*D+2) = _
    ring
  exact red j (by assumption)

/-- The exceptional times are uniform over compact windows and all components. -/
theorem events (deg : p.totalDegree ≤ D) {ε : ℝ} (he : 0 < ε) (i : σ) :
    ∃ B : Finset ℝ, B.card ≤ (2*D+2) ^ Fintype.card σ ∧
      ∀ x : σ → ℝ, x i ∉ B → Regular (cut p D ε) i x := by
  obtain ⟨T,ht,eq⟩ := enumerate {x | ¬ Regular (cut p D ε) i x}
    (fun T sub => count deg he i T (fun x hx => sub hx))
  refine ⟨T.image (· i),card_image_le.trans ht,fun x hx => ?_⟩
  by_contra bad
  exact hx (mem_image.mpr ⟨x,show x ∈ (T : Set _) by rw [eq]; exact bad,rfl⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePenalty
