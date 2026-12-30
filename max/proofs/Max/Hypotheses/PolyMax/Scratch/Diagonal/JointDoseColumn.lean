import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePopulation

/-! # How many agreeing targets can fail to protect a pair?

Fix one real edge of F, either orientation, and one position on
it. Test any subset of agreeing donors against the same projected
demand. Count failures by total projected capacity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseColumn

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointMixedMinority JointMixedMate JointOrderStar
open JointBridgeEnd JointBridgeRequest Finset
open JointDoseInventory JointCycleEnds JointCyclePairing JointCycleInventory
open JointOrderReuse JointBridgeSection JointDoseForce JointDoseMargin
open SignSpread.EventModel JointMixedLocus
open JointDosePopulation
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y u v : Space}
  {k : Axis} {w : JointMixedSliceMap.Point}

theorem certifies (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hi : i ∈ users p q j T F u v)
    (hl : l ∈ senders j) (same : Agree p q i l j u k m)
    (high : Crosses p q i l j u k) :
    u ∈ labels (certain p q j T F m) l ∧ v ∈ labels (certain p q j T F m) l := by
  have act := (mem_filter.mp hi).1
  have tu := (good.start act).1
  have eq := (mem_filter.mp hi).2
  have old := used r big sub act
  rw [eq] at old
  have tv := old.2.1
  have ask : asks p q j T F m l u v := ⟨i,hi,k,same⟩
  have hit : sees p q j T F m (fun i l x k => Crosses p q i l j x k) l u v :=
    ⟨i,hi,k,same,high⟩
  rcases old.1 with a|a
  · have he : (l,u,v) ∈ certain p q j T F m :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,mem_product.mpr ⟨tu,tv⟩⟩,
        a.2.2.1,a.2.2.2.1,.inl ask⟩,.inl hit⟩
    exact ⟨mem.mpr ⟨_,he,rfl,mem_insert_self ..⟩,mem.mpr ⟨_,he,rfl,by simp [endsOf]⟩⟩
  have he : (l,v,u) ∈ certain p q j T F m :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,mem_product.mpr ⟨tv,tu⟩⟩,
      a.2.2.1,a.2.2.2.1,.inr ask⟩,.inr hit⟩
  exact ⟨mem.mpr ⟨_,he,rfl,by simp [endsOf]⟩,mem.mpr ⟨_,he,rfl,mem_insert_self ..⟩⟩

theorem saves (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hi : i ∈ users p q j T F u v)
    (hl : l ∈ senders j) (same : Agree p q i l j u k m)
    (high : Crosses p q i l j u k) :
    u ∈ saved p q j T F m l ∧ v ∈ saved p q j T F m l := by
  have mono : labels (certain p q j T F m) l ⊆ saved p q j T F m l := by
    intro z hz
    obtain ⟨e,h,a,b⟩ := mem.mp hz
    exact mem.mpr ⟨e,lower r big sub good h,a,b⟩
  exact (certifies r big sub good hi hl same high).imp (fun h => mono h) (fun h => mono h)

def Affordable {ι : Type*} (S : Finset ι) (c : ι → ℝ) (z : ℝ) (H : ℕ) :=
  0 < z ∧ 250001 * (∑ l ∈ S, c l) ≤ H * (250000*z)

theorem price {ι : Type*} {S V : Finset ι} {c : ι → ℝ} {z : ℝ} {H : ℕ}
    (budget : Affordable S c z H) (nn : ∀ l ∈ S, 0 ≤ c l)
    (sub : V ⊆ S) (test : ∀ l ∈ V, 250000*z ≤ 250001*c l) :
    V.card ≤ H := by
  have eq : (V.card:ℝ) * (250000*z) ≤ H * (250000*z) := by
    calc
      _ = ∑ _l ∈ V, 250000*z := by simp
      _ ≤ ∑ l ∈ V, 250001*c l := sum_le_sum test
      _ = 250001 * ∑ l ∈ V, c l := (Finset.mul_sum ..).symm
      _ ≤ 250001 * ∑ l ∈ S, c l := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (fun l h _ => nn l h)) (by norm_num)
      _ ≤ _ := budget.2
  exact_mod_cast le_of_mul_le_mul_right eq (mul_pos (by norm_num) budget.1)

/-- A failed comparison costs strictly more than the threshold.
At an integral budget the final unit cannot be spent. -/
theorem sharp {ι : Type*} {S V : Finset ι} {c : ι → ℝ} {z : ℝ} {H : ℕ}
    (budget : Affordable S c z (H+1)) (nn : ∀ l ∈ S, 0 ≤ c l)
    (sub : V ⊆ S) (test : ∀ l ∈ V, 250000*z < 250001*c l) :
    V.card ≤ H := by
  rcases V.eq_empty_or_nonempty with rfl | ne
  · simp
  have eq : (V.card:ℝ) * (250000*z) < ((H+1:ℕ):ℝ) * (250000*z) := by
    calc
      _ = ∑ _l ∈ V, 250000*z := by simp
      _ < ∑ l ∈ V, 250001*c l := sum_lt_sum_of_nonempty ne test
      _ = 250001 * ∑ l ∈ V, c l := (Finset.mul_sum ..).symm
      _ ≤ 250001 * ∑ l ∈ S, c l := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (fun l h _ => nn l h)) (by norm_num)
      _ ≤ _ := budget.2
  have small : V.card < H+1 := by
    exact_mod_cast lt_of_mul_lt_mul_right eq (mul_pos (by norm_num) budget.1).le
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseColumn
