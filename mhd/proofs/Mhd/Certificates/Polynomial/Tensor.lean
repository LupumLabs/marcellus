import Mhd.Certificates.Polynomial.Product

/-!
# Sharp isolation on prescribed patterns of changed blocks

Each block is a product of alphabets. Holding all other blocks fixed,
the function must be a sum of terms using at most the block's interaction
budget. This is a separate bound in each block. Terms may couple blocks
and no bound is imposed on the total number of coordinates they use.

On inputs differing from the target in exactly the blocks in s, the best
possible uniform error is the product of the individual errors in s.
A single product of shell polynomials attains the bounds simultaneously.
For the converse, change one block at a time, choosing its new value from
the corresponding slice of the competitor. No separability, symmetry or
finiteness of the alphabets is assumed in that argument.
-/

namespace Mhd.Certificates.Polynomial.Product
noncomputable section

open Finset Mhd.Certificates.Polynomial.SignedMoments

section Block

variable {n k : ℕ} {α : Fin n → Type*}

theorem sample_injective : Function.Injective (sample (n := n)) := by
  intro i j h
  simp [sample] at h
  exact Fin.ext h

theorem sample_ne_one (i : Fin n) : sample i ≠ 1 :=
  (sub_lt_self (1 : ℝ) (by positivity : 0 < ((i.val+1 : ℕ) : ℝ))).ne

/-- Inverse masses of the signed shell rules. Include zero for the case
where there are fewer than k+1 shells and isolation is exact. -/
def shellErrors (n k : ℕ) : Finset ℝ := by
  classical
  exact insert 0 ((univ.powersetCard (k+1)).image
    fun s : Finset (Fin n) => (mass (Exchange.rule sample s))⁻¹)

private theorem zero_mem_shellErrors : 0 ∈ shellErrors n k := by
  classical
  exact mem_insert_self _ _

def blockError (n k : ℕ) : ℝ :=
  (shellErrors n k).max' ⟨0, zero_mem_shellErrors⟩

theorem blockError_nonneg : 0 ≤ blockError n k :=
  le_max' _ _ zero_mem_shellErrors

theorem inverse_mass_le_blockError {s : Finset (Fin n)} (hs : s.card = k+1) :
    (mass (Exchange.rule sample s))⁻¹ ≤ blockError n k := by
  classical
  refine le_max' (shellErrors n k) _ ?_
  exact mem_insert_of_mem (mem_image.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,rfl⟩)

theorem blockError_le_one : blockError n k ≤ 1 := by
  classical
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · exact zero_le_one
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  have hm := Exchange.rule_moments sample_injective (mem_powersetCard.mp hs).2
  have h := abs_sum_le_sum_abs (Exchange.rule sample s) univ
  rw [hm.total, abs_one] at h
  exact inv_le_one_of_one_le₀ h

theorem blockError_eq_zero_iff : blockError n k = 0 ↔ n ≤ k := by
  classical
  constructor
  · intro h
    by_contra! hk
    obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr
      (show k+1 ≤ (univ : Finset (Fin n)).card by simpa using hk)
    have hm := Exchange.rule_moments sample_injective (mem_powersetCard.mp hs).2
    have hm' := abs_sum_le_sum_abs (Exchange.rule sample s) univ
    rw [hm.total,abs_one] at hm'
    have ht := inverse_mass_le_blockError (mem_powersetCard.mp hs).2
    exact (inv_pos.mpr (zero_lt_one.trans_le hm')).not_ge (ht.trans_eq h)
  intro hk
  refine le_antisymm (max'_le _ _ _ ?_) blockError_nonneg
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · exact le_rfl
  obtain ⟨s,hs,_⟩ := mem_image.mp ht
  have h := card_le_univ s
  rw [(mem_powersetCard.mp hs).2, Fintype.card_fin] at h
  omega

/-- Equality at the optimum is allowed here, including zero error. -/
theorem block_minimizer (z : ∀ i, α i) (k : ℕ) :
    ∃ f, Interaction k f ∧ f z = 1 ∧ ∀ x, x ≠ z → |f x| ≤ blockError n k := by
  classical
  by_cases hk : n ≤ k
  · refine ⟨fun x => if x = z then 1 else 0, .term _ univ (by simpa using hk)
      (fun x y h => by rw [funext (fun i => h i (mem_univ _))]), by simp, ?_⟩
    intro x hx
    simpa only [if_neg hx, abs_zero] using (blockError_nonneg (n := n) (k := k))
  obtain ⟨s,hs,_,_,ha,_,_⟩ := Exchange.synthesize sample_injective sample_ne_one
    (show k < Fintype.card (Fin n) by simpa using lt_of_not_ge hk)
  have he := inverse_mass_le_blockError hs
  let d (x : ∀ i, α i) := (univ.filter fun i => x i ≠ z i).card
  have hd : Interaction 1 (fun x => 1 - (d x : ℝ)) := by
    have h (x : ∀ i, α i) : 1 - (d x : ℝ) =
        1 + ∑ i, (if x i ≠ z i then (-1 : ℝ) else 0) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one,sub_eq_add_neg]
    simp_rw [h]
    refine (Interaction.const 1).add (Interaction.sum _ (fun i x =>
      if x i ≠ z i then (-1 : ℝ) else 0) ?_)
    intro i
    refine Interaction.term _ {i} (by simp) fun x y h => ?_
    rw [h i (mem_singleton_self _)]
  refine ⟨_,hd.polynomial (Exchange.normalized sample (fun _ => 1) s k),
    by simpa [d] using ha.1, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < d x := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hn : d x ≤ n := by simpa [d] using card_le_univ (univ.filter fun i => x i ≠ z i)
  simpa only [sample,Nat.sub_add_cancel hp] using (ha.2 ⟨d x - 1,by omega⟩).trans he

/-- A slice can be rescaled by its value at the target. The conclusion
also covers a zero value, where any changed input is a witness. -/
theorem Interaction.block_lower [∀ i, Nontrivial (α i)] {f : (∀ i, α i) → ℝ}
    (hf : Interaction k f) (z : ∀ i, α i) (hn : 0 < n) :
    ∃ x, x ≠ z ∧ blockError n k * |f z| ≤ |f x| := by
  classical
  by_contra! h
  choose y hy using fun i => exists_ne (z i)
  have hpos := (abs_nonneg _).trans_lt (h y (Function.ne_iff.mpr ⟨⟨0,hn⟩,hy _⟩))
  have hz := pos_of_mul_pos_right hpos blockError_nonneg
  have he := pos_of_mul_pos_left hpos (abs_nonneg _)
  have ha : Admits z k (blockError n k) := by
    refine ⟨_, (hf.mul (Interaction.const (k := 0) (f z)⁻¹)), mul_inv_cancel₀
      (abs_pos.mp hz), fun x hx => ?_⟩
    rw [← div_eq_mul_inv,abs_div,div_lt_iff₀ hz]
    exact h x hx
  have hlt : blockError n k < blockError n k := by
    apply (max'_lt_iff _ _).mpr
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have hm := (admits_iff_mass z he).mp ha s (mem_powersetCard.mp hs).2
    exact (inv_lt_iff_one_lt_mul₀' (pos_of_mul_pos_left (zero_lt_one.trans hm) he.le)).mpr hm
  exact lt_irrefl _ hlt

end Block

section Patterns

variable {ι : Type*} [DecidableEq ι] {n k : ι → ℕ}
  {α : (i : ι) → Fin (n i) → Type*} {f : (∀ i j, α i j) → ℝ}

/-- Separate interaction budgets, required for every choice of the
coordinates outside the active block. -/
def Separate (k : ι → ℕ) (f : (∀ i j, α i j) → ℝ) : Prop :=
  ∀ (i : ι) (x : ∀ i j, α i j), Interaction (k i) (fun y => f (Function.update x i y))

/-- Exactly the blocks in s have changed, with at least one changed
coordinate in each. -/
def Pattern (z x : ∀ i j, α i j) (s : Finset ι) : Prop :=
  ∀ i, i ∈ s ↔ x i ≠ z i

omit [DecidableEq ι] in
theorem Pattern.pos {z x : ∀ i j, α i j} {s : Finset ι} (h : Pattern z x s)
    (i : ι) (hi : i ∈ s) : 0 < n i := by
  obtain ⟨j,_⟩ := Function.ne_iff.mp ((h i).mp hi)
  exact Nat.zero_lt_of_lt j.isLt

/-- Each prescribed pattern forces a large error somewhere, even on an
infinite family of blocks, as long as that pattern itself is finite. -/
theorem Separate.pattern_lower [∀ i j, Nontrivial (α i j)] (hf : Separate k f)
    (z : ∀ i j, α i j) (s : Finset ι) (hs : ∀ i ∈ s, 0 < n i) :
    ∃ x, Pattern z x s ∧ (∏ i ∈ s, blockError (n i) (k i)) * |f z| ≤ |f x| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨z,fun i => by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,hb⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    have hxi : x i = z i := by by_contra h; exact hi ((hx i).mpr h)
    obtain ⟨y,hy,he⟩ := (hf i x).block_lower (z i) (hs i (mem_insert_self _ _))
    refine ⟨Function.update x i y,fun j => ?_,?_⟩
    · by_cases hj : j = i
      · subst j
        simp [hy]
      simp only [mem_insert,hj,false_or,Function.update_of_ne hj,hx j]
    rw [← hxi,Function.update_eq_self] at he
    rw [prod_insert hi,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb blockError_nonneg).trans he

variable [Fintype ι]

/-- Multiplying block functions realizes their separate budgets. -/
theorem separate_prod {g : ∀ i, (∀ j, α i j) → ℝ} (hg : ∀ i, Interaction (k i) (g i)) :
    Separate k (fun x => ∏ i, g i (x i)) := by
  intro i x
  let c := ∏ j ∈ univ.erase i, g j (x j)
  have h (y : ∀ j, α i j) : (∏ j, g j (Function.update x i y j)) = g i y * c := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [h]
  exact (hg i).mul (Interaction.const (k := 0) c)

/-- One function attains every pattern bound at once. No nontriviality
assumption is needed for the construction. -/
theorem pattern_minimizer (z : ∀ i j, α i j) (k : ι → ℕ) :
    ∃ f, Separate k f ∧ f z = 1 ∧ ∀ (s : Finset ι) x, Pattern z x s →
      |f x| ≤ ∏ i ∈ s, blockError (n i) (k i) := by
  choose g hg hz he using fun i => block_minimizer (z i) (k i)
  refine ⟨_,separate_prod hg,by simp [hz],fun s x hx => ?_⟩
  rw [abs_prod,← prod_subset (subset_univ s) (f := fun i => |g i (x i)|) ?_]
  · exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i hi => he i _ ((hx i).mp hi))
  intro i _ hi
  have h : x i = z i := by by_contra h; exact hi ((hx i).mpr h)
  rw [h,hz,abs_one]

/-- Exact simultaneous test for any downward-closed error constraints.
The constraints may depend on the pattern. A pattern containing an empty
block cannot occur and so contributes no inequality. -/
theorem pattern_iff [∀ i j, Nontrivial (α i j)] (z : ∀ i j, α i j)
    (P : Finset ι → ℝ → Prop) (hP : ∀ s, Antitone (P s)) :
    (∃ f, Separate k f ∧ f z = 1 ∧ ∀ (s : Finset ι) x, Pattern z x s → P s |f x|) ↔
      ∀ s : Finset ι, (∀ i ∈ s, 0 < n i) → P s (∏ i ∈ s, blockError (n i) (k i)) := by
  constructor
  · rintro ⟨f,hf,hz,h⟩ s hs
    obtain ⟨x,hx,he⟩ := hf.pattern_lower z s hs
    rw [hz,abs_one,mul_one] at he
    exact hP s he (h s x hx)
  intro h
  obtain ⟨f,hf,hz,he⟩ := pattern_minimizer z k
  exact ⟨f,hf,hz,fun s x hx => hP s (he s x hx) (h s hx.pos)⟩

/-- Any chosen family of patterns and arbitrary weak caps, including zero. -/
theorem pattern_caps_iff [∀ i j, Nontrivial (α i j)] (z : ∀ i j, α i j)
    (test : Finset ι → Prop) (cap : Finset ι → ℝ) :
    (∃ f, Separate k f ∧ f z = 1 ∧
      ∀ (s : Finset ι) x, Pattern z x s → test s → |f x| ≤ cap s) ↔
      ∀ s : Finset ι, (∀ i ∈ s, 0 < n i) → test s →
        (∏ i ∈ s, blockError (n i) (k i)) ≤ cap s :=
  pattern_iff z (fun s e => test s → e ≤ cap s) fun _ _ _ h h' ht => h.trans (h' ht)

/-- Strict caps need strict inequalities even when some optimum vanishes. -/
theorem pattern_strict_iff [∀ i j, Nontrivial (α i j)] (z : ∀ i j, α i j)
    (test : Finset ι → Prop) (cap : Finset ι → ℝ) :
    (∃ f, Separate k f ∧ f z = 1 ∧
      ∀ (s : Finset ι) x, Pattern z x s → test s → |f x| < cap s) ↔
      ∀ s : Finset ι, (∀ i ∈ s, 0 < n i) → test s →
        (∏ i ∈ s, blockError (n i) (k i)) < cap s :=
  pattern_iff z (fun s e => test s → e < cap s) fun _ _ _ h h' ht => h.trans_lt (h' ht)

end Patterns

/-- With equal block sizes and budgets, suppression once at least r blocks
have changed costs exactly the r-th power of the single-block error. The
alphabets may still differ between every pair of coordinates. -/
theorem threshold_iff {ι : Type*} [DecidableEq ι] [Fintype ι] {n k r : ℕ}
    {α : ι → Fin n → Type*} [∀ i j, Nontrivial (α i j)] (z : ∀ i j, α i j)
    (hn : 0 < n) (hr : r ≤ Fintype.card ι) (η : ℝ) :
    (∃ f, Separate (fun _ => k) f ∧ f z = 1 ∧
      ∀ (s : Finset ι) x, Pattern z x s → r ≤ s.card → |f x| ≤ η) ↔
      blockError n k ^ r ≤ η := by
  rw [pattern_caps_iff z (fun s => r ≤ s.card) (fun _ => η)]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr
      (show r ≤ (univ : Finset ι).card by simpa using hr)
    have he := (mem_powersetCard.mp hs).2
    simpa only [prod_const,he] using h s (fun _ _ => hn) he.ge
  intro h s _ hs
  rw [prod_const]
  exact (pow_le_pow_of_le_one blockError_nonneg blockError_le_one hs).trans h

end
end Mhd.Certificates.Polynomial.Product
