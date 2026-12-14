import Mhd.Certificates.Polynomial.LagrangeExchange
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Isolating one point of a product grid

Each term may use an arbitrary function of at most k coordinates. On a
binary subgrid, averaging on Hamming shells gives a polynomial of degree
at most k. Conversely, a polynomial in the number of changed coordinates
lifts to the whole grid with the same interaction bound. Thus the exact
tolerance test uses only n scalar samples, independent of the alphabets.
-/

namespace Mhd.Certificates.Polynomial.Product
noncomputable section

open Finset _root_.Polynomial
open Mhd.Certificates.Polynomial.SignedMoments

variable {n k l : ℕ} {α : Fin n → Type*} {η : ℝ}

/-- Finite sums of functions on coordinate subsets of size at most k. -/
inductive Interaction (k : ℕ) : ((∀ i, α i) → ℝ) → Prop where
  | term (f : (∀ i, α i) → ℝ) (s : Finset (Fin n)) (hs : s.card ≤ k)
      (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Interaction k f
  | add {f g} : Interaction k f → Interaction k g → Interaction k (fun x => f x + g x)

def Admits (z : ∀ i, α i) (k : ℕ) (η : ℝ) : Prop :=
  ∃ f, Interaction k f ∧ f z = 1 ∧ ∀ x, x ≠ z → |f x| < η

/-- On shell r use 1-r. The origin is the ordinary moment target 1. -/
def sample (i : Fin n) : ℝ := 1 - (↑(i.val+1) : ℝ)

private theorem shell_count (t : Finset (Fin n)) (r : ℕ) :
    (univ.powersetCard r |>.filter (t ⊆ ·)).card * n.choose t.card =
      n.choose r * r.choose t.card := by
  by_cases h : t.card ≤ r
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h,
      card_univ,Fintype.card_fin,Nat.choose_mul h,mul_comm]
  have he : (univ.powersetCard r |>.filter (t ⊆ ·)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨hs,ht⟩ := mem_filter.mp hs
    exact h ((card_le_card ht).trans_eq (mem_powersetCard.mp hs).2)
  rw [he,card_empty,zero_mul,Nat.choose_eq_zero_of_lt (lt_of_not_ge h),mul_zero]

private theorem shell_indicator (t : Finset (Fin n)) (c : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ t.card ∧ ∀ r : ℕ,
      (∑ s ∈ univ.powersetCard r, if t ⊆ s then c else 0) =
        (n.choose r : ℝ) * p.eval (1-(r : ℝ)) := by
  let a := (n.choose t.card : ℝ)
  let b := (t.card.factorial : ℝ)
  have ha : 0 < a := by
    unfold a
    exact_mod_cast Nat.choose_pos (show t.card ≤ n by simpa using card_le_univ t)
  have hb : 0 < b := by unfold b; exact_mod_cast Nat.factorial_pos t.card
  refine ⟨C (c/(a*b)) * (descPochhammer ℝ t.card).comp (1-X),?_,fun r => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [descPochhammer_natDegree]
    simpa using Nat.mul_le_mul_left t.card (show (1-X : ℝ[X]).natDegree ≤ 1 from
      (natDegree_sub_le _ _).trans (by simp))
  have he : ((univ.powersetCard r |>.filter (t ⊆ ·)).card : ℝ) * a =
      (n.choose r : ℝ) * r.choose t.card := by unfold a; exact_mod_cast shell_count t r
  rw [← sum_filter,sum_const,nsmul_eq_mul,eval_mul,eval_C,eval_comp,eval_sub,eval_one,
    eval_X,sub_sub_cancel,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  change _ = _ * (c/(a*b) * (b * _))
  field_simp
  linarith only [congrArg (fun x : ℝ => x*c) he]

/-- Split off one binary coordinate. The difference term is charged
to the set t of coordinates that must be active. -/
private theorem shell_local (u t : Finset (Fin n)) (f : Finset (Fin n) → ℝ)
    (hf : ∀ a b, (∀ i ∈ u, i ∈ a ↔ i ∈ b) → f a = f b) :
    ∃ p : ℝ[X], p.natDegree ≤ u.card + t.card ∧ ∀ r : ℕ,
      (∑ s ∈ univ.powersetCard r, if t ⊆ s then f s else 0) =
        (n.choose r : ℝ) * p.eval (1-(r : ℝ)) := by
  induction u using Finset.induction_on generalizing t f with
  | empty =>
    have he (s) : f s = f ∅ := hf _ _ (by simp)
    simpa only [he,card_empty,zero_add] using shell_indicator t (f ∅)
  | @insert i u hi ih =>
    let g (s : Finset (Fin n)) := f (s.erase i)
    let h (s : Finset (Fin n)) := f (insert i s) - g s
    have hg (a b) (hab : ∀ j ∈ u, j ∈ a ↔ j ∈ b) : g a = g b := by
      apply hf
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp
      simp only [mem_erase,hab j hj]
    have hh (a b) (hab : ∀ j ∈ u, j ∈ a ↔ j ∈ b) : h a = h b := by
      refine congrArg₂ (· - ·) (hf _ _ ?_) (hg a b hab)
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp
      simp only [mem_insert,hab j hj]
    obtain ⟨p,hp,hp'⟩ := ih t g hg
    obtain ⟨q,hq,hq'⟩ := ih (insert i t) h hh
    refine ⟨p+q,(natDegree_add_le _ _).trans ?_,fun r => ?_⟩
    · rw [card_insert_of_notMem hi]
      have := card_insert_le i t
      omega
    rw [eval_add,mul_add,← hp',← hq',← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : i ∈ s
    · by_cases ht : t ⊆ s <;> simp [insert_subset_iff,hs,h,ht]
    simp [insert_subset_iff,hs,g]

/-- Polynomial of the uniform shell means on the binary subgrid z,y. -/
theorem Interaction.shell {f : (∀ i, α i) → ℝ} (hf : Interaction k f)
    (z y : ∀ i, α i) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ r : ℕ,
      (∑ s ∈ (univ : Finset (Fin n)).powersetCard r,
        f (fun i => if i ∈ s then y i else z i)) =
        (n.choose r : ℝ) * p.eval (1-(r : ℝ)) := by
  induction hf with
  | term f u hu hf =>
    let g (s : Finset (Fin n)) := f (fun i => if i ∈ s then y i else z i)
    obtain ⟨p,hp,he⟩ := shell_local u ∅ g (by
      intro a b hab
      apply hf
      intro i hi
      simp only [hab i hi])
    refine ⟨p,(by simpa using hp : p.natDegree ≤ u.card) |>.trans hu,fun r => ?_⟩
    simpa [g] using he r
  | add _ _ ih jh =>
    obtain ⟨p,hp,hp'⟩ := ih
    obtain ⟨q,hq,hq'⟩ := jh
    refine ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),fun r => ?_⟩
    rw [sum_add_distrib,hp',hq',eval_add,mul_add]

namespace Interaction

variable {f g : (∀ i, α i) → ℝ}

theorem const (c : ℝ) : Interaction (α := α) k (fun _ => c) :=
  term _ ∅ (Nat.zero_le _) fun _ _ _ => rfl

theorem weaken (hf : Interaction k f) (h : k ≤ l) : Interaction l f := by
  induction hf with
  | term f s hs hf => exact term f s (hs.trans h) hf
  | add _ _ ih jh => exact ih.add jh

/-- Tying coordinates together and changing alphabets preserves the order. -/
theorem substitute {m : ℕ} {β : Fin m → Type*} (hf : Interaction k f)
    (σ : Fin n → Fin m) (g : ∀ i, β (σ i) → α i) :
    Interaction k (fun x : ∀ j, β j => f (fun i => g i (x (σ i)))) := by
  induction hf with
  | term f s hs hf =>
    refine term _ (s.image σ) (card_image_le.trans hs) fun x y h => hf _ _ ?_
    intro i hi
    exact congrArg (g i) (h _ (mem_image_of_mem _ hi))
  | add _ _ ih jh => exact ih.add jh

theorem sum {ι : Type*} (s : Finset ι) (f : ι → (∀ i, α i) → ℝ)
    (hf : ∀ i, Interaction k (f i)) : Interaction k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) (k := k) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

theorem mul (hf : Interaction k f) (hg : Interaction l g) :
    Interaction (k+l) (fun x => f x * g x) := by
  induction hf with
  | term f s hs hf =>
    induction hg with
    | term g t ht hg =>
      refine term _ (s ∪ t) ((card_union_le _ _).trans (Nat.add_le_add hs ht)) ?_
      intro x y h
      rw [hf x y (fun i hi => h i (mem_union_left _ hi)),
        hg x y (fun i hi => h i (mem_union_right _ hi))]
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh

theorem pow (hf : Interaction 1 f) (k : ℕ) : Interaction k (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem polynomial (hf : Interaction 1 f) (a : Coeff k) :
    Interaction k (fun x => value a (f x)) := by
  apply sum univ (fun i x => a i * f x ^ i.val)
  intro i
  exact ((const (k := 0) (a i)).mul (hf.pow i.val)).weaken (by omega)

end Interaction

theorem of_samples (z : ∀ i, α i) (a : Coeff k) (h : value a 1 = 1)
    (hb : ∀ i : Fin n, |value a (sample i)| < η) : Admits z k η := by
  classical
  let d (x : ∀ i, α i) := (univ.filter fun i => x i ≠ z i).card
  have hd : Interaction 1 (fun x => 1 - (d x : ℝ)) := by
    have he (x : ∀ i, α i) : 1 - (d x : ℝ) =
        1 + ∑ i, (if x i ≠ z i then (-1 : ℝ) else 0) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one,sub_eq_add_neg]
    simp_rw [he]
    refine (Interaction.const 1).add (Interaction.sum _ (fun i x =>
      if x i ≠ z i then (-1 : ℝ) else 0) ?_)
    intro i
    refine Interaction.term _ {i} (by simp) fun x y h => ?_
    rw [h i (mem_singleton_self _)]
  refine ⟨_,hd.polynomial a,by simpa [d] using h,fun x hx => ?_⟩
  have hp : 0 < d x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hn : d x ≤ n := by simpa [d] using card_le_univ (univ.filter fun i => x i ≠ z i)
  simpa only [sample,Nat.sub_add_cancel hp] using hb ⟨d x - 1,by omega⟩

/-- Exact reduction to n equispaced samples even for nonsymmetric terms. -/
theorem admits_iff [∀ i, Nontrivial (α i)] (z : ∀ i, α i) :
    Admits z k η ↔ ∃ a : Coeff k, value a 1 = 1 ∧ ∀ i : Fin n, |value a (sample i)| < η := by
  refine ⟨?_,fun ⟨a,h,hb⟩ => of_samples z a h hb⟩
  rintro ⟨f,hf,hz,hb⟩
  choose y hy using fun i => exists_ne (z i)
  obtain ⟨p,hp,he⟩ := hf.shell z y
  let a : Coeff k := fun i => p.coeff i.val
  have ha (t : ℝ) : value a t = p.eval t := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),← Fin.sum_univ_eq_sum_range]
    rfl
  refine ⟨a,?_,fun i => ?_⟩
  · rw [ha]
    simpa [hz] using (he 0).symm
  let r := i.val+1
  let s := (univ : Finset (Fin n)).powersetCard r
  have hr : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (show r ≤ n from i.isLt)
  have hs : s.card = n.choose r := by simp [s,card_powersetCard]
  rw [ha]
  apply lt_of_mul_lt_mul_left _ hr.le
  change (n.choose r : ℝ) * |p.eval (1-(r : ℝ))| < _
  rw [← abs_of_pos hr,← abs_mul,← he,abs_of_pos hr]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  conv_rhs => rw [← hs,← nsmul_eq_mul,← sum_const]
  apply sum_lt_sum_of_nonempty (card_pos.mp (by rw [hs]; exact Nat.choose_pos i.isLt))
  intro t ht
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < t.card by
    rw [(mem_powersetCard.mp ht).2]
    exact Nat.succ_pos _)
  apply hb
  intro h
  exact hy j (by simpa [hj] using congrFun h j)

/-- A complete certificate using only supports of size k+1 on the shell grid. -/
theorem admits_iff_mass [∀ i, Nontrivial (α i)] (z : ∀ i, α i) (hη : 0 < η) :
    Admits z k η ↔ ∀ s : Finset (Fin n), s.card = k+1 →
      1 < mass (Exchange.rule sample s) * η := by
  rw [admits_iff,Exchange.strict_iff _ _ hη]
  · intro i j h
    simp [sample] at h
    exact Fin.ext h
  intro i
  exact (sub_lt_self (1 : ℝ) (by positivity : 0 < ((i.val+1 : ℕ) : ℝ))).ne

end
end Mhd.Certificates.Polynomial.Product
