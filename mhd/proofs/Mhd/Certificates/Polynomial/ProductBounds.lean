import Mhd.Certificates.Polynomial.Product
import Mhd.Certificates.Polynomial.ChebyshevGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Square-root interaction bounds

Resample the coordinates independently with common probability t.
The average has degree at most the interaction order, and its derivative
at zero adds the effects of all single-coordinate changes. Chebyshev
extremality bounds this sum. A rescaled Chebyshev polynomial of Hamming
distance gives the converse order.
-/

namespace Mhd.Certificates.Polynomial.Product
noncomputable section

open Finset Real _root_.Polynomial _root_.Polynomial.Chebyshev
open Mhd.Certificates.Polynomial.SignedMoments

variable {n k : ℕ} {α : Fin n → Type*} {η : ℝ}

private def average (s : Finset (Fin n)) (g : Finset (Fin n) → ℝ) : ℝ[X] :=
  ∑ t ∈ s.powerset, (1-X)^(s.card-t.card) * X^t.card * C (g t)

private theorem average_insert {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s)
    (g : Finset (Fin n) → ℝ) :
    average (insert i s) g =
      (1-X)*average s g + X*average s (fun t => g (insert i t)) := by
  unfold average
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have := card_le_card (mem_powerset.mp ht)
    rw [card_insert_of_notMem hi,show s.card+1-t.card = s.card-t.card+1 by omega,pow_succ]
    ring
  refine sum_congr rfl fun t ht => ?_
  rw [card_insert_of_notMem hi,card_insert_of_notMem (fun h => hi (mem_powerset.mp ht h)),
    Nat.add_sub_add_right,pow_succ X]
  ring

private theorem average_local (s u : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (hg : ∀ a ⊆ s, ∀ b ⊆ s, (∀ j ∈ u, j ∈ a ↔ j ∈ b) → g a = g b) :
    (average s g).natDegree ≤ u.card := by
  induction s using Finset.induction_on generalizing u g with
  | empty => simp [average]
  | @insert i s hi ih =>
    rw [average_insert hi]
    by_cases hu : i ∈ u
    · have h₀ : (average s g).natDegree ≤ (u.erase i).card := by
        apply ih
        intro a ha b hb hab
        apply hg a (ha.trans (subset_insert _ _)) b (hb.trans (subset_insert _ _))
        intro j hj
        by_cases he : j = i
        · subst j
          exact iff_of_false (fun h => hi (ha h)) (fun h => hi (hb h))
        exact hab j (mem_erase.mpr ⟨he,hj⟩)
      have h₁ : (average s (fun t => g (insert i t))).natDegree ≤ (u.erase i).card := by
        apply ih
        intro a ha b hb hab
        apply hg _ (insert_subset_insert i ha) _ (insert_subset_insert i hb)
        intro j hj
        by_cases he : j = i
        · simp [he]
        simpa [he] using hab j (mem_erase.mpr ⟨he,hj⟩)
      have hd : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      have := card_erase_add_one hu
      refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
        (natDegree_mul_le.trans ?_))
      · omega
      rw [natDegree_X]
      omega
    have he : average s (fun t => g (insert i t)) = average s g := by
      refine sum_congr rfl fun t ht => ?_
      have ht' := mem_powerset.mp ht
      have eq : g (insert i t) = g t := by
        apply hg _ (insert_subset_insert i ht') _ (ht'.trans (subset_insert _ _))
        intro j hj
        simp [show j ≠ i from fun h => hu (h ▸ hj)]
      simp only [eq]
    rw [he,← add_mul,sub_add_cancel,one_mul]
    exact ih _ _ fun a ha b hb => hg a (ha.trans (subset_insert _ _))
      b (hb.trans (subset_insert _ _))

private theorem average_degree {f : (∀ i, α i) → ℝ} (hf : Interaction k f)
    (z y : ∀ i, α i) :
    (average univ (fun t => f (fun i => if i ∈ t then y i else z i))).natDegree ≤ k := by
  induction hf with
  | term f u hu hf =>
    refine (average_local _ u _ ?_).trans hu
    intro a _ b _ hab
    apply hf
    intro i hi
    simp only [hab i hi]
  | add _ _ ih jh =>
    unfold average at *
    simp only [map_add,mul_add,sum_add_distrib]
    exact (natDegree_add_le _ _).trans (max_le ih jh)

private theorem average_bound (s : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (hg : ∀ t, |g t| ≤ 1) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(average s g).eval x| ≤ 1 := by
  induction s using Finset.induction_on generalizing g with
  | empty => simpa [average] using hg ∅
  | @insert i s hi ih =>
    rw [average_insert hi,eval_add,eval_mul,eval_mul,eval_sub,eval_one,eval_X]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2),abs_of_nonneg hx.1]
    exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr hx.2) (ih g hg))
      (mul_le_of_le_one_right hx.1 (ih _ fun t => hg (insert i t)))).trans_eq (sub_add_cancel _ _)

private theorem average_zero (s : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    (average s g).eval 0 = g ∅ ∧
      (derivative (average s g)).eval 0 = ∑ i ∈ s, (g {i} - g ∅) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [average]
  | @insert i s hi ih =>
    rw [average_insert hi,sum_insert hi]
    simp only [map_add,derivative_mul,derivative_X,map_sub,derivative_one,eval_add,eval_mul,
      eval_sub,eval_one,eval_zero,eval_X,(ih g).1,(ih g).2,(ih (fun t => g (insert i t))).1]
    simp
    ring

/-- A bounded k-coordinate interaction cannot have large simultaneous
single-coordinate drops, even on alphabets of different sizes. -/
theorem Interaction.sensitivity {f : (∀ i, α i) → ℝ} (hf : Interaction k f)
    (hb : ∀ x, |f x| ≤ 1) (z y : ∀ i, α i) :
    ∑ i, (f z - f (Function.update z i (y i))) ≤ 2 * (k : ℝ)^2 := by
  let g (s : Finset (Fin n)) := f (fun i => if i ∈ s then y i else z i)
  let p := average univ g
  let q : ℝ[X] := C (1/2) * (1-X)
  have hd : (p.comp q).natDegree ≤ k := by
    have hq : q.natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (average_degree hf z y) hq).trans
      (Nat.mul_one _).le)
  have ht (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |(p.comp q).eval x| ≤ 1 := by
    rw [eval_comp]
    apply average_bound _ _ (fun _ => hb _)
    rw [show q.eval x = 1/2 * (1-x) by simp [q]]
    constructor <;> linarith only [hx.1,hx.2]
  have hc := eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl
    (degree_le_of_natDegree_le hd) ht
  have hq : q.eval 1 = 0 := by simp [q]
  have hq' : (derivative q).eval 1 = -(1/2) := by simp [q,derivative_mul]
  have hp : (derivative p).eval 0 = ∑ i, (g {i} - g ∅) := (average_zero _ g).2
  have hg (i) : g {i} = f (Function.update z i (y i)) := by
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp
    simp [h]
  simp only [Function.iterate_one,derivative_T_eval_one,Int.cast_natCast,derivative_comp,
    eval_mul,eval_comp,hq,hq',hp,hg,show g ∅ = f z by simp [g],sum_sub_distrib] at hc
  rw [sum_sub_distrib]
  linarith only [hc]

/-- Disjoint block changes obey the same budget. Only the positive
drops count. Coordinates that never change can use y i = z i. -/
theorem Interaction.block_sensitivity {m : ℕ} {f : (∀ i, α i) → ℝ} (hf : Interaction k f)
    (hb : ∀ x, |f x| ≤ 1) (z y : ∀ i, α i) (σ : Fin n → Fin m) :
    ∑ j, max (f z - f (fun i => if σ i = j then y i else z i)) 0 ≤ 2 * (k : ℝ)^2 := by
  let b (j : Fin m) := f (fun i => if σ i = j then y i else z i)
  let g (i : Fin n) (a : Bool) := if a then y i else z i
  let a (j : Fin m) := decide (b j ≤ f z)
  have h := (hf.substitute (β := fun _ => Bool) σ g).sensitivity
    (fun _ => hb _) (fun _ => false) a
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) h
  change max (f z - b j) 0 = f z -
    f (fun i => g i (Function.update (fun _ => false) j (a j) (σ i)))
  by_cases hj : b j ≤ f z
  · rw [max_eq_left (sub_nonneg.mpr hj)]
    refine congrArg (f z - ·) (congrArg f ?_)
    funext i
    by_cases hi : σ i = j <;> simp [g,a,hj,hi]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hj))]
  have he : (fun i => g i (Function.update (fun _ => false) j (a j) (σ i))) = z := by
    funext i
    by_cases hi : σ i = j <;> simp [g,a,hj,hi]
  rw [he,sub_self]

/-- A [0,1]-valued test of order k has at most k² disjoint blocks
that individually change the output from one to zero. -/
theorem Interaction.block_count {m : ℕ} {f : (∀ i, α i) → ℝ} (hf : Interaction k f)
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (z y : ∀ i, α i) (σ : Fin n → Fin m)
    (hz : f z = 1) (hy : ∀ j, f (fun i => if σ i = j then y i else z i) = 0) :
    m ≤ k^2 := by
  have hg : Interaction k (fun x => f x + f x + (-1)) :=
    (hf.add hf).add (Interaction.const _)
  have hs := hg.block_sensitivity (fun x => abs_le.mpr (by
    constructor <;> linarith only [(hb x).1,(hb x).2])) z y σ
  simp only [hz,hy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  norm_num at hs
  exact_mod_cast (show (m : ℝ) ≤ (k : ℝ)^2 by linarith only [hs])

/-- Necessary interaction order at any tolerance at most one. -/
theorem Admits.lower [∀ i, Nontrivial (α i)] {z : ∀ i, α i} (h : Admits z k η)
    (hn : 0 < n) (hη : η ≤ 1) :
    (n : ℝ) * (1-η) < 2 * (k : ℝ)^2 := by
  obtain ⟨f,hf,hz,hb⟩ := h
  choose y hy using fun i => exists_ne (z i)
  have h₁ (x) : |f x| ≤ 1 := by
    by_cases hx : x = z
    · simp [hx,hz]
    exact (hb x hx).le.trans hη
  refine lt_of_lt_of_le ?_ (hf.sensitivity h₁ z y)
  conv_lhs => rw [← Fintype.card_fin n,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_lt_sum_of_nonempty (card_pos.mp (by simpa using hn))
  intro i _
  rw [hz]
  apply sub_lt_sub_left
  refine (le_abs_self _).trans_lt (hb _ ?_)
  intro h
  exact hy i (by simpa using congrFun h i)

/-- Excluding the center to tolerance one sixth forces 5n < 12k². -/
theorem Admits.sixth_lower [∀ i, Nontrivial (α i)] {z : ∀ i, α i}
    (h : Admits z k (1/6)) (hn : 0 < n) : 5*n < 12*k^2 := by
  exact_mod_cast (show 5*(n : ℝ) < 12*(k : ℝ)^2 by
    linarith only [h.lower hn (by norm_num)])

/-- Map the nonzero shells to [-1,1] and normalize at the missing shell. -/
theorem admits_chebyshev (z : ∀ i, α i) (hn : 1 < n)
    (hη : 1 < η * (T ℝ k).eval (1+2/((n : ℝ)-1))) : Admits z k η := by
  let a := 2/((n : ℝ)-1)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by unfold a; positivity
  let b := (T ℝ k).eval (1+a)
  have hb : 0 < b := lt_of_lt_of_le (by positivity) (chebyshev_growth ha.le k)
  let p := (T ℝ k).comp (1 + C a * X)
  have hp : p.natDegree ≤ k := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_T,Int.natAbs_natCast]
    have h : (1 + C a * X).natDegree ≤ 1 := (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left k h).trans (Nat.mul_one _).le
  let q := C b⁻¹ * p
  let c : Coeff k := fun i => q.coeff i.val
  have he (x : ℝ) : value c x = (T ℝ k).eval (1+a*x) / b := by
    have hq : q.natDegree ≤ k := (natDegree_C_mul_le _ _).trans hp
    have hc : value c x = q.eval x := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq),← Fin.sum_univ_eq_sum_range]
      rfl
    rw [hc,div_eq_inv_mul]
    simp [q,p]
  refine of_samples z c ?_ fun i => ?_
  · rw [he,mul_one]
    exact div_self hb.ne'
  have hx : 1+a*sample i ∈ Set.Icc (-1 : ℝ) 1 := by
    have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have heq : a*((n : ℝ)-1) = 2 := div_mul_cancel₀ _ (by linarith)
    unfold sample
    push_cast
    constructor
    · linarith only [heq,mul_le_mul_of_nonneg_left hi ha.le]
    linarith only [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) i.val)]
  rw [he,abs_div,abs_of_pos hb,div_lt_iff₀ hb]
  refine lt_of_le_of_lt ?_ hη
  rw [← cos_arccos hx.1 hx.2,T_real_cos]
  exact abs_cos_le_one _

/-- The square-root order is sufficient on every product alphabet. -/
theorem admits_sixth (z : ∀ i, α i) (h : 5*(n-1) < 2*k^2) : Admits z k (1/6) := by
  by_cases hn : 1 < n
  · apply admits_chebyshev z hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have h' : 5*((n : ℝ)-1) < 2*(k : ℝ)^2 := by
      have hc : (5 : ℝ)*↑(n-1 : ℕ) < 2*(k : ℝ)^2 := by exact_mod_cast h
      rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hc
    have ht := chebyshev_growth (by positivity : 0 ≤ 2/((n : ℝ)-1)) k
    have hl : 5 < (k : ℝ)^2 * (2/((n : ℝ)-1)) := by
      rw [← mul_div_assoc,lt_div_iff₀ (by linarith)]
      linarith only [h']
    linarith only [ht,hl]
  classical
  have hk : n ≤ k := by
    by_cases hk : k = 0
    · simp [hk] at h
    omega
  refine ⟨fun x => if x = z then 1 else 0,Interaction.term _ univ (by simpa using hk)
    (fun x y he => by rw [funext fun i => he i (mem_univ i)]),by simp,fun x hx => ?_⟩
  norm_num [hx]

end
end Mhd.Certificates.Polynomial.Product
