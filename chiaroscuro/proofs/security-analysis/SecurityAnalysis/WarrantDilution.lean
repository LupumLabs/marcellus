/-
  Machine-checked proofs of Ch. 39 and Ch. 46-47 contractual option-warrant
  and subscription-right book-value and earning-power dilution, including the
  global 2^n-subset post-exercise BVPS floor optimality and attainability
  theorem (Graham and Dodd, Security Analysis, Ch. 39, pp. 503-506;
  Ch. 46-47, pp. 634-643: Petroleum Corporation of America, American Airlines).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating
import SecurityAnalysis.LeaseCoverage

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.participating
open SecurityAnalysis.Generated.lease_coverage
open SecurityAnalysis.Generated.warrant_dilution

namespace SecurityAnalysis

private theorem wd_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem wd_u128_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | some c => c.val = a.val + b.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

private theorem wd_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

private theorem wd_ratVal_of_reduce (r : RationalI128) (n : Int) (d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d)
    (hcross : r.num.val * (d : Int) = n * (r.den.val : Int)) :
    ratVal r = (n : ℚ) / (d : ℚ) := by
  unfold ratVal
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

/-- Every warrant tranche in `l` issues strictly positive shares. -/
def AllPosWarrantShares (l : List KernelWarrantTranche) : Prop :=
  ∀ t ∈ l, 0 < t.warrant_shares.val

/-- Exact contractual strike ordering
    `a.exercise_proceeds / a.warrant_shares ≤ b.exercise_proceeds / b.warrant_shares`. -/
def WarrantStrikeLe (a b : KernelWarrantTranche) : Prop :=
  a.exercise_proceeds.val * b.warrant_shares.val ≤
    b.exercise_proceeds.val * a.warrant_shares.val

/-- Prefix `0..m` of `l` is sorted in non-decreasing contractual strike order. -/
def WarrantSortedPrefix (l : List KernelWarrantTranche) (m : Nat) : Prop :=
  ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
    a ≤ b → b < m → WarrantStrikeLe l[a] l[b]

/-- Full list `l` is sorted in non-decreasing contractual strike order. -/
def WarrantSorted (l : List KernelWarrantTranche) : Prop :=
  WarrantSortedPrefix l l.length

/-- Sum of `exercise_proceeds` over warrant tranches selected by a Boolean mask. -/
def warrantSubsetProceeds : List Bool → List KernelWarrantTranche → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, t :: ts => (if b then t.exercise_proceeds.val else 0) + warrantSubsetProceeds bs ts

/-- Sum of `warrant_shares` over warrant tranches selected by a Boolean mask. -/
def warrantSubsetShares : List Bool → List KernelWarrantTranche → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, t :: ts => (if b then t.warrant_shares.val else 0) + warrantSubsetShares bs ts

/-- Sum of `exercise_proceeds` over all warrant tranches in `l`. -/
def warrantTotalProceeds : List KernelWarrantTranche → Nat
  | [] => 0
  | t :: ts => t.exercise_proceeds.val + warrantTotalProceeds ts

/-- Sum of `warrant_shares` over all warrant tranches in `l`. -/
def warrantTotalShares : List KernelWarrantTranche → Nat
  | [] => 0
  | t :: ts => t.warrant_shares.val + warrantTotalShares ts

/-- Number of warrant tranches selected (`true`) in a Boolean subset mask. -/
def warrantMaskCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + warrantMaskCount bs

private def warrantUnselectedProceeds : List Bool → List KernelWarrantTranche → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, t :: ts => (if b then 0 else t.exercise_proceeds.val) + warrantUnselectedProceeds bs ts

private def warrantUnselectedShares : List Bool → List KernelWarrantTranche → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, t :: ts => (if b then 0 else t.warrant_shares.val) + warrantUnselectedShares bs ts

private theorem warrantStrikeLe_refl (a : KernelWarrantTranche) : WarrantStrikeLe a a :=
  le_refl _

private theorem warrantStrikeLe_trans {a b c : KernelWarrantTranche}
    (hb : 0 < b.warrant_shares.val)
    (hab : WarrantStrikeLe a b) (hbc : WarrantStrikeLe b c) : WarrantStrikeLe a c := by
  unfold WarrantStrikeLe at hab hbc ⊢
  have hmul :
      a.exercise_proceeds.val * c.warrant_shares.val * b.warrant_shares.val ≤
      c.exercise_proceeds.val * a.warrant_shares.val * b.warrant_shares.val := by
    calc
      a.exercise_proceeds.val * c.warrant_shares.val * b.warrant_shares.val
          = (a.exercise_proceeds.val * b.warrant_shares.val) * c.warrant_shares.val := by ring
      _ ≤ (b.exercise_proceeds.val * a.warrant_shares.val) * c.warrant_shares.val :=
            Nat.mul_le_mul_right _ hab
      _ = (b.exercise_proceeds.val * c.warrant_shares.val) * a.warrant_shares.val := by ring
      _ ≤ (c.exercise_proceeds.val * b.warrant_shares.val) * a.warrant_shares.val :=
            Nat.mul_le_mul_right _ hbc
      _ = c.exercise_proceeds.val * a.warrant_shares.val * b.warrant_shares.val := by ring
  exact Nat.le_of_mul_le_mul_right hmul hb

private theorem allPosWarrantShares_perm {l₁ l₂ : List KernelWarrantTranche}
    (hp : l₁.Perm l₂) (h : AllPosWarrantShares l₁) : AllPosWarrantShares l₂ := by
  intro t ht
  exact h t (hp.mem_iff.mpr ht)

private theorem warrant_perm_swap_adj :
    ∀ (l : List KernelWarrantTranche) (i : Nat) (h : i + 1 < l.length),
      ((l.set i l[i + 1]).set (i + 1) l[i]).Perm l := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i h
    cases i with
    | zero =>
      cases xs with
      | nil => simp at h
      | cons y ys =>
        simp only [List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
          List.getElem_cons_succ]
        exact List.Perm.swap x y ys
    | succ i' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ]
      have h' : i' + 1 < xs.length := by simp at h; omega
      exact (ih i' h').cons x

private def warrantPrefixMask (k len : Nat) : List Bool :=
  List.replicate k true ++ List.replicate (len - k) false

private theorem warrantPrefixMask_length {k len : Nat} (h : k ≤ len) :
    (warrantPrefixMask k len).length = len := by
  simp [warrantPrefixMask]; omega

private theorem warrantMaskCount_prefixMask {k len : Nat} :
    warrantMaskCount (warrantPrefixMask k len) = k := by
  unfold warrantPrefixMask
  have h1 : ∀ (a b : List Bool), warrantMaskCount (a ++ b) = warrantMaskCount a + warrantMaskCount b := by
    intro a b
    induction a with
    | nil => simp [warrantMaskCount]
    | cons x xs ih => simp [warrantMaskCount, ih]; omega
  have ht : ∀ n : Nat, warrantMaskCount (List.replicate n true) = n := by
    intro n
    induction n with
    | zero => simp [warrantMaskCount]
    | succ n ih => simp [List.replicate_succ, warrantMaskCount, ih]; omega
  have hf : ∀ n : Nat, warrantMaskCount (List.replicate n false) = 0 := by
    intro n
    induction n with
    | zero => simp [warrantMaskCount]
    | succ n ih => simp [List.replicate_succ, warrantMaskCount, ih]
  rw [h1, ht, hf, Nat.add_zero]

private theorem warrantSubset_prefixMask :
    ∀ (l : List KernelWarrantTranche) (k : Nat), k ≤ l.length →
      warrantSubsetProceeds (warrantPrefixMask k l.length) l = warrantTotalProceeds (l.take k) ∧
      warrantSubsetShares (warrantPrefixMask k l.length) l = warrantTotalShares (l.take k) := by
  intro l
  induction l with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [warrantPrefixMask, warrantSubsetProceeds, warrantTotalProceeds,
      warrantSubsetShares, warrantTotalShares]
  | cons t ts ih =>
    intro k hk
    cases k with
    | zero =>
      have hrep : ∀ (xs : List KernelWarrantTranche),
          warrantSubsetProceeds (List.replicate xs.length false) xs = 0 ∧
          warrantSubsetShares (List.replicate xs.length false) xs = 0 := by
        intro xs
        induction xs with
        | nil => simp [warrantSubsetProceeds, warrantSubsetShares]
        | cons x xs ihx =>
          simp [List.replicate_succ, warrantSubsetProceeds, warrantSubsetShares, ihx]
      simpa [warrantPrefixMask, warrantTotalProceeds, warrantTotalShares] using hrep (t :: ts)
    | succ k' =>
      have hk' : k' ≤ ts.length := by simp at hk; omega
      have ⟨hp, hs⟩ := ih k' hk'
      have hsub : (t :: ts).length - (k' + 1) = ts.length - k' := by simp
      constructor
      · simp only [warrantPrefixMask, hsub, List.replicate_succ, List.cons_append,
          warrantSubsetProceeds, ↓reduceIte, List.take_succ_cons, warrantTotalProceeds]
        exact congrArg (t.exercise_proceeds.val + ·) hp
      · simp only [warrantPrefixMask, hsub, List.replicate_succ, List.cons_append,
          warrantSubsetShares, ↓reduceIte, List.take_succ_cons, warrantTotalShares]
        exact congrArg (t.warrant_shares.val + ·) hs

private theorem warrantSubset_perm_transport {l₁ l₂ : List KernelWarrantTranche}
    (hp : l₁.Perm l₂) :
    ∀ (m₁ : List Bool), m₁.length = l₁.length →
      ∃ m₂ : List Bool, m₂.length = l₂.length ∧
        warrantMaskCount m₂ = warrantMaskCount m₁ ∧
        warrantSubsetProceeds m₂ l₂ = warrantSubsetProceeds m₁ l₁ ∧
        warrantSubsetShares m₂ l₂ = warrantSubsetShares m₁ l₁ := by
  induction hp with
  | nil =>
    intro m₁ hm₁
    cases m₁ with
    | nil => exact ⟨[], rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp at hm₁
  | cons x _ ih =>
    intro m₁ hm₁
    cases m₁ with
    | nil => simp at hm₁
    | cons b ms =>
      obtain ⟨m₂, hm₂_len, hm₂_c, hm₂_p, hm₂_s⟩ := ih ms (by simpa using hm₁)
      exact ⟨b :: m₂, by simp [hm₂_len], by simp [warrantMaskCount, hm₂_c],
        by simp [warrantSubsetProceeds, hm₂_p], by simp [warrantSubsetShares, hm₂_s]⟩
  | swap x y l =>
    intro m₁ hm₁
    cases m₁ with
    | nil => simp at hm₁
    | cons b₁ rest =>
      cases rest with
      | nil => simp at hm₁
      | cons b₂ ms =>
        refine ⟨b₂ :: b₁ :: ms, by simpa using hm₁, ?_, ?_, ?_⟩
        · simp only [warrantMaskCount]; omega
        · simp only [warrantSubsetProceeds]; omega
        · simp only [warrantSubsetShares]; omega
  | trans _ _ ih₁ ih₂ =>
    intro m₁ hm₁
    obtain ⟨m₂, hm₂_len, hm₂_c, hm₂_p, hm₂_s⟩ := ih₁ m₁ hm₁
    obtain ⟨m₃, hm₃_len, hm₃_c, hm₃_p, hm₃_s⟩ := ih₂ m₂ hm₂_len
    exact ⟨m₃, hm₃_len, hm₃_c.trans hm₂_c, hm₃_p.trans hm₂_p, hm₃_s.trans hm₂_s⟩

private theorem warrantSubset_append_split :
    ∀ (m : List Bool) (l : List KernelWarrantTranche) (k : Nat),
      m.length = l.length →
      warrantSubsetProceeds m l =
        warrantSubsetProceeds (m.take k) (l.take k) +
          warrantSubsetProceeds (m.drop k) (l.drop k) ∧
      warrantSubsetShares m l =
        warrantSubsetShares (m.take k) (l.take k) +
          warrantSubsetShares (m.drop k) (l.drop k) := by
  intro m
  induction m with
  | nil =>
    intro l k hm
    cases l with
    | nil => simp [warrantSubsetProceeds, warrantSubsetShares]
    | cons _ _ => simp at hm
  | cons b ms ih =>
    intro l k hm
    cases l with
    | nil => simp at hm
    | cons t ts =>
      have hms : ms.length = ts.length := by simpa using hm
      cases k with
      | zero => simp [warrantSubsetProceeds, warrantSubsetShares]
      | succ k' =>
        have ⟨hp, hs⟩ := ih ts k' hms
        constructor
        · simp only [List.take_succ_cons, List.drop_succ_cons, warrantSubsetProceeds]; omega
        · simp only [List.take_succ_cons, List.drop_succ_cons, warrantSubsetShares]; omega

private theorem warrant_selected_add_unselected :
    ∀ (m : List Bool) (l : List KernelWarrantTranche),
      m.length = l.length →
      warrantSubsetProceeds m l + warrantUnselectedProceeds m l = warrantTotalProceeds l ∧
      warrantSubsetShares m l + warrantUnselectedShares m l = warrantTotalShares l := by
  intro m
  induction m with
  | nil =>
    intro l hm
    cases l with
    | nil => simp [warrantSubsetProceeds, warrantUnselectedProceeds, warrantTotalProceeds,
        warrantSubsetShares, warrantUnselectedShares, warrantTotalShares]
    | cons _ _ => simp at hm
  | cons b ms ih =>
    intro l hm
    cases l with
    | nil => simp at hm
    | cons t ts =>
      have ⟨hp, hs⟩ := ih ts (by simpa using hm)
      cases b
      · simp only [warrantSubsetProceeds, warrantUnselectedProceeds, warrantTotalProceeds,
          warrantSubsetShares, warrantUnselectedShares, warrantTotalShares,
          Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [warrantSubsetProceeds, warrantUnselectedProceeds, warrantTotalProceeds,
          warrantSubsetShares, warrantUnselectedShares, warrantTotalShares, ↓reduceIte]
        omega

private theorem warrant_unselected_bound_of_all_le (E S : Nat) :
    ∀ (m : List Bool) (l : List KernelWarrantTranche),
      (∀ t ∈ l, t.exercise_proceeds.val * S ≤ E * t.warrant_shares.val) →
      warrantUnselectedProceeds m l * S ≤ E * warrantUnselectedShares m l := by
  intro m
  induction m with
  | nil => intro l _; simp [warrantUnselectedProceeds, warrantUnselectedShares]
  | cons b ms ih =>
    intro l hall
    cases l with
    | nil => simp [warrantUnselectedProceeds, warrantUnselectedShares]
    | cons t ts =>
      have ht := hall t (by simp)
      have htail := ih ts (fun x hx => hall x (by simp [hx]))
      cases b
      · simp only [warrantUnselectedProceeds, warrantUnselectedShares,
          Bool.false_eq_true, ↓reduceIte]
        have h1 : (t.exercise_proceeds.val + warrantUnselectedProceeds ms ts) * S =
            t.exercise_proceeds.val * S + warrantUnselectedProceeds ms ts * S := Nat.add_mul _ _ _
        have h2 : E * (t.warrant_shares.val + warrantUnselectedShares ms ts) =
            E * t.warrant_shares.val + E * warrantUnselectedShares ms ts := Nat.mul_add _ _ _
        omega
      · simp only [warrantUnselectedProceeds, warrantUnselectedShares, ↓reduceIte, Nat.zero_add]
        exact htail

private theorem warrant_selected_bound_of_all_ge (E S : Nat) :
    ∀ (m : List Bool) (l : List KernelWarrantTranche),
      (∀ t ∈ l, E * t.warrant_shares.val ≤ t.exercise_proceeds.val * S) →
      E * warrantSubsetShares m l ≤ warrantSubsetProceeds m l * S := by
  intro m
  induction m with
  | nil => intro l _; simp [warrantSubsetProceeds, warrantSubsetShares]
  | cons b ms ih =>
    intro l hall
    cases l with
    | nil => simp [warrantSubsetProceeds, warrantSubsetShares]
    | cons t ts =>
      have ht := hall t (by simp)
      have htail := ih ts (fun x hx => hall x (by simp [hx]))
      cases b
      · simp only [warrantSubsetProceeds, warrantSubsetShares,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact htail
      · simp only [warrantSubsetProceeds, warrantSubsetShares, ↓reduceIte]
        have h1 : E * (t.warrant_shares.val + warrantSubsetShares ms ts) =
            E * t.warrant_shares.val + E * warrantSubsetShares ms ts := Nat.mul_add _ _ _
        have h2 : (t.exercise_proceeds.val + warrantSubsetProceeds ms ts) * S =
            t.exercise_proceeds.val * S + warrantSubsetProceeds ms ts * S := Nat.add_mul _ _ _
        omega

private theorem warrantTotalProceeds_take_succ (l : List KernelWarrantTranche) (k : Nat)
    (hk : k < l.length) :
    warrantTotalProceeds (l.take (k + 1)) =
      warrantTotalProceeds (l.take k) + l[k].exercise_proceeds.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [warrantTotalProceeds]
  | cons x xs ih => simp [warrantTotalProceeds, ih]; omega

private theorem warrantTotalShares_take_succ (l : List KernelWarrantTranche) (k : Nat)
    (hk : k < l.length) :
    warrantTotalShares (l.take (k + 1)) =
      warrantTotalShares (l.take k) + l[k].warrant_shares.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [warrantTotalShares]
  | cons x xs ih => simp [warrantTotalShares, ih]; omega

private theorem warrantTotalProceeds_perm {l₁ l₂ : List KernelWarrantTranche}
    (hp : l₁.Perm l₂) : warrantTotalProceeds l₁ = warrantTotalProceeds l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [warrantTotalProceeds, ih]
  | swap x y l => simp [warrantTotalProceeds]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem warrantTotalShares_perm {l₁ l₂ : List KernelWarrantTranche}
    (hp : l₁.Perm l₂) : warrantTotalShares l₁ = warrantTotalShares l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [warrantTotalShares, ih]
  | swap x y l => simp [warrantTotalShares]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Exact specification of `warrant_strike_lt`. -/
@[step]
theorem warrant_strike_lt_spec (lhs rhs : KernelWarrantTranche) :
    warrant_strike_lt lhs rhs ⦃ b =>
      b = true ↔
        lhs.exercise_proceeds.val * rhs.warrant_shares.val <
          rhs.exercise_proceeds.val * lhs.warrant_shares.val ⦄ := by
  unfold warrant_strike_lt
  step as ⟨ord, hord_lt, hord_eq, hord_gt⟩
  cases ord with
  | Less =>
    simp only [WP.spec_ok, true_iff]
    exact hord_lt.mp rfl
  | Equal =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    have heq := hord_eq.mp rfl
    omega
  | Greater =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    have hgt := hord_gt.mp rfl
    omega

private structure WarrantSiftInv (orig cur : List KernelWarrantTranche) (m j : Nat) : Prop where
  perm : cur.Perm orig
  j_lt_m : j < m
  m_le : m ≤ cur.length
  sorted_other : ∀ (a b : Nat) (ha : a < cur.length) (hb : b < cur.length),
    a < b → b < m → a ≠ j → b ≠ j → WarrantStrikeLe cur[a] cur[b]
  j_le_right : ∀ (b : Nat) (hb : b < cur.length),
    j < b → b < m → WarrantStrikeLe cur[j] cur[b]

private theorem sift_warrant_down_loop_aux :
    ∀ (fuel : Nat) (orig : List KernelWarrantTranche)
      (tranches : Slice KernelWarrantTranche) (j : Std.Usize) (m : Nat),
    AllPosWarrantShares orig →
    j.val ≤ fuel →
    WarrantSiftInv orig tranches.val m j.val →
    sift_warrant_down_loop tranches j ⦃ out =>
      out.val.Perm orig ∧ WarrantSortedPrefix out.val m ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro orig tranches j m _ hfuel hinv
    unfold sift_warrant_down_loop
    rw [loop]
    dsimp only
    have hj0 : j.val = 0 := by omega
    have hnot : ¬(j > 0#usize) := by scalar_tac
    have hbody : sift_warrant_down_loop.body tranches j = ok (done tranches) := by
      unfold sift_warrant_down_loop.body
      simp [hnot]
    rw [hbody]
    simp only [WP.spec_ok]
    refine ⟨hinv.perm, ?_⟩
    intro a b ha hb hab hbm
    by_cases heq : a = b
    · subst heq; exact warrantStrikeLe_refl _
    · by_cases ha0 : a = 0
      · subst ha0
        have := hinv.j_le_right b hb (by omega) hbm
        simpa [hj0] using this
      · exact hinv.sorted_other a b ha hb (by omega) hbm (by omega) (by omega)
  | succ n ih =>
    intro orig tranches j m hpos hfuel hinv
    unfold sift_warrant_down_loop
    rw [loop]
    dsimp only
    by_cases hgt : j > 0#usize
    · have hj_pos : 0 < j.val := by scalar_tac
      have hj_lt : j.val < tranches.val.length := by have := hinv.j_lt_m; have := hinv.m_le; omega
      have hbody_spec :
          sift_warrant_down_loop.body tranches j ⦃ cf =>
            match cf with
            | done out => out.val.Perm orig ∧ WarrantSortedPrefix out.val m
            | cont (s, i) => i.val + 1 = j.val ∧ WarrantSiftInv orig s.val m i.val ⦄ := by
        unfold sift_warrant_down_loop.body
        simp only [hgt, ↓reduceIte]
        step as ⟨kwt, hkwt⟩
        step as ⟨i, hi⟩
        have hi_lt : i.val < tranches.val.length := by omega
        step as ⟨kwt1, hkwt1⟩
        step as ⟨b, hb⟩
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          have hlt_strike :
              kwt.exercise_proceeds.val * kwt1.warrant_shares.val <
              kwt1.exercise_proceeds.val * kwt.warrant_shares.val := hb.mp hbt
          step as ⟨prev, hprev⟩
          step as ⟨tranches1, htranches1⟩
          step as ⟨s, hs⟩
          have hs_val : s.val = (tranches.val.set i.val kwt).set j.val prev := by
            rw [hs, htranches1]; rfl
          have hj_eq : j.val = i.val + 1 := by omega
          have hswap_perm : s.val.Perm tranches.val := by
            simp only [hs_val, hkwt, hprev, hj_eq]
            have hi1 : i.val + 1 < tranches.val.length := by omega
            exact warrant_perm_swap_adj tranches.val i.val hi1
          have hs_len : s.val.length = tranches.val.length := hswap_perm.length_eq
          have hs_get : ∀ (t : Nat) (ht : t < s.val.length),
              s.val[t] =
                if t = j.val then tranches.val[i.val]
                else if t = i.val then tranches.val[j.val]
                else tranches.val[t]'(by omega) := by
            intro t ht
            have ht_c : t < tranches.val.length := by omega
            simp only [hs_val]
            by_cases htj : t = j.val
            · subst htj; rw [List.getElem_set_self]; simp [hprev]
            · rw [List.getElem_set_ne (by omega)]
              by_cases hti : t = i.val
              · subst hti; rw [List.getElem_set_self]; simp [htj, hkwt]
              · rw [List.getElem_set_ne (by omega)]; simp [htj, hti]
          refine ⟨by omega, {
            perm := hswap_perm.trans hinv.perm
            j_lt_m := by have := hinv.j_lt_m; omega
            m_le := by have := hinv.m_le; omega
            sorted_other := by
              intro a b' ha hb' hab hbm hai hbi
              have ha_c : a < tranches.val.length := by omega
              have hb_c : b' < tranches.val.length := by omega
              rw [hs_get a ha, hs_get b' hb']
              by_cases haj : a = j.val
              · have hbj : b' ≠ j.val := by omega
                simp only [haj, ↓reduceIte, hbj, hbi]
                exact hinv.sorted_other i.val b' hi_lt hb_c (by omega) hbm (by omega) hbj
              · by_cases hbj : b' = j.val
                · simp only [haj, hai, ↓reduceIte, hbj]
                  exact hinv.sorted_other a i.val ha_c hi_lt (by omega)
                    (by have := hinv.j_lt_m; omega) haj (by omega)
                · simp only [haj, hai, hbj, hbi, ↓reduceIte]
                  exact hinv.sorted_other a b' ha_c hb_c hab hbm haj hbj
            j_le_right := by
              intro b' hb' hib hbm
              have hb_c : b' < tranches.val.length := by omega
              have hi_s : i.val < s.val.length := by omega
              rw [hs_get i.val hi_s, hs_get b' hb']
              have hij_ne : i.val ≠ j.val := by omega
              have hbi : b' ≠ i.val := by omega
              by_cases hbj : b' = j.val
              · simp only [hij_ne, ↓reduceIte, hbj]
                rw [hkwt, hkwt1] at hlt_strike
                unfold WarrantStrikeLe; omega
              · simp only [hij_ne, ↓reduceIte, hbj, hbi]
                exact hinv.j_le_right b' hb_c (by omega) hbm
          }⟩
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have hge_strike : WarrantStrikeLe tranches.val[i.val] tranches.val[j.val] := by
            unfold WarrantStrikeLe
            by_contra hlt_c
            have : b = true := hb.mpr (by rw [hkwt, hkwt1]; omega)
            exact hbt this
          refine ⟨hinv.perm, ?_⟩
          intro a b' ha hb' hab hbm
          by_cases heq : a = b'
          · subst heq; exact warrantStrikeLe_refl _
          · by_cases haj : a = j.val
            · subst haj; exact hinv.j_le_right b' hb' (by omega) hbm
            · by_cases hbj : b' = j.val
              · subst hbj
                by_cases hai : a = i.val
                · subst hai; exact hge_strike
                · have ha_le_i : WarrantStrikeLe tranches.val[a] tranches.val[i.val] :=
                    hinv.sorted_other a i.val ha hi_lt (by omega)
                      (by have := hinv.j_lt_m; omega) haj (by omega)
                  have hi_pos : 0 < tranches.val[i.val].warrant_shares.val :=
                    allPosWarrantShares_perm hinv.perm.symm hpos _ (List.getElem_mem hi_lt)
                  exact warrantStrikeLe_trans hi_pos ha_le_i hge_strike
              · exact hinv.sorted_other a b' ha hb' (by omega) hbm haj hbj
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done out => simpa using hcf_post
      | cont st =>
        rcases st with ⟨s, i⟩
        rcases hcf_post with ⟨hi_eq, hinv1⟩
        exact ih orig s i m hpos (by omega) hinv1
    · have hj0 : j.val = 0 := by scalar_tac
      have hbody : sift_warrant_down_loop.body tranches j = ok (done tranches) := by
        unfold sift_warrant_down_loop.body
        simp [hgt]
      rw [hbody]
      simp only [WP.spec_ok]
      refine ⟨hinv.perm, ?_⟩
      intro a b ha hb hab hbm
      by_cases heq : a = b
      · subst heq; exact warrantStrikeLe_refl _
      · by_cases ha0 : a = 0
        · subst ha0
          have := hinv.j_le_right b hb (by omega) hbm
          simpa [hj0] using this
        · exact hinv.sorted_other a b ha hb (by omega) hbm (by omega) (by omega)

@[step]
private theorem sift_warrant_down_spec (tranches : Slice KernelWarrantTranche) (start : Std.Usize)
    (hpos : AllPosWarrantShares tranches.val)
    (hstart : start.val < tranches.val.length)
    (hpre : WarrantSortedPrefix tranches.val start.val) :
    sift_warrant_down tranches start ⦃ out =>
      out.val.Perm tranches.val ∧ WarrantSortedPrefix out.val (start.val + 1) ⦄ := by
  apply sift_warrant_down_loop_aux start.val tranches.val tranches start (start.val + 1)
    hpos (le_refl _)
  refine {
    perm := List.Perm.refl _
    j_lt_m := by omega
    m_le := by omega
    sorted_other := by
      intro a b ha hb hab hbm _ hbj
      exact hpre a b ha hb (by omega) (by omega)
    j_le_right := by intro b _ hjb hbm; omega
  }

private theorem sort_warrants_loop_aux :
    ∀ (fuel : Nat) (orig : List KernelWarrantTranche)
      (tranches : Slice KernelWarrantTranche) (i : Std.Usize),
    AllPosWarrantShares orig →
    tranches.val.Perm orig →
    tranches.val.length - i.val ≤ fuel →
    WarrantSortedPrefix tranches.val i.val →
    sort_warrants_by_strike_loop tranches i ⦃ out =>
      out.val.Perm orig ∧ WarrantSorted out.val ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro orig tranches i _ hperm hfuel hpre
    unfold sort_warrants_by_strike_loop
    rw [loop]
    dsimp only
    have hnot : ¬(i < Slice.len tranches) := by
      have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      scalar_tac
    have hbody : sort_warrants_by_strike_loop.body tranches i = ok (done tranches) := by
      unfold sort_warrants_by_strike_loop.body
      simp [hnot]
    rw [hbody]
    simp only [WP.spec_ok]
    refine ⟨hperm, ?_⟩
    intro a b ha hb hab hbm
    exact hpre a b ha hb hab (by omega)
  | succ n ih =>
    intro orig tranches i hpos hperm hfuel hpre
    unfold sort_warrants_by_strike_loop
    rw [loop]
    dsimp only
    by_cases hlt : i < Slice.len tranches
    · have hi_lt : i.val < tranches.val.length := by
        have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          sort_warrants_by_strike_loop.body tranches i ⦃ cf =>
            match cf with
            | done _ => False
            | cont (tranches1, i2) =>
                i2.val = i.val + 1 ∧
                tranches1.val.Perm orig ∧
                WarrantSortedPrefix tranches1.val i2.val ⦄ := by
        unfold sort_warrants_by_strike_loop.body
        simp only [hlt, ↓reduceIte]
        have hpos_cur : AllPosWarrantShares tranches.val := allPosWarrantShares_perm hperm.symm hpos
        step with sift_warrant_down_spec tranches i hpos_cur hi_lt hpre as ⟨tranches1, hperm1, hpre1⟩
        have hi_bound : i.val < Usize.max := by
          have : tranches.val.length ≤ Usize.max := by scalar_tac
          omega
        step as ⟨i2, hi2⟩
        refine ⟨by omega, hperm1.trans hperm, ?_⟩
        simpa [hi2] using hpre1
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done _ => exact False.elim hcf_post
      | cont st =>
        rcases st with ⟨tranches1, i2⟩
        rcases hcf_post with ⟨hi2_eq, hperm1, hpre1⟩
        have hlen1 : tranches1.val.length = tranches.val.length :=
          (hperm1.trans hperm.symm).length_eq
        exact ih orig tranches1 i2 hpos hperm1 (by omega) hpre1
    · have hbody : sort_warrants_by_strike_loop.body tranches i = ok (done tranches) := by
        unfold sort_warrants_by_strike_loop.body
        simp [hlt]
      rw [hbody]
      simp only [WP.spec_ok]
      have hge : tranches.val.length ≤ i.val := by
        have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
        scalar_tac
      refine ⟨hperm, ?_⟩
      intro a b ha hb hab hbm
      exact hpre a b ha hb hab (by omega)

/-- Exact specification of `sort_warrants_by_strike`. -/
@[step]
theorem sort_warrants_by_strike_spec (tranches : Slice KernelWarrantTranche)
    (hpos : AllPosWarrantShares tranches.val) :
    sort_warrants_by_strike tranches ⦃ out =>
      out.val.Perm tranches.val ∧ WarrantSorted out.val ⦄ := by
  apply sort_warrants_loop_aux tranches.val.length tranches.val tranches 1#usize
    hpos (List.Perm.refl _) (by omega)
  intro a b ha hb hab hb1
  have hb1' : b < 1 := by scalar_tac
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha0; subst hb0
  exact warrantStrikeLe_refl _

private theorem validate_and_sum_warrants_loop_aux :
    ∀ (fuel : Nat) (tranches : Slice KernelWarrantTranche)
      (copied : alloc.vec.Vec KernelWarrantTranche)
      (tot_sh tot_pr : Std.U128) (idx : Std.Usize),
    idx.val ≤ tranches.val.length →
    tranches.val.length - idx.val ≤ fuel →
    copied.val = tranches.val.take idx.val →
    AllPosWarrantShares copied.val →
    tot_sh.val = warrantTotalShares (tranches.val.take idx.val) →
    tot_pr.val = warrantTotalProceeds (tranches.val.take idx.val) →
    validate_and_sum_warrants_loop tranches copied tot_sh tot_pr idx ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok (out_v, out_sh, out_pr) =>
          out_v.val = tranches.val ∧
          AllPosWarrantShares tranches.val ∧
          out_sh.val = warrantTotalShares tranches.val ∧
          out_pr.val = warrantTotalProceeds tranches.val ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro tranches copied tot_sh tot_pr idx hle hfuel hcopy hpos hsh hpr
    unfold validate_and_sum_warrants_loop
    rw [loop]
    dsimp only
    have heq : idx.val = tranches.val.length := by omega
    have hnot : ¬(idx < Slice.len tranches) := by
      have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      scalar_tac
    unfold validate_and_sum_warrants_loop.body
    simp only [hnot, ↓reduceIte, WP.spec_ok]
    rw [heq, List.take_length] at hcopy hsh hpr
    rw [hcopy] at hpos
    exact ⟨hcopy, hpos, hsh, hpr⟩
  | succ n ih =>
    intro tranches copied tot_sh tot_pr idx hle hfuel hcopy hpos hsh hpr
    unfold validate_and_sum_warrants_loop
    rw [loop]
    dsimp only
    by_cases hlt : idx < Slice.len tranches
    · have hidx_lt : idx.val < tranches.val.length := by
        have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          validate_and_sum_warrants_loop.body tranches copied tot_sh tot_pr idx ⦃ cf =>
            match cf with
            | done (core.result.Result.Err _) => True
            | done (core.result.Result.Ok _) => False
            | cont (copied1, next_sh, next_pr, idx1) =>
                idx1.val = idx.val + 1 ∧
                copied1.val = tranches.val.take idx1.val ∧
                AllPosWarrantShares copied1.val ∧
                next_sh.val = warrantTotalShares (tranches.val.take idx1.val) ∧
                next_pr.val = warrantTotalProceeds (tranches.val.take idx1.val) ⦄ := by
        unfold validate_and_sum_warrants_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨t, ht⟩
        by_cases hzero : t.warrant_shares = 0#u128
        · simp only [hzero, ↓reduceIte, WP.spec_ok]
        · simp only [hzero, ↓reduceIte]
          have ht_pos : 0 < t.warrant_shares.val := by
            by_contra hle0
            have h0 : t.warrant_shares.val = 0 := by omega
            have : t.warrant_shares = 0#u128 := by scalar_tac
            exact hzero this
          apply wd_bind_wp (wd_u128_checked_add_wp tot_sh t.warrant_shares)
          intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some next_sh =>
            apply wd_bind_wp (wd_u128_checked_add_wp tot_pr t.exercise_proceeds)
            intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some next_pr =>
              have hlen_bound : copied.val.length < Usize.max := by
                have hlen_c : copied.val.length = idx.val := by rw [hcopy, List.length_take]; omega
                have hlen_t : tranches.val.length ≤ Usize.max := by scalar_tac
                omega
              step as ⟨copied1, hcopied1⟩
              have hidx_bound : idx.val < Usize.max := by
                have : tranches.val.length ≤ Usize.max := by scalar_tac
                omega
              step as ⟨idx1, hidx1⟩
              have htake_succ : tranches.val.take (idx.val + 1) =
                  tranches.val.take idx.val ++ [t] := by
                rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt, Option.toList_some, ht]
              have hcopied1_eq : copied1.val = tranches.val.take idx1.val := by
                rw [hcopied1, hcopy, hidx1, htake_succ]
              refine ⟨by omega, hcopied1_eq, ?_, ?_, ?_⟩
              · intro x hx
                rw [hcopied1, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx_old | hx_new
                · exact hpos x hx_old
                · rw [hx_new]; exact ht_pos
              · rw [hidx1, warrantTotalShares_take_succ tranches.val idx.val hidx_lt, ← hsh, ← ht]
                exact ho
              · rw [hidx1, warrantTotalProceeds_take_succ tranches.val idx.val hidx_lt, ← hpr, ← ht]
                exact ho1
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done r =>
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok _ => exact False.elim hcf_post
      | cont st =>
        rcases st with ⟨copied1, next_sh, next_pr, idx1⟩
        rcases hcf_post with ⟨hidx1, hcopy1, hpos1, hsh1, hpr1⟩
        exact ih tranches copied1 next_sh next_pr idx1 (by omega) (by omega) hcopy1 hpos1 hsh1 hpr1
    · have hge : tranches.val.length ≤ idx.val := by
        have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
        scalar_tac
      have heq : idx.val = tranches.val.length := by omega
      unfold validate_and_sum_warrants_loop.body
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [heq, List.take_length] at hcopy hsh hpr
      rw [hcopy] at hpos
      exact ⟨hcopy, hpos, hsh, hpr⟩

private theorem validate_and_sum_warrants_spec (tranches : Slice KernelWarrantTranche) :
    validate_and_sum_warrants tranches ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok (out_v, out_sh, out_pr) =>
          tranches.val.length ≤ MAX_WARRANT_TRANCHES.val ∧
          out_v.val = tranches.val ∧
          AllPosWarrantShares tranches.val ∧
          out_sh.val = warrantTotalShares tranches.val ∧
          out_pr.val = warrantTotalProceeds tranches.val ⦄ := by
  unfold validate_and_sum_warrants
  by_cases hgt : Slice.len tranches > MAX_WARRANT_TRANCHES
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
  · simp only [hgt, ↓reduceIte]
    have hle_max : tranches.val.length ≤ MAX_WARRANT_TRANCHES.val := by
      have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      scalar_tac
    have hloop := validate_and_sum_warrants_loop_aux tranches.val.length tranches
      (alloc.vec.Vec.new KernelWarrantTranche) 0#u128 0#u128 0#usize
      (Nat.zero_le _) (by omega) (by simp)
      (by intro t ht; simp at ht) (by simp [warrantTotalShares]) (by simp [warrantTotalProceeds])
    obtain ⟨res, hres_eq, hres_post⟩ := WP.spec_imp_exists hloop
    rw [hres_eq]
    simp only [WP.spec_ok]
    cases res with
    | Err _ => trivial
    | Ok tup => exact ⟨hle_max, hres_post⟩

private structure AccumWarrantInv (basic_equity basic_shares : Nat)
    (sorted : List KernelWarrantTranche)
    (curr_eq curr_sh dil_sh dil_pr k : Nat) : Prop where
  k_le : k ≤ sorted.length
  dil_sh_eq : dil_sh = warrantTotalShares (sorted.take k)
  dil_pr_eq : dil_pr = warrantTotalProceeds (sorted.take k)
  curr_eq_eq : curr_eq = basic_equity + dil_pr
  curr_sh_eq : curr_sh = basic_shares + dil_sh
  prefix_le_running : ∀ (j : Nat) (hj : j < k),
    let t := sorted[j]'(by omega)
    t.exercise_proceeds.val * curr_sh ≤ curr_eq * t.warrant_shares.val

private theorem accumulate_bvps_dilutive_warrants_loop_aux :
    ∀ (fuel : Nat) (basic_equity basic_shares : Nat)
      (sorted : Slice KernelWarrantTranche)
      (curr_eq curr_sh dil_sh dil_pr : Std.U128) (k : Std.Usize),
    0 < basic_shares →
    AllPosWarrantShares sorted.val →
    WarrantSorted sorted.val →
    sorted.val.length - k.val ≤ fuel →
    AccumWarrantInv basic_equity basic_shares sorted.val
      curr_eq.val curr_sh.val dil_sh.val dil_pr.val k.val →
    accumulate_bvps_dilutive_warrants_loop sorted curr_eq curr_sh dil_sh dil_pr k ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok (out_eq, out_sh, out_dsh, out_dpr, out_k) =>
          out_k.val ≤ sorted.val.length ∧
          out_dsh.val = warrantTotalShares (sorted.val.take out_k.val) ∧
          out_dpr.val = warrantTotalProceeds (sorted.val.take out_k.val) ∧
          out_eq.val = basic_equity + out_dpr.val ∧
          out_sh.val = basic_shares + out_dsh.val ∧
          (∀ (j : Nat) (hj_len : j < sorted.val.length), j < out_k.val →
            (sorted.val[j]'hj_len).exercise_proceeds.val * out_sh.val ≤
              out_eq.val * (sorted.val[j]'hj_len).warrant_shares.val) ∧
          (∀ (j : Nat) (hj : j < sorted.val.length), out_k.val ≤ j →
            out_eq.val * (sorted.val[j]'hj).warrant_shares.val ≤
              (sorted.val[j]'hj).exercise_proceeds.val * out_sh.val) ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro basic_equity basic_shares sorted curr_eq curr_sh dil_sh dil_pr k
      _ _ _ hfuel hinv
    unfold accumulate_bvps_dilutive_warrants_loop
    rw [loop]
    dsimp only
    have hk_eq : k.val = sorted.val.length := by have := hinv.k_le; omega
    have hnot : ¬(k < Slice.len sorted) := by
      have hlen : (Slice.len sorted).val = sorted.val.length := by scalar_tac
      scalar_tac
    unfold accumulate_bvps_dilutive_warrants_loop.body
    simp only [hnot, ↓reduceIte, WP.spec_ok]
    refine ⟨hinv.k_le, hinv.dil_sh_eq, hinv.dil_pr_eq, hinv.curr_eq_eq, hinv.curr_sh_eq,
      fun j _ hj => hinv.prefix_le_running j hj, ?_⟩
    intro j hj hkj; omega
  | succ n ih =>
    intro basic_equity basic_shares sorted curr_eq curr_sh dil_sh dil_pr k
      hbs_pos hpos hsorted hfuel hinv
    unfold accumulate_bvps_dilutive_warrants_loop
    rw [loop]
    dsimp only
    by_cases hlt : k < Slice.len sorted
    · have hk_lt : k.val < sorted.val.length := by
        have hlen : (Slice.len sorted).val = sorted.val.length := by scalar_tac
        scalar_tac
      have hcurr_sh_pos : 0 < curr_sh.val := by
        have := hinv.curr_sh_eq; omega
      have hbody_spec :
          accumulate_bvps_dilutive_warrants_loop.body sorted curr_eq curr_sh dil_sh dil_pr k ⦃ cf =>
            match cf with
            | done (core.result.Result.Err _) => True
            | done (core.result.Result.Ok (out_eq, out_sh, out_dsh, out_dpr, out_k)) =>
                out_k.val ≤ sorted.val.length ∧
                out_dsh.val = warrantTotalShares (sorted.val.take out_k.val) ∧
                out_dpr.val = warrantTotalProceeds (sorted.val.take out_k.val) ∧
                out_eq.val = basic_equity + out_dpr.val ∧
                out_sh.val = basic_shares + out_dsh.val ∧
                (∀ (j : Nat) (hj_len : j < sorted.val.length), j < out_k.val →
                  (sorted.val[j]'hj_len).exercise_proceeds.val * out_sh.val ≤
                    out_eq.val * (sorted.val[j]'hj_len).warrant_shares.val) ∧
                (∀ (j : Nat) (hj : j < sorted.val.length), out_k.val ≤ j →
                  out_eq.val * (sorted.val[j]'hj).warrant_shares.val ≤
                    (sorted.val[j]'hj).exercise_proceeds.val * out_sh.val)
            | cont (neq, nsh, ndsh, ndpr, nk) =>
                nk.val = k.val + 1 ∧
                AccumWarrantInv basic_equity basic_shares sorted.val
                  neq.val nsh.val ndsh.val ndpr.val nk.val ⦄ := by
        unfold accumulate_bvps_dilutive_warrants_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨t, ht⟩
        step as ⟨ro, hro_lt, hro_eq, hro_gt⟩
        cases ro with
        | Less =>
          have ht_lt : t.exercise_proceeds.val * curr_sh.val <
              curr_eq.val * t.warrant_shares.val := hro_lt.mp rfl
          simp only [bind_tc_ok, ↓reduceIte]
          apply wd_bind_wp (wd_u128_checked_add_wp curr_eq t.exercise_proceeds)
          intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some next_eq =>
            apply wd_bind_wp (wd_u128_checked_add_wp curr_sh t.warrant_shares)
            intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some next_sh =>
              apply wd_bind_wp (wd_u128_checked_add_wp dil_sh t.warrant_shares)
              intro o2 ho2
              cases o2 with
              | none => simp only [WP.spec_ok]
              | some next_dsh =>
                apply wd_bind_wp (wd_u128_checked_add_wp dil_pr t.exercise_proceeds)
                intro o3 ho3
                cases o3 with
                | none => simp only [WP.spec_ok]
                | some next_dpr =>
                  have hk_bound : k.val < Usize.max := by
                    have : sorted.val.length ≤ Usize.max := by scalar_tac
                    omega
                  step as ⟨k1, hk1⟩
                  refine ⟨by omega, {
                    k_le := by omega
                    dil_sh_eq := by
                      rw [hk1, warrantTotalShares_take_succ sorted.val k.val hk_lt, ← hinv.dil_sh_eq, ← ht]
                      exact ho2
                    dil_pr_eq := by
                      rw [hk1, warrantTotalProceeds_take_succ sorted.val k.val hk_lt, ← hinv.dil_pr_eq, ← ht]
                      exact ho3
                    curr_eq_eq := by have := hinv.curr_eq_eq; omega
                    curr_sh_eq := by have := hinv.curr_sh_eq; omega
                    prefix_le_running := by
                      intro j hj
                      have hj_lt : j < sorted.val.length := by omega
                      have hj_le_k : WarrantStrikeLe (sorted.val[j]'hj_lt) t := by
                        rw [ht]
                        exact hsorted j k.val hj_lt hk_lt (by omega) hk_lt
                      have ht_pos : 0 < t.warrant_shares.val :=
                        hpos t (by rw [ht]; exact List.getElem_mem hk_lt)
                      -- First prove t's strike ≤ next_eq / next_sh (from t < curr).
                      have ht_le_next :
                          t.exercise_proceeds.val * next_sh.val ≤
                            next_eq.val * t.warrant_shares.val := by
                        rw [ho, ho1]
                        nlinarith
                      -- Transitivity: sorted[j] ≤ t ≤ next_eq / next_sh.
                      have hmul :
                          (sorted.val[j]'hj_lt).exercise_proceeds.val * next_sh.val * t.warrant_shares.val ≤
                          next_eq.val * (sorted.val[j]'hj_lt).warrant_shares.val * t.warrant_shares.val := by
                        calc
                          (sorted.val[j]'hj_lt).exercise_proceeds.val * next_sh.val * t.warrant_shares.val
                              = ((sorted.val[j]'hj_lt).exercise_proceeds.val * t.warrant_shares.val) * next_sh.val := by ring
                          _ ≤ (t.exercise_proceeds.val * (sorted.val[j]'hj_lt).warrant_shares.val) * next_sh.val :=
                                Nat.mul_le_mul_right _ hj_le_k
                          _ = (t.exercise_proceeds.val * next_sh.val) * (sorted.val[j]'hj_lt).warrant_shares.val := by ring
                          _ ≤ (next_eq.val * t.warrant_shares.val) * (sorted.val[j]'hj_lt).warrant_shares.val :=
                                Nat.mul_le_mul_right _ ht_le_next
                          _ = next_eq.val * (sorted.val[j]'hj_lt).warrant_shares.val * t.warrant_shares.val := by ring
                      exact Nat.le_of_mul_le_mul_right hmul ht_pos
                  }⟩
        | Equal =>
          have ht_ge : curr_eq.val * t.warrant_shares.val ≤
              t.exercise_proceeds.val * curr_sh.val := by
            have := hro_eq.mp rfl; omega
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨hinv.k_le, hinv.dil_sh_eq, hinv.dil_pr_eq, hinv.curr_eq_eq, hinv.curr_sh_eq,
            fun j _ hj => hinv.prefix_le_running j hj, ?_⟩
          intro j hj hkj
          have hk_le_j : WarrantStrikeLe t (sorted.val[j]'hj) := by
            rw [ht]; exact hsorted k.val j hk_lt hj hkj hj
          have ht_pos : 0 < t.warrant_shares.val :=
            hpos t (by rw [ht]; exact List.getElem_mem hk_lt)
          have hmul :
              curr_eq.val * (sorted.val[j]'hj).warrant_shares.val * t.warrant_shares.val ≤
              (sorted.val[j]'hj).exercise_proceeds.val * curr_sh.val * t.warrant_shares.val := by
            calc
              curr_eq.val * (sorted.val[j]'hj).warrant_shares.val * t.warrant_shares.val
                  = (curr_eq.val * t.warrant_shares.val) * (sorted.val[j]'hj).warrant_shares.val := by ring
              _ ≤ (t.exercise_proceeds.val * curr_sh.val) * (sorted.val[j]'hj).warrant_shares.val :=
                    Nat.mul_le_mul_right _ ht_ge
              _ = (t.exercise_proceeds.val * (sorted.val[j]'hj).warrant_shares.val) * curr_sh.val := by ring
              _ ≤ ((sorted.val[j]'hj).exercise_proceeds.val * t.warrant_shares.val) * curr_sh.val :=
                    Nat.mul_le_mul_right _ hk_le_j
              _ = (sorted.val[j]'hj).exercise_proceeds.val * curr_sh.val * t.warrant_shares.val := by ring
          exact Nat.le_of_mul_le_mul_right hmul ht_pos
        | Greater =>
          have ht_ge : curr_eq.val * t.warrant_shares.val ≤
              t.exercise_proceeds.val * curr_sh.val := by
            have := hro_gt.mp rfl; omega
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨hinv.k_le, hinv.dil_sh_eq, hinv.dil_pr_eq, hinv.curr_eq_eq, hinv.curr_sh_eq,
            fun j _ hj => hinv.prefix_le_running j hj, ?_⟩
          intro j hj hkj
          have hk_le_j : WarrantStrikeLe t (sorted.val[j]'hj) := by
            rw [ht]; exact hsorted k.val j hk_lt hj hkj hj
          have ht_pos : 0 < t.warrant_shares.val :=
            hpos t (by rw [ht]; exact List.getElem_mem hk_lt)
          have hmul :
              curr_eq.val * (sorted.val[j]'hj).warrant_shares.val * t.warrant_shares.val ≤
              (sorted.val[j]'hj).exercise_proceeds.val * curr_sh.val * t.warrant_shares.val := by
            calc
              curr_eq.val * (sorted.val[j]'hj).warrant_shares.val * t.warrant_shares.val
                  = (curr_eq.val * t.warrant_shares.val) * (sorted.val[j]'hj).warrant_shares.val := by ring
              _ ≤ (t.exercise_proceeds.val * curr_sh.val) * (sorted.val[j]'hj).warrant_shares.val :=
                    Nat.mul_le_mul_right _ ht_ge
              _ = (t.exercise_proceeds.val * (sorted.val[j]'hj).warrant_shares.val) * curr_sh.val := by ring
              _ ≤ ((sorted.val[j]'hj).exercise_proceeds.val * t.warrant_shares.val) * curr_sh.val :=
                    Nat.mul_le_mul_right _ hk_le_j
              _ = (sorted.val[j]'hj).exercise_proceeds.val * curr_sh.val * t.warrant_shares.val := by ring
          exact Nat.le_of_mul_le_mul_right hmul ht_pos
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res =>
        cases res with
        | Err _ => simp only [WP.spec_ok]
        | Ok tup => exact hcf_post
      | cont st =>
        rcases st with ⟨neq, nsh, ndsh, ndpr, nk⟩
        rcases hcf_post with ⟨hnk, hinv1⟩
        exact ih basic_equity basic_shares sorted neq nsh ndsh ndpr nk
          hbs_pos hpos hsorted (by omega) hinv1
    · have hge : sorted.val.length ≤ k.val := by
        have hlen : (Slice.len sorted).val = sorted.val.length := by scalar_tac
        scalar_tac
      have hk_eq : k.val = sorted.val.length := by have := hinv.k_le; omega
      unfold accumulate_bvps_dilutive_warrants_loop.body
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      refine ⟨hinv.k_le, hinv.dil_sh_eq, hinv.dil_pr_eq, hinv.curr_eq_eq, hinv.curr_sh_eq,
        fun j _ hj => hinv.prefix_le_running j hj, ?_⟩
      intro j hj hkj; omega

private theorem div_rational_i128_by_u128_signed_spec (r : RationalI128) (divisor : Std.U128) :
    div_rational_i128_by_u128_signed r divisor ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok q =>
          0 < r.den.val ∧ 0 < divisor.val ∧
          0 < q.den.val ∧
          ratVal q = ratVal r / (divisor.val : ℚ) ⦄ := by
  unfold div_rational_i128_by_u128_signed
  by_cases hden0 : r.den = 0#u128
  · simp only [hden0, ↓reduceIte, WP.spec_ok]
  · simp only [hden0, ↓reduceIte]
    have hrden_pos : 0 < r.den.val := by
      by_contra hle; have : r.den = 0#u128 := by scalar_tac
      exact hden0 this
    by_cases hdiv0 : divisor = 0#u128
    · simp only [hdiv0, ↓reduceIte, WP.spec_ok]
    · simp only [hdiv0, ↓reduceIte]
      have hdiv_pos : 0 < divisor.val := by
        by_contra hle; have : divisor = 0#u128 := by scalar_tac
        exact hdiv0 this
      by_cases hnum0 : r.num = 0#i128
      · simp only [hnum0, ↓reduceIte, WP.spec_ok]
        have hr0 : r.num.val = 0 := by rw [hnum0]; rfl
        refine ⟨hrden_pos, hdiv_pos, by decide, ?_⟩
        simp [ratVal, hr0]
      · simp only [hnum0, ↓reduceIte]
        step as ⟨mag, hmag⟩
        step as ⟨r1, hr1⟩
        cases r1 with
        | Err _ => simp only [WP.spec_ok]
        | Ok quot_u =>
          rcases hr1 with ⟨_, _, hq_den_pos, hq_eq⟩
          have hq_val : (quot_u.num.val : ℚ) / (quot_u.den.val : ℚ) =
              (mag.val : ℚ) / (r.den.val : ℚ) / (divisor.val : ℚ) := by
            simpa [ratU128Q] using hq_eq
          by_cases hge0 : r.num >= 0#i128
          · simp only [hge0, ↓reduceIte]
            have hr_nonneg : 0 ≤ r.num.val := by scalar_tac
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some pos =>
              have hpos_val : pos.val = (quot_u.num.val : Int) := ho.1
              refine ⟨hrden_pos, hdiv_pos, hq_den_pos, ?_⟩
              unfold ratVal
              have hr_eq_mag : (r.num.val : ℚ) = (mag.val : ℚ) := by
                have : (mag.val : Int) = r.num.val := by omega
                exact_mod_cast this.symm
              rw [hpos_val, hr_eq_mag]
              simpa using hq_val
          · simp only [hge0, ↓reduceIte]
            have hr_neg : r.num.val < 0 := by scalar_tac
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some neg =>
              have hneg_val : neg.val = -(quot_u.num.val : Int) := ho
              refine ⟨hrden_pos, hdiv_pos, hq_den_pos, ?_⟩
              unfold ratVal
              have hr_eq_neg_mag : (r.num.val : ℚ) = -(mag.val : ℚ) := by
                have : (mag.val : Int) = -r.num.val := by omega
                have hq : (mag.val : ℚ) = -(r.num.val : ℚ) := by exact_mod_cast this
                linarith
              rw [hneg_val, hr_eq_neg_mag]
              push_cast
              rw [neg_div, neg_div, neg_div, hq_val]

/-- Exact postcondition bundle for a successful `evaluate_warrant_dilution` run. -/
structure WarrantDilutionOk (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche) (a : KernelWarrantDilutionAudit) : Prop where
  basic_shares_pos : 0 < input.basic_shares.val
  proceeds_return_den_pos : 0 < input.proceeds_return_den.val
  len_le_max : tranches.val.length ≤ MAX_WARRANT_TRANCHES.val
  all_pos_shares : AllPosWarrantShares tranches.val
  tranche_count_eq : a.tranche_count.val = tranches.val.length
  total_warrant_shares_eq : a.total_warrant_shares.val = warrantTotalShares tranches.val
  total_exercise_proceeds_eq : a.total_exercise_proceeds.val = warrantTotalProceeds tranches.val
  overhang_den_pos : 0 < a.warrant_overhang_ratio.den.val
  overhang_coprime : Nat.Coprime a.warrant_overhang_ratio.num.val a.warrant_overhang_ratio.den.val
  overhang_eq :
    ratU128Q a.warrant_overhang_ratio =
      (a.total_warrant_shares.val : ℚ) / (input.basic_shares.val : ℚ)
  full_shares_eq : a.full_exercise_shares.val = input.basic_shares.val + a.total_warrant_shares.val
  full_equity_eq :
    a.full_exercise_book_equity.val =
      input.common_book_equity.val + (a.total_exercise_proceeds.val : Int)
  basic_bvps_den_pos : 0 < a.basic_bvps.den.val
  basic_bvps_coprime : Nat.Coprime a.basic_bvps.num.val.natAbs a.basic_bvps.den.val
  basic_bvps_eq :
    ratVal a.basic_bvps = (input.common_book_equity.val : ℚ) / (input.basic_shares.val : ℚ)
  full_bvps_den_pos : 0 < a.full_exercise_bvps.den.val
  full_bvps_coprime : Nat.Coprime a.full_exercise_bvps.num.val.natAbs a.full_exercise_bvps.den.val
  full_bvps_eq :
    ratVal a.full_exercise_bvps =
      (a.full_exercise_book_equity.val : ℚ) / (a.full_exercise_shares.val : ℚ)
  basic_eps_den_pos : 0 < a.basic_eps.den.val
  basic_eps_coprime : Nat.Coprime a.basic_eps.num.val.natAbs a.basic_eps.den.val
  basic_eps_eq :
    ratVal a.basic_eps = (input.net_income_to_common.val : ℚ) / (input.basic_shares.val : ℚ)
  full_eps_zero_den_pos : 0 < a.full_exercise_eps_zero_return.den.val
  full_eps_zero_coprime :
    Nat.Coprime a.full_exercise_eps_zero_return.num.val.natAbs
      a.full_exercise_eps_zero_return.den.val
  full_eps_zero_eq :
    ratVal a.full_exercise_eps_zero_return =
      (input.net_income_to_common.val : ℚ) / (a.full_exercise_shares.val : ℚ)
  inc_earn_den_pos : 0 < a.incremental_proceeds_earnings.den.val
  inc_earn_eq :
    ratU128Q a.incremental_proceeds_earnings =
      (a.total_exercise_proceeds.val : ℚ) *
        ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ))
  full_earn_rate_den_pos : 0 < a.full_exercise_earnings_at_proceeds_rate.den.val
  full_earn_rate_coprime :
    Nat.Coprime a.full_exercise_earnings_at_proceeds_rate.num.val.natAbs
      a.full_exercise_earnings_at_proceeds_rate.den.val
  full_earn_rate_eq :
    ratVal a.full_exercise_earnings_at_proceeds_rate =
      (input.net_income_to_common.val : ℚ) + ratU128Q a.incremental_proceeds_earnings
  full_eps_rate_den_pos : 0 < a.full_exercise_eps_at_proceeds_rate.den.val
  full_eps_rate_eq :
    ratVal a.full_exercise_eps_at_proceeds_rate =
      ratVal a.full_exercise_earnings_at_proceeds_rate / (a.full_exercise_shares.val : ℚ)
  min_bvps_den_pos : 0 < a.min_post_exercise_bvps.den.val
  min_bvps_coprime :
    Nat.Coprime a.min_post_exercise_bvps.num.val.natAbs a.min_post_exercise_bvps.den.val
  min_bvps_spec :
    (input.common_book_equity.val < 0 ∧
      a.dilutive_tranche_count.val = 0 ∧
      a.dilutive_warrant_shares.val = 0 ∧
      a.dilutive_exercise_proceeds.val = 0 ∧
      ratVal a.min_post_exercise_bvps = ratVal a.basic_bvps) ∨
    (0 ≤ input.common_book_equity.val ∧
      ∃ (sorted : List KernelWarrantTranche),
        sorted.Perm tranches.val ∧
        WarrantSorted sorted ∧
        a.dilutive_tranche_count.val ≤ sorted.length ∧
        a.dilutive_warrant_shares.val =
          warrantTotalShares (sorted.take a.dilutive_tranche_count.val) ∧
        a.dilutive_exercise_proceeds.val =
          warrantTotalProceeds (sorted.take a.dilutive_tranche_count.val) ∧
        ratVal a.min_post_exercise_bvps =
          ((input.common_book_equity.val : ℚ) + (a.dilutive_exercise_proceeds.val : ℚ)) /
            ((input.basic_shares.val : ℚ) + (a.dilutive_warrant_shares.val : ℚ)) ∧
        (∀ (j : Nat) (hj_len : j < sorted.length), j < a.dilutive_tranche_count.val →
          (sorted[j]'hj_len).exercise_proceeds.val *
              (input.basic_shares.val + a.dilutive_warrant_shares.val) ≤
            (input.common_book_equity.val.toNat + a.dilutive_exercise_proceeds.val) *
              (sorted[j]'hj_len).warrant_shares.val) ∧
        (∀ (j : Nat) (hj : j < sorted.length), a.dilutive_tranche_count.val ≤ j →
          (input.common_book_equity.val.toNat + a.dilutive_exercise_proceeds.val) *
              (sorted[j]'hj).warrant_shares.val ≤
            (sorted[j]'hj).exercise_proceeds.val *
              (input.basic_shares.val + a.dilutive_warrant_shares.val)))

private theorem finalize_warrant_dilution_audit_spec
    (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche)
    (tranche_count : Std.Usize)
    (total_warrant_shares total_exercise_proceeds : Std.U128)
    (dilutive_tranche_count : Std.Usize)
    (dilutive_warrant_shares dilutive_exercise_proceeds : Std.U128)
    (min_post_exercise_bvps : RationalI128)
    (hbs_pos : 0 < input.basic_shares.val)
    (hret_pos : 0 < input.proceeds_return_den.val)
    (hlen_max : tranches.val.length ≤ MAX_WARRANT_TRANCHES.val)
    (hpos : AllPosWarrantShares tranches.val)
    (htc : tranche_count.val = tranches.val.length)
    (htws : total_warrant_shares.val = warrantTotalShares tranches.val)
    (htep : total_exercise_proceeds.val = warrantTotalProceeds tranches.val)
    (hmin_den : 0 < min_post_exercise_bvps.den.val)
    (hmin_cop : Nat.Coprime min_post_exercise_bvps.num.val.natAbs min_post_exercise_bvps.den.val)
    (hmin_core :
      (input.common_book_equity.val < 0 ∧
        dilutive_tranche_count.val = 0 ∧
        dilutive_warrant_shares.val = 0 ∧
        dilutive_exercise_proceeds.val = 0 ∧
        ratVal min_post_exercise_bvps =
          (input.common_book_equity.val : ℚ) / (input.basic_shares.val : ℚ)) ∨
      (0 ≤ input.common_book_equity.val ∧
        ∃ (sorted : List KernelWarrantTranche),
          sorted.Perm tranches.val ∧
          WarrantSorted sorted ∧
          dilutive_tranche_count.val ≤ sorted.length ∧
          dilutive_warrant_shares.val =
            warrantTotalShares (sorted.take dilutive_tranche_count.val) ∧
          dilutive_exercise_proceeds.val =
            warrantTotalProceeds (sorted.take dilutive_tranche_count.val) ∧
          ratVal min_post_exercise_bvps =
            ((input.common_book_equity.val : ℚ) + (dilutive_exercise_proceeds.val : ℚ)) /
              ((input.basic_shares.val : ℚ) + (dilutive_warrant_shares.val : ℚ)) ∧
          (∀ (j : Nat) (hj_len : j < sorted.length), j < dilutive_tranche_count.val →
            (sorted[j]'hj_len).exercise_proceeds.val *
                (input.basic_shares.val + dilutive_warrant_shares.val) ≤
              (input.common_book_equity.val.toNat + dilutive_exercise_proceeds.val) *
                (sorted[j]'hj_len).warrant_shares.val) ∧
          (∀ (j : Nat) (hj : j < sorted.length), dilutive_tranche_count.val ≤ j →
            (input.common_book_equity.val.toNat + dilutive_exercise_proceeds.val) *
                (sorted[j]'hj).warrant_shares.val ≤
              (sorted[j]'hj).exercise_proceeds.val *
                (input.basic_shares.val + dilutive_warrant_shares.val)))) :
    finalize_warrant_dilution_audit input tranche_count total_warrant_shares
      total_exercise_proceeds dilutive_tranche_count dilutive_warrant_shares
      dilutive_exercise_proceeds min_post_exercise_bvps ⦃ res =>
        match res with
        | core.result.Result.Err _ => True
        | core.result.Result.Ok a => WarrantDilutionOk input tranches a ⦄ := by
  unfold finalize_warrant_dilution_audit
  step as ⟨r, hr⟩
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok overhang =>
    rcases hr with ⟨_, hov_den, hov_cross, hov_cop⟩
    have hov_eq : ratU128Q overhang =
        (total_warrant_shares.val : ℚ) / (input.basic_shares.val : ℚ) :=
      wd_ratU128Q_of_reduce overhang total_warrant_shares.val input.basic_shares.val
        hov_den hbs_pos hov_cross
    apply wd_bind_wp (wd_u128_checked_add_wp input.basic_shares total_warrant_shares)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some full_sh =>
      have hfull_sh_pos : 0 < full_sh.val := by omega
      step as ⟨o1, ho1⟩
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some eq_acc0 =>
        have heq0_val : accVal eq_acc0 = input.common_book_equity.val := by
          simpa [accVal, SignedAcc256.ZERO, u256Val] using ho1
        step as ⟨o2, ho2⟩
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some eq_pos =>
          have heq_pos_val : u256Val eq_pos = u256Val eq_acc0.pos + total_exercise_proceeds.val :=
            ho2
          step as ⟨o3, ho3⟩
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some full_eq =>
            have hfull_eq_val : full_eq.val =
                input.common_book_equity.val + (total_exercise_proceeds.val : Int) := by
              dsimp only [accVal] at ho3 heq0_val
              omega
            step as ⟨r1, hr1⟩
            cases r1 with
            | Err _ => simp only [WP.spec_ok]
            | Ok basic_bvps =>
              rcases hr1 with ⟨_, hbb_den, _, hbb_cop, hbb_eq⟩
              step as ⟨r2, hr2⟩
              cases r2 with
              | Err _ => simp only [WP.spec_ok]
              | Ok full_bvps =>
                rcases hr2 with ⟨_, hfb_den, _, hfb_cop, hfb_eq⟩
                step as ⟨r3, hr3⟩
                cases r3 with
                | Err _ => simp only [WP.spec_ok]
                | Ok basic_eps =>
                  rcases hr3 with ⟨_, hbe_den, _, hbe_cop, hbe_eq⟩
                  step as ⟨r4, hr4⟩
                  cases r4 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok full_eps_zero =>
                    rcases hr4 with ⟨_, hfez_den, _, hfez_cop, hfez_eq⟩
                    step as ⟨r5, hr5⟩
                    cases r5 with
                    | Err _ => simp only [WP.spec_ok]
                    | Ok inc_earn =>
                      rcases hr5 with ⟨_, hie_den, hie_eq⟩
                      have hie_q : ratU128Q inc_earn =
                          (total_exercise_proceeds.val : ℚ) *
                            ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ)) := by
                        have hmul : (total_exercise_proceeds.val : ℚ) * (input.proceeds_return_num.val : ℚ) /
                            (input.proceeds_return_den.val : ℚ) =
                            (total_exercise_proceeds.val : ℚ) *
                              ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ)) := by
                          ring
                        rw [← hmul]
                        exact hie_eq
                      step as ⟨r6, hr6⟩
                      cases r6 with
                      | Err _ => simp only [WP.spec_ok]
                      | Ok full_earn_rate =>
                        rcases hr6 with ⟨_, hfer_den, hfer_cop, hfer_eq⟩
                        apply wd_bind_wp
                          (div_rational_i128_by_u128_signed_spec full_earn_rate full_sh)
                        intro r7 hr7
                        cases r7 with
                        | Err err7 =>
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                            bind_tc_ok, WP.spec_ok]
                        | Ok full_eps_rate =>
                          rcases hr7 with ⟨_, _, hfepr_den, hfepr_eq⟩
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,
                            bind_tc_ok, WP.spec_ok]
                          refine {
                            basic_shares_pos := hbs_pos
                            proceeds_return_den_pos := hret_pos
                            len_le_max := hlen_max
                            all_pos_shares := hpos
                            tranche_count_eq := htc
                            total_warrant_shares_eq := htws
                            total_exercise_proceeds_eq := htep
                            overhang_den_pos := hov_den
                            overhang_coprime := hov_cop
                            overhang_eq := hov_eq
                            full_shares_eq := ho
                            full_equity_eq := hfull_eq_val
                            basic_bvps_den_pos := hbb_den
                            basic_bvps_coprime := hbb_cop
                            basic_bvps_eq := hbb_eq
                            full_bvps_den_pos := hfb_den
                            full_bvps_coprime := hfb_cop
                            full_bvps_eq := hfb_eq
                            basic_eps_den_pos := hbe_den
                            basic_eps_coprime := hbe_cop
                            basic_eps_eq := hbe_eq
                            full_eps_zero_den_pos := hfez_den
                            full_eps_zero_coprime := hfez_cop
                            full_eps_zero_eq := hfez_eq
                            inc_earn_den_pos := hie_den
                            inc_earn_eq := hie_q
                            full_earn_rate_den_pos := hfer_den
                            full_earn_rate_coprime := hfer_cop
                            full_earn_rate_eq := hfer_eq
                            full_eps_rate_den_pos := hfepr_den
                            full_eps_rate_eq := hfepr_eq
                            min_bvps_den_pos := hmin_den
                            min_bvps_coprime := hmin_cop
                            min_bvps_spec := by
                              rcases hmin_core with hneg | hpos_eq
                              · left
                                rcases hneg with ⟨h1, h2, h3, h4, h5⟩
                                exact ⟨h1, h2, h3, h4, by rw [h5, hbb_eq]⟩
                              · right; exact hpos_eq
                          }

/-- Exact specification of `evaluate_warrant_dilution`. -/
@[step]
theorem evaluate_warrant_dilution_spec (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche) :
    evaluate_warrant_dilution input tranches ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok a => WarrantDilutionOk input tranches a ⦄ := by
  unfold evaluate_warrant_dilution
  by_cases hbs0 : input.basic_shares = 0#u128
  · simp only [hbs0, ↓reduceIte, WP.spec_ok]
  · simp only [hbs0, ↓reduceIte]
    have hbs_pos : 0 < input.basic_shares.val := by
      by_contra hle; have : input.basic_shares = 0#u128 := by scalar_tac
      exact hbs0 this
    by_cases hret0 : input.proceeds_return_den = 0#u128
    · simp only [hret0, ↓reduceIte, WP.spec_ok]
    · simp only [hret0, ↓reduceIte]
      have hret_pos : 0 < input.proceeds_return_den.val := by
        by_contra hle; have : input.proceeds_return_den = 0#u128 := by scalar_tac
        exact hret0 this
      apply wd_bind_wp (validate_and_sum_warrants_spec tranches)
      intro r hr
      cases r with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok val =>
        rcases val with ⟨sorted_tranches, total_ws, total_pr⟩
        rcases hr with ⟨hlen_max, hv_eq, hpos, htws, htep⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have htc : (alloc.vec.Vec.len sorted_tranches).val = tranches.val.length := by
          have : (alloc.vec.Vec.len sorted_tranches).val = sorted_tranches.val.length := by scalar_tac
          rw [this, hv_eq]
        step as ⟨o, ho⟩
        cases o with
        | none =>
          have hneg : input.common_book_equity.val < 0 := ho
          step as ⟨r1, hr1⟩
          cases r1 with
          | Err _ => simp only [WP.spec_ok]
          | Ok basic_bvps_rat =>
            rcases hr1 with ⟨_, hmin_den, _, hmin_cop, hmin_eq⟩
            exact finalize_warrant_dilution_audit_spec input tranches
              (alloc.vec.Vec.len sorted_tranches) total_ws total_pr
              0#usize 0#u128 0#u128 basic_bvps_rat
              hbs_pos hret_pos hlen_max hpos htc htws htep hmin_den hmin_cop
              (Or.inl ⟨hneg, rfl, rfl, rfl, hmin_eq⟩)
        | some non_neg_equity =>
          have heq_nonneg : 0 ≤ input.common_book_equity.val := ho.2
          have hnn_val : non_neg_equity.val = input.common_book_equity.val.toNat := by
            have := ho.1; omega
          simp only [lift, alloc.vec.Vec.deref_mut, alloc.vec.Vec.deref, bind_tc_ok]
          let s_tr : Slice KernelWarrantTranche := ⟨sorted_tranches.val, sorted_tranches.property⟩
          have hpos_v : AllPosWarrantShares s_tr.val := by
            show AllPosWarrantShares sorted_tranches.val; rw [hv_eq]; exact hpos
          step with sort_warrants_by_strike_spec s_tr hpos_v as
            ⟨s1, hs1_perm, hs1_sorted⟩
          have hs1_perm_orig : s1.val.Perm tranches.val := by
            have : s_tr.val = tranches.val := hv_eq
            rw [← this]; exact hs1_perm
          have hs1_pos : AllPosWarrantShares s1.val :=
            allPosWarrantShares_perm hs1_perm_orig.symm hpos
          have hacc_spec :
              accumulate_bvps_dilutive_warrants non_neg_equity input.basic_shares
                ⟨s1.val, s1.property⟩ ⦃ res =>
                match res with
                | core.result.Result.Err _ => True
                | core.result.Result.Ok (out_eq, out_sh, out_dsh, out_dpr, out_k) =>
                    out_k.val ≤ s1.val.length ∧
                    out_dsh.val = warrantTotalShares (s1.val.take out_k.val) ∧
                    out_dpr.val = warrantTotalProceeds (s1.val.take out_k.val) ∧
                    out_eq.val = non_neg_equity.val + out_dpr.val ∧
                    out_sh.val = input.basic_shares.val + out_dsh.val ∧
                    (∀ (j : Nat) (hj_len : j < s1.val.length), j < out_k.val →
                      (s1.val[j]'hj_len).exercise_proceeds.val * out_sh.val ≤
                        out_eq.val * (s1.val[j]'hj_len).warrant_shares.val) ∧
                    (∀ (j : Nat) (hj : j < s1.val.length), out_k.val ≤ j →
                      out_eq.val * (s1.val[j]'hj).warrant_shares.val ≤
                        (s1.val[j]'hj).exercise_proceeds.val * out_sh.val) ⦄ := by
            apply accumulate_bvps_dilutive_warrants_loop_aux s1.val.length non_neg_equity.val
              input.basic_shares.val s1 non_neg_equity input.basic_shares 0#u128 0#u128 0#usize
              hbs_pos hs1_pos hs1_sorted (by omega)
            refine {
              k_le := Nat.zero_le _
              dil_sh_eq := by simp [warrantTotalShares]
              dil_pr_eq := by simp [warrantTotalProceeds]
              curr_eq_eq := by simp
              curr_sh_eq := by simp
              prefix_le_running := by intro j hj; scalar_tac
            }
          apply wd_bind_wp hacc_spec
          intro r1 hr1
          cases r1 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok, WP.spec_ok]
          | Ok val1 =>
            rcases val1 with ⟨min_eq_u, min_sh_u, d_sh, d_pr, d_cnt⟩
            rcases hr1 with ⟨hdk_le, hdsh_eq, hdpr_eq, hmeq_eq, hmsh_eq, hpre_le, hsuf_ge⟩
            simp only [bind_tc_ok]
            step as ⟨o1, ho1⟩
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some min_eq_i =>
              have hmeqi_val : min_eq_i.val = (min_eq_u.val : Int) := ho1.1
              step as ⟨r2, hr2⟩
              cases r2 with
              | Err _ => simp only [WP.spec_ok]
              | Ok min_bvps_rat =>
                rcases hr2 with ⟨_, hmin_den, _, hmin_cop, hmin_eq_raw⟩
                have hmeq_int : min_eq_i.val =
                    input.common_book_equity.val + (d_pr.val : Int) := by
                  have : (non_neg_equity.val : Int) = input.common_book_equity.val := by omega
                  omega
                have hmin_eq_q : ratVal min_bvps_rat =
                    ((input.common_book_equity.val : ℚ) + (d_pr.val : ℚ)) /
                      ((input.basic_shares.val : ℚ) + (d_sh.val : ℚ)) := by
                  rw [hmin_eq_raw, hmeq_int, hmsh_eq]
                  push_cast
                  rfl
                have hpre_cast : ∀ (j : Nat) (hj_len : j < s1.val.length), j < d_cnt.val →
                    (s1.val[j]'hj_len).exercise_proceeds.val *
                        (input.basic_shares.val + d_sh.val) ≤
                      (input.common_book_equity.val.toNat + d_pr.val) *
                        (s1.val[j]'hj_len).warrant_shares.val := by
                  intro j hj_len hj
                  simpa [hmeq_eq, hmsh_eq, hnn_val] using hpre_le j hj_len hj
                have hsuf_cast : ∀ (j : Nat) (hj : j < s1.val.length), d_cnt.val ≤ j →
                    (input.common_book_equity.val.toNat + d_pr.val) *
                        (s1.val[j]'hj).warrant_shares.val ≤
                      (s1.val[j]'hj).exercise_proceeds.val *
                        (input.basic_shares.val + d_sh.val) := by
                  intro j hj hkj
                  simpa [hmeq_eq, hmsh_eq, hnn_val] using hsuf_ge j hj hkj
                exact finalize_warrant_dilution_audit_spec input tranches
                  (alloc.vec.Vec.len sorted_tranches) total_ws total_pr
                  d_cnt d_sh d_pr min_bvps_rat
                  hbs_pos hret_pos hlen_max hpos htc htws htep hmin_den hmin_cop
                  (Or.inr ⟨heq_nonneg, s1.val, hs1_perm_orig, hs1_sorted, hdk_le,
                    hdsh_eq, hdpr_eq, hmin_eq_q, hpre_cast, hsuf_cast⟩)

/-- **Full-Exercise Equity Conservation**:
    `full_exercise_shares * full_exercise_bvps = common_book_equity + total_exercise_proceeds`. -/
theorem warrant_full_exercise_equity_conservation (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche) (a : KernelWarrantDilutionAudit)
    (hok : evaluate_warrant_dilution input tranches = ok (core.result.Result.Ok a)) :
    (a.full_exercise_shares.val : ℚ) * ratVal a.full_exercise_bvps =
      (input.common_book_equity.val : ℚ) + (a.total_exercise_proceeds.val : ℚ) := by
  have hspec := evaluate_warrant_dilution_spec input tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have hfs_pos : (0 : ℚ) < (a.full_exercise_shares.val : ℚ) := by
    have : 0 < a.full_exercise_shares.val := by
      have := hspec.full_shares_eq; have := hspec.basic_shares_pos; omega
    exact_mod_cast this
  rw [hspec.full_bvps_eq, mul_div_cancel₀ _ (ne_of_gt hfs_pos), hspec.full_equity_eq]
  push_cast
  rfl

/-- **Single-Tranche Contractual BVPS Direction Law** (Ch. 39, pp. 503-506):
    For a single warrant tranche `[t]`, full exercise dilutes BVPS iff the
    contractual strike `t.exercise_proceeds / t.warrant_shares` is strictly
    below basic BVPS, leaves BVPS unchanged iff equal, and is accretive iff
    strictly above basic BVPS. -/
theorem warrant_single_tranche_bvps_direction_law (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche) (t : KernelWarrantTranche)
    (a : KernelWarrantDilutionAudit)
    (hsingle : tranches.val = [t])
    (hok : evaluate_warrant_dilution input tranches = ok (core.result.Result.Ok a)) :
    (ratVal a.full_exercise_bvps < ratVal a.basic_bvps ↔
      (t.exercise_proceeds.val : ℚ) / (t.warrant_shares.val : ℚ) < ratVal a.basic_bvps) ∧
    (ratVal a.full_exercise_bvps = ratVal a.basic_bvps ↔
      (t.exercise_proceeds.val : ℚ) / (t.warrant_shares.val : ℚ) = ratVal a.basic_bvps) ∧
    (ratVal a.basic_bvps < ratVal a.full_exercise_bvps ↔
      ratVal a.basic_bvps < (t.exercise_proceeds.val : ℚ) / (t.warrant_shares.val : ℚ)) := by
  have hspec := evaluate_warrant_dilution_spec input tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have hws_eq : a.total_warrant_shares.val = t.warrant_shares.val := by
    have := hspec.total_warrant_shares_eq; rw [hsingle] at this
    simpa [warrantTotalShares] using this
  have hpr_eq : a.total_exercise_proceeds.val = t.exercise_proceeds.val := by
    have := hspec.total_exercise_proceeds_eq; rw [hsingle] at this
    simpa [warrantTotalProceeds] using this
  have hbs_pos : (0 : ℚ) < (input.basic_shares.val : ℚ) := by
    exact_mod_cast hspec.basic_shares_pos
  have htw_pos : (0 : ℚ) < (t.warrant_shares.val : ℚ) := by
    have : 0 < t.warrant_shares.val := hspec.all_pos_shares t (by rw [hsingle]; simp)
    exact_mod_cast this
  have hfs_pos : (0 : ℚ) < (a.full_exercise_shares.val : ℚ) := by
    have : a.full_exercise_shares.val = input.basic_shares.val + t.warrant_shares.val := by
      rw [hspec.full_shares_eq, hws_eq]
    have hq : (a.full_exercise_shares.val : ℚ) =
        (input.basic_shares.val : ℚ) + (t.warrant_shares.val : ℚ) := by exact_mod_cast this
    linarith
  have hdiff :
      ratVal a.full_exercise_bvps - ratVal a.basic_bvps =
        ((t.warrant_shares.val : ℚ) / (a.full_exercise_shares.val : ℚ)) *
          ((t.exercise_proceeds.val : ℚ) / (t.warrant_shares.val : ℚ) - ratVal a.basic_bvps) := by
    rw [hspec.full_bvps_eq, hspec.basic_bvps_eq, hspec.full_equity_eq, hspec.full_shares_eq,
      hws_eq, hpr_eq]
    push_cast
    have hne_bs : (input.basic_shares.val : ℚ) ≠ 0 := ne_of_gt hbs_pos
    have hne_tw : (t.warrant_shares.val : ℚ) ≠ 0 := ne_of_gt htw_pos
    have hne_sum : ((input.basic_shares.val : ℚ) + (t.warrant_shares.val : ℚ)) ≠ 0 := by linarith
    field_simp [hne_bs, hne_tw, hne_sum]
    ring
  have hfac_pos : (0 : ℚ) < (t.warrant_shares.val : ℚ) / (a.full_exercise_shares.val : ℚ) :=
    div_pos htw_pos hfs_pos
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hlt
      have h1 : ratVal a.full_exercise_bvps - ratVal a.basic_bvps < 0 := sub_lt_zero.mpr hlt
      rw [hdiff] at h1
      nlinarith
    · intro hlt
      have h1 : (t.exercise_proceeds.val : ℚ) / (t.warrant_shares.val : ℚ) - ratVal a.basic_bvps < 0 :=
        sub_lt_zero.mpr hlt
      have h2 : ratVal a.full_exercise_bvps - ratVal a.basic_bvps < 0 := by
        rw [hdiff]; exact mul_neg_of_pos_of_neg hfac_pos h1
      linarith
  · constructor
    · intro heq
      have h1 : ratVal a.full_exercise_bvps - ratVal a.basic_bvps = 0 := sub_eq_zero.mpr heq
      rw [hdiff] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hfac_pos)
      linarith
    · intro heq
      have h1 : ratVal a.full_exercise_bvps - ratVal a.basic_bvps = 0 := by
        rw [hdiff, heq, sub_self, mul_zero]
      linarith
  · constructor
    · intro hlt
      have h1 : 0 < ratVal a.full_exercise_bvps - ratVal a.basic_bvps := sub_pos.mpr hlt
      rw [hdiff] at h1
      nlinarith
    · intro hlt
      have h1 : 0 < (t.exercise_proceeds.val : ℚ) / (t.warrant_shares.val : ℚ) - ratVal a.basic_bvps :=
        sub_pos.mpr hlt
      have h2 : 0 < ratVal a.full_exercise_bvps - ratVal a.basic_bvps := by
        rw [hdiff]; exact mul_pos hfac_pos h1
      linarith

/-- **Zero-Return EPS Dilution Law**:
    With non-negative net income and 0% assumed return on exercise proceeds,
    full exercise never raises EPS (`full_exercise_eps_zero_return ≤ basic_eps`),
    and strictly dilutes EPS iff both net income and total warrant shares are
    strictly positive. -/
theorem warrant_zero_return_eps_dilution_law (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche) (a : KernelWarrantDilutionAudit)
    (hni : 0 ≤ input.net_income_to_common.val)
    (hok : evaluate_warrant_dilution input tranches = ok (core.result.Result.Ok a)) :
    ratVal a.full_exercise_eps_zero_return ≤ ratVal a.basic_eps ∧
    (ratVal a.full_exercise_eps_zero_return < ratVal a.basic_eps ↔
      0 < input.net_income_to_common.val ∧ 0 < a.total_warrant_shares.val) := by
  have hspec := evaluate_warrant_dilution_spec input tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have hbs_pos : (0 : ℚ) < (input.basic_shares.val : ℚ) := by
    exact_mod_cast hspec.basic_shares_pos
  have hfs_eq : (a.full_exercise_shares.val : ℚ) =
      (input.basic_shares.val : ℚ) + (a.total_warrant_shares.val : ℚ) := by
    exact_mod_cast hspec.full_shares_eq
  have hws_nonneg : (0 : ℚ) ≤ (a.total_warrant_shares.val : ℚ) := Nat.cast_nonneg _
  have hfs_pos : (0 : ℚ) < (a.full_exercise_shares.val : ℚ) := by linarith
  have hni_q : (0 : ℚ) ≤ (input.net_income_to_common.val : ℚ) := by exact_mod_cast hni
  rw [hspec.full_eps_zero_eq, hspec.basic_eps_eq]
  constructor
  · rw [div_le_div_iff₀ hfs_pos hbs_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hfs_pos hbs_pos, hfs_eq]
    constructor
    · intro hlt
      have hprod : (0 : ℚ) < (input.net_income_to_common.val : ℚ) * (a.total_warrant_shares.val : ℚ) := by
        nlinarith
      have hni_pos_q : (0 : ℚ) < (input.net_income_to_common.val : ℚ) := by
        by_contra hle; have h0 : (input.net_income_to_common.val : ℚ) = 0 := by linarith
        rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
      have hws_pos_q : (0 : ℚ) < (a.total_warrant_shares.val : ℚ) := by
        by_contra hle; have h0 : (a.total_warrant_shares.val : ℚ) = 0 := by linarith
        rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
      exact ⟨by exact_mod_cast hni_pos_q, by exact_mod_cast hws_pos_q⟩
    · rintro ⟨hni_pos, hws_pos⟩
      have h1 : (0 : ℚ) < (input.net_income_to_common.val : ℚ) := by exact_mod_cast hni_pos
      have h2 : (0 : ℚ) < (a.total_warrant_shares.val : ℚ) := by exact_mod_cast hws_pos
      nlinarith

/-- **Proceeds-Return EPS Crossover Law** (Ch. 39, p. 504):
    When `total_warrant_shares > 0`, full exercise at caller-supplied proceeds
    return rate `r = proceeds_return_num / proceeds_return_den` dilutes EPS iff
    `r * (total_exercise_proceeds / total_warrant_shares) < basic_eps`. -/
theorem warrant_proceeds_return_crossover_law (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche) (a : KernelWarrantDilutionAudit)
    (hws : 0 < a.total_warrant_shares.val)
    (hok : evaluate_warrant_dilution input tranches = ok (core.result.Result.Ok a)) :
    ratVal a.full_exercise_eps_at_proceeds_rate < ratVal a.basic_eps ↔
      ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ)) *
        ((a.total_exercise_proceeds.val : ℚ) / (a.total_warrant_shares.val : ℚ)) <
        ratVal a.basic_eps := by
  have hspec := evaluate_warrant_dilution_spec input tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have hbs_pos : (0 : ℚ) < (input.basic_shares.val : ℚ) := by
    exact_mod_cast hspec.basic_shares_pos
  have hws_pos : (0 : ℚ) < (a.total_warrant_shares.val : ℚ) := by exact_mod_cast hws
  have hfs_eq : (a.full_exercise_shares.val : ℚ) =
      (input.basic_shares.val : ℚ) + (a.total_warrant_shares.val : ℚ) := by
    exact_mod_cast hspec.full_shares_eq
  have hfs_pos : (0 : ℚ) < (a.full_exercise_shares.val : ℚ) := by linarith
  rw [hspec.full_eps_rate_eq, hspec.full_earn_rate_eq, hspec.inc_earn_eq, hspec.basic_eps_eq]
  rw [div_lt_div_iff₀ hfs_pos hbs_pos]
  have hne_ws : (a.total_warrant_shares.val : ℚ) ≠ 0 := ne_of_gt hws_pos
  have hne_bs : (input.basic_shares.val : ℚ) ≠ 0 := ne_of_gt hbs_pos
  have hrhs_iff :
      ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ)) *
        ((a.total_exercise_proceeds.val : ℚ) / (a.total_warrant_shares.val : ℚ)) <
        (input.net_income_to_common.val : ℚ) / (input.basic_shares.val : ℚ) ↔
      (a.total_exercise_proceeds.val : ℚ) *
        ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ)) *
        (input.basic_shares.val : ℚ) <
        (input.net_income_to_common.val : ℚ) * (a.total_warrant_shares.val : ℚ) := by
    have hrewrite :
        ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ)) *
          ((a.total_exercise_proceeds.val : ℚ) / (a.total_warrant_shares.val : ℚ)) =
        ((a.total_exercise_proceeds.val : ℚ) *
          ((input.proceeds_return_num.val : ℚ) / (input.proceeds_return_den.val : ℚ))) /
          (a.total_warrant_shares.val : ℚ) := by ring
    rw [hrewrite, div_lt_div_iff₀ hws_pos hbs_pos]
  rw [hrhs_iff, hfs_eq]
  constructor <;> intro h <;> linarith

/-- **Global `2^n`-Subset BVPS Optimality and Attainability Theorem**
    (Ch. 39, pp. 503-506; Ch. 46-47, pp. 634-643):
    For ALL signed `common_book_equity` (positive, zero, or negative),
    `min_post_exercise_bvps` is a global lower bound across every one of the
    `2^n` possible exercise subsets `mask`, lies at or below both `basic_bvps`
    and `full_exercise_bvps`, and is exactly attained by a subset mask of
    cardinality `dilutive_tranche_count`. -/
theorem warrant_min_bvps_global_subset_optimality (input : KernelWarrantDilutionInput)
    (tranches : Slice KernelWarrantTranche) (a : KernelWarrantDilutionAudit)
    (hok : evaluate_warrant_dilution input tranches = ok (core.result.Result.Ok a)) :
    (∀ (mask : List Bool), mask.length = tranches.val.length →
      ratVal a.min_post_exercise_bvps ≤
        ((input.common_book_equity.val : ℚ) + (warrantSubsetProceeds mask tranches.val : ℚ)) /
          ((input.basic_shares.val : ℚ) + (warrantSubsetShares mask tranches.val : ℚ))) ∧
    ratVal a.min_post_exercise_bvps ≤ ratVal a.basic_bvps ∧
    ratVal a.min_post_exercise_bvps ≤ ratVal a.full_exercise_bvps ∧
    (∃ (optMask : List Bool), optMask.length = tranches.val.length ∧
      warrantMaskCount optMask = a.dilutive_tranche_count.val ∧
      ratVal a.min_post_exercise_bvps =
        ((input.common_book_equity.val : ℚ) + (warrantSubsetProceeds optMask tranches.val : ℚ)) /
          ((input.basic_shares.val : ℚ) + (warrantSubsetShares optMask tranches.val : ℚ))) := by
  have hspec := evaluate_warrant_dilution_spec input tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have hbs_pos : (0 : ℚ) < (input.basic_shares.val : ℚ) := by
    exact_mod_cast hspec.basic_shares_pos
  have hbound : ∀ (mask : List Bool), mask.length = tranches.val.length →
      ratVal a.min_post_exercise_bvps ≤
        ((input.common_book_equity.val : ℚ) + (warrantSubsetProceeds mask tranches.val : ℚ)) /
          ((input.basic_shares.val : ℚ) + (warrantSubsetShares mask tranches.val : ℚ)) := by
    intro mask hmask_len
    have hsh_pos : (0 : ℚ) < (input.basic_shares.val : ℚ) + (warrantSubsetShares mask tranches.val : ℚ) := by
      have : (0 : ℚ) ≤ (warrantSubsetShares mask tranches.val : ℚ) := Nat.cast_nonneg _
      linarith
    rcases hspec.min_bvps_spec with hneg | hpos_eq
    · rcases hneg with ⟨heq_neg, _, _, _, hmin_eq⟩
      rw [hmin_eq, hspec.basic_bvps_eq, div_le_div_iff₀ hbs_pos hsh_pos]
      have h1 : (input.common_book_equity.val : ℚ) < 0 := by exact_mod_cast heq_neg
      have h2 : (0 : ℚ) ≤ (warrantSubsetProceeds mask tranches.val : ℚ) := Nat.cast_nonneg _
      have h3 : (0 : ℚ) ≤ (warrantSubsetShares mask tranches.val : ℚ) := Nat.cast_nonneg _
      nlinarith
    · rcases hpos_eq with ⟨heq_nn, sorted, hperm, _, hk_le, hdsh_eq, hdpr_eq, hmin_eq, hpre_le, hsuf_ge⟩
      obtain ⟨ms, hms_len, _, hms_p, hms_s⟩ := warrantSubset_perm_transport hperm.symm mask hmask_len
      rw [← hms_p, ← hms_s, hmin_eq]
      set k := a.dilutive_tranche_count.val
      set E := input.common_book_equity.val.toNat + a.dilutive_exercise_proceeds.val
      set S := input.basic_shares.val + a.dilutive_warrant_shares.val
      have hS_pos : (0 : ℚ) < (S : ℚ) := by
        have : 0 < S := by have := hspec.basic_shares_pos; omega
        exact_mod_cast this
      have hEq_cast : (input.common_book_equity.val : ℚ) = (input.common_book_equity.val.toNat : ℚ) := by
        have : (input.common_book_equity.val.toNat : Int) = input.common_book_equity.val := by omega
        exact_mod_cast this.symm
      have hLHS_num : (input.common_book_equity.val : ℚ) + (a.dilutive_exercise_proceeds.val : ℚ) = (E : ℚ) := by
        rw [hEq_cast]; exact_mod_cast rfl
      have hLHS_den : (input.basic_shares.val : ℚ) + (a.dilutive_warrant_shares.val : ℚ) = (S : ℚ) := by
        exact_mod_cast rfl
      have hsh_ms_pos : (0 : ℚ) < (input.basic_shares.val : ℚ) + (warrantSubsetShares ms sorted : ℚ) := by
        rw [hms_s]; exact hsh_pos
      rw [hLHS_num, hLHS_den, hEq_cast, div_le_div_iff₀ hS_pos hsh_ms_pos]
      -- Split mask ms at k into prefix (take k) and suffix (drop k).
      have ⟨hsplit_p, hsplit_s⟩ := warrantSubset_append_split ms sorted k hms_len
      have htake_len : (ms.take k).length = (sorted.take k).length := by
        simp [hms_len]
      have ⟨hpart_p, hpart_s⟩ := warrant_selected_add_unselected (ms.take k) (sorted.take k) htake_len
      have hall_pre : ∀ t ∈ sorted.take k, t.exercise_proceeds.val * S ≤ E * t.warrant_shares.val := by
        intro t ht
        rw [List.mem_iff_getElem] at ht
        rcases ht with ⟨j, hj, rfl⟩
        have hjk : j < k := by rw [List.length_take] at hj; omega
        have hj_s : j < sorted.length := by omega
        simpa [List.getElem_take] using hpre_le j hj_s hjk
      have hall_suf : ∀ t ∈ sorted.drop k, E * t.warrant_shares.val ≤ t.exercise_proceeds.val * S := by
        intro t ht
        rw [List.mem_iff_getElem] at ht
        rcases ht with ⟨j, hj, rfl⟩
        have hkj : k + j < sorted.length := by rw [List.length_drop] at hj; omega
        simpa [List.getElem_drop] using hsuf_ge (k + j) hkj (by omega)
      have hun_pre : warrantUnselectedProceeds (ms.take k) (sorted.take k) * S ≤
          E * warrantUnselectedShares (ms.take k) (sorted.take k) :=
        warrant_unselected_bound_of_all_le E S (ms.take k) (sorted.take k) hall_pre
      have hsel_suf : E * warrantSubsetShares (ms.drop k) (sorted.drop k) ≤
          warrantSubsetProceeds (ms.drop k) (sorted.drop k) * S :=
        warrant_selected_bound_of_all_ge E S (ms.drop k) (sorted.drop k) hall_suf
      -- Key Nat cross-multiplication identity: E * (B + subS) ≤ (E0 + subP) * S.
      have hnat :
          E * (input.basic_shares.val + warrantSubsetShares ms sorted) ≤
            (input.common_book_equity.val.toNat + warrantSubsetProceeds ms sorted) * S := by
        have hsubS_eq : input.basic_shares.val + warrantSubsetShares ms sorted +
            warrantUnselectedShares (ms.take k) (sorted.take k) =
            S + warrantSubsetShares (ms.drop k) (sorted.drop k) := by
          omega
        have hsubP_eq : input.common_book_equity.val.toNat + warrantSubsetProceeds ms sorted +
            warrantUnselectedProceeds (ms.take k) (sorted.take k) =
            E + warrantSubsetProceeds (ms.drop k) (sorted.drop k) := by
          omega
        have h_lhs :
            E * (input.basic_shares.val + warrantSubsetShares ms sorted) +
              E * warrantUnselectedShares (ms.take k) (sorted.take k) =
            E * S + E * warrantSubsetShares (ms.drop k) (sorted.drop k) := by
          calc
            E * (input.basic_shares.val + warrantSubsetShares ms sorted) +
                E * warrantUnselectedShares (ms.take k) (sorted.take k)
                = E * (input.basic_shares.val + warrantSubsetShares ms sorted +
                    warrantUnselectedShares (ms.take k) (sorted.take k)) := (Nat.mul_add _ _ _).symm
            _ = E * (S + warrantSubsetShares (ms.drop k) (sorted.drop k)) := by rw [hsubS_eq]
            _ = E * S + E * warrantSubsetShares (ms.drop k) (sorted.drop k) := Nat.mul_add _ _ _
        have h_rhs :
            (input.common_book_equity.val.toNat + warrantSubsetProceeds ms sorted) * S +
              warrantUnselectedProceeds (ms.take k) (sorted.take k) * S =
            E * S + warrantSubsetProceeds (ms.drop k) (sorted.drop k) * S := by
          calc
            (input.common_book_equity.val.toNat + warrantSubsetProceeds ms sorted) * S +
                warrantUnselectedProceeds (ms.take k) (sorted.take k) * S
                = (input.common_book_equity.val.toNat + warrantSubsetProceeds ms sorted +
                    warrantUnselectedProceeds (ms.take k) (sorted.take k)) * S := (Nat.add_mul _ _ _).symm
            _ = (E + warrantSubsetProceeds (ms.drop k) (sorted.drop k)) * S := by rw [hsubP_eq]
            _ = E * S + warrantSubsetProceeds (ms.drop k) (sorted.drop k) * S := Nat.add_mul _ _ _
        omega
      exact_mod_cast hnat
  have hbasic_le : ratVal a.min_post_exercise_bvps ≤ ratVal a.basic_bvps := by
    have h0 := hbound (List.replicate tranches.val.length false) (by simp)
    have hzero : ∀ (xs : List KernelWarrantTranche),
        warrantSubsetProceeds (List.replicate xs.length false) xs = 0 ∧
        warrantSubsetShares (List.replicate xs.length false) xs = 0 := by
      intro xs; induction xs with
      | nil => simp [warrantSubsetProceeds, warrantSubsetShares]
      | cons x xs ih => simp [List.replicate_succ, warrantSubsetProceeds, warrantSubsetShares, ih]
    rcases hzero tranches.val with ⟨hp0, hs0⟩
    rw [hp0, hs0] at h0
    simpa [hspec.basic_bvps_eq] using h0
  have hfull_le : ratVal a.min_post_exercise_bvps ≤ ratVal a.full_exercise_bvps := by
    have h1 := hbound (List.replicate tranches.val.length true) (by simp)
    have hall : ∀ (xs : List KernelWarrantTranche),
        warrantSubsetProceeds (List.replicate xs.length true) xs = warrantTotalProceeds xs ∧
        warrantSubsetShares (List.replicate xs.length true) xs = warrantTotalShares xs := by
      intro xs; induction xs with
      | nil => simp [warrantSubsetProceeds, warrantTotalProceeds, warrantSubsetShares, warrantTotalShares]
      | cons x xs ih =>
        simp [List.replicate_succ, warrantSubsetProceeds, warrantTotalProceeds,
          warrantSubsetShares, warrantTotalShares, ih]
    rcases hall tranches.val with ⟨hp1, hs1⟩
    rw [hp1, hs1, ← hspec.total_exercise_proceeds_eq, ← hspec.total_warrant_shares_eq] at h1
    rw [hspec.full_bvps_eq, hspec.full_equity_eq, hspec.full_shares_eq]
    simpa using h1
  have hattain : ∃ (optMask : List Bool), optMask.length = tranches.val.length ∧
      warrantMaskCount optMask = a.dilutive_tranche_count.val ∧
      ratVal a.min_post_exercise_bvps =
        ((input.common_book_equity.val : ℚ) + (warrantSubsetProceeds optMask tranches.val : ℚ)) /
          ((input.basic_shares.val : ℚ) + (warrantSubsetShares optMask tranches.val : ℚ)) := by
    rcases hspec.min_bvps_spec with hneg | hpos_eq
    · rcases hneg with ⟨_, hdc0, _, _, hmin_eq⟩
      refine ⟨List.replicate tranches.val.length false, by simp, ?_, ?_⟩
      · have hcf : ∀ n, warrantMaskCount (List.replicate n false) = 0 := by
          intro n; induction n with
          | zero => simp [warrantMaskCount]
          | succ n ih => simp [List.replicate_succ, warrantMaskCount, ih]
        rw [hcf, hdc0]
      · have hzero : ∀ (xs : List KernelWarrantTranche),
            warrantSubsetProceeds (List.replicate xs.length false) xs = 0 ∧
            warrantSubsetShares (List.replicate xs.length false) xs = 0 := by
          intro xs; induction xs with
          | nil => simp [warrantSubsetProceeds, warrantSubsetShares]
          | cons x xs ih => simp [List.replicate_succ, warrantSubsetProceeds, warrantSubsetShares, ih]
        rcases hzero tranches.val with ⟨hp0, hs0⟩
        rw [hp0, hs0, hmin_eq, hspec.basic_bvps_eq]
        simp
    · rcases hpos_eq with ⟨_, sorted, hperm, _, hk_le, hdsh_eq, hdpr_eq, hmin_eq, _, _⟩
      let pMask := warrantPrefixMask a.dilutive_tranche_count.val sorted.length
      have hpMask_len : pMask.length = sorted.length := warrantPrefixMask_length hk_le
      obtain ⟨optMask, hopt_len, hopt_cnt, hopt_p, hopt_s⟩ :=
        warrantSubset_perm_transport hperm pMask hpMask_len
      have ⟨hp_eq, hs_eq⟩ := warrantSubset_prefixMask sorted a.dilutive_tranche_count.val hk_le
      refine ⟨optMask, hopt_len, ?_, ?_⟩
      · rw [hopt_cnt]; exact warrantMaskCount_prefixMask
      · rw [hopt_p, hopt_s, hp_eq, hs_eq, ← hdpr_eq, ← hdsh_eq]
        exact hmin_eq
  exact ⟨hbound, hbasic_le, hfull_le, hattain⟩

end SecurityAnalysis
