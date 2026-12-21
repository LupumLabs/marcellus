import SecurityAnalysis.Wide

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated Generated.dilution

/-- Every claim in `l` adds strictly positive incremental shares. -/
def AllPosShares (l : List KernelConvertibleClaim) : Prop :=
  ∀ c ∈ l, 0 < c.incremental_shares.val

/-- Exact rational comparison `a.avoided_charge / a.incremental_shares ≤
    b.avoided_charge / b.incremental_shares`. -/
def ClaimEpsLe (a b : KernelConvertibleClaim) : Prop :=
  a.avoided_charge.val * b.incremental_shares.val ≤
    b.avoided_charge.val * a.incremental_shares.val

/-- Prefix `0..m` of `l` is sorted in non-decreasing incremental-EPS order. -/
def ClaimSortedPrefix (l : List KernelConvertibleClaim) (m : Nat) : Prop :=
  ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
    a ≤ b → b < m → ClaimEpsLe l[a] l[b]

/-- Full list `l` is sorted in non-decreasing incremental-EPS order. -/
def ClaimSorted (l : List KernelConvertibleClaim) : Prop :=
  ClaimSortedPrefix l l.length

/-- Sum of `avoided_charge` over claims selected by a Boolean mask. -/
def subsetEarnings : List Bool → List KernelConvertibleClaim → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, c :: cs => (if b then c.avoided_charge.val else 0) + subsetEarnings bs cs

/-- Sum of `incremental_shares` over claims selected by a Boolean mask. -/
def subsetShares : List Bool → List KernelConvertibleClaim → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, c :: cs => (if b then c.incremental_shares.val else 0) + subsetShares bs cs

/-- Sum of `avoided_charge` over all claims in `l`. -/
def totalEarnings : List KernelConvertibleClaim → Nat
  | [] => 0
  | c :: cs => c.avoided_charge.val + totalEarnings cs

/-- Sum of `incremental_shares` over all claims in `l`. -/
def totalShares : List KernelConvertibleClaim → Nat
  | [] => 0
  | c :: cs => c.incremental_shares.val + totalShares cs

private def unselectedEarnings : List Bool → List KernelConvertibleClaim → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, c :: cs => (if b then 0 else c.avoided_charge.val) + unselectedEarnings bs cs

private def unselectedShares : List Bool → List KernelConvertibleClaim → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, c :: cs => (if b then 0 else c.incremental_shares.val) + unselectedShares bs cs

private theorem claimEpsLe_refl (a : KernelConvertibleClaim) : ClaimEpsLe a a :=
  le_refl _

private theorem claimEpsLe_trans {a b c : KernelConvertibleClaim}
    (hb : 0 < b.incremental_shares.val)
    (hab : ClaimEpsLe a b) (hbc : ClaimEpsLe b c) : ClaimEpsLe a c := by
  unfold ClaimEpsLe at hab hbc ⊢
  have hmul :
      a.avoided_charge.val * c.incremental_shares.val * b.incremental_shares.val ≤
      c.avoided_charge.val * a.incremental_shares.val * b.incremental_shares.val := by
    calc
      a.avoided_charge.val * c.incremental_shares.val * b.incremental_shares.val
          = (a.avoided_charge.val * b.incremental_shares.val) * c.incremental_shares.val := by ring
      _ ≤ (b.avoided_charge.val * a.incremental_shares.val) * c.incremental_shares.val :=
            Nat.mul_le_mul_right _ hab
      _ = (b.avoided_charge.val * c.incremental_shares.val) * a.incremental_shares.val := by ring
      _ ≤ (c.avoided_charge.val * b.incremental_shares.val) * a.incremental_shares.val :=
            Nat.mul_le_mul_right _ hbc
      _ = c.avoided_charge.val * a.incremental_shares.val * b.incremental_shares.val := by ring
  exact Nat.le_of_mul_le_mul_right hmul hb

private theorem allPosShares_perm {l₁ l₂ : List KernelConvertibleClaim}
    (hp : l₁.Perm l₂) (h : AllPosShares l₁) : AllPosShares l₂ := by
  intro c hc
  exact h c (hp.mem_iff.mpr hc)

private theorem perm_swap_adj :
    ∀ (l : List KernelConvertibleClaim) (i : Nat) (h : i + 1 < l.length),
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

/-- Number of claims selected (`true`) in a Boolean subset mask. -/
def maskCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + maskCount bs

private def prefixMask (k len : Nat) : List Bool :=
  List.replicate k true ++ List.replicate (len - k) false

private theorem prefixMask_length {k len : Nat} (h : k ≤ len) :
    (prefixMask k len).length = len := by
  simp [prefixMask]; omega

private theorem maskCount_prefixMask {k len : Nat} :
    maskCount (prefixMask k len) = k := by
  unfold prefixMask
  have h1 : ∀ (a b : List Bool), maskCount (a ++ b) = maskCount a + maskCount b := by
    intro a b
    induction a with
    | nil => simp [maskCount]
    | cons x xs ih => simp [maskCount, ih]; omega
  have ht : ∀ n : Nat, maskCount (List.replicate n true) = n := by
    intro n
    induction n with
    | zero => simp [maskCount]
    | succ n ih => simp [List.replicate_succ, maskCount, ih]; omega
  have hf : ∀ n : Nat, maskCount (List.replicate n false) = 0 := by
    intro n
    induction n with
    | zero => simp [maskCount]
    | succ n ih => simp [List.replicate_succ, maskCount, ih]
  rw [h1, ht, hf, Nat.add_zero]

private theorem subset_prefixMask :
    ∀ (l : List KernelConvertibleClaim) (k : Nat), k ≤ l.length →
      subsetEarnings (prefixMask k l.length) l = totalEarnings (l.take k) ∧
      subsetShares (prefixMask k l.length) l = totalShares (l.take k) := by
  intro l
  induction l with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [prefixMask, subsetEarnings, totalEarnings, subsetShares, totalShares]
  | cons c cs ih =>
    intro k hk
    cases k with
    | zero =>
      have hrep : ∀ (xs : List KernelConvertibleClaim),
          subsetEarnings (List.replicate xs.length false) xs = 0 ∧
          subsetShares (List.replicate xs.length false) xs = 0 := by
        intro xs
        induction xs with
        | nil => simp [subsetEarnings, subsetShares]
        | cons x xs ihx =>
          simp [List.replicate_succ, subsetEarnings, subsetShares, ihx]
      simpa [prefixMask, totalEarnings, totalShares] using hrep (c :: cs)
    | succ k' =>
      have hk' : k' ≤ cs.length := by simp at hk; omega
      have ⟨he, hs⟩ := ih k' hk'
      have hsub : (c :: cs).length - (k' + 1) = cs.length - k' := by simp
      constructor
      · simp only [prefixMask, hsub, List.replicate_succ, List.cons_append, subsetEarnings,
          ↓reduceIte, List.take_succ_cons, totalEarnings]
        exact congrArg (c.avoided_charge.val + ·) he
      · simp only [prefixMask, hsub, List.replicate_succ, List.cons_append, subsetShares,
          ↓reduceIte, List.take_succ_cons, totalShares]
        exact congrArg (c.incremental_shares.val + ·) hs

private theorem subset_perm_transport {l₁ l₂ : List KernelConvertibleClaim}
    (hp : l₁.Perm l₂) :
    ∀ (m₁ : List Bool), m₁.length = l₁.length →
      ∃ m₂ : List Bool, m₂.length = l₂.length ∧
        maskCount m₂ = maskCount m₁ ∧
        subsetEarnings m₂ l₂ = subsetEarnings m₁ l₁ ∧
        subsetShares m₂ l₂ = subsetShares m₁ l₁ := by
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
      obtain ⟨m₂, hm₂_len, hm₂_c, hm₂_e, hm₂_s⟩ := ih ms (by simpa using hm₁)
      exact ⟨b :: m₂, by simp [hm₂_len], by simp [maskCount, hm₂_c],
        by simp [subsetEarnings, hm₂_e], by simp [subsetShares, hm₂_s]⟩
  | swap x y l =>
    intro m₁ hm₁
    cases m₁ with
    | nil => simp at hm₁
    | cons b₁ rest =>
      cases rest with
      | nil => simp at hm₁
      | cons b₂ ms =>
        refine ⟨b₂ :: b₁ :: ms, by simpa using hm₁, ?_, ?_, ?_⟩
        · simp only [maskCount]; omega
        · simp only [subsetEarnings]; omega
        · simp only [subsetShares]; omega
  | trans _ _ ih₁ ih₂ =>
    intro m₁ hm₁
    obtain ⟨m₂, hm₂_len, hm₂_c, hm₂_e, hm₂_s⟩ := ih₁ m₁ hm₁
    obtain ⟨m₃, hm₃_len, hm₃_c, hm₃_e, hm₃_s⟩ := ih₂ m₂ hm₂_len
    exact ⟨m₃, hm₃_len, hm₃_c.trans hm₂_c, hm₃_e.trans hm₂_e, hm₃_s.trans hm₂_s⟩

private theorem subset_append_split :
    ∀ (m : List Bool) (l : List KernelConvertibleClaim) (k : Nat),
      m.length = l.length →
      subsetEarnings m l =
        subsetEarnings (m.take k) (l.take k) + subsetEarnings (m.drop k) (l.drop k) ∧
      subsetShares m l =
        subsetShares (m.take k) (l.take k) + subsetShares (m.drop k) (l.drop k) := by
  intro m
  induction m with
  | nil =>
    intro l k hm
    cases l with
    | nil => simp [subsetEarnings, subsetShares]
    | cons _ _ => simp at hm
  | cons b ms ih =>
    intro l k hm
    cases l with
    | nil => simp at hm
    | cons c cs =>
      have hms : ms.length = cs.length := by simpa using hm
      cases k with
      | zero =>
        simp [subsetEarnings, subsetShares]
      | succ k' =>
        have ⟨he, hs⟩ := ih cs k' hms
        constructor
        · simp only [List.take_succ_cons, List.drop_succ_cons, subsetEarnings]
          omega
        · simp only [List.take_succ_cons, List.drop_succ_cons, subsetShares]
          omega

private theorem selected_add_unselected :
    ∀ (m : List Bool) (l : List KernelConvertibleClaim),
      m.length = l.length →
      subsetEarnings m l + unselectedEarnings m l = totalEarnings l ∧
      subsetShares m l + unselectedShares m l = totalShares l := by
  intro m
  induction m with
  | nil =>
    intro l hm
    cases l with
    | nil => simp [subsetEarnings, unselectedEarnings, totalEarnings,
        subsetShares, unselectedShares, totalShares]
    | cons _ _ => simp at hm
  | cons b ms ih =>
    intro l hm
    cases l with
    | nil => simp at hm
    | cons c cs =>
      have ⟨he, hs⟩ := ih cs (by simpa using hm)
      cases b
      · simp only [subsetEarnings, unselectedEarnings, totalEarnings,
          subsetShares, unselectedShares, totalShares, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [subsetEarnings, unselectedEarnings, totalEarnings,
          subsetShares, unselectedShares, totalShares, ↓reduceIte]
        omega

private theorem unselected_bound_of_all_le (E S : Nat) :
    ∀ (m : List Bool) (l : List KernelConvertibleClaim),
      (∀ c ∈ l, c.avoided_charge.val * S ≤ E * c.incremental_shares.val) →
      unselectedEarnings m l * S ≤ E * unselectedShares m l := by
  intro m
  induction m with
  | nil => intro l _; simp [unselectedEarnings, unselectedShares]
  | cons b ms ih =>
    intro l hall
    cases l with
    | nil => simp [unselectedEarnings, unselectedShares]
    | cons c cs =>
      have hc := hall c (by simp)
      have htail := ih cs (fun x hx => hall x (by simp [hx]))
      cases b
      · simp only [unselectedEarnings, unselectedShares, Bool.false_eq_true, ↓reduceIte]
        have h1 : (c.avoided_charge.val + unselectedEarnings ms cs) * S =
            c.avoided_charge.val * S + unselectedEarnings ms cs * S := Nat.add_mul _ _ _
        have h2 : E * (c.incremental_shares.val + unselectedShares ms cs) =
            E * c.incremental_shares.val + E * unselectedShares ms cs := Nat.mul_add _ _ _
        omega
      · simp only [unselectedEarnings, unselectedShares, ↓reduceIte, Nat.zero_add]
        exact htail

private theorem selected_bound_of_all_ge (E S : Nat) :
    ∀ (m : List Bool) (l : List KernelConvertibleClaim),
      (∀ c ∈ l, E * c.incremental_shares.val ≤ c.avoided_charge.val * S) →
      E * subsetShares m l ≤ subsetEarnings m l * S := by
  intro m
  induction m with
  | nil => intro l _; simp [subsetEarnings, subsetShares]
  | cons b ms ih =>
    intro l hall
    cases l with
    | nil => simp [subsetEarnings, subsetShares]
    | cons c cs =>
      have hc := hall c (by simp)
      have htail := ih cs (fun x hx => hall x (by simp [hx]))
      cases b
      · simp only [subsetEarnings, subsetShares, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact htail
      · simp only [subsetEarnings, subsetShares, ↓reduceIte]
        have h1 : E * (c.incremental_shares.val + subsetShares ms cs) =
            E * c.incremental_shares.val + E * subsetShares ms cs := Nat.mul_add _ _ _
        have h2 : (c.avoided_charge.val + subsetEarnings ms cs) * S =
            c.avoided_charge.val * S + subsetEarnings ms cs * S := Nat.add_mul _ _ _
        omega

private theorem totalEarnings_take_succ (l : List KernelConvertibleClaim) (k : Nat)
    (hk : k < l.length) :
    totalEarnings (l.take (k + 1)) = totalEarnings (l.take k) + l[k].avoided_charge.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [totalEarnings]
  | cons x xs ih => simp [totalEarnings, ih]; omega

private theorem totalShares_take_succ (l : List KernelConvertibleClaim) (k : Nat)
    (hk : k < l.length) :
    totalShares (l.take (k + 1)) = totalShares (l.take k) + l[k].incremental_shares.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [totalShares]
  | cons x xs ih => simp [totalShares, ih]; omega

/-- Exact specification of `claim_eps_lt`. -/
@[step]
theorem claim_eps_lt_spec (lhs rhs : KernelConvertibleClaim) :
    claim_eps_lt lhs rhs ⦃ b =>
      b = true ↔
        lhs.avoided_charge.val * rhs.incremental_shares.val <
          rhs.avoided_charge.val * lhs.incremental_shares.val ⦄ := by
  unfold claim_eps_lt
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

private structure SiftInv (orig : List KernelConvertibleClaim)
    (cur : List KernelConvertibleClaim) (m j : Nat) : Prop where
  perm : cur.Perm orig
  j_lt_m : j < m
  m_le : m ≤ cur.length
  sorted_other : ∀ (a b : Nat) (ha : a < cur.length) (hb : b < cur.length),
    a < b → b < m → a ≠ j → b ≠ j → ClaimEpsLe cur[a] cur[b]
  j_le_right : ∀ (b : Nat) (hb : b < cur.length),
    j < b → b < m → ClaimEpsLe cur[j] cur[b]

private theorem sift_claim_down_loop_aux :
    ∀ (fuel : Nat) (orig : List KernelConvertibleClaim)
      (claims : Slice KernelConvertibleClaim) (j : Std.Usize) (m : Nat),
    AllPosShares orig →
    j.val ≤ fuel →
    SiftInv orig claims.val m j.val →
    sift_claim_down_loop claims j ⦃ out =>
      out.val.Perm orig ∧ ClaimSortedPrefix out.val m ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro orig claims j m hpos hfuel hinv
    unfold sift_claim_down_loop
    rw [loop]
    dsimp only
    have hj0 : j.val = 0 := by omega
    have hnot : ¬(j > 0#usize) := by scalar_tac
    have hbody : sift_claim_down_loop.body claims j = ok (done claims) := by
      unfold sift_claim_down_loop.body
      simp [hnot]
    rw [hbody]
    simp only [WP.spec_ok]
    refine ⟨hinv.perm, ?_⟩
    intro a b ha hb hab hbm
    by_cases heq : a = b
    · subst heq; exact claimEpsLe_refl _
    · by_cases ha0 : a = 0
      · subst ha0
        have := hinv.j_le_right b hb (by omega) hbm
        simpa [hj0] using this
      · exact hinv.sorted_other a b ha hb (by omega) hbm (by omega) (by omega)
  | succ n ih =>
    intro orig claims j m hpos hfuel hinv
    unfold sift_claim_down_loop
    rw [loop]
    dsimp only
    by_cases hgt : j > 0#usize
    · have hj_pos : 0 < j.val := by scalar_tac
      have hj_lt : j.val < claims.val.length := by have := hinv.j_lt_m; have := hinv.m_le; omega
      have hbody_spec :
          sift_claim_down_loop.body claims j ⦃ cf =>
            match cf with
            | done out => out.val.Perm orig ∧ ClaimSortedPrefix out.val m
            | cont (s, i) => i.val + 1 = j.val ∧ SiftInv orig s.val m i.val ⦄ := by
        unfold sift_claim_down_loop.body
        simp only [hgt, ↓reduceIte]
        step as ⟨kcc, hkcc⟩
        step as ⟨i, hi⟩
        have hi_lt : i.val < claims.val.length := by omega
        step as ⟨kcc1, hkcc1⟩
        step as ⟨b, hb⟩
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          have hlt_eps :
              kcc.avoided_charge.val * kcc1.incremental_shares.val <
              kcc1.avoided_charge.val * kcc.incremental_shares.val := hb.mp hbt
          step as ⟨prev, hprev⟩
          step as ⟨claims1, hclaims1⟩
          step as ⟨s, hs⟩
          have hs_val : s.val = (claims.val.set i.val kcc).set j.val prev := by
            rw [hs, hclaims1]
            rfl
          have hj_eq : j.val = i.val + 1 := by omega
          have hswap_perm : s.val.Perm claims.val := by
            simp only [hs_val, hkcc, hprev, hj_eq]
            have hi1 : i.val + 1 < claims.val.length := by omega
            exact perm_swap_adj claims.val i.val hi1
          have hs_len : s.val.length = claims.val.length := hswap_perm.length_eq
          have hs_get : ∀ (t : Nat) (ht : t < s.val.length),
              s.val[t] =
                if t = j.val then claims.val[i.val]
                else if t = i.val then claims.val[j.val]
                else claims.val[t]'(by omega) := by
            intro t ht
            have ht_c : t < claims.val.length := by omega
            simp only [hs_val]
            by_cases htj : t = j.val
            · subst htj
              rw [List.getElem_set_self]
              simp [hprev]
            · rw [List.getElem_set_ne (by omega)]
              by_cases hti : t = i.val
              · subst hti
                rw [List.getElem_set_self]
                simp [htj, hkcc]
              · rw [List.getElem_set_ne (by omega)]
                simp [htj, hti]
          refine ⟨by omega, {
            perm := hswap_perm.trans hinv.perm
            j_lt_m := by have := hinv.j_lt_m; omega
            m_le := by have := hinv.m_le; omega
            sorted_other := by
              intro a b' ha hb' hab hbm hai hbi
              have ha_c : a < claims.val.length := by omega
              have hb_c : b' < claims.val.length := by omega
              rw [hs_get a ha, hs_get b' hb']
              by_cases haj : a = j.val
              · have hbj : b' ≠ j.val := by omega
                simp only [haj, ↓reduceIte, hbj, hbi]
                exact hinv.sorted_other i.val b' hi_lt hb_c (by omega) hbm (by omega) hbj
              · by_cases hbj : b' = j.val
                · simp only [haj, hai, ↓reduceIte, hbj]
                  exact hinv.sorted_other a i.val ha_c hi_lt (by omega) (by have := hinv.j_lt_m; omega)
                    haj (by omega)
                · simp only [haj, hai, hbj, hbi, ↓reduceIte]
                  exact hinv.sorted_other a b' ha_c hb_c hab hbm haj hbj
            j_le_right := by
              intro b' hb' hib hbm
              have hb_c : b' < claims.val.length := by omega
              have hi_s : i.val < s.val.length := by omega
              rw [hs_get i.val hi_s, hs_get b' hb']
              have hij_ne : i.val ≠ j.val := by omega
              have hbi : b' ≠ i.val := by omega
              by_cases hbj : b' = j.val
              · simp only [hij_ne, ↓reduceIte, hbj]
                rw [hkcc, hkcc1] at hlt_eps
                unfold ClaimEpsLe; omega
              · simp only [hij_ne, ↓reduceIte, hbj, hbi]
                exact hinv.j_le_right b' hb_c (by omega) hbm
          }⟩
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have hge_eps : ClaimEpsLe claims.val[i.val] claims.val[j.val] := by
            unfold ClaimEpsLe
            by_contra hlt_c
            have : b = true := hb.mpr (by rw [hkcc, hkcc1]; omega)
            exact hbt this
          refine ⟨hinv.perm, ?_⟩
          intro a b' ha hb' hab hbm
          by_cases heq : a = b'
          · subst heq; exact claimEpsLe_refl _
          · by_cases haj : a = j.val
            · subst haj
              exact hinv.j_le_right b' hb' (by omega) hbm
            · by_cases hbj : b' = j.val
              · subst hbj
                by_cases hai : a = i.val
                · subst hai; exact hge_eps
                · have ha_le_i : ClaimEpsLe claims.val[a] claims.val[i.val] :=
                    hinv.sorted_other a i.val ha hi_lt (by omega)
                      (by have := hinv.j_lt_m; omega) haj (by omega)
                  have hi_pos : 0 < claims.val[i.val].incremental_shares.val :=
                    allPosShares_perm hinv.perm.symm hpos _ (List.getElem_mem hi_lt)
                  exact claimEpsLe_trans hi_pos ha_le_i hge_eps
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
      have hbody : sift_claim_down_loop.body claims j = ok (done claims) := by
        unfold sift_claim_down_loop.body
        simp [hgt]
      rw [hbody]
      simp only [WP.spec_ok]
      refine ⟨hinv.perm, ?_⟩
      intro a b ha hb hab hbm
      by_cases heq : a = b
      · subst heq; exact claimEpsLe_refl _
      · by_cases ha0 : a = 0
        · subst ha0
          have := hinv.j_le_right b hb (by omega) hbm
          simpa [hj0] using this
        · exact hinv.sorted_other a b ha hb (by omega) hbm (by omega) (by omega)

@[step]
private theorem sift_claim_down_spec (claims : Slice KernelConvertibleClaim) (start : Std.Usize)
    (hpos : AllPosShares claims.val)
    (hstart : start.val < claims.val.length)
    (hpre : ClaimSortedPrefix claims.val start.val) :
    sift_claim_down claims start ⦃ out =>
      out.val.Perm claims.val ∧ ClaimSortedPrefix out.val (start.val + 1) ⦄ := by
  apply sift_claim_down_loop_aux start.val claims.val claims start (start.val + 1) hpos (le_refl _)
  refine {
    perm := List.Perm.refl _
    j_lt_m := by omega
    m_le := by omega
    sorted_other := by
      intro a b ha hb hab hbm _ hbj
      exact hpre a b ha hb (by omega) (by omega)
    j_le_right := by
      intro b _ hjb hbm
      omega
  }

private theorem sort_claims_loop_aux :
    ∀ (fuel : Nat) (orig : List KernelConvertibleClaim)
      (claims : Slice KernelConvertibleClaim) (i : Std.Usize),
    AllPosShares orig →
    claims.val.Perm orig →
    claims.val.length - i.val ≤ fuel →
    ClaimSortedPrefix claims.val i.val →
    sort_claims_by_incremental_eps_loop claims i ⦃ out =>
      out.val.Perm orig ∧ ClaimSorted out.val ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro orig claims i _ hperm hfuel hpre
    unfold sort_claims_by_incremental_eps_loop
    rw [loop]
    dsimp only
    have hnot : ¬(i < Slice.len claims) := by
      have hlen : (Slice.len claims).val = claims.val.length := by scalar_tac
      scalar_tac
    have hbody : sort_claims_by_incremental_eps_loop.body claims i = ok (done claims) := by
      unfold sort_claims_by_incremental_eps_loop.body
      simp [hnot]
    rw [hbody]
    simp only [WP.spec_ok]
    refine ⟨hperm, ?_⟩
    intro a b ha hb hab hbm
    exact hpre a b ha hb hab (by omega)
  | succ n ih =>
    intro orig claims i hpos hperm hfuel hpre
    unfold sort_claims_by_incremental_eps_loop
    rw [loop]
    dsimp only
    by_cases hlt : i < Slice.len claims
    · have hi_lt : i.val < claims.val.length := by
        have hlen : (Slice.len claims).val = claims.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          sort_claims_by_incremental_eps_loop.body claims i ⦃ cf =>
            match cf with
            | done _ => False
            | cont (claims1, i2) =>
                i2.val = i.val + 1 ∧
                claims1.val.Perm orig ∧
                ClaimSortedPrefix claims1.val i2.val ⦄ := by
        unfold sort_claims_by_incremental_eps_loop.body
        simp only [hlt, ↓reduceIte]
        have hpos_cur : AllPosShares claims.val := allPosShares_perm hperm.symm hpos
        step with sift_claim_down_spec claims i hpos_cur hi_lt hpre as ⟨claims1, hperm1, hpre1⟩
        have hi_bound : i.val < Usize.max := by
          have : claims.val.length ≤ Usize.max := by scalar_tac
          omega
        step as ⟨i2, hi2⟩
        refine ⟨by omega, hperm1.trans hperm, ?_⟩
        simpa [hi2] using hpre1
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done _ => exact False.elim hcf_post
      | cont st =>
        rcases st with ⟨claims1, i2⟩
        rcases hcf_post with ⟨hi2_eq, hperm1, hpre1⟩
        have hlen1 : claims1.val.length = claims.val.length :=
          (hperm1.trans hperm.symm).length_eq
        exact ih orig claims1 i2 hpos hperm1 (by omega) hpre1
    · have hi_ge : claims.val.length ≤ i.val := by
        have hlen : (Slice.len claims).val = claims.val.length := by scalar_tac
        scalar_tac
      have hbody : sort_claims_by_incremental_eps_loop.body claims i = ok (done claims) := by
        unfold sort_claims_by_incremental_eps_loop.body
        simp [hlt]
      rw [hbody]
      simp only [WP.spec_ok]
      refine ⟨hperm, ?_⟩
      intro a b ha hb hab hbm
      exact hpre a b ha hb hab (by omega)

/-- Exact specification of `sort_claims_by_incremental_eps`: preserves the
    multiset of claims (`List.Perm`) and orders them by exact non-decreasing
    incremental EPS whenever every claim has positive incremental shares. -/
@[step]
theorem sort_claims_by_incremental_eps_spec (claims : Slice KernelConvertibleClaim)
    (hpos : AllPosShares claims.val) :
    sort_claims_by_incremental_eps claims ⦃ out =>
      out.val.Perm claims.val ∧ ClaimSorted out.val ⦄ := by
  apply sort_claims_loop_aux claims.val.length claims.val claims 1#usize
    hpos (List.Perm.refl _) (by scalar_tac)
  intro a b ha hb hab hbm
  have h1 : (1#usize).val = 1 := by scalar_tac
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha0; subst hb0
  exact claimEpsLe_refl _

private theorem validate_and_copy_loop_aux :
    ∀ (fuel : Nat) (claims : Slice KernelConvertibleClaim)
      (tranches : alloc.vec.Vec KernelConvertibleClaim) (idx : Std.Usize),
    claims.val.length - idx.val ≤ fuel →
    idx.val ≤ claims.val.length →
    tranches.val = claims.val.take idx.val →
    AllPosShares tranches.val →
    validate_and_copy_claims_loop claims tranches idx ⦃ res =>
      match res with
      | .Ok out => out.val = claims.val ∧ AllPosShares out.val
      | .Err _ => True ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro claims tranches idx hfuel hle htake hpos
    unfold validate_and_copy_claims_loop
    rw [loop]
    dsimp only
    have hnot : ¬(idx < Slice.len claims) := by
      have hlen : (Slice.len claims).val = claims.val.length := by scalar_tac
      scalar_tac
    have hbody : validate_and_copy_claims_loop.body claims tranches idx =
        ok (done (core.result.Result.Ok tranches)) := by
      unfold validate_and_copy_claims_loop.body
      simp [hnot]
    rw [hbody]
    simp only [WP.spec_ok]
    have hidx_eq : idx.val = claims.val.length := by omega
    rw [htake, hidx_eq, List.take_length]
    exact ⟨rfl, by rw [← List.take_length (l := claims.val), ← hidx_eq, ← htake]; exact hpos⟩
  | succ n ih =>
    intro claims tranches idx hfuel hle htake hpos
    unfold validate_and_copy_claims_loop
    rw [loop]
    dsimp only
    by_cases hlt : idx < Slice.len claims
    · have hidx_lt : idx.val < claims.val.length := by
        have hlen : (Slice.len claims).val = claims.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          validate_and_copy_claims_loop.body claims tranches idx ⦃ cf =>
            match cf with
            | done res =>
              match res with
              | .Ok out => out.val = claims.val ∧ AllPosShares out.val
              | .Err _ => True
            | cont (tranches1, idx1) =>
                idx1.val = idx.val + 1 ∧
                tranches1.val = claims.val.take idx1.val ∧
                AllPosShares tranches1.val ⦄ := by
        unfold validate_and_copy_claims_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨claim, hclaim⟩
        by_cases hz : claim.incremental_shares = 0#u128
        · simp only [hz, ↓reduceIte, WP.spec_ok]
        · simp only [hz, ↓reduceIte]
          have hc_pos : 0 < claim.incremental_shares.val := by
            by_contra h; apply hz; scalar_tac
          have hpush_bound : tranches.val.length < Usize.max := by
            have : claims.val.length ≤ Usize.max := by scalar_tac
            rw [htake, List.length_take]
            omega
          step as ⟨tranches1, htr1⟩
          step as ⟨idx1, hidx1⟩
          have htr1_val : tranches1.val = tranches.val ++ [claim] := by simpa using htr1
          have htake1 : tranches1.val = claims.val.take idx1.val := by
            rw [htr1_val, htake, hidx1, List.take_add_one,
              List.getElem?_eq_getElem hidx_lt, Option.toList_some, hclaim]
          refine ⟨by omega, htake1, ?_⟩
          intro c hc
          rw [htr1_val, List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hpos c hc
          · exact hc_pos
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨tranches1, idx1⟩
        rcases hcf_post with ⟨hidx1_eq, htake1, hpos1⟩
        exact ih claims tranches1 idx1 (by omega) (by omega) htake1 hpos1
    · have hidx_eq : idx.val = claims.val.length := by
        have hlen : (Slice.len claims).val = claims.val.length := by scalar_tac
        have hge : claims.val.length ≤ idx.val := by scalar_tac
        omega
      have hbody : validate_and_copy_claims_loop.body claims tranches idx =
          ok (done (core.result.Result.Ok tranches)) := by
        unfold validate_and_copy_claims_loop.body
        simp [hlt]
      rw [hbody]
      simp only [WP.spec_ok]
      rw [htake, hidx_eq, List.take_length]
      exact ⟨rfl, by rw [← List.take_length (l := claims.val), ← hidx_eq, ← htake]; exact hpos⟩

@[step]
private theorem validate_and_copy_claims_spec (claims : Slice KernelConvertibleClaim) :
    validate_and_copy_claims claims ⦃ res =>
      match res with
      | .Ok out => out.val = claims.val ∧ AllPosShares out.val
      | .Err _ => True ⦄ := by
  unfold validate_and_copy_claims
  by_cases hgt : Slice.len claims > MAX_CONVERTIBLE_CLAIMS
  · simp [hgt]
  · simp only [hgt, ↓reduceIte]
    apply validate_and_copy_loop_aux claims.val.length claims
      (alloc.vec.Vec.new KernelConvertibleClaim) 0#usize (by scalar_tac) (by scalar_tac)
    · simp
    · intro c hc; simp at hc

private structure AccumInv (basic_e basic_s : Nat) (sorted : List KernelConvertibleClaim)
    (curr_e curr_s k : Nat) : Prop where
  k_le : k ≤ sorted.length
  e_eq : curr_e = basic_e + totalEarnings (sorted.take k)
  s_eq : curr_s = basic_s + totalShares (sorted.take k)
  monotone : curr_e * basic_s ≤ basic_e * curr_s
  strict_if_pos : 0 < k → curr_e * basic_s < basic_e * curr_s
  prefix_lt : ∀ (i : Nat) (hi : i < sorted.length), i < k →
    sorted[i].avoided_charge.val * curr_s < curr_e * sorted[i].incremental_shares.val

private def AccumPost (basic_e basic_s : Nat) (sorted : List KernelConvertibleClaim)
    (res : core.result.Result (Std.U128 × Std.U128 × Std.Usize) DilutionKernelError) : Prop :=
  match res with
  | .Ok (e_out, s_out, k_out) =>
      AccumInv basic_e basic_s sorted e_out.val s_out.val k_out.val ∧
      (∀ (i : Nat) (hi : i < sorted.length), k_out.val ≤ i →
        e_out.val * sorted[i].incremental_shares.val ≤
          sorted[i].avoided_charge.val * s_out.val)
  | .Err _ => True

private theorem suffix_ge_of_cutoff {sorted : List KernelConvertibleClaim}
    (hsorted : ClaimSorted sorted) (hpos : AllPosShares sorted)
    {e_out s_out k : Nat} (hk : k < sorted.length)
    (hstop : e_out * sorted[k].incremental_shares.val ≤
      sorted[k].avoided_charge.val * s_out) :
    ∀ (i : Nat) (hi : i < sorted.length), k ≤ i →
      e_out * sorted[i].incremental_shares.val ≤ sorted[i].avoided_charge.val * s_out := by
  intro i hi hki
  have hle := hsorted k i hk hi hki hi
  unfold ClaimEpsLe at hle
  have hsk_pos : 0 < sorted[k].incremental_shares.val := hpos _ (List.getElem_mem hk)
  have hmul :
      e_out * sorted[i].incremental_shares.val * sorted[k].incremental_shares.val ≤
      sorted[i].avoided_charge.val * s_out * sorted[k].incremental_shares.val := by
    calc
      e_out * sorted[i].incremental_shares.val * sorted[k].incremental_shares.val
          = (e_out * sorted[k].incremental_shares.val) * sorted[i].incremental_shares.val := by
              ring
      _ ≤ (sorted[k].avoided_charge.val * s_out) * sorted[i].incremental_shares.val :=
            Nat.mul_le_mul_right _ hstop
      _ = (sorted[k].avoided_charge.val * sorted[i].incremental_shares.val) * s_out := by ring
      _ ≤ (sorted[i].avoided_charge.val * sorted[k].incremental_shares.val) * s_out :=
            Nat.mul_le_mul_right _ hle
      _ = sorted[i].avoided_charge.val * s_out * sorted[k].incremental_shares.val := by ring
  exact Nat.le_of_mul_le_mul_right hmul hsk_pos

private theorem accumulate_loop_aux :
    ∀ (fuel : Nat) (basic_e basic_s : Nat) (sorted : Slice KernelConvertibleClaim)
      (curr_e curr_s : Std.U128) (k : Std.Usize),
    0 < basic_s →
    ClaimSorted sorted.val →
    AllPosShares sorted.val →
    sorted.val.length - k.val ≤ fuel →
    AccumInv basic_e basic_s sorted.val curr_e.val curr_s.val k.val →
    accumulate_dilutive_tranches_loop sorted curr_e curr_s k ⦃ res =>
      AccumPost basic_e basic_s sorted.val res ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro basic_e basic_s sorted curr_e curr_s k _ _ _ hfuel hinv
    unfold accumulate_dilutive_tranches_loop
    rw [loop]
    dsimp only
    have hnot : ¬(k < Slice.len sorted) := by
      have hlen : (Slice.len sorted).val = sorted.val.length := by scalar_tac
      have := hinv.k_le
      scalar_tac
    have hbody : accumulate_dilutive_tranches_loop.body sorted curr_e curr_s k =
        ok (done (core.result.Result.Ok (curr_e, curr_s, k))) := by
      unfold accumulate_dilutive_tranches_loop.body
      simp [hnot]
    rw [hbody]
    simp only [WP.spec_ok, AccumPost]
    refine ⟨hinv, ?_⟩
    intro i hi hki
    have := hinv.k_le
    omega
  | succ n ih =>
    intro basic_e basic_s sorted curr_e curr_s k hbs hsorted hpos hfuel hinv
    unfold accumulate_dilutive_tranches_loop
    rw [loop]
    dsimp only
    by_cases hlt : k < Slice.len sorted
    · have hk_lt : k.val < sorted.val.length := by
        have hlen : (Slice.len sorted).val = sorted.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          accumulate_dilutive_tranches_loop.body sorted curr_e curr_s k ⦃ cf =>
            match cf with
            | done res => AccumPost basic_e basic_s sorted.val res
            | cont (ne, ns, k1) =>
                k1.val = k.val + 1 ∧
                AccumInv basic_e basic_s sorted.val ne.val ns.val k1.val ⦄ := by
        unfold accumulate_dilutive_tranches_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨tranche, htr⟩
        step as ⟨ord, hord_lt, hord_eq, hord_gt⟩
        cases ord with
        | Equal =>
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AccumPost]
          have hstop :
              curr_e.val * sorted.val[k.val].incremental_shares.val ≤
                sorted.val[k.val].avoided_charge.val * curr_s.val := by
            have heq := hord_eq.mp rfl
            rw [htr] at heq; omega
          exact ⟨hinv, suffix_ge_of_cutoff hsorted hpos hk_lt hstop⟩
        | Greater =>
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AccumPost]
          have hstop :
              curr_e.val * sorted.val[k.val].incremental_shares.val ≤
                sorted.val[k.val].avoided_charge.val * curr_s.val := by
            have hgt := hord_gt.mp rfl
            rw [htr] at hgt; omega
          exact ⟨hinv, suffix_ge_of_cutoff hsorted hpos hk_lt hstop⟩
        | Less =>
          simp only [bind_tc_ok, ↓reduceIte]
          have hdil :
              tranche.avoided_charge.val * curr_s.val <
                curr_e.val * tranche.incremental_shares.val := hord_lt.mp rfl
          step as ⟨o_e, ho_e⟩
          cases o_e with
          | none => simp only [WP.spec_ok, AccumPost]
          | some ne =>
            have hne : ne.val = curr_e.val + tranche.avoided_charge.val := by scalar_tac
            step as ⟨o_s, ho_s⟩
            cases o_s with
            | none => simp only [WP.spec_ok, AccumPost]
            | some ns =>
              have hns : ns.val = curr_s.val + tranche.incremental_shares.val := by scalar_tac
              have hk_bound : k.val < Usize.max := by
                have : sorted.val.length ≤ Usize.max := by scalar_tac
                omega
              step as ⟨k1, hk1⟩
              have hcs_pos : 0 < curr_s.val := by have := hinv.s_eq; omega
              have hstep_strict : ne.val * curr_s.val < curr_e.val * ns.val := by
                have h1 : ne.val * curr_s.val =
                    curr_e.val * curr_s.val + tranche.avoided_charge.val * curr_s.val := by
                  rw [hne]; ring
                have h2 : curr_e.val * ns.val =
                    curr_e.val * curr_s.val + curr_e.val * tranche.incremental_shares.val := by
                  rw [hns]; ring
                omega
              have hne_strict_basic : ne.val * basic_s < basic_e * ns.val := by
                have hmul : ne.val * basic_s * curr_s.val < basic_e * ns.val * curr_s.val := by
                  calc
                    ne.val * basic_s * curr_s.val
                        = (ne.val * curr_s.val) * basic_s := by ring
                    _ < (curr_e.val * ns.val) * basic_s := Nat.mul_lt_mul_of_pos_right hstep_strict hbs
                    _ = (curr_e.val * basic_s) * ns.val := by ring
                    _ ≤ (basic_e * curr_s.val) * ns.val := Nat.mul_le_mul_right _ hinv.monotone
                    _ = basic_e * ns.val * curr_s.val := by ring
                exact Nat.lt_of_mul_lt_mul_right hmul
              refine ⟨by omega, {
                k_le := by omega
                e_eq := by
                  rw [hk1, totalEarnings_take_succ sorted.val k.val hk_lt, hne, hinv.e_eq, htr]
                  omega
                s_eq := by
                  rw [hk1, totalShares_take_succ sorted.val k.val hk_lt, hns, hinv.s_eq, htr]
                  omega
                monotone := Nat.le_of_lt hne_strict_basic
                strict_if_pos := fun _ => hne_strict_basic
                prefix_lt := by
                  intro i hi hik1
                  by_cases hik : i < k.val
                  · have hprev := hinv.prefix_lt i hi hik
                    have hord_ik :
                        sorted.val[i].avoided_charge.val * tranche.incremental_shares.val ≤
                          tranche.avoided_charge.val * sorted.val[i].incremental_shares.val := by
                      rw [htr]
                      exact hsorted i k.val hi hk_lt (by omega) hk_lt
                    have h1 : sorted.val[i].avoided_charge.val * ns.val =
                        sorted.val[i].avoided_charge.val * curr_s.val +
                          sorted.val[i].avoided_charge.val * tranche.incremental_shares.val := by
                      rw [hns]; ring
                    have h2 : ne.val * sorted.val[i].incremental_shares.val =
                        curr_e.val * sorted.val[i].incremental_shares.val +
                          tranche.avoided_charge.val * sorted.val[i].incremental_shares.val := by
                      rw [hne]; ring
                    omega
                  · have hiek : i = k.val := by omega
                    subst hiek
                    rw [← htr]
                    have h1 : tranche.avoided_charge.val * ns.val =
                        tranche.avoided_charge.val * curr_s.val +
                          tranche.avoided_charge.val * tranche.incremental_shares.val := by
                      rw [hns]; ring
                    have h2 : ne.val * tranche.incremental_shares.val =
                        curr_e.val * tranche.incremental_shares.val +
                          tranche.avoided_charge.val * tranche.incremental_shares.val := by
                      rw [hne]; ring
                    omega
              }⟩
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨ne, ns, k1⟩
        rcases hcf_post with ⟨hk1_eq, hinv1⟩
        exact ih basic_e basic_s sorted ne ns k1 hbs hsorted hpos (by omega) hinv1
    · have hk_eq : k.val = sorted.val.length := by
        have hlen : (Slice.len sorted).val = sorted.val.length := by scalar_tac
        have hle := hinv.k_le
        have hge : sorted.val.length ≤ k.val := by scalar_tac
        omega
      have hbody : accumulate_dilutive_tranches_loop.body sorted curr_e curr_s k =
          ok (done (core.result.Result.Ok (curr_e, curr_s, k))) := by
        unfold accumulate_dilutive_tranches_loop.body
        simp [hlt]
      rw [hbody]
      simp only [WP.spec_ok, AccumPost]
      refine ⟨hinv, ?_⟩
      intro i hi hki
      omega

@[step]
private theorem accumulate_dilutive_tranches_spec
    (basic_e basic_s : Std.U128) (sorted : Slice KernelConvertibleClaim)
    (hbs : 0 < basic_s.val) (hsorted : ClaimSorted sorted.val) (hpos : AllPosShares sorted.val) :
    accumulate_dilutive_tranches basic_e basic_s sorted ⦃ res =>
      AccumPost basic_e.val basic_s.val sorted.val res ⦄ := by
  apply accumulate_loop_aux sorted.val.length basic_e.val basic_s.val sorted
    basic_e basic_s 0#usize hbs hsorted hpos (by scalar_tac)
  refine {
    k_le := by scalar_tac
    e_eq := by simp [totalEarnings]
    s_eq := by simp [totalShares]
    monotone := le_refl _
    strict_if_pos := by intro h; scalar_tac
    prefix_lt := by intro i _ hi; scalar_tac
  }

/-- Global subset optimality on a sorted list given prefix `<` and suffix `≥`. -/
private theorem sorted_subset_optimal {basic_e basic_s e_star s_star k : Nat}
    {sorted : List KernelConvertibleClaim}
    (hinv : AccumInv basic_e basic_s sorted e_star s_star k)
    (hsuf : ∀ (i : Nat) (hi : i < sorted.length), k ≤ i →
      e_star * sorted[i].incremental_shares.val ≤ sorted[i].avoided_charge.val * s_star)
    (m : List Bool) (hm : m.length = sorted.length) :
    e_star * (basic_s + subsetShares m sorted) ≤
      (basic_e + subsetEarnings m sorted) * s_star := by
  have ⟨hsplit_e, hsplit_s⟩ := subset_append_split m sorted k hm
  have hlen_pre : (m.take k).length = (sorted.take k).length := by
    simp [hm]
  have ⟨hpre_e, hpre_s⟩ := selected_add_unselected (m.take k) (sorted.take k) hlen_pre
  have hpre_all : ∀ c ∈ sorted.take k,
      c.avoided_charge.val * s_star ≤ e_star * c.incremental_shares.val := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [List.length_take] at hi
    have hi_s : i < sorted.length := by omega
    have hi_k : i < k := by omega
    rw [List.getElem_take]
    exact Nat.le_of_lt (hinv.prefix_lt i hi_s hi_k)
  have hsuf_all : ∀ c ∈ sorted.drop k,
      e_star * c.incremental_shares.val ≤ c.avoided_charge.val * s_star := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [List.length_drop] at hi
    have hki_s : k + i < sorted.length := by omega
    rw [List.getElem_drop]
    exact hsuf (k + i) hki_s (by omega)
  have hun_bound :
      unselectedEarnings (m.take k) (sorted.take k) * s_star ≤
        e_star * unselectedShares (m.take k) (sorted.take k) :=
    unselected_bound_of_all_le e_star s_star (m.take k) (sorted.take k) hpre_all
  have hsel_bound :
      e_star * subsetShares (m.drop k) (sorted.drop k) ≤
        subsetEarnings (m.drop k) (sorted.drop k) * s_star :=
    selected_bound_of_all_ge e_star s_star (m.drop k) (sorted.drop k) hsuf_all
  have hcomb :
      e_star * (basic_s + subsetShares m sorted) +
        e_star * unselectedShares (m.take k) (sorted.take k) ≤
      (basic_e + subsetEarnings m sorted) * s_star +
        e_star * unselectedShares (m.take k) (sorted.take k) := by
    calc
      e_star * (basic_s + subsetShares m sorted) +
          e_star * unselectedShares (m.take k) (sorted.take k)
          = e_star * (basic_s + (subsetShares (m.take k) (sorted.take k) +
              unselectedShares (m.take k) (sorted.take k))) +
            e_star * subsetShares (m.drop k) (sorted.drop k) := by
              rw [hsplit_s]; ring
      _ = e_star * s_star + e_star * subsetShares (m.drop k) (sorted.drop k) := by
            rw [hpre_s, ← hinv.s_eq]
      _ ≤ e_star * s_star + subsetEarnings (m.drop k) (sorted.drop k) * s_star :=
            Nat.add_le_add_left hsel_bound _
      _ = (basic_e + (subsetEarnings (m.take k) (sorted.take k) +
            unselectedEarnings (m.take k) (sorted.take k))) * s_star +
          subsetEarnings (m.drop k) (sorted.drop k) * s_star := by
            rw [hinv.e_eq, ← hpre_e]
      _ = (basic_e + subsetEarnings m sorted) * s_star +
          unselectedEarnings (m.take k) (sorted.take k) * s_star := by
            rw [hsplit_e]; ring
      _ ≤ (basic_e + subsetEarnings m sorted) * s_star +
          e_star * unselectedShares (m.take k) (sorted.take k) :=
            Nat.add_le_add_left hun_bound _
  exact Nat.le_of_add_le_add_right hcomb

/-- Exact specification of successful (`Ok`) outcomes of
    `evaluate_diluted_earning_power` (Graham and Dodd, Ch. 39, pp. 495-503):
    1. Strictly positive `basic_shares` and `AllPosShares claims`.
    2. Deficit invariance when `basic_earnings < 0`.
    3. When `basic_earnings ≥ 0`: monotone non-increasing diluted EPS,
       bidirectional strictness (`0 < applied_count ↔ diluted EPS < basic EPS`),
       an explicit subset witness attaining the returned earnings, shares, and
       applied count, AND global optimality against ALL `2^n` subsets of
       `claims`. Error (`Err`) outcomes are unconstrained. -/
@[step]
theorem evaluate_diluted_earning_power_spec
    (basic_earnings : Std.I128) (basic_shares : Std.U128)
    (claims : Slice KernelConvertibleClaim) :
    evaluate_diluted_earning_power basic_earnings basic_shares claims ⦃ res =>
      match res with
      | .Ok out =>
          0 < basic_shares.val ∧
          AllPosShares claims.val ∧
          (basic_earnings.val < 0 →
            out.is_deficit = true ∧
            out.applied_count = 0#usize ∧
            out.diluted_earnings = basic_earnings ∧
            out.diluted_shares = basic_shares) ∧
          (0 ≤ basic_earnings.val →
            out.is_deficit = false ∧
            0 ≤ out.diluted_earnings.val ∧
            0 < out.diluted_shares.val ∧
            out.diluted_earnings.val.toNat * basic_shares.val ≤
              basic_earnings.val.toNat * out.diluted_shares.val ∧
            (0 < out.applied_count.val ↔
              out.diluted_earnings.val.toNat * basic_shares.val <
                basic_earnings.val.toNat * out.diluted_shares.val) ∧
            (∃ (witness : List Bool),
              witness.length = claims.val.length ∧
              maskCount witness = out.applied_count.val ∧
              out.diluted_earnings.val.toNat =
                basic_earnings.val.toNat + subsetEarnings witness claims.val ∧
              out.diluted_shares.val =
                basic_shares.val + subsetShares witness claims.val) ∧
            ∀ (mask : List Bool), mask.length = claims.val.length →
              out.diluted_earnings.val.toNat *
                  (basic_shares.val + subsetShares mask claims.val) ≤
                (basic_earnings.val.toNat + subsetEarnings mask claims.val) *
                  out.diluted_shares.val)
      | .Err _ => True ⦄ := by
  unfold evaluate_diluted_earning_power
  by_cases hbs0 : basic_shares = 0#u128
  · simp [hbs0]
  · simp only [hbs0, ↓reduceIte]
    have hbs_pos : 0 < basic_shares.val := by by_contra h; apply hbs0; scalar_tac
    step as ⟨r_val, hr_val⟩
    cases r_val with
    | Err e =>
      step as ⟨cf, hcf⟩
      rw [hcf]; dsimp only
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok tranches =>
      rcases hr_val with ⟨htr_eq, htr_pos⟩
      have hclaims_pos : AllPosShares claims.val := by rw [← htr_eq]; exact htr_pos
      step as ⟨cf, hcf⟩
      rw [hcf]; dsimp only
      step as ⟨opt_nn, hnn⟩
      cases opt_nn with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨hbs_pos, hclaims_pos, ?_, ?_⟩
        · intro _; exact ⟨trivial, trivial, trivial, trivial⟩
        · intro hge; omega
      | some non_neg_basic =>
        have hbe_nn : 0 ≤ basic_earnings.val := hnn.2
        have hnn_eq : non_neg_basic.val = basic_earnings.val.toNat := by omega
        simp only [alloc.vec.Vec.deref_mut, alloc.vec.Vec.deref, lift, bind_tc_ok]
        let s_tr : Slice KernelConvertibleClaim := ⟨tranches.val, tranches.property⟩
        have hs_pos : AllPosShares s_tr.val := htr_pos
        step with sort_claims_by_incremental_eps_spec s_tr hs_pos as ⟨s1, hs1_perm, hs1_sorted⟩
        have hs1_perm_claims : s1.val.Perm claims.val := by
          have : s_tr.val = claims.val := htr_eq
          rw [← this]; exact hs1_perm
        have hs1_pos : AllPosShares s1.val := allPosShares_perm hs1_perm.symm hs_pos
        step with accumulate_dilutive_tranches_spec non_neg_basic basic_shares
            ⟨s1.val, s1.property⟩ hbs_pos hs1_sorted hs1_pos as ⟨r_acc, hr_acc⟩
        cases r_acc with
        | Err e =>
          step as ⟨cf1, hcf1⟩
          rw [hcf1]; dsimp only
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok tup =>
          rcases tup with ⟨curr_e, curr_s, applied_count⟩
          rcases hr_acc with ⟨hinv, hsuf⟩
          step as ⟨cf1, hcf1⟩
          rw [hcf1]; dsimp only
          step as ⟨opt_de, hde⟩
          cases opt_de with
          | none => simp only [WP.spec_ok]
          | some diluted_e =>
            simp only [WP.spec_ok]
            have hde_nn : 0 ≤ diluted_e.val := by omega
            have hde_nat : diluted_e.val.toNat = curr_e.val := by omega
            have hcs_pos : 0 < curr_s.val := by have := hinv.s_eq; omega
            refine ⟨hbs_pos, hclaims_pos, ?_, ?_⟩
            · intro hlt; omega
            · intro _
              refine ⟨trivial, hde_nn, hcs_pos, ?_, ?_, ?_, ?_⟩
              · rw [hde_nat, ← hnn_eq]; exact hinv.monotone
              · constructor
                · intro hpos_k; rw [hde_nat, ← hnn_eq]; exact hinv.strict_if_pos hpos_k
                · intro hlt_eps
                  by_contra hnot_pos
                  have hk0 : applied_count.val = 0 := by omega
                  have he0 : curr_e.val = non_neg_basic.val := by
                    simpa [hk0, totalEarnings] using hinv.e_eq
                  have hs0 : curr_s.val = basic_shares.val := by
                    simpa [hk0, totalShares] using hinv.s_eq
                  rw [hde_nat, he0, hs0, hnn_eq] at hlt_eps
                  omega
              · have hpm_len : (prefixMask applied_count.val s1.val.length).length = s1.val.length :=
                  prefixMask_length hinv.k_le
                have ⟨hpm_e, hpm_s⟩ := subset_prefixMask s1.val applied_count.val hinv.k_le
                obtain ⟨witness, hw_len, hw_cnt, hw_e, hw_s⟩ :=
                  subset_perm_transport hs1_perm_claims (prefixMask applied_count.val s1.val.length) hpm_len
                refine ⟨witness, hw_len, ?_, ?_, ?_⟩
                · rw [hw_cnt, maskCount_prefixMask]
                · rw [hde_nat, hinv.e_eq, ← hnn_eq, hw_e, hpm_e]
                · rw [hinv.s_eq, hw_s, hpm_s]
              · intro mask hmask_len
                obtain ⟨m_sorted, hm_len, _, hm_e, hm_s⟩ :=
                  subset_perm_transport hs1_perm_claims.symm mask hmask_len
                rw [hde_nat, ← hnn_eq, ← hm_e, ← hm_s]
                exact sorted_subset_optimal hinv hsuf m_sorted hm_len

/-- Deficit invariance (Graham and Dodd, Ch. 39): when basic earnings are
    negative, no convertible claims are applied (zero-charge conversions would
    artificially reduce the loss per share). -/
theorem dilution_deficit_invariance
    (basic_earnings : Std.I128) (basic_shares : Std.U128)
    (claims : Slice KernelConvertibleClaim) (out : KernelDilutedResult)
    (h : evaluate_diluted_earning_power basic_earnings basic_shares claims = ok (.Ok out))
    (hneg : basic_earnings.val < 0) :
    out.is_deficit = true ∧
    out.applied_count = 0#usize ∧
    out.diluted_earnings = basic_earnings ∧
    out.diluted_shares = basic_shares := by
  have hs := evaluate_diluted_earning_power_spec basic_earnings basic_shares claims
  rw [h, WP.spec_ok] at hs
  exact hs.2.2.1 hneg

/-- Monotone anti-dilution (Graham and Dodd, Ch. 39): for non-negative basic
    earnings, diluted EPS never exceeds basic EPS, and is strictly lower
    if and only if at least one convertible tranche is applied. -/
theorem dilution_monotone_non_increasing
    (basic_earnings : Std.I128) (basic_shares : Std.U128)
    (claims : Slice KernelConvertibleClaim) (out : KernelDilutedResult)
    (h : evaluate_diluted_earning_power basic_earnings basic_shares claims = ok (.Ok out))
    (hnn : 0 ≤ basic_earnings.val) :
    out.is_deficit = false ∧
    0 ≤ out.diluted_earnings.val ∧
    0 < out.diluted_shares.val ∧
    out.diluted_earnings.val.toNat * basic_shares.val ≤
      basic_earnings.val.toNat * out.diluted_shares.val ∧
    (0 < out.applied_count.val ↔
      out.diluted_earnings.val.toNat * basic_shares.val <
        basic_earnings.val.toNat * out.diluted_shares.val) := by
  have hs := evaluate_diluted_earning_power_spec basic_earnings basic_shares claims
  rw [h, WP.spec_ok] at hs
  rcases hs.2.2.2 hnn with ⟨h1, h2, h3, h4, h5, _, _⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Global `2^n`-subset optimality (Graham and Dodd, Ch. 39): for non-negative
    basic earnings, the greedy incremental-EPS dilution kernel returns the
    exact earnings, shares, and count of an attainable subset of `claims` whose
    diluted EPS is a global minimum across ALL `2^n` subsets of `claims`,
    expressed by exact integer cross-multiplication. -/
theorem dilution_global_subset_optimality
    (basic_earnings : Std.I128) (basic_shares : Std.U128)
    (claims : Slice KernelConvertibleClaim) (out : KernelDilutedResult)
    (h : evaluate_diluted_earning_power basic_earnings basic_shares claims = ok (.Ok out))
    (hnn : 0 ≤ basic_earnings.val) :
    (∃ (witness : List Bool),
      witness.length = claims.val.length ∧
      maskCount witness = out.applied_count.val ∧
      out.diluted_earnings.val.toNat =
        basic_earnings.val.toNat + subsetEarnings witness claims.val ∧
      out.diluted_shares.val =
        basic_shares.val + subsetShares witness claims.val) ∧
    (∀ (mask : List Bool), mask.length = claims.val.length →
      out.diluted_earnings.val.toNat * (basic_shares.val + subsetShares mask claims.val) ≤
        (basic_earnings.val.toNat + subsetEarnings mask claims.val) * out.diluted_shares.val) := by
  have hs := evaluate_diluted_earning_power_spec basic_earnings basic_shares claims
  rw [h, WP.spec_ok] at hs
  rcases hs.2.2.2 hnn with ⟨_, _, _, _, _, hwit, hopt⟩
  exact ⟨hwit, hopt⟩

end SecurityAnalysis
