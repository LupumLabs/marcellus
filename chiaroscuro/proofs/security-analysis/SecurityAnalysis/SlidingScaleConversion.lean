/-
  Machine-checked proofs of Ch. 24 sequential sliding-scale block conversion
  schedules, principal and share conservation, harmonic-mean conversion price
  brackets, Hiram Walker / Anaconda Copper naive-overhang illusion and overhang
  savings, competitive forestalling dilution law, flat-schedule collapse,
  zero/full conversion boundaries, and monotonicity in already-converted
  principal (Graham and Dodd, Security Analysis, Ch. 24, pp. 316-318).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.sliding_scale_conversion

namespace SecurityAnalysis

/-- Sum of contractual `block_principal` across a list of conversion blocks. -/
def ssPrincipalSum : List KernelConversionBlock → ℕ
  | [] => 0
  | b :: bs => b.block_principal.val + ssPrincipalSum bs

/-- Sum of contractual `block_shares` across a list of conversion blocks. -/
def ssSharesSum : List KernelConversionBlock → ℕ
  | [] => 0
  | b :: bs => b.block_shares.val + ssSharesSum bs

/-- All blocks have strictly positive principal, strictly positive shares, and
    monotonically non-decreasing implied conversion prices `p_k / s_k`. -/
def ssValidBlocks (l : List KernelConversionBlock) : Prop :=
  (∀ k, (hk : k < l.length) → 0 < l[k].block_principal.val ∧ 0 < l[k].block_shares.val) ∧
  (∀ k, (hk : k + 1 < l.length) →
    l[k].block_principal.val * l[k + 1].block_shares.val ≤
      l[k + 1].block_principal.val * l[k].block_shares.val)

private theorem ssPrincipalSum_append (l1 l2 : List KernelConversionBlock) :
    ssPrincipalSum (l1 ++ l2) = ssPrincipalSum l1 + ssPrincipalSum l2 := by
  induction l1 with
  | nil => simp [ssPrincipalSum]
  | cons x xs ih => simp [ssPrincipalSum, ih]; omega

private theorem ssSharesSum_append (l1 l2 : List KernelConversionBlock) :
    ssSharesSum (l1 ++ l2) = ssSharesSum l1 + ssSharesSum l2 := by
  induction l1 with
  | nil => simp [ssSharesSum]
  | cons x xs ih => simp [ssSharesSum, ih]; omega

private theorem ssPrincipalSum_take_succ (l : List KernelConversionBlock) (k : ℕ) (hk : k < l.length) :
    ssPrincipalSum (l.take (k + 1)) = ssPrincipalSum (l.take k) + l[k].block_principal.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, ssPrincipalSum_append]
  simp [ssPrincipalSum]

private theorem ssSharesSum_take_succ (l : List KernelConversionBlock) (k : ℕ) (hk : k < l.length) :
    ssSharesSum (l.take (k + 1)) = ssSharesSum (l.take k) + l[k].block_shares.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, ssSharesSum_append]
  simp [ssSharesSum]

private theorem ssSharesSum_split (l : List KernelConversionBlock) (k : ℕ) (hk : k < l.length) :
    ssSharesSum l = ssSharesSum (l.take k) + l[k].block_shares.val + ssSharesSum (l.drop (k + 1)) := by
  have h1 : l = l.take (k + 1) ++ l.drop (k + 1) := (List.take_append_drop (k + 1) l).symm
  conv_lhs => rw [h1]
  rw [ssSharesSum_append, ssSharesSum_take_succ l k hk]

private theorem ssPrincipalSum_split (l : List KernelConversionBlock) (k : ℕ) (hk : k < l.length) :
    ssPrincipalSum l = ssPrincipalSum (l.take k) + l[k].block_principal.val +
      ssPrincipalSum (l.drop (k + 1)) := by
  have h1 : l = l.take (k + 1) ++ l.drop (k + 1) := (List.take_append_drop (k + 1) l).symm
  conv_lhs => rw [h1]
  rw [ssPrincipalSum_append, ssPrincipalSum_take_succ l k hk]

private theorem ssValidBlocks_mono_price {l : List KernelConversionBlock}
    (hv : ssValidBlocks l) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    l[i].block_principal.val * l[j].block_shares.val ≤
      l[j].block_principal.val * l[i].block_shares.val := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ k ih =>
    by_cases heq : i = k + 1
    · subst heq; exact le_rfl
    · have hik : i ≤ k := by omega
      have hk : k < l.length := by omega
      have h1 := ih hik hk
      have h2 := hv.2 k hj
      have hsk_pos : 0 < l[k].block_shares.val := (hv.1 k hk).2
      have hpk_pos : 0 < l[k].block_principal.val := (hv.1 k hk).1
      -- (p_i * s_{k+1}) * s_k * p_k <= (p_{k+1} * s_i) * s_k * p_k
      have hmul : (l[i].block_principal.val * l[k + 1].block_shares.val) *
          (l[k].block_principal.val * l[k].block_shares.val) ≤
          (l[k + 1].block_principal.val * l[i].block_shares.val) *
          (l[k].block_principal.val * l[k].block_shares.val) := by
        calc (l[i].block_principal.val * l[k + 1].block_shares.val) *
              (l[k].block_principal.val * l[k].block_shares.val)
            = (l[i].block_principal.val * l[k].block_shares.val) *
              (l[k].block_principal.val * l[k + 1].block_shares.val) := by ring
          _ ≤ (l[k].block_principal.val * l[i].block_shares.val) *
              (l[k + 1].block_principal.val * l[k].block_shares.val) :=
                Nat.mul_le_mul h1 h2
          _ = (l[k + 1].block_principal.val * l[i].block_shares.val) *
              (l[k].block_principal.val * l[k].block_shares.val) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hpk_pos hsk_pos)

private theorem ssSharesSum_pos_of_nonempty {l : List KernelConversionBlock}
    (hne : 0 < l.length) (hv : ssValidBlocks l) :
    0 < ssSharesSum l := by
  cases l with
  | nil => simp at hne
  | cons x xs =>
    simp only [ssSharesSum]
    have hx := (hv.1 0 (by simp)).2
    simp only [List.getElem_cons_zero] at hx
    omega

private theorem ssPrincipalSum_pos_of_nonempty {l : List KernelConversionBlock}
    (hne : 0 < l.length) (hv : ssValidBlocks l) :
    0 < ssPrincipalSum l := by
  cases l with
  | nil => simp at hne
  | cons x xs =>
    simp only [ssPrincipalSum]
    have hx := (hv.1 0 (by simp)).1
    simp only [List.getElem_cons_zero] at hx
    omega

private theorem ss_weighted_price_bounds_drop {l : List KernelConversionBlock}
    (_hv : ssValidBlocks l) {k : ℕ} (hk : k ≤ l.length)
    (pLo sLo pHi sHi : ℕ)
    (hlo : ∀ j, (hj : j < l.length) → k ≤ j → pLo * l[j].block_shares.val ≤ l[j].block_principal.val * sLo)
    (hhi : ∀ j, (hj : j < l.length) → k ≤ j → l[j].block_principal.val * sHi ≤ pHi * l[j].block_shares.val) :
    pLo * ssSharesSum (l.drop k) ≤ ssPrincipalSum (l.drop k) * sLo ∧
    ssPrincipalSum (l.drop k) * sHi ≤ pHi * ssSharesSum (l.drop k) := by
  have hgen : ∀ n, k + n = l.length →
      pLo * ssSharesSum (l.drop k) ≤ ssPrincipalSum (l.drop k) * sLo ∧
      ssPrincipalSum (l.drop k) * sHi ≤ pHi * ssSharesSum (l.drop k) := by
    intro n
    induction n generalizing k with
    | zero =>
      intro hlen
      have hkeq : k = l.length := by omega
      rw [hkeq, List.drop_length]
      simp [ssSharesSum, ssPrincipalSum]
    | succ m ih =>
      intro hlen
      have hklt : k < l.length := by omega
      have hdrop : l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons hklt
      rw [hdrop]
      simp only [ssSharesSum, ssPrincipalSum]
      have h1 := hlo k hklt (le_refl k)
      have h2 := hhi k hklt (le_refl k)
      have hrest := ih (k := k + 1) (by omega)
        (fun j hj hkj => hlo j hj (by omega))
        (fun j hj hkj => hhi j hj (by omega))
        (by omega)
      constructor
      · calc pLo * (l[k].block_shares.val + ssSharesSum (l.drop (k + 1)))
            = pLo * l[k].block_shares.val + pLo * ssSharesSum (l.drop (k + 1)) := by ring
          _ ≤ l[k].block_principal.val * sLo + ssPrincipalSum (l.drop (k + 1)) * sLo :=
                Nat.add_le_add h1 hrest.1
          _ = (l[k].block_principal.val + ssPrincipalSum (l.drop (k + 1))) * sLo := by ring
      · calc (l[k].block_principal.val + ssPrincipalSum (l.drop (k + 1))) * sHi
            = l[k].block_principal.val * sHi + ssPrincipalSum (l.drop (k + 1)) * sHi := by ring
          _ ≤ pHi * l[k].block_shares.val + pHi * ssSharesSum (l.drop (k + 1)) :=
                Nat.add_le_add h2 hrest.2
          _ = pHi * (l[k].block_shares.val + ssSharesSum (l.drop (k + 1))) := by ring
  exact hgen (l.length - k) (by omega)

private theorem ss_strict_drop_sum_lt {l : List KernelConversionBlock}
    (hv : ssValidBlocks l) (hne : 0 < l.length)
    (hlt : l[0].block_principal.val * l[l.length - 1].block_shares.val <
      l[l.length - 1].block_principal.val * l[0].block_shares.val) :
    l[0].block_principal.val * ssSharesSum l < ssPrincipalSum l * l[0].block_shares.val := by
  have hlast_lt : l.length - 1 < l.length := by omega
  have htake_le : l[0].block_principal.val * ssSharesSum (l.take (l.length - 1)) ≤
      ssPrincipalSum (l.take (l.length - 1)) * l[0].block_shares.val := by
    have hgen : ∀ k, k ≤ l.length →
        l[0].block_principal.val * ssSharesSum (l.take k) ≤
          ssPrincipalSum (l.take k) * l[0].block_shares.val := by
      intro k
      induction k with
      | zero => intro _; simp [ssSharesSum, ssPrincipalSum]
      | succ m ih =>
        intro hm
        have hmlt : m < l.length := by omega
        rw [ssSharesSum_take_succ l m hmlt, ssPrincipalSum_take_succ l m hmlt]
        have h1 := ih (by omega)
        have h2 := ssValidBlocks_mono_price hv (Nat.zero_le m) hmlt
        calc l[0].block_principal.val * (ssSharesSum (l.take m) + l[m].block_shares.val)
            = l[0].block_principal.val * ssSharesSum (l.take m) +
                l[0].block_principal.val * l[m].block_shares.val := by ring
          _ ≤ ssPrincipalSum (l.take m) * l[0].block_shares.val +
                l[m].block_principal.val * l[0].block_shares.val := Nat.add_le_add h1 h2
          _ = (ssPrincipalSum (l.take m) + l[m].block_principal.val) * l[0].block_shares.val := by
                ring
    exact hgen (l.length - 1) (by omega)
  have hsh_sp := ssSharesSum_split l (l.length - 1) hlast_lt
  have hpr_sp := ssPrincipalSum_split l (l.length - 1) hlast_lt
  have hdrop_nil : l.drop (l.length - 1 + 1) = [] := by
    have : l.length - 1 + 1 = l.length := by omega
    rw [this, List.drop_length]
  rw [hdrop_nil] at hsh_sp hpr_sp
  simp only [ssSharesSum, ssPrincipalSum, Nat.add_zero] at hsh_sp hpr_sp
  rw [hsh_sp, hpr_sp]
  calc l[0].block_principal.val *
        (ssSharesSum (l.take (l.length - 1)) + l[l.length - 1].block_shares.val)
      = l[0].block_principal.val * ssSharesSum (l.take (l.length - 1)) +
          l[0].block_principal.val * l[l.length - 1].block_shares.val := by ring
    _ < ssPrincipalSum (l.take (l.length - 1)) * l[0].block_shares.val +
          l[l.length - 1].block_principal.val * l[0].block_shares.val :=
          Nat.add_lt_add_of_le_of_lt htake_le hlt
    _ = (ssPrincipalSum (l.take (l.length - 1)) + l[l.length - 1].block_principal.val) *
          l[0].block_shares.val := by ring

private theorem ss_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem ss_loop_unfold_done {α β : Type} {f : α → Result (ControlFlow α β)}
    {x : α} {r : β} (h : f x = ok (done r)) :
    loop f x = ok r := by
  rw [loop]; simp [h]

private theorem ss_loop_unfold_cont {α β : Type} {f : α → Result (ControlFlow α β)}
    {x x' : α} (h : f x = ok (cont x')) :
    loop f x = loop f x' := by
  rw [loop]; simp [h]

private theorem ss_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem ss_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem ss_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem ss_usize_add_one_wp (i : Std.Usize) (h : i.val + 1 ≤ UScalar.max UScalarTy.Usize) :
    (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
  have hspec := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  obtain ⟨j, hj_eq, hj_val⟩ := WP.spec_imp_exists hspec
  rw [hj_eq, WP.spec_ok]; simpa using hj_val

private theorem ss_usize_sub_one_wp (i : Std.Usize) (h : 1 ≤ i.val) :
    (i - 1#usize) ⦃ j => j.val = i.val - 1 ⦄ := by
  have hspec := UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac)
  obtain ⟨j, hj_eq, hj_val⟩ := WP.spec_imp_exists hspec
  rw [hj_eq, WP.spec_ok]; simpa using hj_val.1

private theorem ss_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem ss_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem ss_slice_index_wp {α : Type} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]'hi ⦄ := by
  have hspec := Slice.index_usize_spec s i (by scalar_tac)
  obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists hspec
  rw [hx_eq, WP.spec_ok]; simpa using hx_val

private theorem ss_slice_is_empty_wp {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s ⦃ b => b = true ↔ s.val.length = 0 ⦄ := by
  have hspec := core.slice.Slice.is_empty_spec s
  obtain ⟨b, hb_eq, hb_val⟩ := WP.spec_imp_exists hspec
  rw [hb_eq, WP.spec_ok, hb_val]

private theorem ss_u256_zero_hi (lo : Std.U128) :
    u256Val { hi := 0#u128, lo } = lo.val := by
  unfold u256Val
  have h0 : (0#u128).val = 0 := by decide
  simp [h0]

private theorem ss_u256_hi_eq_zero (u : U256) (h : ¬ (u.hi != 0#u128) = true) :
    u256Val u = u.lo.val := by
  have hhi : u.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val; rw [hhi, zero_mul, zero_add]

private theorem ss_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem ss_cmp_u256_spec (a b : U256) :
    wide.cmp_u256 a b ⦃ ord =>
      (ord = RatioOrdering.Less ↔ u256Val a < u256Val b) ∧
      (ord = RatioOrdering.Equal ↔ u256Val a = u256Val b) ∧
      (ord = RatioOrdering.Greater ↔ u256Val b < u256Val a) ⦄ := by
  obtain ⟨ord, hord_eq, h1, h2, h3⟩ := WP.spec_imp_exists (cmp_u256_spec a b)
  rw [hord_eq, WP.spec_ok]
  exact ⟨h1, h2, h3⟩

private theorem ss_ratio_ordering_eq_less (ro : RatioOrdering) :
    wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro RatioOrdering.Less ⦃ b =>
      b = true ↔ ro = RatioOrdering.Less ⦄ := by
  unfold wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases ro <;> simp [wide.RatioOrdering.read_discriminant]

private theorem ss_ratio_ordering_eq_greater (ro : RatioOrdering) :
    wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro RatioOrdering.Greater ⦃ b =>
      b = true ↔ ro = RatioOrdering.Greater ⦄ := by
  unfold wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases ro <;> simp [wide.RatioOrdering.read_discriminant]

private theorem ss_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv
  exact hdiv

private theorem ss_reduced_nat_eq {n1 d1 n2 d2 : ℕ}
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hc1 : Nat.Coprime n1 d1) (hc2 : Nat.Coprime n2 d2)
    (hcross : n1 * d2 = n2 * d1) :
    n1 = n2 ∧ d1 = d2 := by
  by_cases ha0 : n1 = 0
  · have hb0 : n2 = 0 := by
      rw [ha0, zero_mul] at hcross
      exact (Nat.mul_eq_zero.mp hcross.symm).resolve_right (by omega)
    have hda : d1 = 1 := by simpa [ha0, Nat.Coprime] using hc1
    have hdb : d2 = 1 := by simpa [hb0, Nat.Coprime] using hc2
    exact ⟨by omega, by omega⟩
  · have hda : d1 ∣ d2 := by
      have hdiv : d1 ∣ n1 * d2 := ⟨n2, by linarith⟩
      exact hc1.symm.dvd_of_dvd_mul_left hdiv
    have hdb : d2 ∣ d1 := by
      have hdiv : d2 ∣ n2 * d1 := ⟨n1, by linarith⟩
      exact hc2.symm.dvd_of_dvd_mul_left hdiv
    have hden_eq : d1 = d2 := Nat.dvd_antisymm hda hdb
    have hnum_eq : n1 = n2 := by
      have h1 : n1 * d2 = n2 * d2 := by simpa [hden_eq] using hcross
      exact Nat.eq_of_mul_eq_mul_right hd2 h1
    exact ⟨hnum_eq, hden_eq⟩

private theorem ss_cross_eq {n1 d1 n2 d2 v1 v2 c : ℕ}
    (hc : 0 < c) (h1 : n1 * c = v1 * d1) (h2 : n2 * c = v2 * d2) (hv : v1 = v2) :
    n1 * d2 = n2 * d1 := by
  apply Nat.eq_of_mul_eq_mul_right hc
  calc (n1 * d2) * c = (n1 * c) * d2 := by ring
    _ = (v1 * d1) * d2 := by rw [h1]
    _ = (v2 * d2) * d1 := by rw [hv]; ring
    _ = (n2 * c) * d1 := by rw [← h2]
    _ = (n2 * d1) * c := by ring

private theorem ssPrincipalSum_le_mul_pow (l : List KernelConversionBlock) :
    ssPrincipalSum l ≤ l.length * 2 ^ 128 := by
  induction l with
  | nil => simp [ssPrincipalSum]
  | cons x xs ih =>
    simp only [ssPrincipalSum, List.length_cons]
    have hx : x.block_principal.val < 2 ^ 128 := by scalar_tac
    have hmul : (xs.length + 1) * 2 ^ 128 = xs.length * 2 ^ 128 + 2 ^ 128 := by ring
    omega

private theorem ssValidBlocks_take_of_prefix
    {l : List KernelConversionBlock} {m : ℕ} (hm : m ≤ l.length)
    (hpos : ∀ k, (hk : k < m) →
      0 < (l[k]'(Nat.lt_of_lt_of_le hk hm)).block_principal.val ∧
      0 < (l[k]'(Nat.lt_of_lt_of_le hk hm)).block_shares.val)
    (hmono : ∀ k, (hk : k + 1 < m) →
      (l[k]'(Nat.lt_of_lt_of_le (by omega) hm)).block_principal.val *
        (l[k + 1]'(Nat.lt_of_lt_of_le hk hm)).block_shares.val ≤
      (l[k + 1]'(Nat.lt_of_lt_of_le hk hm)).block_principal.val *
        (l[k]'(Nat.lt_of_lt_of_le (by omega) hm)).block_shares.val) :
    ssValidBlocks (l.take m) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hkm : k < m := by simp at hk; omega
    simpa [List.getElem_take] using hpos k hkm
  · have hkm : k + 1 < m := by simp at hk; omega
    simpa [List.getElem_take] using hmono k hkm

private theorem ss_validate_blocks_loop_spec
    (blocks : Slice KernelConversionBlock) (n : ℕ) :
    ∀ (i : Std.Usize) (hi : i.val ≤ blocks.val.length),
      blocks.val.length - i.val = n →
      (∀ k, (hk : k < i.val) →
        0 < (blocks.val[k]'(Nat.lt_of_lt_of_le hk hi)).block_principal.val ∧
        0 < (blocks.val[k]'(Nat.lt_of_lt_of_le hk hi)).block_shares.val) →
      (∀ k, (hk : k + 1 < i.val) →
        (blocks.val[k]'(Nat.lt_of_lt_of_le (by omega) hi)).block_principal.val *
          (blocks.val[k + 1]'(Nat.lt_of_lt_of_le hk hi)).block_shares.val ≤
        (blocks.val[k + 1]'(Nat.lt_of_lt_of_le hk hi)).block_principal.val *
          (blocks.val[k]'(Nat.lt_of_lt_of_le (by omega) hi)).block_shares.val) →
      sliding_scale_conversion.validate_blocks_loop blocks i ⦃ res =>
        match res with
        | core.result.Result.Ok _ => ssValidBlocks blocks.val
        | core.result.Result.Err (SlidingScaleKernelError.ZeroBlockPrincipal idx) =>
          ssValidBlocks (blocks.val.take idx.val) ∧
          ∃ hidx : idx.val < blocks.val.length,
            (blocks.val[idx.val]'hidx).block_principal.val = 0
        | core.result.Result.Err (SlidingScaleKernelError.ZeroBlockShares idx) =>
          ssValidBlocks (blocks.val.take idx.val) ∧
          ∃ hidx : idx.val < blocks.val.length,
            0 < (blocks.val[idx.val]'hidx).block_principal.val ∧
            (blocks.val[idx.val]'hidx).block_shares.val = 0
        | core.result.Result.Err (SlidingScaleKernelError.NonMonotoneConversionPrice idx) =>
          ssValidBlocks (blocks.val.take idx.val) ∧
          ∃ hidx : idx.val < blocks.val.length,
            0 < idx.val ∧
            0 < (blocks.val[idx.val]'hidx).block_principal.val ∧
            0 < (blocks.val[idx.val]'hidx).block_shares.val ∧
            (blocks.val[idx.val]'hidx).block_principal.val *
              (blocks.val[idx.val - 1]'(by omega)).block_shares.val <
            (blocks.val[idx.val - 1]'(by omega)).block_principal.val *
              (blocks.val[idx.val]'hidx).block_shares.val
        | core.result.Result.Err _ => False ⦄ := by
  induction n with
  | zero =>
    intro i hi hdiff hpos hmono
    have hnotlt : ¬ (i < Slice.len blocks) := by scalar_tac
    have hbody : sliding_scale_conversion.validate_blocks_loop.body blocks i =
        ok (done (core.result.Result.Ok ())) := by
      unfold sliding_scale_conversion.validate_blocks_loop.body
      simp [hnotlt]
    unfold sliding_scale_conversion.validate_blocks_loop
    rw [ss_loop_unfold_done hbody, WP.spec_ok]
    exact ⟨fun k hk => hpos k (by omega), fun k hk => hmono k (by omega)⟩
  | succ m ih =>
    intro i hi hdiff hpos hmono
    have hlt_nat : i.val < blocks.val.length := by omega
    have hlt : i < Slice.len blocks := by scalar_tac
    obtain ⟨b, hb_eq, hb_get⟩ := WP.spec_imp_exists (ss_slice_index_wp blocks i hlt_nat)
    by_cases hbp0 : b.block_principal = 0#u128
    · have hbody : sliding_scale_conversion.validate_blocks_loop.body blocks i =
          ok (done (core.result.Result.Err (SlidingScaleKernelError.ZeroBlockPrincipal i))) := by
        unfold sliding_scale_conversion.validate_blocks_loop.body
        rw [if_pos hlt, hb_eq, bind_tc_ok, if_pos hbp0]
      unfold sliding_scale_conversion.validate_blocks_loop
      rw [ss_loop_unfold_done hbody, WP.spec_ok]
      refine ⟨ssValidBlocks_take_of_prefix hi hpos hmono, hlt_nat, ?_⟩
      rw [← hb_get, hbp0]; decide
    · have hbp_pos : 0 < b.block_principal.val := ss_u128_pos hbp0
      by_cases hbs0 : b.block_shares = 0#u128
      · have hbody : sliding_scale_conversion.validate_blocks_loop.body blocks i =
            ok (done (core.result.Result.Err (SlidingScaleKernelError.ZeroBlockShares i))) := by
          unfold sliding_scale_conversion.validate_blocks_loop.body
          rw [if_pos hlt, hb_eq, bind_tc_ok, if_neg hbp0, if_pos hbs0]
        unfold sliding_scale_conversion.validate_blocks_loop
        rw [ss_loop_unfold_done hbody, WP.spec_ok]
        refine ⟨ssValidBlocks_take_of_prefix hi hpos hmono, hlt_nat,
          by rw [← hb_get]; exact hbp_pos, ?_⟩
        rw [← hb_get, hbs0]; decide
      · have hbs_pos : 0 < b.block_shares.val := ss_u128_pos hbs0
        have hi1_bound : i.val + 1 ≤ UScalar.max UScalarTy.Usize := by
          have hlen_le : blocks.val.length ≤ UScalar.max UScalarTy.Usize := by scalar_tac
          omega
        by_cases higt : i > 0#usize
        · have hi_pos : 0 < i.val := by scalar_tac
          obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (ss_usize_sub_one_wp i hi_pos)
          have hi2_lt : i2.val < blocks.val.length := by omega
          obtain ⟨prev, hprev_eq, hprev_get⟩ := WP.spec_imp_exists (ss_slice_index_wp blocks i2 hi2_lt)
          obtain ⟨ro, hro_eq, hro_spec⟩ := WP.spec_imp_exists
            (cmp_u128_ratio_spec b.block_principal b.block_shares
              prev.block_principal prev.block_shares)
          obtain ⟨b1, hb1_eq, hb1_spec⟩ := WP.spec_imp_exists (ss_ratio_ordering_eq_less ro)
          by_cases hb1t : b1 = true
          · have hbody : sliding_scale_conversion.validate_blocks_loop.body blocks i =
                ok (done (core.result.Result.Err
                  (SlidingScaleKernelError.NonMonotoneConversionPrice i))) := by
              unfold sliding_scale_conversion.validate_blocks_loop.body
              rw [if_pos hlt, hb_eq, bind_tc_ok, if_neg hbp0, if_neg hbs0, if_pos higt,
                hi2_eq, bind_tc_ok, hprev_eq, bind_tc_ok, hro_eq, bind_tc_ok,
                hb1_eq, bind_tc_ok, if_pos hb1t]
            unfold sliding_scale_conversion.validate_blocks_loop
            rw [ss_loop_unfold_done hbody, WP.spec_ok]
            have hlt_ratio : b.block_principal.val * prev.block_shares.val <
                prev.block_principal.val * b.block_shares.val :=
              hro_spec.1.mp (hb1_spec.mp hb1t)
            refine ⟨ssValidBlocks_take_of_prefix hi hpos hmono, hlt_nat, hi_pos,
              by rw [← hb_get]; exact hbp_pos, by rw [← hb_get]; exact hbs_pos, ?_⟩
            simpa [hb_get, hprev_get, hi2_val] using hlt_ratio
          · have hge_ratio : prev.block_principal.val * b.block_shares.val ≤
                b.block_principal.val * prev.block_shares.val := by
              have hnot_less : ro ≠ RatioOrdering.Less := fun h => hb1t (hb1_spec.mpr h)
              cases ro with
              | Less => exact absurd rfl hnot_less
              | Equal => have := hro_spec.2.1.mp rfl; omega
              | Greater => have := hro_spec.2.2.mp rfl; omega
            obtain ⟨i3, hi3_eq, hi3_val⟩ := WP.spec_imp_exists (ss_usize_add_one_wp i hi1_bound)
            have hbody : sliding_scale_conversion.validate_blocks_loop.body blocks i =
                ok (cont i3) := by
              unfold sliding_scale_conversion.validate_blocks_loop.body
              rw [if_pos hlt, hb_eq, bind_tc_ok, if_neg hbp0, if_neg hbs0, if_pos higt,
                hi2_eq, bind_tc_ok, hprev_eq, bind_tc_ok, hro_eq, bind_tc_ok,
                hb1_eq, bind_tc_ok, if_neg hb1t, hi3_eq, bind_tc_ok]
            unfold sliding_scale_conversion.validate_blocks_loop
            rw [ss_loop_unfold_cont hbody]
            apply ih i3 (by omega) (by omega)
            · intro k hk
              by_cases hki : k < i.val
              · exact hpos k hki
              · have hkeq : k = i.val := by omega
                subst hkeq; simpa [hb_get] using And.intro hbp_pos hbs_pos
            · intro k hk
              by_cases hki : k + 1 < i.val
              · exact hmono k hki
              · have hkeq : k = i2.val := by omega
                have hk1eq : k + 1 = i.val := by omega
                have h1 : blocks.val[k]'(Nat.lt_of_lt_of_le (by omega) hi) = prev := by
                  rw [hprev_get]; congr 1
                have h2 : blocks.val[k + 1]'(Nat.lt_of_lt_of_le hk (by omega)) = b := by
                  rw [hb_get]; congr 1
                rw [h1, h2]; exact hge_ratio
        · have hi0 : i.val = 0 := by scalar_tac
          obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (ss_usize_add_one_wp i hi1_bound)
          have hbody : sliding_scale_conversion.validate_blocks_loop.body blocks i =
              ok (cont i2) := by
            unfold sliding_scale_conversion.validate_blocks_loop.body
            rw [if_pos hlt, hb_eq, bind_tc_ok, if_neg hbp0, if_neg hbs0, if_neg higt,
              hi2_eq, bind_tc_ok]
          unfold sliding_scale_conversion.validate_blocks_loop
          rw [ss_loop_unfold_cont hbody]
          apply ih i2 (by omega) (by omega)
          · intro k hk
            have hk0 : k = 0 := by omega
            subst hk0; simpa [hb_get, hi0] using And.intro hbp_pos hbs_pos
          · intro k hk; omega

private theorem ss_validate_converted_principal_loop_spec
    (already : Std.U128) (blocks : Slice KernelConversionBlock)
    (hlen16 : blocks.val.length ≤ 16) (n : ℕ) :
    ∀ (tot : U256) (i : Std.Usize), i.val ≤ blocks.val.length →
      blocks.val.length - i.val = n →
      u256Val tot = ssPrincipalSum (blocks.val.take i.val) →
      sliding_scale_conversion.validate_converted_principal_loop already blocks tot i ⦃ res =>
        match res with
        | core.result.Result.Ok _ => already.val ≤ ssPrincipalSum blocks.val
        | core.result.Result.Err SlidingScaleKernelError.ConvertedExceedsTotalPrincipal =>
          ssPrincipalSum blocks.val < already.val
        | core.result.Result.Err _ => False ⦄ := by
  induction n with
  | zero =>
    intro tot i hi hdiff htot
    have hnotlt : ¬ (i < Slice.len blocks) := by scalar_tac
    have hieq : i.val = blocks.val.length := by omega
    rw [hieq, List.take_length] at htot
    obtain ⟨ro, hro_eq, hro_spec⟩ :=
      WP.spec_imp_exists (ss_cmp_u256_spec { hi := 0#u128, lo := already } tot)
    obtain ⟨b, hb_eq, hb_spec⟩ := WP.spec_imp_exists (ss_ratio_ordering_eq_greater ro)
    by_cases hbt : b = true
    · have hbody : sliding_scale_conversion.validate_converted_principal_loop.body
          already blocks tot i =
          ok (done (core.result.Result.Err
            SlidingScaleKernelError.ConvertedExceedsTotalPrincipal)) := by
        unfold sliding_scale_conversion.validate_converted_principal_loop.body
        rw [if_neg hnotlt, hro_eq, bind_tc_ok, hb_eq, bind_tc_ok, if_pos hbt]
      unfold sliding_scale_conversion.validate_converted_principal_loop
      rw [ss_loop_unfold_done hbody, WP.spec_ok]
      have hgt : u256Val tot < u256Val { hi := 0#u128, lo := already } :=
        hro_spec.2.2.mp (hb_spec.mp hbt)
      rw [ss_u256_zero_hi, htot] at hgt
      exact hgt
    · have hbody : sliding_scale_conversion.validate_converted_principal_loop.body
          already blocks tot i = ok (done (core.result.Result.Ok ())) := by
        unfold sliding_scale_conversion.validate_converted_principal_loop.body
        rw [if_neg hnotlt, hro_eq, bind_tc_ok, hb_eq, bind_tc_ok, if_neg hbt]
      unfold sliding_scale_conversion.validate_converted_principal_loop
      rw [ss_loop_unfold_done hbody, WP.spec_ok]
      have hnot_gt : ro ≠ RatioOrdering.Greater := fun h => hbt (hb_spec.mpr h)
      have hle : u256Val { hi := 0#u128, lo := already } ≤ u256Val tot := by
        cases ro with
        | Greater => exact absurd rfl hnot_gt
        | Less => have := hro_spec.1.mp rfl; omega
        | Equal => have := hro_spec.2.1.mp rfl; omega
      rw [ss_u256_zero_hi, htot] at hle
      exact hle
  | succ m ih =>
    intro tot i hi hdiff htot
    have hlt_nat : i.val < blocks.val.length := by omega
    have hlt : i < Slice.len blocks := by scalar_tac
    obtain ⟨b, hb_eq, hb_get⟩ := WP.spec_imp_exists (ss_slice_index_wp blocks i hlt_nat)
    obtain ⟨o, ho_eq, ho_spec⟩ := WP.spec_imp_exists (add_u256_u128_spec tot b.block_principal)
    cases o with
    | none =>
      exfalso
      have htot_le : u256Val tot ≤ (blocks.val.take i.val).length * 2 ^ 128 := by
        rw [htot]; exact ssPrincipalSum_le_mul_pow _
      have htake_le : (blocks.val.take i.val).length ≤ 15 := by simp; omega
      have htot_15 : u256Val tot ≤ 15 * 2 ^ 128 :=
        Nat.le_trans htot_le (Nat.mul_le_mul_right _ htake_le)
      have hb_lt : b.block_principal.val < 2 ^ 128 := by scalar_tac
      have hpow : 16 * 2 ^ 128 < 2 ^ 256 := by norm_num
      have hsum_lt : u256Val tot + b.block_principal.val < 2 ^ 256 := by omega
      exact Nat.not_le_of_lt hsum_lt ho_spec
    | some next =>
      dsimp only at ho_spec
      have hi1_bound : i.val + 1 ≤ UScalar.max UScalarTy.Usize := by
        have hlen_le : blocks.val.length ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (ss_usize_add_one_wp i hi1_bound)
      have hbody : sliding_scale_conversion.validate_converted_principal_loop.body
          already blocks tot i = ok (cont (next, i2)) := by
        unfold sliding_scale_conversion.validate_converted_principal_loop.body
        rw [if_pos hlt, hb_eq, bind_tc_ok, ho_eq, bind_tc_ok]
        dsimp only
        rw [hi2_eq, bind_tc_ok]
      unfold sliding_scale_conversion.validate_converted_principal_loop
      rw [ss_loop_unfold_cont hbody]
      apply ih next i2 (by omega) (by omega)
      rw [hi2_val, ssPrincipalSum_take_succ blocks.val i.val hlt_nat, ← htot, ← hb_get]
      exact ho_spec

/-- Loop invariant for `scan_conversion_blocks_loop` over prefix `0..i`. -/
private def ssScanInv (already : ℕ) (l : List KernelConversionBlock)
    (st : BlockScanAcc) (k : ℕ) : Prop :=
  st.total_principal.val = ssPrincipalSum (l.take k) ∧
  st.total_shares.val = ssSharesSum (l.take k) ∧
  (if st.active_found then
    ∃ _ha : st.active_index.val < k,
    ∃ hal : st.active_index.val < l.length,
      ssPrincipalSum (l.take st.active_index.val) ≤ already ∧
      already < ssPrincipalSum (l.take (st.active_index.val + 1)) ∧
      st.converted_in_active.val = already - ssPrincipalSum (l.take st.active_index.val) ∧
      st.remaining_in_active.val =
        (l[st.active_index.val]'hal).block_principal.val - st.converted_in_active.val ∧
      st.full_shares_before_active.val = ssSharesSum (l.take st.active_index.val) ∧
      st.full_shares_after_active.val =
        ssSharesSum ((l.take k).drop (st.active_index.val + 1))
  else
    ssPrincipalSum (l.take k) ≤ already ∧
    (0 < k → st.active_index.val = k - 1) ∧
    st.converted_in_active.val = 0 ∧
    st.remaining_in_active.val = 0 ∧
    st.full_shares_before_active.val = ssSharesSum (l.take k) ∧
    st.full_shares_after_active.val = 0)

private theorem ss_step_block_scan_spec
    (already : Std.U128) (l : List KernelConversionBlock)
    (state : BlockScanAcc) (i : Std.Usize) (hi : i.val < l.length)
    (hinv : ssScanInv already.val l state i.val) :
    sliding_scale_conversion.step_block_scan already state (l[i.val]'hi) i ⦃ o =>
      match o with
      | none => True
      | some next => ssScanInv already.val l next (i.val + 1) ⦄ := by
  unfold sliding_scale_conversion.step_block_scan
  set b := l[i.val]'hi
  rcases hinv with ⟨htp, hts, hst⟩
  apply ss_bind_wp (ss_checked_add_wp state.total_principal b.block_principal); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some next_p =>
    dsimp only at ho ⊢
    have hnp : next_p.val = ssPrincipalSum (l.take (i.val + 1)) := by
      rw [ssPrincipalSum_take_succ l i.val hi, ← htp]; exact ho
    apply ss_bind_wp (ss_checked_add_wp state.total_shares b.block_shares); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some next_s =>
      dsimp only at ho1 ⊢
      have hns : next_s.val = ssSharesSum (l.take (i.val + 1)) := by
        rw [ssSharesSum_take_succ l i.val hi, ← hts]; exact ho1
      by_cases haf : state.active_found = true
      · rw [if_pos haf]
        simp only [haf, ↓reduceIte] at hst
        rcases hst with ⟨ha, hal, hle_a, hlt_a, hconv, hrem, hbef, haft⟩
        apply ss_bind_wp (ss_checked_add_wp state.full_shares_after_active b.block_shares)
        intro o2 ho2
        cases o2 with
        | none => rw [WP.spec_ok]; trivial
        | some after_s =>
          dsimp only at ho2 ⊢
          rw [WP.spec_ok]
          refine ⟨hnp, hns, ?_⟩
          simp only [haf, ↓reduceIte]
          refine ⟨by omega, hal, hle_a, hlt_a, hconv, hrem, hbef, ?_⟩
          have hdrop_eq : (l.take (i.val + 1)).drop (state.active_index.val + 1) =
              (l.take i.val).drop (state.active_index.val + 1) ++ [b] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
              List.drop_append_of_le_length (by simp; omega)]
          rw [hdrop_eq, ssSharesSum_append]
          simp only [ssSharesSum, Nat.add_zero]
          rw [ho2, haft]
      · rw [if_neg haf]
        rw [if_neg haf] at hst
        rcases hst with ⟨hle_p, _, _, _, _, _⟩
        by_cases halt : already < next_p
        · rw [if_pos halt]
          have halt_nat : already.val < next_p.val := by scalar_tac
          have hle_tp : state.total_principal.val ≤ already.val := by omega
          apply ss_bind_wp (ss_u128_sub_wp already state.total_principal hle_tp)
          intro conv_a hca
          have hca_le : conv_a.val ≤ b.block_principal.val := by omega
          apply ss_bind_wp (ss_u128_sub_wp b.block_principal conv_a hca_le)
          intro rem_a hra
          rw [WP.spec_ok]
          refine ⟨hnp, hns, ?_⟩
          simp only [↓reduceIte]
          refine ⟨by omega, hi, hle_p, by rw [← hnp]; exact halt_nat,
            by rw [hca, htp], by rw [hra], hts, ?_⟩
          have hlen_take : (l.take (i.val + 1)).length = i.val + 1 := by simp; omega
          rw [List.drop_eq_nil_of_le (by omega)]
          simp [ssSharesSum]
        · rw [if_neg halt, WP.spec_ok]
          have hge_nat : next_p.val ≤ already.val := by scalar_tac
          refine ⟨hnp, hns, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, fun _ => by omega, by decide, by decide, hns, by decide⟩

private theorem ss_scan_blocks_loop_spec
    (already : Std.U128) (blocks : Slice KernelConversionBlock) (n : ℕ) :
    ∀ (state : BlockScanAcc) (i : Std.Usize), i.val ≤ blocks.val.length →
      blocks.val.length - i.val = n →
      ssScanInv already.val blocks.val state i.val →
      sliding_scale_conversion.scan_conversion_blocks_loop already blocks state i ⦃ o =>
        match o with
        | none => True
        | some st => ssScanInv already.val blocks.val st blocks.val.length ⦄ := by
  induction n with
  | zero =>
    intro state i hi hdiff hinv
    have hnotlt : ¬ (i < Slice.len blocks) := by scalar_tac
    have hieq : i.val = blocks.val.length := by omega
    have hbody : sliding_scale_conversion.scan_conversion_blocks_loop.body
        already blocks state i = ok (done (some state)) := by
      unfold sliding_scale_conversion.scan_conversion_blocks_loop.body
      simp [hnotlt]
    unfold sliding_scale_conversion.scan_conversion_blocks_loop
    rw [ss_loop_unfold_done hbody, WP.spec_ok]
    rw [← hieq]; exact hinv
  | succ m ih =>
    intro state i hi hdiff hinv
    have hlt_nat : i.val < blocks.val.length := by omega
    have hlt : i < Slice.len blocks := by scalar_tac
    obtain ⟨b, hb_eq, hb_get⟩ := WP.spec_imp_exists (ss_slice_index_wp blocks i hlt_nat)
    obtain ⟨o, ho_eq, ho_spec⟩ := WP.spec_imp_exists
      (ss_step_block_scan_spec already blocks.val state i hlt_nat hinv)
    rw [← hb_get] at ho_eq
    cases o with
    | none =>
      have hbody : sliding_scale_conversion.scan_conversion_blocks_loop.body
          already blocks state i = ok (done none) := by
        unfold sliding_scale_conversion.scan_conversion_blocks_loop.body
        rw [if_pos hlt, hb_eq, bind_tc_ok, ho_eq, bind_tc_ok]
      unfold sliding_scale_conversion.scan_conversion_blocks_loop
      rw [ss_loop_unfold_done hbody, WP.spec_ok]; trivial
    | some next =>
      dsimp only at ho_spec
      have hi1_bound : i.val + 1 ≤ UScalar.max UScalarTy.Usize := by
        have hlen_le : blocks.val.length ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (ss_usize_add_one_wp i hi1_bound)
      have hbody : sliding_scale_conversion.scan_conversion_blocks_loop.body
          already blocks state i = ok (cont (next, i2)) := by
        unfold sliding_scale_conversion.scan_conversion_blocks_loop.body
        rw [if_pos hlt, hb_eq, bind_tc_ok, ho_eq, bind_tc_ok]
        dsimp only
        rw [hi2_eq, bind_tc_ok]
      unfold sliding_scale_conversion.scan_conversion_blocks_loop
      rw [ss_loop_unfold_cont hbody]
      apply ih next i2 (by omega) (by omega)
      rw [hi2_val]; exact ho_spec

private theorem ss_reduce_u256_over_product_spec
    (mag : U256) (d1 d2 : Std.U128) :
    sliding_scale_conversion.reduce_u256_over_product mag d1 d2 ⦃ o =>
      match o with
      | none => True
      | some r =>
        0 < r.den.val ∧
        r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ∧
        Nat.Coprime r.num.val r.den.val ⦄ := by
  unfold sliding_scale_conversion.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := ss_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := ss_u128_pos hd2
      apply ss_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => rw [WP.spec_ok]; trivial
      | some g1 =>
        dsimp only at ho
        have hg1_pos : 0 < g1.val := by rw [ho.2.2]; exact Nat.gcd_pos_of_pos_right _ hd1_pos
        have hg1_ne : g1.val ≠ 0 := Nat.ne_of_gt hg1_pos
        apply ss_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => rw [WP.spec_ok]; trivial
        | some p =>
          dsimp only at ho1
          rcases p with ⟨m1, r1⟩
          dsimp only at ho1 ⊢
          apply ss_bind_wp (ss_u128_div_wp d1 g1 hg1_ne); intro d1_red hd1_red
          have hg1_dvd_mag : g1.val ∣ u256Val mag := by rw [ho.2.2]; exact Nat.gcd_dvd_left _ _
          have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [ho.2.2]; exact Nat.gcd_dvd_right _ _
          have hm1_mul : u256Val m1 * g1.val = u256Val mag :=
            ss_nat_div_exact_mul hg1_dvd_mag ho1.2.1 ho1.2.2
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d1
          have hd1_red_pos : 0 < d1_red.val :=
            Nat.pos_of_mul_pos_right (by omega : 0 < d1_red.val * g1.val)
          have hcop1 : Nat.Coprime (u256Val m1) d1_red.val := by
            have hm1_div : u256Val m1 = u256Val mag / g1.val := by
              rw [← hm1_mul, Nat.mul_div_cancel _ hg1_pos]
            rw [hm1_div, hd1_red, ho.2.2]
            exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd1_pos)
          apply ss_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => rw [WP.spec_ok]; trivial
          | some g2 =>
            dsimp only at ho2
            have hg2_pos : 0 < g2.val := by rw [ho2.2.2]; exact Nat.gcd_pos_of_pos_right _ hd2_pos
            have hg2_ne : g2.val ≠ 0 := Nat.ne_of_gt hg2_pos
            apply ss_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => rw [WP.spec_ok]; trivial
            | some p1 =>
              dsimp only at ho3
              rcases p1 with ⟨m2, r2⟩
              dsimp only at ho3 ⊢
              apply ss_bind_wp (ss_u128_div_wp d2 g2 hg2_ne); intro d2_red hd2_red
              have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [ho2.2.2]; exact Nat.gcd_dvd_left _ _
              have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [ho2.2.2]; exact Nat.gcd_dvd_right _ _
              have hm2_mul : u256Val m2 * g2.val = u256Val m1 :=
                ss_nat_div_exact_mul hg2_dvd_m1 ho3.2.1 ho3.2.2
              have hd2_mul : d2_red.val * g2.val = d2.val := by
                rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d2
              have hd2_red_pos : 0 < d2_red.val :=
                Nat.pos_of_mul_pos_right (by omega : 0 < d2_red.val * g2.val)
              have hcop2 : Nat.Coprime (u256Val m2) d2_red.val := by
                have hm2_div : u256Val m2 = u256Val m1 / g2.val := by
                  rw [← hm2_mul, Nat.mul_div_cancel _ hg2_pos]
                rw [hm2_div, hd2_red, ho2.2.2]
                exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd2_pos)
              have hcop_prod : Nat.Coprime (u256Val m2) (d1_red.val * d2_red.val) :=
                (hcop1.coprime_dvd_left ⟨g2.val, hm2_mul.symm⟩).mul_right hcop2
              by_cases hhi : (m2.hi != 0#u128) = true
              · rw [if_pos hhi, WP.spec_ok]; trivial
              · rw [if_neg hhi]
                have hm2_lo : u256Val m2 = m2.lo.val := ss_u256_hi_eq_zero m2 hhi
                apply ss_bind_wp (ss_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => rw [WP.spec_ok]; trivial
                | some den =>
                  dsimp only at ho4
                  rw [WP.spec_ok]
                  refine ⟨by rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos, ?_, ?_⟩
                  · rw [← hm2_lo, ho4]
                    calc u256Val m2 * (d1.val * d2.val)
                        = u256Val m2 * ((d1_red.val * g1.val) * (d2_red.val * g2.val)) := by
                            rw [hd1_mul, hd2_mul]
                      _ = (u256Val m2 * g2.val * g1.val) * (d1_red.val * d2_red.val) := by ring
                      _ = (u256Val m1 * g1.val) * (d1_red.val * d2_red.val) := by rw [hm2_mul]
                      _ = u256Val mag * (d1_red.val * d2_red.val) := by rw [hm1_mul]
                  · rw [← hm2_lo, ho4]; exact hcop_prod

private theorem ss_ratio_of_conversion_prices_spec
    (num_block den_block : KernelConversionBlock) :
    sliding_scale_conversion.ratio_of_conversion_prices num_block den_block ⦃ o =>
      match o with
      | none => True
      | some r =>
        0 < r.den.val ∧
        r.num.val * (num_block.block_shares.val * den_block.block_principal.val) =
          (num_block.block_principal.val * den_block.block_shares.val) * r.den.val ∧
        Nat.Coprime r.num.val r.den.val ⦄ := by
  unfold sliding_scale_conversion.ratio_of_conversion_prices
  apply ss_bind_wp (ss_mul_u128_wide_spec num_block.block_principal den_block.block_shares)
  intro wide_num hw
  obtain ⟨o, ho_eq, ho_spec⟩ := WP.spec_imp_exists
    (ss_reduce_u256_over_product_spec wide_num num_block.block_shares den_block.block_principal)
  rw [ho_eq, WP.spec_ok]
  cases o with
  | none => trivial
  | some r =>
    dsimp only at ho_spec
    rw [hw] at ho_spec
    exact ho_spec

private theorem ss_add_whole_and_scaled_fraction_spec
    (whole a b den : Std.U128) :
    sliding_scale_conversion.add_whole_and_scaled_fraction whole a b den ⦃ o =>
      match o with
      | none => True
      | some r =>
        0 < r.den.val ∧
        r.num.val * den.val = (whole.val * den.val + a.val * b.val) * r.den.val ∧
        Nat.Coprime r.num.val r.den.val ⦄ := by
  unfold sliding_scale_conversion.add_whole_and_scaled_fraction
  apply ss_bind_wp (ss_mul_u128_wide_spec whole den); intro ws hws
  apply ss_bind_wp (ss_mul_u128_wide_spec a b); intro fp hfp
  apply ss_bind_wp (add_u256_spec ws fp); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some tot =>
    dsimp only at ho
    apply ss_bind_wp (reduce_u256_over_u128_spec tot den); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some p =>
      dsimp only at ho1
      rcases p with ⟨num, d⟩
      dsimp only at ho1 ⊢
      change ok (some ({ num, den := d } : RationalU128)) ⦃ _ => _ ⦄
      rw [WP.spec_ok]
      rcases ho1 with ⟨_, hd_pos, hcop, hcross⟩
      refine ⟨hd_pos, ?_, hcop⟩
      rw [ho, hws, hfp] at hcross
      exact hcross

private theorem ss_compute_conversion_share_outputs_spec
    (first_block active_block : KernelConversionBlock)
    (remaining_principal : Std.U128)
    (scan : BlockScanAcc) :
    sliding_scale_conversion.compute_conversion_share_outputs
      first_block active_block remaining_principal scan ⦃ o =>
      match o with
      | none => True
      | some out =>
        0 < out.already_converted_shares.den.val ∧
        Nat.Coprime out.already_converted_shares.num.val out.already_converted_shares.den.val ∧
        0 < out.remaining_conversion_shares.den.val ∧
        Nat.Coprime out.remaining_conversion_shares.num.val out.remaining_conversion_shares.den.val ∧
        (if scan.active_found then
          out.already_converted_shares.num.val * active_block.block_principal.val =
            (scan.full_shares_before_active.val * active_block.block_principal.val +
              scan.converted_in_active.val * active_block.block_shares.val) *
              out.already_converted_shares.den.val ∧
          out.remaining_conversion_shares.num.val * active_block.block_principal.val =
            (scan.full_shares_after_active.val * active_block.block_principal.val +
              scan.remaining_in_active.val * active_block.block_shares.val) *
              out.remaining_conversion_shares.den.val ∧
          ∃ rp, out.remaining_blended_conversion_price = some rp ∧
            0 < rp.den.val ∧
            Nat.Coprime rp.num.val rp.den.val ∧
            rp.num.val * out.remaining_conversion_shares.num.val =
              (remaining_principal.val * out.remaining_conversion_shares.den.val) * rp.den.val
        else
          out.already_converted_shares.num.val = scan.total_shares.val ∧
          out.already_converted_shares.den.val = 1 ∧
          out.remaining_conversion_shares.num.val = 0 ∧
          out.remaining_conversion_shares.den.val = 1 ∧
          out.remaining_blended_conversion_price = none) ∧
        0 < out.naive_initial_conversion_shares.den.val ∧
        Nat.Coprime out.naive_initial_conversion_shares.num.val
          out.naive_initial_conversion_shares.den.val ∧
        out.naive_initial_conversion_shares.num.val * first_block.block_principal.val =
          (scan.total_principal.val * first_block.block_shares.val) *
            out.naive_initial_conversion_shares.den.val ∧
        0 < out.overhang_shares_saved_by_sliding_scale.den.val ∧
        Nat.Coprime out.overhang_shares_saved_by_sliding_scale.num.val
          out.overhang_shares_saved_by_sliding_scale.den.val ∧
        scan.total_shares.val * first_block.block_principal.val ≤
          scan.total_principal.val * first_block.block_shares.val ∧
        out.overhang_shares_saved_by_sliding_scale.num.val * first_block.block_principal.val =
          (scan.total_principal.val * first_block.block_shares.val -
            scan.total_shares.val * first_block.block_principal.val) *
            out.overhang_shares_saved_by_sliding_scale.den.val ⦄ := by
  unfold sliding_scale_conversion.compute_conversion_share_outputs
  by_cases haf : scan.active_found = true
  · rw [if_pos haf]
    apply ss_bind_wp (ss_add_whole_and_scaled_fraction_spec
      scan.full_shares_before_active scan.converted_in_active
      active_block.block_shares active_block.block_principal); intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some conv_sh =>
      dsimp only at ho
      apply ss_bind_wp (ss_add_whole_and_scaled_fraction_spec
        scan.full_shares_after_active scan.remaining_in_active
        active_block.block_shares active_block.block_principal); intro o1 ho1
      cases o1 with
      | none => rw [WP.spec_ok]; trivial
      | some rem_sh =>
        dsimp only at ho1
        apply ss_bind_wp (ss_mul_u128_wide_spec remaining_principal rem_sh.den); intro rpn hrpn
        apply ss_bind_wp (reduce_u256_over_u128_spec rpn rem_sh.num); intro o2 ho2
        cases o2 with
        | none => rw [WP.spec_ok]; trivial
        | some p =>
          dsimp only at ho2
          rcases p with ⟨rp_num, rp_den⟩
          dsimp only at ho2 ⊢
          apply ss_bind_wp (ss_mul_u128_wide_spec scan.total_principal first_block.block_shares)
          intro naive_w hnw
          apply ss_bind_wp (reduce_u256_over_u128_spec naive_w first_block.block_principal)
          intro o3 ho3
          cases o3 with
          | none => rw [WP.spec_ok]; trivial
          | some p1 =>
            dsimp only at ho3
            rcases p1 with ⟨n_num, n_den⟩
            dsimp only at ho3 ⊢
            apply ss_bind_wp (ss_mul_u128_wide_spec scan.total_shares first_block.block_principal)
            intro act_w haw
            apply ss_bind_wp (sub_u256_spec naive_w act_w); intro o4 ho4
            cases o4 with
            | none => rw [WP.spec_ok]; trivial
            | some saved_w =>
              dsimp only at ho4
              apply ss_bind_wp (reduce_u256_over_u128_spec saved_w first_block.block_principal)
              intro o5 ho5
              cases o5 with
              | none => rw [WP.spec_ok]; trivial
              | some p2 =>
                dsimp only at ho5
                rcases p2 with ⟨s_num, s_den⟩
                dsimp only at ho5 ⊢
                change ok (some _) ⦃ _ => _ ⦄
                rw [WP.spec_ok]
                rcases ho2 with ⟨_, hrp_den, hrp_cop, hrp_cross⟩
                rcases ho3 with ⟨_, hn_den, hn_cop, hn_cross⟩
                rcases ho5 with ⟨_, hs_den, hs_cop, hs_cross⟩
                have hle_act : scan.total_shares.val * first_block.block_principal.val ≤
                    scan.total_principal.val * first_block.block_shares.val := by
                  rw [← hnw, ← haw]; omega
                have hsaved_val : u256Val saved_w =
                    scan.total_principal.val * first_block.block_shares.val -
                      scan.total_shares.val * first_block.block_principal.val := by
                  rw [← hnw, ← haw]; omega
                refine ⟨ho.1, ho.2.2, ho1.1, ho1.2.2, ?_, hn_den, hn_cop, by rw [← hnw]; exact hn_cross,
                  hs_den, hs_cop, hle_act, by rw [← hsaved_val]; exact hs_cross⟩
                simp only [haf, ↓reduceIte]
                exact ⟨ho.2.1, ho1.2.1, { num := rp_num, den := rp_den }, rfl,
                  hrp_den, hrp_cop, by rw [← hrpn]; exact hrp_cross⟩
  · rw [if_neg haf]
    apply ss_bind_wp (ss_mul_u128_wide_spec scan.total_principal first_block.block_shares)
    intro naive_w hnw
    apply ss_bind_wp (reduce_u256_over_u128_spec naive_w first_block.block_principal)
    intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some p =>
      dsimp only at ho
      rcases p with ⟨n_num, n_den⟩
      dsimp only at ho ⊢
      apply ss_bind_wp (ss_mul_u128_wide_spec scan.total_shares first_block.block_principal)
      intro act_w haw
      apply ss_bind_wp (sub_u256_spec naive_w act_w); intro o1 ho1
      cases o1 with
      | none => rw [WP.spec_ok]; trivial
      | some saved_w =>
        dsimp only at ho1
        apply ss_bind_wp (reduce_u256_over_u128_spec saved_w first_block.block_principal)
        intro o2 ho2
        cases o2 with
        | none => rw [WP.spec_ok]; trivial
        | some p1 =>
          dsimp only at ho2
          rcases p1 with ⟨s_num, s_den⟩
          dsimp only at ho2 ⊢
          change ok (some _) ⦃ _ => _ ⦄
          rw [WP.spec_ok]
          rcases ho with ⟨_, hn_den, hn_cop, hn_cross⟩
          rcases ho2 with ⟨_, hs_den, hs_cop, hs_cross⟩
          have hle_act : scan.total_shares.val * first_block.block_principal.val ≤
              scan.total_principal.val * first_block.block_shares.val := by
            rw [← hnw, ← haw]; omega
          have hsaved_val : u256Val saved_w =
              scan.total_principal.val * first_block.block_shares.val -
                scan.total_shares.val * first_block.block_principal.val := by
            rw [← hnw, ← haw]; omega
          have hone : (1#u128).val = 1 := by decide
          have hzero : (0#u128).val = 0 := by decide
          refine ⟨by rw [hone]; omega, by rw [hone]; exact Nat.coprime_one_right _,
            by rw [hone]; omega, by rw [hzero, hone]; exact Nat.coprime_one_right _,
            ?_, hn_den, hn_cop, by rw [← hnw]; exact hn_cross,
            hs_den, hs_cop, hle_act, by rw [← hsaved_val]; exact hs_cross⟩
          rw [if_neg haf]
          exact ⟨rfl, hone, hzero, hone, rfl⟩

/-- Theorem 1: Complete functional specification and strict validation precedence for
    `evaluate_sliding_scale_conversion` (`ZeroOpeningShares` < `EmptyBlocks` <
    `TooManyBlocks` < `ZeroBlockPrincipal`/`ZeroBlockShares`/`NonMonotoneConversionPrice`
    < `ConvertedExceedsTotalPrincipal` < `Overflow`). -/
theorem evaluate_sliding_scale_conversion_spec
    (input : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock) :
    evaluate_sliding_scale_conversion input blocks ⦃ res =>
      match res with
      | core.result.Result.Err SlidingScaleKernelError.ZeroOpeningShares =>
        input.opening_common_shares.val = 0
      | core.result.Result.Err SlidingScaleKernelError.EmptyBlocks =>
        0 < input.opening_common_shares.val ∧ blocks.val.length = 0
      | core.result.Result.Err SlidingScaleKernelError.TooManyBlocks =>
        0 < input.opening_common_shares.val ∧ 16 < blocks.val.length
      | core.result.Result.Err (SlidingScaleKernelError.ZeroBlockPrincipal idx) =>
        0 < input.opening_common_shares.val ∧ 0 < blocks.val.length ∧ blocks.val.length ≤ 16 ∧
        ssValidBlocks (blocks.val.take idx.val) ∧
        ∃ hidx : idx.val < blocks.val.length,
          (blocks.val[idx.val]'hidx).block_principal.val = 0
      | core.result.Result.Err (SlidingScaleKernelError.ZeroBlockShares idx) =>
        0 < input.opening_common_shares.val ∧ 0 < blocks.val.length ∧ blocks.val.length ≤ 16 ∧
        ssValidBlocks (blocks.val.take idx.val) ∧
        ∃ hidx : idx.val < blocks.val.length,
          0 < (blocks.val[idx.val]'hidx).block_principal.val ∧
          (blocks.val[idx.val]'hidx).block_shares.val = 0
      | core.result.Result.Err (SlidingScaleKernelError.NonMonotoneConversionPrice idx) =>
        0 < input.opening_common_shares.val ∧ 0 < blocks.val.length ∧ blocks.val.length ≤ 16 ∧
        ssValidBlocks (blocks.val.take idx.val) ∧
        ∃ hidx : idx.val < blocks.val.length,
          0 < idx.val ∧
          0 < (blocks.val[idx.val]'hidx).block_principal.val ∧
          0 < (blocks.val[idx.val]'hidx).block_shares.val ∧
          (blocks.val[idx.val]'hidx).block_principal.val *
            (blocks.val[idx.val - 1]'(by omega)).block_shares.val <
          (blocks.val[idx.val - 1]'(by omega)).block_principal.val *
            (blocks.val[idx.val]'hidx).block_shares.val
      | core.result.Result.Err SlidingScaleKernelError.ConvertedExceedsTotalPrincipal =>
        0 < input.opening_common_shares.val ∧ 0 < blocks.val.length ∧ blocks.val.length ≤ 16 ∧
        ssValidBlocks blocks.val ∧
        ssPrincipalSum blocks.val < input.already_converted_principal.val
      | core.result.Result.Err SlidingScaleKernelError.Overflow =>
        0 < input.opening_common_shares.val ∧ 0 < blocks.val.length ∧ blocks.val.length ≤ 16 ∧
        ssValidBlocks blocks.val ∧
        input.already_converted_principal.val ≤ ssPrincipalSum blocks.val
      | core.result.Result.Ok audit =>
        0 < input.opening_common_shares.val ∧
        0 < blocks.val.length ∧ blocks.val.length ≤ 16 ∧
        ssValidBlocks blocks.val ∧
        input.already_converted_principal.val ≤ ssPrincipalSum blocks.val ∧
        audit.block_count.val = blocks.val.length ∧
        audit.total_issue_principal.val = ssPrincipalSum blocks.val ∧
        audit.remaining_principal.val =
          audit.total_issue_principal.val - input.already_converted_principal.val ∧
        audit.total_max_conversion_shares.val = ssSharesSum blocks.val ∧
        audit.post_full_conversion_common_shares.val =
          input.opening_common_shares.val + audit.total_max_conversion_shares.val ∧
        ∃ ha : audit.active_block_index.val < blocks.val.length,
        ∃ h0 : 0 < blocks.val.length,
        ∃ hl : blocks.val.length - 1 < blocks.val.length,
          let firstB := blocks.val[0]'h0
          let activeB := blocks.val[audit.active_block_index.val]'ha
          let lastB := blocks.val[blocks.val.length - 1]'hl
          0 < audit.initial_conversion_price.den.val ∧
          Nat.Coprime audit.initial_conversion_price.num.val audit.initial_conversion_price.den.val ∧
          audit.initial_conversion_price.num.val * firstB.block_shares.val =
            firstB.block_principal.val * audit.initial_conversion_price.den.val ∧
          0 < audit.active_conversion_price.den.val ∧
          Nat.Coprime audit.active_conversion_price.num.val audit.active_conversion_price.den.val ∧
          audit.active_conversion_price.num.val * activeB.block_shares.val =
            activeB.block_principal.val * audit.active_conversion_price.den.val ∧
          0 < audit.final_conversion_price.den.val ∧
          Nat.Coprime audit.final_conversion_price.num.val audit.final_conversion_price.den.val ∧
          audit.final_conversion_price.num.val * lastB.block_shares.val =
            lastB.block_principal.val * audit.final_conversion_price.den.val ∧
          0 < audit.blended_conversion_price.den.val ∧
          Nat.Coprime audit.blended_conversion_price.num.val audit.blended_conversion_price.den.val ∧
          audit.blended_conversion_price.num.val * audit.total_max_conversion_shares.val =
            audit.total_issue_principal.val * audit.blended_conversion_price.den.val ∧
          0 < audit.max_dilution_ownership_share.den.val ∧
          Nat.Coprime audit.max_dilution_ownership_share.num.val
            audit.max_dilution_ownership_share.den.val ∧
          audit.max_dilution_ownership_share.num.val * audit.post_full_conversion_common_shares.val =
            audit.total_max_conversion_shares.val * audit.max_dilution_ownership_share.den.val ∧
          0 < audit.active_to_initial_conversion_ratio.den.val ∧
          Nat.Coprime audit.active_to_initial_conversion_ratio.num.val
            audit.active_to_initial_conversion_ratio.den.val ∧
          audit.active_to_initial_conversion_ratio.num.val *
              (firstB.block_shares.val * activeB.block_principal.val) =
            (firstB.block_principal.val * activeB.block_shares.val) *
              audit.active_to_initial_conversion_ratio.den.val ∧
          0 < audit.final_to_initial_conversion_ratio.den.val ∧
          Nat.Coprime audit.final_to_initial_conversion_ratio.num.val
            audit.final_to_initial_conversion_ratio.den.val ∧
          audit.final_to_initial_conversion_ratio.num.val *
              (firstB.block_shares.val * lastB.block_principal.val) =
            (firstB.block_principal.val * lastB.block_shares.val) *
              audit.final_to_initial_conversion_ratio.den.val ∧
          0 < audit.already_converted_shares.den.val ∧
          Nat.Coprime audit.already_converted_shares.num.val audit.already_converted_shares.den.val ∧
          0 < audit.remaining_conversion_shares.den.val ∧
          Nat.Coprime audit.remaining_conversion_shares.num.val
            audit.remaining_conversion_shares.den.val ∧
          0 < audit.naive_initial_conversion_shares.den.val ∧
          Nat.Coprime audit.naive_initial_conversion_shares.num.val
            audit.naive_initial_conversion_shares.den.val ∧
          audit.naive_initial_conversion_shares.num.val * firstB.block_principal.val =
            (audit.total_issue_principal.val * firstB.block_shares.val) *
              audit.naive_initial_conversion_shares.den.val ∧
          0 < audit.overhang_shares_saved_by_sliding_scale.den.val ∧
          Nat.Coprime audit.overhang_shares_saved_by_sliding_scale.num.val
            audit.overhang_shares_saved_by_sliding_scale.den.val ∧
          audit.total_max_conversion_shares.val * firstB.block_principal.val ≤
            audit.total_issue_principal.val * firstB.block_shares.val ∧
          audit.overhang_shares_saved_by_sliding_scale.num.val * firstB.block_principal.val =
            (audit.total_issue_principal.val * firstB.block_shares.val -
              audit.total_max_conversion_shares.val * firstB.block_principal.val) *
              audit.overhang_shares_saved_by_sliding_scale.den.val ∧
          (audit.fully_converted = true ↔
            input.already_converted_principal.val = audit.total_issue_principal.val) ∧
          (if audit.fully_converted then
            audit.active_block_index.val = blocks.val.length - 1 ∧
            audit.remaining_in_active_block.val = 0 ∧
            audit.already_converted_shares.num.val = audit.total_max_conversion_shares.val ∧
            audit.already_converted_shares.den.val = 1 ∧
            audit.remaining_conversion_shares.num.val = 0 ∧
            audit.remaining_conversion_shares.den.val = 1 ∧
            audit.remaining_blended_conversion_price = none
          else
            ssPrincipalSum (blocks.val.take audit.active_block_index.val) ≤
              input.already_converted_principal.val ∧
            input.already_converted_principal.val <
              ssPrincipalSum (blocks.val.take (audit.active_block_index.val + 1)) ∧
            audit.remaining_in_active_block.val =
              activeB.block_principal.val -
                (input.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take audit.active_block_index.val)) ∧
            audit.already_converted_shares.num.val * activeB.block_principal.val =
              (ssSharesSum (blocks.val.take audit.active_block_index.val) *
                  activeB.block_principal.val +
                (input.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take audit.active_block_index.val)) *
                  activeB.block_shares.val) *
                audit.already_converted_shares.den.val ∧
            audit.remaining_conversion_shares.num.val * activeB.block_principal.val =
              (ssSharesSum (blocks.val.drop (audit.active_block_index.val + 1)) *
                  activeB.block_principal.val +
                audit.remaining_in_active_block.val * activeB.block_shares.val) *
                audit.remaining_conversion_shares.den.val ∧
            ∃ rp, audit.remaining_blended_conversion_price = some rp ∧
              0 < rp.den.val ∧
              Nat.Coprime rp.num.val rp.den.val ∧
              rp.num.val * audit.remaining_conversion_shares.num.val =
                (audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
                  rp.den.val) ∧
          (audit.sliding_scale_step_up_present = true ↔
            firstB.block_principal.val * lastB.block_shares.val <
              lastB.block_principal.val * firstB.block_shares.val) ∧
          (audit.competitive_forestalling_active = true ↔
            audit.fully_converted = false ∧
            activeB.block_principal.val * lastB.block_shares.val <
              lastB.block_principal.val * activeB.block_shares.val) ⦄ := by
  unfold evaluate_sliding_scale_conversion
  by_cases hopen : input.opening_common_shares = 0#u128
  · rw [if_pos hopen, WP.spec_ok, hopen]; simp
  · rw [if_neg hopen]
    have hopen_pos : 0 < input.opening_common_shares.val := ss_u128_pos hopen
    apply ss_bind_wp (ss_slice_is_empty_wp blocks); intro b hb
    by_cases hbt : b = true
    · rw [if_pos hbt, WP.spec_ok]; exact ⟨hopen_pos, hb.mp hbt⟩
    · rw [if_neg hbt]
      have hpos : 0 < blocks.val.length := by
        have hne : blocks.val.length ≠ 0 := fun h => hbt (hb.mpr h)
        omega
      have hmax_val : sliding_scale_conversion.MAX_CONVERSION_BLOCKS.val = 16 := by
        unfold sliding_scale_conversion.MAX_CONVERSION_BLOCKS; decide
      by_cases htoo : Slice.len blocks > sliding_scale_conversion.MAX_CONVERSION_BLOCKS
      · rw [if_pos htoo, WP.spec_ok]
        have hlen : (Slice.len blocks).val = blocks.val.length := by simp [Slice.len]
        have hgt : sliding_scale_conversion.MAX_CONVERSION_BLOCKS.val < (Slice.len blocks).val := by
          scalar_tac
        exact ⟨hopen_pos, by omega⟩
      · rw [if_neg htoo]
        have hle16 : blocks.val.length ≤ 16 := by
          have hlen : (Slice.len blocks).val = blocks.val.length := by simp [Slice.len]
          have hle : (Slice.len blocks).val ≤ sliding_scale_conversion.MAX_CONVERSION_BLOCKS.val := by
            scalar_tac
          omega
        have hvb_wp := ss_validate_blocks_loop_spec blocks blocks.val.length 0#usize
          (by simp) (by simp) (fun k hk => by simp at hk) (fun k hk => by simp at hk)
        apply ss_bind_wp hvb_wp; intro r hr
        cases r with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok]
          cases e with
          | ZeroBlockPrincipal idx => exact ⟨hopen_pos, hpos, hle16, hr⟩
          | ZeroBlockShares idx => exact ⟨hopen_pos, hpos, hle16, hr⟩
          | NonMonotoneConversionPrice idx => exact ⟨hopen_pos, hpos, hle16, hr⟩
          | ZeroOpeningShares => exact hr.elim
          | EmptyBlocks => exact hr.elim
          | TooManyBlocks => exact hr.elim
          | ConvertedExceedsTotalPrincipal => exact hr.elim
          | Overflow => exact hr.elim
        | Ok _ =>
          dsimp only at hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          have hvcp_wp := ss_validate_converted_principal_loop_spec
            input.already_converted_principal blocks hle16 blocks.val.length
            { hi := 0#u128, lo := 0#u128 } 0#usize (by simp) (by simp)
            (by rw [ss_u256_zero_hi]; simp [ssPrincipalSum])
          apply ss_bind_wp hvcp_wp; intro r1 hr1
          cases r1 with
          | Err e =>
            simp only [
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok, WP.spec_ok]
            cases e with
            | ConvertedExceedsTotalPrincipal => exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
            | Overflow => exact hr1.elim
            | ZeroOpeningShares => exact hr1.elim
            | EmptyBlocks => exact hr1.elim
            | TooManyBlocks => exact hr1.elim
            | ZeroBlockPrincipal _ => exact hr1.elim
            | ZeroBlockShares _ => exact hr1.elim
            | NonMonotoneConversionPrice _ => exact hr1.elim
          | Ok _ =>
            dsimp only at hr1
            simp only [bind_tc_ok]
            have hscan_wp := ss_scan_blocks_loop_spec input.already_converted_principal blocks
              blocks.val.length
              { total_principal := 0#u128, total_shares := 0#u128,
                active_found := false, active_index := 0#usize,
                converted_in_active := 0#u128, remaining_in_active := 0#u128,
                full_shares_before_active := 0#u128, full_shares_after_active := 0#u128 }
              0#usize (by simp) (by simp)
              (by
                refine ⟨by simp [ssPrincipalSum], by simp [ssSharesSum], ?_⟩
                simp [ssPrincipalSum, ssSharesSum])
            apply ss_bind_wp hscan_wp; intro o ho
            cases o with
            | none => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
            | some scan =>
              dsimp only at ho
              rcases ho with ⟨htp_eq, hts_eq, hst_spec⟩
              rw [List.take_length] at htp_eq hts_eq
              have hrem_le : input.already_converted_principal.val ≤ scan.total_principal.val := by
                omega
              apply ss_bind_wp (ss_u128_sub_wp scan.total_principal
                input.already_converted_principal hrem_le); intro rem_p hrem_p
              apply ss_bind_wp (ss_checked_add_wp input.opening_common_shares scan.total_shares)
              intro o1 ho1
              cases o1 with
              | none => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
              | some post_sh =>
                dsimp only at ho1
                have h0_lt : (0#usize).val < blocks.val.length := by simp; exact hpos
                apply ss_bind_wp (ss_slice_index_wp blocks 0#usize h0_lt); intro firstB hfirstB
                have hlen_ge1 : 1 ≤ (Slice.len blocks).val := by simp [Slice.len]; omega
                apply ss_bind_wp (ss_usize_sub_one_wp (Slice.len blocks) hlen_ge1)
                intro last_idx hlast_idx
                have hlast_val : last_idx.val = blocks.val.length - 1 := by
                  rw [hlast_idx]; simp [Slice.len]
                have hlast_lt : last_idx.val < blocks.val.length := by omega
                apply ss_bind_wp (ss_slice_index_wp blocks last_idx hlast_lt); intro lastB hlastB
                have hact_lt : scan.active_index.val < blocks.val.length := by
                  by_cases haf : scan.active_found = true
                  · simp only [haf, ↓reduceIte] at hst_spec; exact hst_spec.1
                  · rw [if_neg haf] at hst_spec
                    have := hst_spec.2.1 hpos; omega
                apply ss_bind_wp (ss_slice_index_wp blocks scan.active_index hact_lt)
                intro activeB hactiveB
                apply ss_bind_wp (reduce_rational_u128_spec
                  firstB.block_principal firstB.block_shares); intro r2 hr2
                cases r2 with
                | Err _ => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                | Ok init_p =>
                  dsimp only at hr2
                  apply ss_bind_wp (reduce_rational_u128_spec
                    activeB.block_principal activeB.block_shares); intro r3 hr3
                  cases r3 with
                  | Err _ => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                  | Ok act_p =>
                    dsimp only at hr3
                    apply ss_bind_wp (reduce_rational_u128_spec
                      lastB.block_principal lastB.block_shares); intro r4 hr4
                    cases r4 with
                    | Err _ => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                    | Ok fin_p =>
                      dsimp only at hr4
                      apply ss_bind_wp (reduce_rational_u128_spec
                        scan.total_principal scan.total_shares); intro r5 hr5
                      cases r5 with
                      | Err _ => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                      | Ok blend_p =>
                        dsimp only at hr5
                        apply ss_bind_wp (reduce_rational_u128_spec
                          scan.total_shares post_sh); intro r6 hr6
                        cases r6 with
                        | Err _ => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                        | Ok dil_sh =>
                          dsimp only at hr6
                          apply ss_bind_wp (ss_ratio_of_conversion_prices_spec firstB activeB)
                          intro o2 ho2
                          cases o2 with
                          | none => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                          | some act_init_r =>
                            dsimp only at ho2
                            apply ss_bind_wp (ss_ratio_of_conversion_prices_spec firstB lastB)
                            intro o3 ho3
                            cases o3 with
                            | none => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                            | some fin_init_r =>
                              dsimp only at ho3
                              apply ss_bind_wp (ss_compute_conversion_share_outputs_spec
                                firstB activeB rem_p scan); intro o4 ho4
                              cases o4 with
                              | none => rw [WP.spec_ok]; exact ⟨hopen_pos, hpos, hle16, hr, hr1⟩
                              | some sh_out =>
                                dsimp only at ho4
                                apply ss_bind_wp (cmp_u128_ratio_spec
                                  firstB.block_principal firstB.block_shares
                                  lastB.block_principal lastB.block_shares); intro ro hro
                                apply ss_bind_wp (ss_ratio_ordering_eq_less ro); intro step_up hstep
                                have hfc_wp :
                                    (if ¬ scan.active_found then ok (true, false)
                                     else do
                                       let ro1 ← wide.cmp_u128_ratio
                                         activeB.block_principal activeB.block_shares
                                         lastB.block_principal lastB.block_shares
                                       let cfa1 ←
                                         wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
                                           ro1 wide.RatioOrdering.Less
                                       ok (false, cfa1)) ⦃ p =>
                                      (p.1 = true ↔ scan.active_found = false) ∧
                                      (p.2 = true ↔
                                        p.1 = false ∧
                                        activeB.block_principal.val * lastB.block_shares.val <
                                          lastB.block_principal.val * activeB.block_shares.val) ⦄ := by
                                  by_cases haf : scan.active_found = true
                                  · have hnaf : ¬ (scan.active_found = true) ↔ False := by simp [haf]
                                    rw [if_neg (by simp [haf])]
                                    apply ss_bind_wp (cmp_u128_ratio_spec
                                      activeB.block_principal activeB.block_shares
                                      lastB.block_principal lastB.block_shares); intro ro1 hro1
                                    apply ss_bind_wp (ss_ratio_ordering_eq_less ro1); intro cfa1 hcfa1
                                    rw [WP.spec_ok]
                                    refine ⟨by simp [haf], ?_⟩
                                    simp only [true_and]
                                    exact hcfa1.trans hro1.1
                                  · have hnaf : scan.active_found = false := by
                                      cases h : scan.active_found
                                      · rfl
                                      · exact absurd h haf
                                    rw [if_pos (by simp [hnaf]), WP.spec_ok]
                                    simp [hnaf]
                                apply ss_bind_wp hfc_wp; intro fc_pair hfc_pair
                                rcases fc_pair with ⟨fully_conv, comp_for⟩
                                dsimp only at hfc_pair ⊢
                                change ok (core.result.Result.Ok _) ⦃ _ => _ ⦄
                                rw [WP.spec_ok]
                                have hfirst_eq : firstB = blocks.val[0]'hpos := by
                                  simpa using hfirstB
                                have hlast_eq : lastB = blocks.val[blocks.val.length - 1]'(by omega) := by
                                  rw [hlastB]; congr 1
                                have hfc_iff : fully_conv = true ↔
                                    input.already_converted_principal.val = scan.total_principal.val := by
                                  rw [hfc_pair.1]
                                  constructor
                                  · intro hf
                                    simp only [hf, Bool.false_eq_true, ↓reduceIte,
                                      List.take_length] at hst_spec
                                    omega
                                  · intro heq
                                    cases haf : scan.active_found
                                    · rfl
                                    · simp only [haf, ↓reduceIte] at hst_spec
                                      rcases hst_spec with ⟨ha, _, _, hlt_a, _, _, _, _⟩
                                      have hle_sum :
                                          ssPrincipalSum (blocks.val.take (scan.active_index.val + 1)) ≤
                                            ssPrincipalSum blocks.val := by
                                        have h1 := ssPrincipalSum_append
                                          (blocks.val.take (scan.active_index.val + 1))
                                          (blocks.val.drop (scan.active_index.val + 1))
                                        rw [List.take_append_drop] at h1
                                        omega
                                      omega
                                refine ⟨hopen_pos, hpos, hle16, hr, hr1, by simp [Slice.len],
                                  htp_eq, hrem_p, hts_eq, ho1, hact_lt, hpos, by omega, ?_⟩
                                dsimp only
                                rw [← hfirst_eq, ← hactiveB, ← hlast_eq]
                                rcases hr2 with ⟨_, h2d, h2x, h2c⟩
                                rcases hr3 with ⟨_, h3d, h3x, h3c⟩
                                rcases hr4 with ⟨_, h4d, h4x, h4c⟩
                                rcases hr5 with ⟨_, h5d, h5x, h5c⟩
                                rcases hr6 with ⟨_, h6d, h6x, h6c⟩
                                rcases ho4 with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12⟩
                                refine ⟨h2d, h2c, h2x, h3d, h3c, h3x, h4d, h4c, h4x,
                                  h5d, h5c, h5x, h6d, h6c, h6x,
                                  ho2.1, ho2.2.2, ho2.2.1, ho3.1, ho3.2.2, ho3.2.1,
                                  hs1, hs2, hs3, hs4, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
                                  hfc_iff, ?_, hstep.trans hro.1, hfc_pair.2⟩
                                by_cases hfc : fully_conv = true
                                · rw [if_pos hfc]
                                  have haf_f : scan.active_found = false := hfc_pair.1.mp hfc
                                  simp only [haf_f, Bool.false_eq_true, ↓reduceIte,
                                    List.take_length] at hst_spec hs5
                                  exact ⟨hst_spec.2.1 hpos, hst_spec.2.2.2.1, hs5⟩
                                · rw [if_neg hfc]
                                  have haf_t : scan.active_found = true := by
                                    cases h : scan.active_found
                                    · exact absurd (hfc_pair.1.mpr h) hfc
                                    · rfl
                                  simp only [haf_t, ↓reduceIte, List.take_length] at hst_spec hs5
                                  rcases hst_spec with ⟨_, _, hle_a, hlt_a, hconv, hrem, hbef, haft⟩
                                  rw [hactiveB] at hs5 ⊢
                                  refine ⟨hle_a, hlt_a, by rw [hrem, hconv], ?_, ?_, hs5.2.2⟩
                                  · rw [← hbef, ← hconv]; exact hs5.1
                                  · rw [← haft]; exact hs5.2.1

/-- Theorem 2: Exact principal conservation, share conservation, and dilution ownership share:
    `already_converted_principal + remaining_principal = total_issue_principal`,
    `opening_common_shares + total_max_conversion_shares = post_full_conversion_common_shares`,
    `already_converted_shares + remaining_conversion_shares = total_max_conversion_shares`
    (in exact cleared-denominator form), and `0 < max_dilution_ownership_share < 1`. -/
theorem sliding_scale_principal_and_share_conservation
    (input : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock)
    (audit : KernelSlidingScaleAudit)
    (h : evaluate_sliding_scale_conversion input blocks = ok (core.result.Result.Ok audit)) :
    input.already_converted_principal.val + audit.remaining_principal.val =
      audit.total_issue_principal.val ∧
    input.opening_common_shares.val + audit.total_max_conversion_shares.val =
      audit.post_full_conversion_common_shares.val ∧
    audit.already_converted_shares.num.val * audit.remaining_conversion_shares.den.val +
      audit.remaining_conversion_shares.num.val * audit.already_converted_shares.den.val =
      audit.total_max_conversion_shares.val *
        (audit.already_converted_shares.den.val * audit.remaining_conversion_shares.den.val) ∧
    0 < audit.max_dilution_ownership_share.num.val ∧
    audit.max_dilution_ownership_share.num.val < audit.max_dilution_ownership_share.den.val := by
  have hspec := evaluate_sliding_scale_conversion_spec input blocks
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨hopen_pos, hpos, _, hv, hle_tot, _, htp, hrem, hts, hpost,
    ha, h0, hl, _, _, _, _, _, _, _, _, _, _, _, _,
    hdil_den, _, hdil_cross, _, _, _, _, _, _,
    hac_den, _, hrc_den, _, _, _, _, _, _, _, _, _, hfc_branch, _, _⟩
  have htot_sh_pos : 0 < audit.total_max_conversion_shares.val := by
    rw [hts]; exact ssSharesSum_pos_of_nonempty hpos hv
  have hdil_num_pos : 0 < audit.max_dilution_ownership_share.num.val := by
    have hprod : 0 < audit.max_dilution_ownership_share.num.val *
        audit.post_full_conversion_common_shares.val := by
      rw [hdil_cross]; exact Nat.mul_pos htot_sh_pos hdil_den
    exact Nat.pos_of_mul_pos_right hprod
  have hdil_lt_one : audit.max_dilution_ownership_share.num.val <
      audit.max_dilution_ownership_share.den.val := by
    have h1 : audit.max_dilution_ownership_share.num.val *
        audit.post_full_conversion_common_shares.val <
        audit.max_dilution_ownership_share.den.val *
        audit.post_full_conversion_common_shares.val := by
      rw [hdil_cross]
      calc audit.total_max_conversion_shares.val * audit.max_dilution_ownership_share.den.val
          < audit.post_full_conversion_common_shares.val *
              audit.max_dilution_ownership_share.den.val :=
            Nat.mul_lt_mul_of_pos_right (by omega) hdil_den
        _ = audit.max_dilution_ownership_share.den.val *
              audit.post_full_conversion_common_shares.val := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨by omega, by omega, ?_, hdil_num_pos, hdil_lt_one⟩
  by_cases hfc : audit.fully_converted = true
  · rw [if_pos hfc] at hfc_branch
    rcases hfc_branch with ⟨_, _, hac_n, hac_d, hrc_n, hrc_d, _⟩
    rw [hac_n, hac_d, hrc_n, hrc_d]; ring
  · rw [if_neg hfc] at hfc_branch
    rcases hfc_branch with ⟨hle_a, hlt_a, hrem_act, hac_eq, hrc_eq, _⟩
    set activeB := blocks.val[audit.active_block_index.val]'ha
    have hap_pos : 0 < activeB.block_principal.val := (hv.1 audit.active_block_index.val ha).1
    have hconv_le : input.already_converted_principal.val -
        ssPrincipalSum (blocks.val.take audit.active_block_index.val) ≤
        activeB.block_principal.val := by
      have htk := ssPrincipalSum_take_succ blocks.val audit.active_block_index.val ha
      change ssPrincipalSum (blocks.val.take (audit.active_block_index.val + 1)) =
        ssPrincipalSum (blocks.val.take audit.active_block_index.val) + activeB.block_principal.val at htk
      omega
    have hsum_act : (input.already_converted_principal.val -
        ssPrincipalSum (blocks.val.take audit.active_block_index.val)) +
        audit.remaining_in_active_block.val = activeB.block_principal.val := by omega
    have hsplit := ssSharesSum_split blocks.val audit.active_block_index.val ha
    apply Nat.eq_of_mul_eq_mul_right hap_pos
    calc (audit.already_converted_shares.num.val * audit.remaining_conversion_shares.den.val +
            audit.remaining_conversion_shares.num.val * audit.already_converted_shares.den.val) *
          activeB.block_principal.val
        = (audit.already_converted_shares.num.val * activeB.block_principal.val) *
            audit.remaining_conversion_shares.den.val +
          (audit.remaining_conversion_shares.num.val * activeB.block_principal.val) *
            audit.already_converted_shares.den.val := by ring
      _ = ((ssSharesSum (blocks.val.take audit.active_block_index.val) +
            ssSharesSum (blocks.val.drop (audit.active_block_index.val + 1))) *
              activeB.block_principal.val +
            ((input.already_converted_principal.val -
              ssPrincipalSum (blocks.val.take audit.active_block_index.val)) +
              audit.remaining_in_active_block.val) * activeB.block_shares.val) *
            (audit.already_converted_shares.den.val * audit.remaining_conversion_shares.den.val) := by
            rw [hac_eq, hrc_eq]; ring
      _ = (ssSharesSum (blocks.val.take audit.active_block_index.val) +
            activeB.block_shares.val +
            ssSharesSum (blocks.val.drop (audit.active_block_index.val + 1))) *
            (audit.already_converted_shares.den.val * audit.remaining_conversion_shares.den.val) *
            activeB.block_principal.val := by
            rw [hsum_act]; ring
      _ = audit.total_max_conversion_shares.val *
            (audit.already_converted_shares.den.val * audit.remaining_conversion_shares.den.val) *
            activeB.block_principal.val := by
            rw [hts, hsplit]

/-- Theorem 3: Harmonic-mean conversion price bracket and latecomer entitlement ratios:
    `p_0 <= blended <= p_last`, `p_0 <= p_active <= p_last`,
    `0 < final_to_initial <= active_to_initial <= 1`, and whenever unconverted principal
    remains (`remaining_blended = some rp`), `p_active <= rp <= p_last`. -/
theorem sliding_scale_harmonic_mean_conversion_price_bracket
    (input : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock)
    (audit : KernelSlidingScaleAudit)
    (h : evaluate_sliding_scale_conversion input blocks = ok (core.result.Result.Ok audit)) :
    audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val ≤
      audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val ∧
    audit.blended_conversion_price.num.val * audit.final_conversion_price.den.val ≤
      audit.final_conversion_price.num.val * audit.blended_conversion_price.den.val ∧
    audit.initial_conversion_price.num.val * audit.active_conversion_price.den.val ≤
      audit.active_conversion_price.num.val * audit.initial_conversion_price.den.val ∧
    audit.active_conversion_price.num.val * audit.final_conversion_price.den.val ≤
      audit.final_conversion_price.num.val * audit.active_conversion_price.den.val ∧
    0 < audit.final_to_initial_conversion_ratio.num.val ∧
    audit.final_to_initial_conversion_ratio.num.val * audit.active_to_initial_conversion_ratio.den.val ≤
      audit.active_to_initial_conversion_ratio.num.val * audit.final_to_initial_conversion_ratio.den.val ∧
    audit.active_to_initial_conversion_ratio.num.val ≤ audit.active_to_initial_conversion_ratio.den.val ∧
    (∀ rp, audit.remaining_blended_conversion_price = some rp →
      audit.active_conversion_price.num.val * rp.den.val ≤
        rp.num.val * audit.active_conversion_price.den.val ∧
      rp.num.val * audit.final_conversion_price.den.val ≤
        audit.final_conversion_price.num.val * rp.den.val) := by
  have hspec := evaluate_sliding_scale_conversion_spec input blocks
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, hpos, _, hv, _, _, htp, hrem, hts, _,
    ha, h0, hl, hi_den, _, hi_cross, ha_den, _, ha_cross, hf_den, _, hf_cross,
    hb_den, _, hb_cross, _, _, _,
    hai_den, _, hai_cross, hfi_den, _, hfi_cross,
    _, _, hrc_den, _, _, _, _, _, _, _, _, _, hfc_branch, _, _⟩
  set firstB := blocks.val[0]'h0
  set activeB := blocks.val[audit.active_block_index.val]'ha
  set lastB := blocks.val[blocks.val.length - 1]'hl
  have hp0_pos := (hv.1 0 h0).1
  have hs0_pos := (hv.1 0 h0).2
  have hpa_pos := (hv.1 audit.active_block_index.val ha).1
  have hsa_pos := (hv.1 audit.active_block_index.val ha).2
  have hpl_pos := (hv.1 (blocks.val.length - 1) hl).1
  have hsl_pos := (hv.1 (blocks.val.length - 1) hl).2
  have hts_pos : 0 < audit.total_max_conversion_shares.val := by
    rw [hts]; exact ssSharesSum_pos_of_nonempty hpos hv
  have hbounds := ss_weighted_price_bounds_drop hv (k := 0) (Nat.zero_le _)
    firstB.block_principal.val firstB.block_shares.val
    lastB.block_principal.val lastB.block_shares.val
    (fun j hj _ => ssValidBlocks_mono_price hv (Nat.zero_le j) hj)
    (fun j hj _ => ssValidBlocks_mono_price hv (by omega) hl)
  simp only [List.drop_zero] at hbounds
  rw [← hts, ← htp] at hbounds
  have h0_le_a := ssValidBlocks_mono_price hv (Nat.zero_le audit.active_block_index.val) ha
  have ha_le_l := ssValidBlocks_mono_price hv (by omega : audit.active_block_index.val ≤ blocks.val.length - 1) hl
  have hinit_le_blend :
      audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val ≤
        audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hs0_pos hts_pos)
    calc (audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val) *
            (firstB.block_shares.val * audit.total_max_conversion_shares.val)
        = (audit.initial_conversion_price.num.val * firstB.block_shares.val) *
            (audit.total_max_conversion_shares.val * audit.blended_conversion_price.den.val) := by ring
      _ = (firstB.block_principal.val * audit.total_max_conversion_shares.val) *
            (audit.initial_conversion_price.den.val * audit.blended_conversion_price.den.val) := by
            rw [hi_cross]; ring
      _ ≤ (audit.total_issue_principal.val * firstB.block_shares.val) *
            (audit.initial_conversion_price.den.val * audit.blended_conversion_price.den.val) :=
            Nat.mul_le_mul_right _ hbounds.1
      _ = (audit.total_issue_principal.val * audit.blended_conversion_price.den.val) *
            (firstB.block_shares.val * audit.initial_conversion_price.den.val) := by ring
      _ = (audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val) *
            (firstB.block_shares.val * audit.total_max_conversion_shares.val) := by
            rw [← hb_cross]; ring
  have hblend_le_fin :
      audit.blended_conversion_price.num.val * audit.final_conversion_price.den.val ≤
        audit.final_conversion_price.num.val * audit.blended_conversion_price.den.val := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hts_pos hsl_pos)
    calc (audit.blended_conversion_price.num.val * audit.final_conversion_price.den.val) *
            (audit.total_max_conversion_shares.val * lastB.block_shares.val)
        = (audit.blended_conversion_price.num.val * audit.total_max_conversion_shares.val) *
            (lastB.block_shares.val * audit.final_conversion_price.den.val) := by ring
      _ = (audit.total_issue_principal.val * lastB.block_shares.val) *
            (audit.blended_conversion_price.den.val * audit.final_conversion_price.den.val) := by
            rw [hb_cross]; ring
      _ ≤ (lastB.block_principal.val * audit.total_max_conversion_shares.val) *
            (audit.blended_conversion_price.den.val * audit.final_conversion_price.den.val) :=
            Nat.mul_le_mul_right _ hbounds.2
      _ = (lastB.block_principal.val * audit.final_conversion_price.den.val) *
            (audit.total_max_conversion_shares.val * audit.blended_conversion_price.den.val) := by ring
      _ = (audit.final_conversion_price.num.val * audit.blended_conversion_price.den.val) *
            (audit.total_max_conversion_shares.val * lastB.block_shares.val) := by
            rw [← hf_cross]; ring
  have hinit_le_act :
      audit.initial_conversion_price.num.val * audit.active_conversion_price.den.val ≤
        audit.active_conversion_price.num.val * audit.initial_conversion_price.den.val := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hs0_pos hsa_pos)
    calc (audit.initial_conversion_price.num.val * audit.active_conversion_price.den.val) *
            (firstB.block_shares.val * activeB.block_shares.val)
        = (audit.initial_conversion_price.num.val * firstB.block_shares.val) *
            (activeB.block_shares.val * audit.active_conversion_price.den.val) := by ring
      _ = (firstB.block_principal.val * activeB.block_shares.val) *
            (audit.initial_conversion_price.den.val * audit.active_conversion_price.den.val) := by
            rw [hi_cross]; ring
      _ ≤ (activeB.block_principal.val * firstB.block_shares.val) *
            (audit.initial_conversion_price.den.val * audit.active_conversion_price.den.val) :=
            Nat.mul_le_mul_right _ h0_le_a
      _ = (activeB.block_principal.val * audit.active_conversion_price.den.val) *
            (firstB.block_shares.val * audit.initial_conversion_price.den.val) := by ring
      _ = (audit.active_conversion_price.num.val * audit.initial_conversion_price.den.val) *
            (firstB.block_shares.val * activeB.block_shares.val) := by
            rw [← ha_cross]; ring
  have hact_le_fin :
      audit.active_conversion_price.num.val * audit.final_conversion_price.den.val ≤
        audit.final_conversion_price.num.val * audit.active_conversion_price.den.val := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hsa_pos hsl_pos)
    calc (audit.active_conversion_price.num.val * audit.final_conversion_price.den.val) *
            (activeB.block_shares.val * lastB.block_shares.val)
        = (audit.active_conversion_price.num.val * activeB.block_shares.val) *
            (lastB.block_shares.val * audit.final_conversion_price.den.val) := by ring
      _ = (activeB.block_principal.val * lastB.block_shares.val) *
            (audit.active_conversion_price.den.val * audit.final_conversion_price.den.val) := by
            rw [ha_cross]; ring
      _ ≤ (lastB.block_principal.val * activeB.block_shares.val) *
            (audit.active_conversion_price.den.val * audit.final_conversion_price.den.val) :=
            Nat.mul_le_mul_right _ ha_le_l
      _ = (lastB.block_principal.val * audit.final_conversion_price.den.val) *
            (activeB.block_shares.val * audit.active_conversion_price.den.val) := by ring
      _ = (audit.final_conversion_price.num.val * audit.active_conversion_price.den.val) *
            (activeB.block_shares.val * lastB.block_shares.val) := by
            rw [← hf_cross]; ring
  have hfi_pos : 0 < audit.final_to_initial_conversion_ratio.num.val := by
    have hprod : 0 < audit.final_to_initial_conversion_ratio.num.val *
        (firstB.block_shares.val * lastB.block_principal.val) := by
      rw [hfi_cross]; exact Nat.mul_pos (Nat.mul_pos hp0_pos hsl_pos) hfi_den
    exact Nat.pos_of_mul_pos_right hprod
  have hfi_le_ai :
      audit.final_to_initial_conversion_ratio.num.val * audit.active_to_initial_conversion_ratio.den.val ≤
        audit.active_to_initial_conversion_ratio.num.val * audit.final_to_initial_conversion_ratio.den.val := by
    have hpos_m : 0 < (firstB.block_shares.val * lastB.block_principal.val) *
        (firstB.block_shares.val * activeB.block_principal.val) :=
      Nat.mul_pos (Nat.mul_pos hs0_pos hpl_pos) (Nat.mul_pos hs0_pos hpa_pos)
    apply Nat.le_of_mul_le_mul_right _ hpos_m
    calc (audit.final_to_initial_conversion_ratio.num.val *
            audit.active_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * lastB.block_principal.val) *
            (firstB.block_shares.val * activeB.block_principal.val))
        = (audit.final_to_initial_conversion_ratio.num.val *
            (firstB.block_shares.val * lastB.block_principal.val)) *
          (firstB.block_shares.val * activeB.block_principal.val *
            audit.active_to_initial_conversion_ratio.den.val) := by ring
      _ = (activeB.block_principal.val * lastB.block_shares.val) *
          (firstB.block_principal.val * firstB.block_shares.val *
            audit.final_to_initial_conversion_ratio.den.val *
            audit.active_to_initial_conversion_ratio.den.val) := by
            rw [hfi_cross]; ring
      _ ≤ (lastB.block_principal.val * activeB.block_shares.val) *
          (firstB.block_principal.val * firstB.block_shares.val *
            audit.final_to_initial_conversion_ratio.den.val *
            audit.active_to_initial_conversion_ratio.den.val) :=
            Nat.mul_le_mul_right _ ha_le_l
      _ = ((firstB.block_principal.val * activeB.block_shares.val) *
            audit.active_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * lastB.block_principal.val) *
            audit.final_to_initial_conversion_ratio.den.val) := by ring
      _ = (audit.active_to_initial_conversion_ratio.num.val *
            audit.final_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * lastB.block_principal.val) *
            (firstB.block_shares.val * activeB.block_principal.val)) := by
            rw [← hai_cross]; ring
  have hai_le_one :
      audit.active_to_initial_conversion_ratio.num.val ≤
        audit.active_to_initial_conversion_ratio.den.val := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hs0_pos hpa_pos)
    rw [hai_cross]
    calc (firstB.block_principal.val * activeB.block_shares.val) *
            audit.active_to_initial_conversion_ratio.den.val
        ≤ (activeB.block_principal.val * firstB.block_shares.val) *
            audit.active_to_initial_conversion_ratio.den.val :=
          Nat.mul_le_mul_right _ h0_le_a
      _ = audit.active_to_initial_conversion_ratio.den.val *
            (firstB.block_shares.val * activeB.block_principal.val) := by ring
  refine ⟨hinit_le_blend, hblend_le_fin, hinit_le_act, hact_le_fin,
    hfi_pos, hfi_le_ai, hai_le_one, ?_⟩
  intro rp hrp_eq
  by_cases hfc : audit.fully_converted = true
  · rw [if_pos hfc] at hfc_branch
    rw [hfc_branch.2.2.2.2.2.2] at hrp_eq
    cases hrp_eq
  · rw [if_neg hfc] at hfc_branch
    rcases hfc_branch with ⟨hle_a, hlt_a, hrem_act, _, hrc_eq, rp', hrp', hrp_den, _, hrp_cross⟩
    rw [hrp'] at hrp_eq
    injection hrp_eq with hrp_same
    subst hrp_same
    have hdrop_bounds := ss_weighted_price_bounds_drop hv
      (k := audit.active_block_index.val + 1) (by omega)
      activeB.block_principal.val activeB.block_shares.val
      lastB.block_principal.val lastB.block_shares.val
      (fun j hj hkj => ssValidBlocks_mono_price hv (by omega) hj)
      (fun j hj _ => ssValidBlocks_mono_price hv (by omega) hl)
    have hrem_p_split : audit.remaining_principal.val =
        audit.remaining_in_active_block.val +
          ssPrincipalSum (blocks.val.drop (audit.active_block_index.val + 1)) := by
      have hsp := ssPrincipalSum_split blocks.val audit.active_block_index.val ha
      have htk := ssPrincipalSum_take_succ blocks.val audit.active_block_index.val ha
      change ssPrincipalSum blocks.val =
        ssPrincipalSum (blocks.val.take audit.active_block_index.val) +
          activeB.block_principal.val +
          ssPrincipalSum (blocks.val.drop (audit.active_block_index.val + 1)) at hsp
      change ssPrincipalSum (blocks.val.take (audit.active_block_index.val + 1)) =
        ssPrincipalSum (blocks.val.take audit.active_block_index.val) + activeB.block_principal.val at htk
      omega
    have hrem_act_pos : 0 < audit.remaining_in_active_block.val := by
      have htk := ssPrincipalSum_take_succ blocks.val audit.active_block_index.val ha
      change ssPrincipalSum (blocks.val.take (audit.active_block_index.val + 1)) =
        ssPrincipalSum (blocks.val.take audit.active_block_index.val) + activeB.block_principal.val at htk
      omega
    have hrc_num_pos : 0 < audit.remaining_conversion_shares.num.val := by
      have hprod : 0 < audit.remaining_conversion_shares.num.val * activeB.block_principal.val := by
        rw [hrc_eq]
        have h1 : 0 < audit.remaining_in_active_block.val * activeB.block_shares.val :=
          Nat.mul_pos hrem_act_pos hsa_pos
        exact Nat.mul_pos (by omega) hrc_den
      exact Nat.pos_of_mul_pos_right hprod
    have hrem_lo : activeB.block_principal.val * audit.remaining_conversion_shares.num.val ≤
        (audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
          activeB.block_shares.val := by
      apply Nat.le_of_mul_le_mul_right _ hpa_pos
      calc (activeB.block_principal.val * audit.remaining_conversion_shares.num.val) *
              activeB.block_principal.val
          = activeB.block_principal.val *
              (audit.remaining_conversion_shares.num.val * activeB.block_principal.val) := by ring
        _ = (activeB.block_principal.val *
              ssSharesSum (blocks.val.drop (audit.active_block_index.val + 1)) *
              activeB.block_principal.val +
            audit.remaining_in_active_block.val * activeB.block_shares.val *
              activeB.block_principal.val) * audit.remaining_conversion_shares.den.val := by
              rw [hrc_eq]; ring
        _ ≤ (ssPrincipalSum (blocks.val.drop (audit.active_block_index.val + 1)) *
              activeB.block_shares.val * activeB.block_principal.val +
            audit.remaining_in_active_block.val * activeB.block_shares.val *
              activeB.block_principal.val) * audit.remaining_conversion_shares.den.val :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hdrop_bounds.1) _)
        _ = ((audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
              activeB.block_shares.val) * activeB.block_principal.val := by
              rw [hrem_p_split]; ring
    have hrem_hi : (audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
        lastB.block_shares.val ≤
        lastB.block_principal.val * audit.remaining_conversion_shares.num.val := by
      apply Nat.le_of_mul_le_mul_right _ hpa_pos
      calc ((audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
              lastB.block_shares.val) * activeB.block_principal.val
          = (audit.remaining_in_active_block.val *
              (activeB.block_principal.val * lastB.block_shares.val) +
            ssPrincipalSum (blocks.val.drop (audit.active_block_index.val + 1)) *
              lastB.block_shares.val * activeB.block_principal.val) *
              audit.remaining_conversion_shares.den.val := by
              rw [hrem_p_split]; ring
        _ ≤ (audit.remaining_in_active_block.val *
              (lastB.block_principal.val * activeB.block_shares.val) +
            lastB.block_principal.val *
              ssSharesSum (blocks.val.drop (audit.active_block_index.val + 1)) *
              activeB.block_principal.val) *
              audit.remaining_conversion_shares.den.val :=
              Nat.mul_le_mul_right _ (Nat.add_le_add
                (Nat.mul_le_mul_left _ ha_le_l)
                (Nat.mul_le_mul_right _ hdrop_bounds.2))
        _ = lastB.block_principal.val *
              ((ssSharesSum (blocks.val.drop (audit.active_block_index.val + 1)) *
                activeB.block_principal.val +
                audit.remaining_in_active_block.val * activeB.block_shares.val) *
                audit.remaining_conversion_shares.den.val) := by ring
        _ = (lastB.block_principal.val * audit.remaining_conversion_shares.num.val) *
              activeB.block_principal.val := by
              rw [← hrc_eq]; ring
    constructor
    · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hsa_pos hrc_num_pos)
      calc (audit.active_conversion_price.num.val * rp'.den.val) *
              (activeB.block_shares.val * audit.remaining_conversion_shares.num.val)
          = (audit.active_conversion_price.num.val * activeB.block_shares.val) *
              (audit.remaining_conversion_shares.num.val * rp'.den.val) := by ring
        _ = (activeB.block_principal.val * audit.remaining_conversion_shares.num.val) *
              (audit.active_conversion_price.den.val * rp'.den.val) := by
              rw [ha_cross]; ring
        _ ≤ ((audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
              activeB.block_shares.val) *
              (audit.active_conversion_price.den.val * rp'.den.val) :=
              Nat.mul_le_mul_right _ hrem_lo
        _ = ((audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
              rp'.den.val) *
              (activeB.block_shares.val * audit.active_conversion_price.den.val) := by ring
        _ = (rp'.num.val * audit.active_conversion_price.den.val) *
              (activeB.block_shares.val * audit.remaining_conversion_shares.num.val) := by
              rw [← hrp_cross]; ring
    · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hsl_pos hrc_num_pos)
      calc (rp'.num.val * audit.final_conversion_price.den.val) *
              (lastB.block_shares.val * audit.remaining_conversion_shares.num.val)
          = (rp'.num.val * audit.remaining_conversion_shares.num.val) *
              (lastB.block_shares.val * audit.final_conversion_price.den.val) := by ring
        _ = ((audit.remaining_principal.val * audit.remaining_conversion_shares.den.val) *
              lastB.block_shares.val) *
              (rp'.den.val * audit.final_conversion_price.den.val) := by
              rw [hrp_cross]; ring
        _ ≤ (lastB.block_principal.val * audit.remaining_conversion_shares.num.val) *
              (rp'.den.val * audit.final_conversion_price.den.val) :=
              Nat.mul_le_mul_right _ hrem_hi
        _ = (lastB.block_principal.val * audit.final_conversion_price.den.val) *
              (audit.remaining_conversion_shares.num.val * rp'.den.val) := by ring
        _ = (audit.final_conversion_price.num.val * rp'.den.val) *
              (lastB.block_shares.val * audit.remaining_conversion_shares.num.val) := by
              rw [← hf_cross]; ring

/-- Theorem 4: Hiram Walker / Anaconda Copper naive-overhang illusion and overhang savings:
    `naive_initial_conversion_shares = total_max_conversion_shares + overhang_shares_saved`,
    and `sliding_scale_step_up_present = true` iff `overhang_shares_saved > 0`
    iff `blended_conversion_price > initial_conversion_price`. -/
theorem sliding_scale_hiram_walker_overhang_illusion_and_savings
    (input : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock)
    (audit : KernelSlidingScaleAudit)
    (h : evaluate_sliding_scale_conversion input blocks = ok (core.result.Result.Ok audit)) :
    audit.naive_initial_conversion_shares.num.val * audit.overhang_shares_saved_by_sliding_scale.den.val =
      (audit.total_max_conversion_shares.val * audit.overhang_shares_saved_by_sliding_scale.den.val +
        audit.overhang_shares_saved_by_sliding_scale.num.val) *
        audit.naive_initial_conversion_shares.den.val ∧
    (audit.sliding_scale_step_up_present = true ↔
      0 < audit.overhang_shares_saved_by_sliding_scale.num.val) ∧
    (audit.sliding_scale_step_up_present = true ↔
      audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val <
        audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val) := by
  have hspec := evaluate_sliding_scale_conversion_spec input blocks
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, hpos, _, hv, _, _, htp, _, hts, _,
    _, h0, hl, hi_den, _, hi_cross, _, _, _, _, _, _,
    hb_den, _, hb_cross, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hn_den, _, hn_cross, hs_den, _, hle_act, hs_cross, _, _, hstep_iff, _⟩
  set firstB := blocks.val[0]'h0
  set lastB := blocks.val[blocks.val.length - 1]'hl
  have hp0_pos := (hv.1 0 h0).1
  have hs0_pos := (hv.1 0 h0).2
  have hts_pos : 0 < audit.total_max_conversion_shares.val := by
    rw [hts]; exact ssSharesSum_pos_of_nonempty hpos hv
  have hpart : audit.naive_initial_conversion_shares.num.val *
      audit.overhang_shares_saved_by_sliding_scale.den.val =
      (audit.total_max_conversion_shares.val *
          audit.overhang_shares_saved_by_sliding_scale.den.val +
        audit.overhang_shares_saved_by_sliding_scale.num.val) *
        audit.naive_initial_conversion_shares.den.val := by
    apply Nat.eq_of_mul_eq_mul_right hp0_pos
    have hsub_add : (audit.total_issue_principal.val * firstB.block_shares.val -
        audit.total_max_conversion_shares.val * firstB.block_principal.val) +
        audit.total_max_conversion_shares.val * firstB.block_principal.val =
        audit.total_issue_principal.val * firstB.block_shares.val :=
      Nat.sub_add_cancel hle_act
    calc (audit.naive_initial_conversion_shares.num.val *
            audit.overhang_shares_saved_by_sliding_scale.den.val) * firstB.block_principal.val
        = (audit.naive_initial_conversion_shares.num.val * firstB.block_principal.val) *
            audit.overhang_shares_saved_by_sliding_scale.den.val := by ring
      _ = (audit.total_issue_principal.val * firstB.block_shares.val) *
            (audit.naive_initial_conversion_shares.den.val *
              audit.overhang_shares_saved_by_sliding_scale.den.val) := by
            rw [hn_cross]; ring
      _ = ((audit.total_issue_principal.val * firstB.block_shares.val -
              audit.total_max_conversion_shares.val * firstB.block_principal.val) +
            audit.total_max_conversion_shares.val * firstB.block_principal.val) *
            (audit.naive_initial_conversion_shares.den.val *
              audit.overhang_shares_saved_by_sliding_scale.den.val) := by
            rw [hsub_add]
      _ = ((audit.total_issue_principal.val * firstB.block_shares.val -
              audit.total_max_conversion_shares.val * firstB.block_principal.val) *
              audit.overhang_shares_saved_by_sliding_scale.den.val +
            audit.total_max_conversion_shares.val * firstB.block_principal.val *
              audit.overhang_shares_saved_by_sliding_scale.den.val) *
            audit.naive_initial_conversion_shares.den.val := by ring
      _ = (audit.overhang_shares_saved_by_sliding_scale.num.val * firstB.block_principal.val +
            audit.total_max_conversion_shares.val * firstB.block_principal.val *
              audit.overhang_shares_saved_by_sliding_scale.den.val) *
            audit.naive_initial_conversion_shares.den.val := by
            rw [← hs_cross]
      _ = (audit.total_max_conversion_shares.val *
              audit.overhang_shares_saved_by_sliding_scale.den.val +
            audit.overhang_shares_saved_by_sliding_scale.num.val) *
            audit.naive_initial_conversion_shares.den.val * firstB.block_principal.val := by ring
  have hstrict_iff :
      firstB.block_principal.val * lastB.block_shares.val <
        lastB.block_principal.val * firstB.block_shares.val ↔
      audit.total_max_conversion_shares.val * firstB.block_principal.val <
        audit.total_issue_principal.val * firstB.block_shares.val := by
    constructor
    · intro hlt
      have hlt' := ss_strict_drop_sum_lt hv hpos hlt
      rw [← hts, ← htp] at hlt'
      linarith
    · intro hlt
      by_contra hnot
      have hge := ssValidBlocks_mono_price hv (Nat.zero_le (blocks.val.length - 1)) hl
      have heq_end : firstB.block_principal.val * lastB.block_shares.val =
          lastB.block_principal.val * firstB.block_shares.val :=
        Nat.le_antisymm hge (Nat.not_lt.mp hnot)
      have hflat := ss_weighted_price_bounds_drop hv (k := 0) (Nat.zero_le _)
        firstB.block_principal.val firstB.block_shares.val
        firstB.block_principal.val firstB.block_shares.val
        (fun j hj _ => ssValidBlocks_mono_price hv (Nat.zero_le j) hj)
        (fun j hj _ => by
          have hj_le := ssValidBlocks_mono_price hv (by omega : j ≤ blocks.val.length - 1) hl
          have hpl_pos := (hv.1 (blocks.val.length - 1) hl).1
          have hsl_pos := (hv.1 (blocks.val.length - 1) hl).2
          apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hpl_pos hsl_pos)
          calc (blocks.val[j].block_principal.val * firstB.block_shares.val) *
                  (lastB.block_principal.val * lastB.block_shares.val)
              = (blocks.val[j].block_principal.val * lastB.block_shares.val) *
                  (lastB.block_principal.val * firstB.block_shares.val) := by ring
            _ ≤ (lastB.block_principal.val * blocks.val[j].block_shares.val) *
                  (firstB.block_principal.val * lastB.block_shares.val) := by
                  rw [← heq_end]; exact Nat.mul_le_mul_right _ hj_le
            _ = (firstB.block_principal.val * blocks.val[j].block_shares.val) *
                  (lastB.block_principal.val * lastB.block_shares.val) := by ring)
      simp only [List.drop_zero] at hflat
      rw [← hts, ← htp] at hflat
      linarith
  have hsaved_iff : 0 < audit.overhang_shares_saved_by_sliding_scale.num.val ↔
      audit.total_max_conversion_shares.val * firstB.block_principal.val <
        audit.total_issue_principal.val * firstB.block_shares.val := by
    constructor
    · intro hpos_s
      have hprod : 0 < (audit.total_issue_principal.val * firstB.block_shares.val -
          audit.total_max_conversion_shares.val * firstB.block_principal.val) *
          audit.overhang_shares_saved_by_sliding_scale.den.val := by
        rw [← hs_cross]; exact Nat.mul_pos hpos_s hp0_pos
      have hdiff_pos : 0 < audit.total_issue_principal.val * firstB.block_shares.val -
          audit.total_max_conversion_shares.val * firstB.block_principal.val :=
        Nat.pos_of_mul_pos_right hprod
      omega
    · intro hlt
      have hprod : 0 < audit.overhang_shares_saved_by_sliding_scale.num.val *
          firstB.block_principal.val := by
        rw [hs_cross]; exact Nat.mul_pos (by omega) hs_den
      exact Nat.pos_of_mul_pos_right hprod
  have hblend_iff :
      audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val <
        audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val ↔
      audit.total_max_conversion_shares.val * firstB.block_principal.val <
        audit.total_issue_principal.val * firstB.block_shares.val := by
    have hL : (audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val) *
        (firstB.block_shares.val * audit.total_max_conversion_shares.val) =
        (audit.total_max_conversion_shares.val * firstB.block_principal.val) *
        (audit.initial_conversion_price.den.val * audit.blended_conversion_price.den.val) := by
      calc (audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val) *
              (firstB.block_shares.val * audit.total_max_conversion_shares.val)
          = (audit.initial_conversion_price.num.val * firstB.block_shares.val) *
              (audit.total_max_conversion_shares.val * audit.blended_conversion_price.den.val) := by ring
        _ = (audit.total_max_conversion_shares.val * firstB.block_principal.val) *
              (audit.initial_conversion_price.den.val * audit.blended_conversion_price.den.val) := by
              rw [hi_cross]; ring
    have hR : (audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val) *
        (firstB.block_shares.val * audit.total_max_conversion_shares.val) =
        (audit.total_issue_principal.val * firstB.block_shares.val) *
        (audit.initial_conversion_price.den.val * audit.blended_conversion_price.den.val) := by
      calc (audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val) *
              (firstB.block_shares.val * audit.total_max_conversion_shares.val)
          = (audit.blended_conversion_price.num.val * audit.total_max_conversion_shares.val) *
              (firstB.block_shares.val * audit.initial_conversion_price.den.val) := by ring
        _ = (audit.total_issue_principal.val * firstB.block_shares.val) *
              (audit.initial_conversion_price.den.val * audit.blended_conversion_price.den.val) := by
              rw [hb_cross]; ring
    have hpos1 := Nat.mul_pos hs0_pos hts_pos
    have hpos2 := Nat.mul_pos hi_den hb_den
    constructor
    · intro hlt
      have h1 := Nat.mul_lt_mul_of_pos_right hlt hpos1
      rw [hL, hR] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    · intro hlt
      have h1 := Nat.mul_lt_mul_of_pos_right hlt hpos2
      rw [← hL, ← hR] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
  exact ⟨hpart, hstep_iff.trans (hstrict_iff.trans hsaved_iff.symm),
    hstep_iff.trans (hstrict_iff.trans hblend_iff.symm)⟩

/-- Theorem 5: Competitive forestalling dilution law:
    competitive forestalling is active iff the issue is not yet fully converted and the
    active conversion price is strictly below the final block price; it vanishes on the
    final block and upon full conversion, and whenever active implies a strict latecomer
    penalty (`final_to_initial < active_to_initial`). -/
theorem sliding_scale_competitive_forestalling_law
    (input : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock)
    (audit : KernelSlidingScaleAudit)
    (h : evaluate_sliding_scale_conversion input blocks = ok (core.result.Result.Ok audit)) :
    (audit.competitive_forestalling_active = true ↔
      audit.fully_converted = false ∧
      audit.active_conversion_price.num.val * audit.final_conversion_price.den.val <
        audit.final_conversion_price.num.val * audit.active_conversion_price.den.val) ∧
    (audit.active_block_index.val = audit.block_count.val - 1 →
      audit.competitive_forestalling_active = false) ∧
    (audit.fully_converted = true →
      audit.competitive_forestalling_active = false) ∧
    (audit.competitive_forestalling_active = true →
      audit.final_to_initial_conversion_ratio.num.val *
          audit.active_to_initial_conversion_ratio.den.val <
        audit.active_to_initial_conversion_ratio.num.val *
          audit.final_to_initial_conversion_ratio.den.val) := by
  have hspec := evaluate_sliding_scale_conversion_spec input blocks
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, hv, _, hbc, _, _, _, _,
    ha, h0, hl, _, _, _, ha_den, _, ha_cross, hf_den, _, hf_cross,
    _, _, _, _, _, _, hai_den, _, hai_cross, hfi_den, _, hfi_cross,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf_iff⟩
  set firstB := blocks.val[0]'h0
  set activeB := blocks.val[audit.active_block_index.val]'ha
  set lastB := blocks.val[blocks.val.length - 1]'hl
  have hp0_pos := (hv.1 0 h0).1
  have hs0_pos := (hv.1 0 h0).2
  have hpa_pos := (hv.1 audit.active_block_index.val ha).1
  have hsa_pos := (hv.1 audit.active_block_index.val ha).2
  have hpl_pos := (hv.1 (blocks.val.length - 1) hl).1
  have hsl_pos := (hv.1 (blocks.val.length - 1) hl).2
  have hprice_lt_iff :
      activeB.block_principal.val * lastB.block_shares.val <
        lastB.block_principal.val * activeB.block_shares.val ↔
      audit.active_conversion_price.num.val * audit.final_conversion_price.den.val <
        audit.final_conversion_price.num.val * audit.active_conversion_price.den.val := by
    have hL : (audit.active_conversion_price.num.val * audit.final_conversion_price.den.val) *
        (activeB.block_shares.val * lastB.block_shares.val) =
        (activeB.block_principal.val * lastB.block_shares.val) *
        (audit.active_conversion_price.den.val * audit.final_conversion_price.den.val) := by
      calc (audit.active_conversion_price.num.val * audit.final_conversion_price.den.val) *
              (activeB.block_shares.val * lastB.block_shares.val)
          = (audit.active_conversion_price.num.val * activeB.block_shares.val) *
              (lastB.block_shares.val * audit.final_conversion_price.den.val) := by ring
        _ = (activeB.block_principal.val * lastB.block_shares.val) *
              (audit.active_conversion_price.den.val * audit.final_conversion_price.den.val) := by
              rw [ha_cross]; ring
    have hR : (audit.final_conversion_price.num.val * audit.active_conversion_price.den.val) *
        (activeB.block_shares.val * lastB.block_shares.val) =
        (lastB.block_principal.val * activeB.block_shares.val) *
        (audit.active_conversion_price.den.val * audit.final_conversion_price.den.val) := by
      calc (audit.final_conversion_price.num.val * audit.active_conversion_price.den.val) *
              (activeB.block_shares.val * lastB.block_shares.val)
          = (audit.final_conversion_price.num.val * lastB.block_shares.val) *
              (activeB.block_shares.val * audit.active_conversion_price.den.val) := by ring
        _ = (lastB.block_principal.val * activeB.block_shares.val) *
              (audit.active_conversion_price.den.val * audit.final_conversion_price.den.val) := by
              rw [hf_cross]; ring
    constructor
    · intro hlt
      have h1 := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos ha_den hf_den)
      rw [← hL, ← hR] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    · intro hlt
      have h1 := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hsa_pos hsl_pos)
      rw [hL, hR] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨by rw [hcf_iff, hprice_lt_iff], ?_, ?_, ?_⟩
  · intro hlast_idx
    cases hcf : audit.competitive_forestalling_active
    · rfl
    · have ⟨_, hlt⟩ := hcf_iff.mp hcf
      have heq_b : activeB = lastB := by
        show blocks.val[audit.active_block_index.val]'ha = blocks.val[blocks.val.length - 1]'hl
        congr 1; omega
      rw [heq_b] at hlt
      exact absurd hlt (lt_irrefl _)
  · intro hfc
    cases hcf : audit.competitive_forestalling_active
    · rfl
    · have ⟨hf, _⟩ := hcf_iff.mp hcf
      rw [hfc] at hf; exact Bool.noConfusion hf
  · intro hcf
    have ⟨_, hlt⟩ := hcf_iff.mp hcf
    have hpos_m := Nat.mul_pos (Nat.mul_pos hs0_pos hpl_pos) (Nat.mul_pos hs0_pos hpa_pos)
    apply Nat.lt_of_mul_lt_mul_right (a := (firstB.block_shares.val * lastB.block_principal.val) *
      (firstB.block_shares.val * activeB.block_principal.val))
    calc (audit.final_to_initial_conversion_ratio.num.val *
            audit.active_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * lastB.block_principal.val) *
            (firstB.block_shares.val * activeB.block_principal.val))
        = (audit.final_to_initial_conversion_ratio.num.val *
            (firstB.block_shares.val * lastB.block_principal.val)) *
          (firstB.block_shares.val * activeB.block_principal.val *
            audit.active_to_initial_conversion_ratio.den.val) := by ring
      _ = (activeB.block_principal.val * lastB.block_shares.val) *
          (firstB.block_principal.val * firstB.block_shares.val *
            audit.final_to_initial_conversion_ratio.den.val *
            audit.active_to_initial_conversion_ratio.den.val) := by
            rw [hfi_cross]; ring
      _ < (lastB.block_principal.val * activeB.block_shares.val) *
          (firstB.block_principal.val * firstB.block_shares.val *
            audit.final_to_initial_conversion_ratio.den.val *
            audit.active_to_initial_conversion_ratio.den.val) :=
            Nat.mul_lt_mul_of_pos_right hlt
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp0_pos hs0_pos) hfi_den) hai_den)
      _ = ((firstB.block_principal.val * activeB.block_shares.val) *
            audit.active_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * lastB.block_principal.val) *
            audit.final_to_initial_conversion_ratio.den.val) := by ring
      _ = (audit.active_to_initial_conversion_ratio.num.val *
            audit.final_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * lastB.block_principal.val) *
            (firstB.block_shares.val * activeB.block_principal.val)) := by
            rw [← hai_cross]; ring

/-- Theorem 6: Flat-schedule collapse:
    when `initial_conversion_price = final_conversion_price` (no step-up across blocks),
    `sliding_scale_step_up_present = false`, `competitive_forestalling_active = false`,
    `overhang_shares_saved = 0/1`, all conversion prices (`initial`, `active`, `final`,
    `blended`, and any `remaining_blended`) coincide identically, and both entitlement
    ratios collapse to `1/1`. -/
theorem sliding_scale_flat_schedule_collapse
    (input : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock)
    (audit : KernelSlidingScaleAudit)
    (h : evaluate_sliding_scale_conversion input blocks = ok (core.result.Result.Ok audit))
    (hflat : audit.initial_conversion_price.num.val * audit.final_conversion_price.den.val =
      audit.final_conversion_price.num.val * audit.initial_conversion_price.den.val) :
    audit.sliding_scale_step_up_present = false ∧
    audit.competitive_forestalling_active = false ∧
    audit.overhang_shares_saved_by_sliding_scale.num.val = 0 ∧
    audit.overhang_shares_saved_by_sliding_scale.den.val = 1 ∧
    audit.blended_conversion_price = audit.initial_conversion_price ∧
    audit.active_conversion_price = audit.initial_conversion_price ∧
    audit.final_conversion_price = audit.initial_conversion_price ∧
    audit.active_to_initial_conversion_ratio.num.val = 1 ∧
    audit.active_to_initial_conversion_ratio.den.val = 1 ∧
    audit.final_to_initial_conversion_ratio.num.val = 1 ∧
    audit.final_to_initial_conversion_ratio.den.val = 1 ∧
    (∀ rp, audit.remaining_blended_conversion_price = some rp →
      rp = audit.initial_conversion_price) := by
  have hbr := sliding_scale_harmonic_mean_conversion_price_bracket input blocks audit h
  have hhw := sliding_scale_hiram_walker_overhang_illusion_and_savings input blocks audit h
  have hcf := sliding_scale_competitive_forestalling_law input blocks audit h
  have hspec := evaluate_sliding_scale_conversion_spec input blocks
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _,
    _, _, _, hi_den, hi_cop, _, ha_den, ha_cop, _, hf_den, hf_cop, _,
    hb_den, hb_cop, _, _, _, _,
    hai_den, hai_cop, _, hfi_den, hfi_cop, _,
    _, _, _, _, _, _, _, hs_den, hs_cop, _, _, _, hfc_branch, _, _⟩
  have hrat_eq : ∀ (x y : RationalU128),
      0 < x.den.val → 0 < y.den.val →
      Nat.Coprime x.num.val x.den.val → Nat.Coprime y.num.val y.den.val →
      x.num.val * y.den.val = y.num.val * x.den.val → x = y := by
    intro x y hx hy hcx hcy hcr
    have ⟨hn, hd⟩ := ss_reduced_nat_eq hx hy hcx hcy hcr
    cases x; cases y
    congr 1 <;> scalar_tac
  have hfin_eq : audit.final_conversion_price = audit.initial_conversion_price :=
    hrat_eq _ _ hf_den hi_den hf_cop hi_cop hflat.symm
  have hblend_cross : audit.blended_conversion_price.num.val * audit.initial_conversion_price.den.val =
      audit.initial_conversion_price.num.val * audit.blended_conversion_price.den.val := by
    have h1 := hbr.1
    have h2 := hbr.2.1
    rw [hfin_eq] at h2
    omega
  have hblend_eq : audit.blended_conversion_price = audit.initial_conversion_price :=
    hrat_eq _ _ hb_den hi_den hb_cop hi_cop hblend_cross
  have hact_cross : audit.active_conversion_price.num.val * audit.initial_conversion_price.den.val =
      audit.initial_conversion_price.num.val * audit.active_conversion_price.den.val := by
    have h1 := hbr.2.2.1
    have h2 := hbr.2.2.2.1
    rw [hfin_eq] at h2
    omega
  have hact_eq : audit.active_conversion_price = audit.initial_conversion_price :=
    hrat_eq _ _ ha_den hi_den ha_cop hi_cop hact_cross
  have hstep_f : audit.sliding_scale_step_up_present = false := by
    cases hs : audit.sliding_scale_step_up_present
    · rfl
    · have hlt := hhw.2.2.mp hs
      rw [hblend_eq] at hlt
      exact absurd hlt (lt_irrefl _)
  have hcf_f : audit.competitive_forestalling_active = false := by
    cases hc : audit.competitive_forestalling_active
    · rfl
    · have ⟨_, hlt⟩ := hcf.1.mp hc
      rw [hact_eq, hfin_eq] at hlt
      exact absurd hlt (lt_irrefl _)
  have hsaved0 : audit.overhang_shares_saved_by_sliding_scale.num.val = 0 := by
    by_contra hne
    have hst := hhw.2.1.mpr (by omega)
    rw [hstep_f] at hst; exact Bool.noConfusion hst
  have hsaved_d1 : audit.overhang_shares_saved_by_sliding_scale.den.val = 1 := by
    simpa [hsaved0, Nat.Coprime] using hs_cop
  have hfi_eq1 : audit.final_to_initial_conversion_ratio.num.val = 1 ∧
      audit.final_to_initial_conversion_ratio.den.val = 1 := by
    have hfi_cross_eq : audit.final_to_initial_conversion_ratio.num.val * 1 =
        1 * audit.final_to_initial_conversion_ratio.den.val := by
      have hspec2 := evaluate_sliding_scale_conversion_spec input blocks
      rw [h, WP.spec_ok] at hspec2
      rcases hspec2 with ⟨_, _, _, hv, _, _, _, _, _, _,
        _, h0, hl, _, _, hi_c, _, _, _, _, _, hf_c,
        _, _, _, _, _, _, _, _, _, _, _, hfi_c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      have h1 : blocks.val[0].block_principal.val * blocks.val[blocks.val.length - 1].block_shares.val =
          blocks.val[blocks.val.length - 1].block_principal.val * blocks.val[0].block_shares.val := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hi_den hf_den)
        calc (blocks.val[0].block_principal.val * blocks.val[blocks.val.length - 1].block_shares.val) *
              (audit.initial_conversion_price.den.val * audit.final_conversion_price.den.val)
            = (blocks.val[0].block_principal.val * audit.initial_conversion_price.den.val) *
              (blocks.val[blocks.val.length - 1].block_shares.val * audit.final_conversion_price.den.val) := by ring
          _ = (audit.initial_conversion_price.num.val * audit.final_conversion_price.den.val) *
              (blocks.val[0].block_shares.val * blocks.val[blocks.val.length - 1].block_shares.val) := by
              rw [← hi_c]; ring
          _ = (audit.final_conversion_price.num.val * audit.initial_conversion_price.den.val) *
              (blocks.val[0].block_shares.val * blocks.val[blocks.val.length - 1].block_shares.val) := by
              rw [hflat]
          _ = (audit.final_conversion_price.num.val * blocks.val[blocks.val.length - 1].block_shares.val) *
              (blocks.val[0].block_shares.val * audit.initial_conversion_price.den.val) := by ring
          _ = (blocks.val[blocks.val.length - 1].block_principal.val * blocks.val[0].block_shares.val) *
              (audit.initial_conversion_price.den.val * audit.final_conversion_price.den.val) := by
              rw [hf_c]; ring
      have hs0_p := (hv.1 0 h0).2
      have hpl_p := (hv.1 (blocks.val.length - 1) hl).1
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hs0_p hpl_p)
      calc (audit.final_to_initial_conversion_ratio.num.val * 1) *
              (blocks.val[0].block_shares.val * blocks.val[blocks.val.length - 1].block_principal.val)
          = audit.final_to_initial_conversion_ratio.num.val *
              (blocks.val[0].block_shares.val * blocks.val[blocks.val.length - 1].block_principal.val) := by ring
        _ = (blocks.val[0].block_principal.val * blocks.val[blocks.val.length - 1].block_shares.val) *
              audit.final_to_initial_conversion_ratio.den.val := hfi_c
        _ = (1 * audit.final_to_initial_conversion_ratio.den.val) *
              (blocks.val[0].block_shares.val * blocks.val[blocks.val.length - 1].block_principal.val) := by
              rw [h1]; ring
    exact ss_reduced_nat_eq hfi_den (by omega) hfi_cop (Nat.coprime_one_right 1) hfi_cross_eq
  have hai_eq1 : audit.active_to_initial_conversion_ratio.num.val = 1 ∧
      audit.active_to_initial_conversion_ratio.den.val = 1 := by
    have h1 := hbr.2.2.2.2.2.1
    have h2 := hbr.2.2.2.2.2.2.1
    rw [hfi_eq1.1, hfi_eq1.2] at h1
    have heq : audit.active_to_initial_conversion_ratio.num.val * 1 =
        1 * audit.active_to_initial_conversion_ratio.den.val := by omega
    exact ss_reduced_nat_eq hai_den (by omega) hai_cop (Nat.coprime_one_right 1) heq
  refine ⟨hstep_f, hcf_f, hsaved0, hsaved_d1, hblend_eq, hact_eq, hfin_eq,
    hai_eq1.1, hai_eq1.2, hfi_eq1.1, hfi_eq1.2, ?_⟩
  intro rp hrp
  have ⟨hlo, hhi⟩ := hbr.2.2.2.2.2.2.2 rp hrp
  rw [hact_eq] at hlo
  rw [hfin_eq] at hhi
  by_cases hfc : audit.fully_converted = true
  · rw [if_pos hfc] at hfc_branch; rw [hfc_branch.2.2.2.2.2.2] at hrp; cases hrp
  · rw [if_neg hfc] at hfc_branch
    rcases hfc_branch with ⟨_, _, _, _, _, rp', hrp', hrp_den, hrp_cop, _⟩
    rw [hrp'] at hrp; injection hrp with hs; subst hs
    exact hrat_eq rp' audit.initial_conversion_price hrp_den hi_den hrp_cop hi_cop (by omega)

/-- Theorem 7: Zero-conversion and full-conversion boundary identities:
    (a) at `already_converted_principal = 0`, `active_block_index = 0`,
        `remaining_principal = total_issue_principal`, `already_converted_shares = 0/1`,
        `remaining_conversion_shares = total_max_conversion_shares/1`,
        `remaining_blended_conversion_price = some blended_conversion_price`,
        and `competitive_forestalling_active = sliding_scale_step_up_present`;
    (b) at `already_converted_principal = total_issue_principal`, `fully_converted = true`,
        `active_block_index = block_count - 1`, `remaining_principal = 0`,
        `remaining_in_active_block = 0`, `already_converted_shares = total_max_conversion_shares/1`,
        `remaining_conversion_shares = 0/1`, `remaining_blended_conversion_price = none`,
        and `competitive_forestalling_active = false`. -/
theorem sliding_scale_zero_and_full_conversion_boundaries
    (input : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock)
    (audit : KernelSlidingScaleAudit)
    (h : evaluate_sliding_scale_conversion input blocks = ok (core.result.Result.Ok audit)) :
    (input.already_converted_principal.val = 0 →
      audit.fully_converted = false ∧
      audit.active_block_index.val = 0 ∧
      audit.remaining_principal.val = audit.total_issue_principal.val ∧
      audit.already_converted_shares.num.val = 0 ∧
      audit.already_converted_shares.den.val = 1 ∧
      audit.remaining_conversion_shares.num.val = audit.total_max_conversion_shares.val ∧
      audit.remaining_conversion_shares.den.val = 1 ∧
      audit.remaining_blended_conversion_price = some audit.blended_conversion_price ∧
      audit.competitive_forestalling_active = audit.sliding_scale_step_up_present) ∧
    (input.already_converted_principal.val = audit.total_issue_principal.val →
      audit.fully_converted = true ∧
      audit.active_block_index.val = audit.block_count.val - 1 ∧
      audit.remaining_principal.val = 0 ∧
      audit.remaining_in_active_block.val = 0 ∧
      audit.already_converted_shares.num.val = audit.total_max_conversion_shares.val ∧
      audit.already_converted_shares.den.val = 1 ∧
      audit.remaining_conversion_shares.num.val = 0 ∧
      audit.remaining_conversion_shares.den.val = 1 ∧
      audit.remaining_blended_conversion_price = none ∧
      audit.competitive_forestalling_active = false) := by
  have hspec := evaluate_sliding_scale_conversion_spec input blocks
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, hpos, _, hv, _, hbc, htp, hrem, hts, _,
    ha, h0, hl, _, _, _, _, _, _, _, _, _,
    hb_den, hb_cop, hb_cross, _, _, _, _, _, _, _, _, _,
    hac_den, hac_cop, hrc_den, hrc_cop, _, _, _, _, _, _, _,
    hfc_iff, hfc_branch, hstep_iff, hcf_iff⟩
  constructor
  · intro hal0
    have htp_pos : 0 < audit.total_issue_principal.val := by
      rw [htp]; exact ssPrincipalSum_pos_of_nonempty hpos hv
    have hfc_f : audit.fully_converted = false := by
      cases hf : audit.fully_converted
      · rfl
      · have := hfc_iff.mp hf; omega
    rw [if_neg (by simp [hfc_f])] at hfc_branch
    rcases hfc_branch with ⟨hle_a, _, hrem_act, hac_eq, hrc_eq, rp, hrp_eq, hrp_den, hrp_cop, hrp_cross⟩
    have ha0 : audit.active_block_index.val = 0 := by
      by_contra hne
      have h1le : 1 ≤ audit.active_block_index.val := by omega
      have hp0_pos := (hv.1 0 h0).1
      have htake1 : ssPrincipalSum (blocks.val.take 1) ≤
          ssPrincipalSum (blocks.val.take audit.active_block_index.val) := by
        have h1 : blocks.val.take audit.active_block_index.val =
            (blocks.val.take audit.active_block_index.val).take 1 ++
            (blocks.val.take audit.active_block_index.val).drop 1 :=
          (List.take_append_drop 1 _).symm
        rw [List.take_take, Nat.min_eq_left h1le] at h1
        conv_rhs => rw [h1]
        rw [ssPrincipalSum_append]; omega
      have htk1_val : ssPrincipalSum (blocks.val.take 1) = (blocks.val[0]'h0).block_principal.val := by
        rw [ssPrincipalSum_take_succ blocks.val 0 h0]; simp [ssPrincipalSum]
      omega
    have hrem_tot : audit.remaining_principal.val = audit.total_issue_principal.val := by omega
    have hac_0 : audit.already_converted_shares.num.val = 0 := by
      have hact_eq0 : blocks.val[audit.active_block_index.val]'ha = blocks.val[0]'h0 := by congr 1
      rw [hact_eq0, ha0, hal0] at hac_eq
      simp only [List.take_zero, ssSharesSum, ssPrincipalSum, Nat.zero_mul, Nat.sub_zero,
        Nat.add_zero] at hac_eq
      have hp0_pos := (hv.1 0 h0).1
      exact (Nat.mul_eq_zero.mp hac_eq).resolve_right (by omega)
    have hac_d1 : audit.already_converted_shares.den.val = 1 := by
      simpa [hac_0, Nat.Coprime] using hac_cop
    have hrc_eq_tot : audit.remaining_conversion_shares.num.val = audit.total_max_conversion_shares.val ∧
        audit.remaining_conversion_shares.den.val = 1 := by
      have hcons := sliding_scale_principal_and_share_conservation input blocks audit h
      have hcr : audit.remaining_conversion_shares.num.val * 1 =
          audit.total_max_conversion_shares.val * audit.remaining_conversion_shares.den.val := by
        have h1 := hcons.2.2.1
        rw [hac_0, hac_d1] at h1
        linarith
      exact ss_reduced_nat_eq hrc_den (by omega) hrc_cop (Nat.coprime_one_right _) hcr
    have hrp_eq_blend : rp = audit.blended_conversion_price := by
      rw [hrem_tot, hrc_eq_tot.1, hrc_eq_tot.2, Nat.mul_one] at hrp_cross
      have hts_pos : 0 < audit.total_max_conversion_shares.val := by
        rw [hts]; exact ssSharesSum_pos_of_nonempty hpos hv
      have ⟨hn, hd⟩ := ss_reduced_nat_eq hrp_den hb_den hrp_cop hb_cop
        (ss_cross_eq hts_pos hrp_cross hb_cross rfl)
      rcases rp with ⟨rn, rd⟩
      cases hbp : audit.blended_conversion_price with
      | mk bn bd =>
        rw [hbp] at hn hd
        congr 1 <;> apply UScalar.eq_of_val_eq <;> assumption
    have hcf_eq_step : audit.competitive_forestalling_active = audit.sliding_scale_step_up_present := by
      apply Bool.eq_iff_iff.mpr
      rw [hcf_iff, hstep_iff, hfc_f]
      have hact_eq0 : blocks.val[audit.active_block_index.val]'ha = blocks.val[0]'h0 := by
        congr 1
      rw [hact_eq0]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    exact ⟨hfc_f, ha0, hrem_tot, hac_0, hac_d1, hrc_eq_tot.1, hrc_eq_tot.2,
      by rw [hrp_eq, hrp_eq_blend], hcf_eq_step⟩
  · intro hal_tot
    have hfc_t : audit.fully_converted = true := hfc_iff.mpr hal_tot
    rw [if_pos hfc_t] at hfc_branch
    rcases hfc_branch with ⟨ha_last, hrem_a0, hac_n, hac_d, hrc_n, hrc_d, hrp_none⟩
    have hcf_f : audit.competitive_forestalling_active = false := by
      cases hc : audit.competitive_forestalling_active
      · rfl
      · have ⟨hf, _⟩ := hcf_iff.mp hc
        rw [hfc_t] at hf; exact Bool.noConfusion hf
    exact ⟨hfc_t, by omega, by omega, hrem_a0, hac_n, hac_d, hrc_n, hrc_d, hrp_none, hcf_f⟩

/-- Theorem 8: Monotonicity in `already_converted_principal`:
    for the same block schedule and opening shares with `c1 <= c2`,
    remaining principal decreases, active block index and active conversion price increase,
    active-to-initial share entitlement decreases, already-converted shares increase,
    remaining conversion shares decrease, `fully_converted` is upward-closed, and
    `competitive_forestalling_active` is downward-closed. -/
theorem sliding_scale_converted_principal_monotonicity
    (in1 in2 : KernelSlidingScaleInput)
    (blocks : Slice KernelConversionBlock)
    (a1 a2 : KernelSlidingScaleAudit)
    (h1 : evaluate_sliding_scale_conversion in1 blocks = ok (core.result.Result.Ok a1))
    (h2 : evaluate_sliding_scale_conversion in2 blocks = ok (core.result.Result.Ok a2))
    (_hopen : in1.opening_common_shares = in2.opening_common_shares)
    (hc_le : in1.already_converted_principal.val ≤ in2.already_converted_principal.val) :
    a2.remaining_principal.val ≤ a1.remaining_principal.val ∧
    a1.active_block_index.val ≤ a2.active_block_index.val ∧
    a1.active_conversion_price.num.val * a2.active_conversion_price.den.val ≤
      a2.active_conversion_price.num.val * a1.active_conversion_price.den.val ∧
    a2.active_to_initial_conversion_ratio.num.val * a1.active_to_initial_conversion_ratio.den.val ≤
      a1.active_to_initial_conversion_ratio.num.val * a2.active_to_initial_conversion_ratio.den.val ∧
    a1.already_converted_shares.num.val * a2.already_converted_shares.den.val ≤
      a2.already_converted_shares.num.val * a1.already_converted_shares.den.val ∧
    a2.remaining_conversion_shares.num.val * a1.remaining_conversion_shares.den.val ≤
      a1.remaining_conversion_shares.num.val * a2.remaining_conversion_shares.den.val ∧
    (a1.fully_converted = true → a2.fully_converted = true) ∧
    (a2.competitive_forestalling_active = true → a1.competitive_forestalling_active = true) := by
  have hs1 := evaluate_sliding_scale_conversion_spec in1 blocks
  have hs2 := evaluate_sliding_scale_conversion_spec in2 blocks
  rw [h1, WP.spec_ok] at hs1
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 with ⟨_, hpos, _, hv, hle1, _, htp1, hrem1, hts1, _,
    ha1, h0, hl, _, _, _, hap1_den, _, hap1_cross, _, _, _,
    _, _, _, _, _, _, hai1_den, _, hai1_cross, _, _, _,
    hac1_den, _, hrc1_den, _, _, _, _, _, _, _, _,
    hfc1_iff, hfc1_br, _, hcf1_iff⟩
  rcases hs2 with ⟨_, _, _, _, hle2, _, htp2, hrem2, hts2, _,
    ha2, _, _, _, _, _, hap2_den, _, hap2_cross, _, _, _,
    _, _, _, _, _, _, hai2_den, _, hai2_cross, _, _, _,
    hac2_den, _, hrc2_den, _, _, _, _, _, _, _, _,
    hfc2_iff, hfc2_br, _, hcf2_iff⟩
  have hrem_le : a2.remaining_principal.val ≤ a1.remaining_principal.val := by omega
  have hfc_mono : a1.fully_converted = true → a2.fully_converted = true := by
    intro hf1
    have heq1 := hfc1_iff.mp hf1
    exact hfc2_iff.mpr (by omega)
  have htake_mono : ∀ {x y : ℕ}, x ≤ y →
      ssPrincipalSum (blocks.val.take x) ≤ ssPrincipalSum (blocks.val.take y) := by
    intro x y hxy
    have h1 : blocks.val.take y = (blocks.val.take y).take x ++ (blocks.val.take y).drop x :=
      (List.take_append_drop x _).symm
    rw [List.take_take, Nat.min_eq_left hxy] at h1
    conv_rhs => rw [h1]
    rw [ssPrincipalSum_append]; omega
  have hidx_le : a1.active_block_index.val ≤ a2.active_block_index.val := by
    by_cases hfc2 : a2.fully_converted = true
    · rw [if_pos hfc2] at hfc2_br; omega
    · rw [if_neg hfc2] at hfc2_br
      have hfc1_f : a1.fully_converted = false := by
        cases h : a1.fully_converted
        · rfl
        · exact absurd (hfc_mono h) hfc2
      rw [if_neg (by simp [hfc1_f])] at hfc1_br
      by_contra hgt
      have hle_step : a2.active_block_index.val + 1 ≤ a1.active_block_index.val := by omega
      have hsum_le := htake_mono hle_step
      omega
  have hprice_le := ssValidBlocks_mono_price hv hidx_le ha2
  set firstB := blocks.val[0]'h0
  set act1 := blocks.val[a1.active_block_index.val]'ha1
  set act2 := blocks.val[a2.active_block_index.val]'ha2
  set lastB := blocks.val[blocks.val.length - 1]'hl
  have hp0_pos := (hv.1 0 h0).1
  have hs0_pos := (hv.1 0 h0).2
  have hpa1_pos := (hv.1 a1.active_block_index.val ha1).1
  have hsa1_pos := (hv.1 a1.active_block_index.val ha1).2
  have hpa2_pos := (hv.1 a2.active_block_index.val ha2).1
  have hsa2_pos := (hv.1 a2.active_block_index.val ha2).2
  have hap_mono :
      a1.active_conversion_price.num.val * a2.active_conversion_price.den.val ≤
        a2.active_conversion_price.num.val * a1.active_conversion_price.den.val := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hsa1_pos hsa2_pos)
    calc (a1.active_conversion_price.num.val * a2.active_conversion_price.den.val) *
            (act1.block_shares.val * act2.block_shares.val)
        = (a1.active_conversion_price.num.val * act1.block_shares.val) *
            (act2.block_shares.val * a2.active_conversion_price.den.val) := by ring
      _ = (act1.block_principal.val * act2.block_shares.val) *
            (a1.active_conversion_price.den.val * a2.active_conversion_price.den.val) := by
            rw [hap1_cross]; ring
      _ ≤ (act2.block_principal.val * act1.block_shares.val) *
            (a1.active_conversion_price.den.val * a2.active_conversion_price.den.val) :=
            Nat.mul_le_mul_right _ hprice_le
      _ = (act2.block_principal.val * a2.active_conversion_price.den.val) *
            (act1.block_shares.val * a1.active_conversion_price.den.val) := by ring
      _ = (a2.active_conversion_price.num.val * a1.active_conversion_price.den.val) *
            (act1.block_shares.val * act2.block_shares.val) := by
            rw [← hap2_cross]; ring
  have hai_mono :
      a2.active_to_initial_conversion_ratio.num.val * a1.active_to_initial_conversion_ratio.den.val ≤
        a1.active_to_initial_conversion_ratio.num.val * a2.active_to_initial_conversion_ratio.den.val := by
    have hpos_m := Nat.mul_pos (Nat.mul_pos hs0_pos hpa2_pos) (Nat.mul_pos hs0_pos hpa1_pos)
    apply Nat.le_of_mul_le_mul_right _ hpos_m
    calc (a2.active_to_initial_conversion_ratio.num.val *
            a1.active_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * act2.block_principal.val) *
            (firstB.block_shares.val * act1.block_principal.val))
        = (a2.active_to_initial_conversion_ratio.num.val *
            (firstB.block_shares.val * act2.block_principal.val)) *
          (firstB.block_shares.val * act1.block_principal.val *
            a1.active_to_initial_conversion_ratio.den.val) := by ring
      _ = (act1.block_principal.val * act2.block_shares.val) *
          (firstB.block_principal.val * firstB.block_shares.val *
            a2.active_to_initial_conversion_ratio.den.val *
            a1.active_to_initial_conversion_ratio.den.val) := by
            rw [hai2_cross]; ring
      _ ≤ (act2.block_principal.val * act1.block_shares.val) *
          (firstB.block_principal.val * firstB.block_shares.val *
            a2.active_to_initial_conversion_ratio.den.val *
            a1.active_to_initial_conversion_ratio.den.val) :=
            Nat.mul_le_mul_right _ hprice_le
      _ = ((firstB.block_principal.val * act1.block_shares.val) *
            a1.active_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * act2.block_principal.val) *
            a2.active_to_initial_conversion_ratio.den.val) := by ring
      _ = (a1.active_to_initial_conversion_ratio.num.val *
            a2.active_to_initial_conversion_ratio.den.val) *
          ((firstB.block_shares.val * act2.block_principal.val) *
            (firstB.block_shares.val * act1.block_principal.val)) := by
            rw [← hai1_cross]; ring
  have hsh_take_mono : ∀ {x y : ℕ}, x ≤ y →
      ssSharesSum (blocks.val.take x) ≤ ssSharesSum (blocks.val.take y) := by
    intro x y hxy
    have h1 : blocks.val.take y = (blocks.val.take y).take x ++ (blocks.val.take y).drop x :=
      (List.take_append_drop x _).symm
    rw [List.take_take, Nat.min_eq_left hxy] at h1
    conv_rhs => rw [h1]
    rw [ssSharesSum_append]; omega
  have hac_mono :
      a1.already_converted_shares.num.val * a2.already_converted_shares.den.val ≤
        a2.already_converted_shares.num.val * a1.already_converted_shares.den.val := by
    by_cases hfc2 : a2.fully_converted = true
    · rw [if_pos hfc2] at hfc2_br
      have hcons1 := sliding_scale_principal_and_share_conservation in1 blocks a1 h1
      rw [hfc2_br.2.2.1, hfc2_br.2.2.2.1, Nat.mul_one]
      have htot_eq : a1.total_max_conversion_shares.val = a2.total_max_conversion_shares.val := by
        omega
      have h1_le : a1.already_converted_shares.num.val * a1.remaining_conversion_shares.den.val ≤
          a1.total_max_conversion_shares.val *
            (a1.already_converted_shares.den.val * a1.remaining_conversion_shares.den.val) := by
        omega
      rw [← htot_eq]
      apply Nat.le_of_mul_le_mul_right _ hrc1_den
      calc a1.already_converted_shares.num.val * a1.remaining_conversion_shares.den.val
          ≤ a1.total_max_conversion_shares.val *
              (a1.already_converted_shares.den.val * a1.remaining_conversion_shares.den.val) := h1_le
        _ = (a1.total_max_conversion_shares.val * a1.already_converted_shares.den.val) *
              a1.remaining_conversion_shares.den.val := by ring
    · rw [if_neg hfc2] at hfc2_br
      have hfc1_f : a1.fully_converted = false := by
        cases h : a1.fully_converted
        · rfl
        · exact absurd (hfc_mono h) hfc2
      rw [if_neg (by simp [hfc1_f])] at hfc1_br
      rcases hfc1_br with ⟨hle1_a, hlt1_a, _, hac1_eq, _, _⟩
      rcases hfc2_br with ⟨hle2_a, _, _, hac2_eq, _, _⟩
      by_cases hsame : a1.active_block_index.val = a2.active_block_index.val
      · have hact_eq : act1 = act2 := by
          show blocks.val[a1.active_block_index.val]'ha1 = blocks.val[a2.active_block_index.val]'ha2
          congr 1
        apply Nat.le_of_mul_le_mul_right _ hpa1_pos
        calc (a1.already_converted_shares.num.val * a2.already_converted_shares.den.val) *
                act1.block_principal.val
            = (a1.already_converted_shares.num.val * act1.block_principal.val) *
                a2.already_converted_shares.den.val := by ring
          _ = (ssSharesSum (blocks.val.take a1.active_block_index.val) * act1.block_principal.val +
                (in1.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take a1.active_block_index.val)) * act1.block_shares.val) *
                (a1.already_converted_shares.den.val * a2.already_converted_shares.den.val) := by
                rw [hac1_eq]; ring
          _ ≤ (ssSharesSum (blocks.val.take a2.active_block_index.val) * act2.block_principal.val +
                (in2.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take a2.active_block_index.val)) * act2.block_shares.val) *
                (a1.already_converted_shares.den.val * a2.already_converted_shares.den.val) := by
                rw [hsame, hact_eq]
                exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
                  (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hc_le _)) _)
          _ = ((ssSharesSum (blocks.val.take a2.active_block_index.val) * act2.block_principal.val +
                (in2.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take a2.active_block_index.val)) * act2.block_shares.val) *
                a2.already_converted_shares.den.val) * a1.already_converted_shares.den.val := by ring
          _ = (a2.already_converted_shares.num.val * act2.block_principal.val) *
                a1.already_converted_shares.den.val := by
                rw [← hac2_eq]
          _ = (a2.already_converted_shares.num.val * a1.already_converted_shares.den.val) *
                act1.block_principal.val := by
                rw [hact_eq]; ring
      · have hlt_idx : a1.active_block_index.val + 1 ≤ a2.active_block_index.val := by omega
        have hrem1_lt : in1.already_converted_principal.val -
            ssPrincipalSum (blocks.val.take a1.active_block_index.val) ≤ act1.block_principal.val := by
          have htk := ssPrincipalSum_take_succ blocks.val a1.active_block_index.val ha1
          change ssPrincipalSum (blocks.val.take (a1.active_block_index.val + 1)) =
            ssPrincipalSum (blocks.val.take a1.active_block_index.val) + act1.block_principal.val at htk
          omega
        have hstep_sh : ssSharesSum (blocks.val.take a1.active_block_index.val) +
            act1.block_shares.val ≤ ssSharesSum (blocks.val.take a2.active_block_index.val) := by
          rw [← ssSharesSum_take_succ blocks.val a1.active_block_index.val ha1]
          exact hsh_take_mono hlt_idx
        apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hpa1_pos hpa2_pos)
        calc (a1.already_converted_shares.num.val * a2.already_converted_shares.den.val) *
                (act1.block_principal.val * act2.block_principal.val)
            = (a1.already_converted_shares.num.val * act1.block_principal.val) *
                (act2.block_principal.val * a2.already_converted_shares.den.val) := by ring
          _ = (ssSharesSum (blocks.val.take a1.active_block_index.val) * act1.block_principal.val +
                (in1.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take a1.active_block_index.val)) * act1.block_shares.val) *
                (act2.block_principal.val * a1.already_converted_shares.den.val *
                  a2.already_converted_shares.den.val) := by
                rw [hac1_eq]; ring
          _ ≤ (ssSharesSum (blocks.val.take a1.active_block_index.val) * act1.block_principal.val +
                act1.block_principal.val * act1.block_shares.val) *
                (act2.block_principal.val * a1.already_converted_shares.den.val *
                  a2.already_converted_shares.den.val) :=
                Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrem1_lt) _)
          _ = (ssSharesSum (blocks.val.take a1.active_block_index.val) + act1.block_shares.val) *
                (act1.block_principal.val * act2.block_principal.val *
                  a1.already_converted_shares.den.val * a2.already_converted_shares.den.val) := by ring
          _ ≤ ssSharesSum (blocks.val.take a2.active_block_index.val) *
                (act1.block_principal.val * act2.block_principal.val *
                  a1.already_converted_shares.den.val * a2.already_converted_shares.den.val) :=
                Nat.mul_le_mul_right _ hstep_sh
          _ ≤ (ssSharesSum (blocks.val.take a2.active_block_index.val) * act2.block_principal.val +
                (in2.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take a2.active_block_index.val)) * act2.block_shares.val) *
                (act1.block_principal.val * a1.already_converted_shares.den.val *
                  a2.already_converted_shares.den.val) := by
                have : ssSharesSum (blocks.val.take a2.active_block_index.val) *
                    (act1.block_principal.val * act2.block_principal.val *
                      a1.already_converted_shares.den.val * a2.already_converted_shares.den.val) =
                    (ssSharesSum (blocks.val.take a2.active_block_index.val) *
                      act2.block_principal.val) *
                    (act1.block_principal.val * a1.already_converted_shares.den.val *
                      a2.already_converted_shares.den.val) := by ring
                rw [this]
                exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          _ = ((ssSharesSum (blocks.val.take a2.active_block_index.val) * act2.block_principal.val +
                (in2.already_converted_principal.val -
                  ssPrincipalSum (blocks.val.take a2.active_block_index.val)) * act2.block_shares.val) *
                a2.already_converted_shares.den.val) *
                (act1.block_principal.val * a1.already_converted_shares.den.val) := by ring
          _ = (a2.already_converted_shares.num.val * act2.block_principal.val) *
                (act1.block_principal.val * a1.already_converted_shares.den.val) := by
                rw [← hac2_eq]
          _ = (a2.already_converted_shares.num.val * a1.already_converted_shares.den.val) *
                (act1.block_principal.val * act2.block_principal.val) := by ring
  have hrc_mono :
      a2.remaining_conversion_shares.num.val * a1.remaining_conversion_shares.den.val ≤
        a1.remaining_conversion_shares.num.val * a2.remaining_conversion_shares.den.val := by
    have hc1 := (sliding_scale_principal_and_share_conservation in1 blocks a1 h1).2.2.1
    have hc2 := (sliding_scale_principal_and_share_conservation in2 blocks a2 h2).2.2.1
    have htot_eq : a1.total_max_conversion_shares.val = a2.total_max_conversion_shares.val := by omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hac1_den hac2_den)
    have h1_scaled :
        (a1.already_converted_shares.num.val * a2.already_converted_shares.den.val) *
          (a1.remaining_conversion_shares.den.val * a2.remaining_conversion_shares.den.val) +
        (a1.remaining_conversion_shares.num.val * a2.remaining_conversion_shares.den.val) *
          (a1.already_converted_shares.den.val * a2.already_converted_shares.den.val) =
        a1.total_max_conversion_shares.val *
          (a1.already_converted_shares.den.val * a2.already_converted_shares.den.val *
            a1.remaining_conversion_shares.den.val * a2.remaining_conversion_shares.den.val) := by
      calc _ = (a1.already_converted_shares.num.val * a1.remaining_conversion_shares.den.val +
                  a1.remaining_conversion_shares.num.val * a1.already_converted_shares.den.val) *
                (a2.already_converted_shares.den.val * a2.remaining_conversion_shares.den.val) := by ring
        _ = _ := by rw [hc1]; ring
    have h2_scaled :
        (a2.already_converted_shares.num.val * a1.already_converted_shares.den.val) *
          (a1.remaining_conversion_shares.den.val * a2.remaining_conversion_shares.den.val) +
        (a2.remaining_conversion_shares.num.val * a1.remaining_conversion_shares.den.val) *
          (a1.already_converted_shares.den.val * a2.already_converted_shares.den.val) =
        a1.total_max_conversion_shares.val *
          (a1.already_converted_shares.den.val * a2.already_converted_shares.den.val *
            a1.remaining_conversion_shares.den.val * a2.remaining_conversion_shares.den.val) := by
      calc _ = (a2.already_converted_shares.num.val * a2.remaining_conversion_shares.den.val +
                  a2.remaining_conversion_shares.num.val * a2.already_converted_shares.den.val) *
                (a1.already_converted_shares.den.val * a1.remaining_conversion_shares.den.val) := by ring
        _ = _ := by rw [hc2, ← htot_eq]; ring
    have hac_scaled :
        (a1.already_converted_shares.num.val * a2.already_converted_shares.den.val) *
          (a1.remaining_conversion_shares.den.val * a2.remaining_conversion_shares.den.val) ≤
        (a2.already_converted_shares.num.val * a1.already_converted_shares.den.val) *
          (a1.remaining_conversion_shares.den.val * a2.remaining_conversion_shares.den.val) :=
      Nat.mul_le_mul_right _ hac_mono
    omega
  have hcf_mono : a2.competitive_forestalling_active = true →
      a1.competitive_forestalling_active = true := by
    intro hcf2
    have ⟨hfc2_f, hlt2⟩ := hcf2_iff.mp hcf2
    have hfc1_f : a1.fully_converted = false := by
      cases h : a1.fully_converted
      · rfl
      · have := hfc_mono h; rw [hfc2_f] at this; exact Bool.noConfusion this
    apply hcf1_iff.mpr
    refine ⟨hfc1_f, ?_⟩
    apply Nat.lt_of_mul_lt_mul_right (a := act2.block_principal.val * act2.block_shares.val)
    calc (act1.block_principal.val * lastB.block_shares.val) *
            (act2.block_principal.val * act2.block_shares.val)
        = (act1.block_principal.val * act2.block_shares.val) *
            (act2.block_principal.val * lastB.block_shares.val) := by ring
      _ < (act2.block_principal.val * act1.block_shares.val) *
            (lastB.block_principal.val * act2.block_shares.val) := by
            calc (act1.block_principal.val * act2.block_shares.val) *
                    (act2.block_principal.val * lastB.block_shares.val)
                ≤ (act2.block_principal.val * act1.block_shares.val) *
                    (act2.block_principal.val * lastB.block_shares.val) :=
                  Nat.mul_le_mul_right _ hprice_le
              _ < (act2.block_principal.val * act1.block_shares.val) *
                    (lastB.block_principal.val * act2.block_shares.val) :=
                  Nat.mul_lt_mul_of_pos_left hlt2 (Nat.mul_pos hpa2_pos hsa1_pos)
      _ = (lastB.block_principal.val * act1.block_shares.val) *
            (act2.block_principal.val * act2.block_shares.val) := by ring
  exact ⟨hrem_le, hidx_le, hap_mono, hai_mono, hac_mono, hrc_mono, hfc_mono, hcf_mono⟩

end SecurityAnalysis
