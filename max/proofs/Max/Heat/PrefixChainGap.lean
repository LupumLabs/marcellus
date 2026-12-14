import Max.Heat.HarmonicLiftOneLie
import Max.Heat.HarmonicLiftThreeSurvivors
import Max.Heat.PrefixChain

/-! # Unbounded loss from confirming the innermost prefix

Give one leaf extra weight in a full one-lie game. A plan can only
confirm that leaf. Instead ask for the child toward it, then for
the other child on rejection. Accepting that second child charges
the extra probe to the distinguished leaf. Two rejections leave
every other candidate truthful.

At height n ≥ 2 with m ≥ n extra copies of the leaf the exact
price is m+n+3. Plans pay m+n+e, where e is the least natural number
with e(e-1)/2 ≥ n. Every nonnegative integer occurs as the gap.
-/

namespace Max.PrefixChain

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open TreeLies
open scoped Classical

set_option autoImplicit false

variable {n h m k a : ℕ} {z p r : Word} {w : Word → ℕ}

private theorem truthful (len : z.length = n) (outer : r.length + a = n)
    (mass : w z ≤ m ∨ (w z ≤ m+1 ∧ r <+: z))
    (cap : ∀ x ≠ z, w x ≤ 1)
    (live : ∀ x ≠ z, 0 < w x → x ∈ extensions r a) : Wins cut (m+a) 0 w := by
  induction m generalizing w with
  | zero =>
    rw [Nat.zero_add]
    apply HarmonicLiftOneLie.clean (prefix_selects n) outer
    · intro x
      by_cases eq : x = z
      · subst x; rcases mass with _ | ⟨_, _⟩ <;> omega
      exact cap x eq
    intro x hx
    by_cases eq : x = z
    · subst x
      obtain ⟨u, hu⟩ := (mass.resolve_left (by omega)).2
      have size := congrArg List.length hu
      rw [List.length_append] at size
      exact ⟨u, by omega, hu.symm⟩
    exact live x eq hx
  | succ m ih =>
    rw [Nat.succ_add]
    apply step z
    intro b
    have sub : update cut w z b ≤ w := update_le _ _
    by_cases yes : b
    · have unique (x) (hx : 0 < update cut w z b x) : x = z := by
        by_contra ne
        obtain ⟨u, hu, rfl⟩ := live x ne (hx.trans_le (sub x))
        have miss : ¬cut z (r ++ u) := fun h =>
          ne (h.eq_of_length (by simp [hu, outer, len])).symm
        have := cap _ ne
        rw [update, if_neg (fun eq => miss (eq.mpr yes))] at hx
        omega
      exact done fun x hx y hy => (unique x hx).trans (unique y hy).symm
    apply ih _ (fun x ne => (sub x).trans (cap x ne))
      (fun x ne hx => live x ne (hx.trans_le (sub x)))
    rw [update, if_neg (show cut z z ≠ b from fun eq => yes (eq.mp List.prefix_rfl))]
    rcases mass with small | ⟨small, hit⟩
    · exact .inl (by omega)
    exact .inr ⟨by omega, hit⟩

private theorem sibling (p z : Word) : ∃ b : Bool, ¬cut (p ++ [!b]) z := by
  by_cases hit : cut (p ++ [true]) z
  · obtain ⟨u, rfl⟩ := hit
    exact ⟨true, by simp [cut, List.IsPrefix]⟩
  exact ⟨false, hit⟩

private theorem child (b : Bool) (x : Word) (hx : x ∈ extensions p (h+1)) :
    (cut (p ++ [b]) x ∧ ¬cut (p ++ [!b]) x) ∨
    (cut (p ++ [!b]) x ∧ ¬cut (p ++ [b]) x) := by
  obtain ⟨u, hu, rfl⟩ := hx
  cases u with
  | nil => simp at hu
  | cons c u => cases b <;> cases c <;> simp [cut, List.IsPrefix]

private theorem extend {x : Word} (outer : r.length + a = n) (inner : p.length + h = n)
    (hx : x ∈ extensions r a) (hit : cut p x) : x ∈ extensions p h := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv⟩ := hit
  have size := congrArg List.length hv
  simp only [List.length_append] at size
  exact ⟨v, by omega, hv.symm⟩

private theorem last (len : z.length = n) (outer : r.length + a = n) (small : a ≤ 1)
    (mass : w z ≤ m) (cap : ∀ x ≠ z, w x ≤ 2)
    (live : ∀ x ≠ z, 0 < w x → x ∈ extensions r a) :
    Wins cut (m+a+2) 0 w := by
  induction m generalizing w with
  | zero =>
    have win := HarmonicLiftOneLie.decreasing (prefix_selects n) outer
      (e := 2) (by simpa [capacity] using small)
      (w := w) (fun x => by
        by_cases eq : x = z
        · subst x; omega
        exact cap x eq) (fun x hx => live x (by rintro rfl; omega) hx)
    exact win.pad (by omega)
  | succ m ih =>
    apply step z
    intro b
    have sub : update cut w z b ≤ w := update_le _ _
    have stay := fun x ne hx => live x ne (lt_of_lt_of_le hx (sub x))
    by_cases yes : b
    · apply Wins.pad (k := m+1+a) _ (by omega)
      apply truthful len outer (.inl ((sub z).trans mass)) _ stay
      intro x ne
      by_cases pos : 0 < w x
      · obtain ⟨u, hu, rfl⟩ := live x ne pos
        have miss : ¬cut z (r ++ u) := fun h =>
          ne (h.eq_of_length (by simp [hu, outer, len])).symm
        have := cap _ ne
        rw [update, if_neg (fun eq => miss (eq.mpr yes))]
        omega
      exact (sub x).trans (le_trans (le_of_not_gt pos) (Nat.zero_le _))
    rw [Nat.succ_add]
    apply ih _ (fun x ne => (sub x).trans (cap x ne)) stay
    simp [update, cut, yes]
    omega

/-- A leaf in both blocks needs no reserve. Outside, reserve one
probe plus the difference between the two heights. -/
theorem one_exception (len : z.length = n) (outer : r.length + a = n)
    (inner : p.length + h = n) (order : h ≤ a) (close : a ≤ h+1) (room : h+2 ≤ m)
    (mass : w z ≤ m) (place : (r <+: z ∧ p <+: z) ∨ w z + a + 1 ≤ m+h)
    (cap : ∀ x ≠ z, w x ≤ 2)
    (live : ∀ x ≠ z, 0 < w x → x ∈ extensions r a)
    (heavy : ∀ x ≠ z, 1 < w x → x ∈ extensions p h) :
    Wins cut (m+h+1) 0 w := by
  induction h generalizing m w a r p with
  | zero =>
    rcases place with ⟨inside, hit⟩ | slack
    · apply Wins.pad (k := m-1+a) _ (by omega)
      apply truthful len outer (.inr ⟨by omega, inside⟩) _ live
      intro x ne
      by_contra! high
      obtain ⟨u, hu, rfl⟩ := heavy x ne high
      rw [List.length_eq_zero_iff.mp hu, List.append_nil] at ne
      exact ne (hit.eq_of_length (by omega))
    exact (last len outer close le_rfl cap live).pad (by omega)
  | succ h ih =>
    obtain ⟨b, miss⟩ := sibling p z
    have size (d : Bool) : (p ++ [d]).length + h = n := by simp; omega
    have toward (hit : p <+: z) : cut (p ++ [b]) z := by
      obtain ⟨u, hu⟩ := hit
      have eq := congrArg List.length hu
      rw [List.length_append] at eq
      exact ((child b z (p := p) (h := h) ⟨u, by omega, hu.symm⟩).resolve_right
        fun c => miss c.1).1
    apply step (p ++ [b])
    intro ans
    have sub : update cut w (p ++ [b]) ans ≤ w := update_le _ _
    by_cases yes : ans
    · refine ih inner (size b) (by omega) le_rfl (show h+2 ≤ m by omega) ((sub z).trans mass)
        ?_ (fun x ne => (sub x).trans (cap x ne)) ?_ ?_
      · by_cases hit : cut (p ++ [b]) z
        · exact .inl ⟨(List.prefix_append ..).trans hit, hit⟩
        right
        have slack := place.resolve_left fun c => hit (toward c.2)
        rw [update, if_neg (fun eq => hit (eq.mpr yes))]
        omega
      · intro x ne hx
        by_cases hit : cut (p ++ [b]) x
        · exact extend outer inner (live x ne (hx.trans_le (sub x)))
            ((List.prefix_append ..).trans hit)
        rw [update, if_neg (fun eq => hit (eq.mpr yes))] at hx
        exact heavy x ne (by omega)
      intro x ne hx
      apply extend outer (size b) (live x ne ((by omega : 0 < _) |>.trans_le (sub x)))
      by_contra hit
      have := cap x ne
      rw [update, if_neg (fun eq => hit (eq.mpr yes))] at hx
      omega
    apply step (p ++ [!b])
    intro ans'
    let v := update cut (update cut w (p ++ [b]) ans) (p ++ [!b]) ans'
    change Wins cut (m+h) 0 v
    have second : v ≤ update cut w (p ++ [b]) ans := update_le _ _
    have both := second.trans sub
    have right (x) (ne : x ≠ z) (hx : 1 < update cut w (p ++ [b]) ans x) :
        cut (p ++ [!b]) x := by
      rcases child b x (heavy x ne (hx.trans_le (sub x))) with ⟨hit, _⟩ | ⟨hit, _⟩
      · have := cap x ne
        rw [update, if_neg (fun eq => yes (eq.mp hit))] at hx
        omega
      exact hit
    have first : update cut w (p ++ [b]) ans z ≤ m-1 ∧
        (r <+: z ∨ update cut w (p ++ [b]) ans z + a + 1 ≤ m + (h+1)) := by
      rcases place with ⟨inside, hit⟩ | slack
      · rw [update, if_neg (fun eq => yes (eq.mp (toward hit)))]
        exact ⟨by omega, .inl inside⟩
      have bound : update cut w (p ++ [b]) ans z ≤ w z := sub z
      exact ⟨by omega, .inr (by omega)⟩
    by_cases accept : ans'
    · have smaller : v z ≤ m-2 := by
        unfold v
        rw [update, if_neg (fun eq => miss (eq.mpr accept))]
        exact Nat.sub_le_sub_right first.1 _
      have kept (x) (ne : x ≠ z) (hx : 0 < v x) : x ∈ extensions (p ++ [!b]) h := by
        apply extend outer (size _) (live x ne (hx.trans_le (both x)))
        by_contra out
        unfold v at hx
        rw [update, if_neg (fun eq => out (eq.mpr accept))] at hx
        exact out (right x ne (by omega))
      exact (ih (size _) (size _) le_rfl (by omega) (show h+2 ≤ m-1 by omega)
        (by omega : v z ≤ m-1) (.inr (by omega))
        (fun x ne => (both x).trans (cap x ne)) kept
        (fun x ne hx => kept x ne (by omega))).pad (by omega)
    have cost : v z ≤ m+h-a ∨ (v z ≤ m+h-a+1 ∧ r <+: z) := by
      have bound : v z ≤ update cut w (p ++ [b]) ans z := second z
      rcases first with ⟨low, inside | slack⟩
      · exact .inr ⟨by omega, inside⟩
      exact .inl (by omega)
    apply Wins.pad (k := m+h-a+a) _ (by omega)
    apply truthful len outer cost _
      (fun x ne hx => live x ne (hx.trans_le (both x)))
    intro x ne
    by_contra! high
    have hit := right x ne (high.trans_le (second x))
    have upper : update cut w (p ++ [b]) ans x ≤ 2 := (sub x).trans (cap x ne)
    unfold v at high
    rw [update, if_neg (fun eq => accept (eq.mp hit))] at high
    omega

private theorem single (n : ℕ) : Plan [n] n := by
  induction n with
  | zero => exact .stop (by simp)
  | succ n ih => exact .split ih ih

private theorem pair (le : h ≤ n) (size : n+1 ≤ k) (room : n ≤ capacity (k-h)) :
    Plan [h,n] k := by
  induction k generalizing h n with
  | zero => omega
  | succ k ih =>
    cases h with
    | zero => exact .confirm ((single n).pad (by omega)) (.stop (by simp))
    | succ h =>
      rw [Nat.succ_sub_succ_eq_sub] at room
      by_cases equal : n = k
      · subst k
        have eq : n-h = (n-(h+1))+1 := by omega
        rw [eq, capacity] at room
        have strict : h+1 < n := by
          by_contra! low
          rw [show n-(h+1) = 0 by omega, capacity] at room
          omega
        exact .confirm (single n) (ih le_rfl strict (by omega))
      exact .split (ih (by omega) (by omega) room) (ih (by omega) (by omega) (le.trans room))

private theorem leaf_single (n m : ℕ) : Plan (List.replicate m 0 ++ [n]) (m+n) := by
  induction m with
  | zero => simpa using single n
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, Nat.succ_add]
    apply Plan.confirm ih
    rw [← List.cons_append, List.dropLast_append_of_ne_nil (by simp : [n] ≠ [])]
    exact .stop (by simp [List.mem_replicate])

/-- Every extra copy of the leaf costs exactly one question in a plan. -/
theorem leaf_pair_iff (pos : 0 < n) :
    Plan (List.replicate m 0 ++ [n,n]) k ↔ n ≤ capacity (k-m-n) := by
  induction m generalizing k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero]
    constructor
    · intro plan
      have win := Plan.game (n := n) (t := 1) plan
      have bound := (HarmonicLiftOneLie.exact_budget (prefix_represented n)
        (prefix_selects n) k 0).mp win
      rw [Nat.sub_zero, ← twice_capacity] at bound
      omega
    intro room
    refine pair le_rfl ?_ room
    by_contra! low
    rw [show k-n = 0 by omega, capacity] at room
    omega
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    constructor
    · intro plan
      cases plan with
      | stop zero => exact (pos.ne' (zero n (by simp))).elim
      | confirm no _ => simpa only [Nat.succ_sub_succ_eq_sub] using ih.mp no
    intro room
    have size : m+n+2 ≤ k := by
      by_contra! low
      rw [show k-(m+1)-n = 0 by omega, capacity] at room
      omega
    obtain _ | k := k
    · omega
    rw [Nat.succ_sub_succ_eq_sub] at room
    have enough : m+n+2 ≤ k := by
      by_contra! low
      rw [show k-m-n = 1 by omega, capacity, capacity] at room
      omega
    apply Plan.confirm (ih.mpr room)
    rw [← List.cons_append, List.dropLast_append_of_ne_nil (by simp : [n,n] ≠ [])]
    exact (leaf_single n (m+2)).pad (by omega)

/-- A single leaf over the two root layers. -/
def spike (z : Word) (m : ℕ) := List.replicate m z ++ [[], []]

theorem spike_nested (len : z.length = n) : Nested n (spike z m) := by
  simp [Nested, spike, List.pairwise_append, List.pairwise_replicate,
    List.mem_replicate]
  rintro x (⟨_, rfl⟩ | rfl)
  · exact len.le
  exact Nat.zero_le _

theorem spike_heights (len : z.length = n) :
    heights n (spike z m) = List.replicate m 0 ++ [n,n] := by
  simp [spike, heights, len]

theorem spike_weight (len : z.length = n) (x : Word) :
    weight n (spike z m) x = if x.length = n then if x = z then m+2 else 2 else 0 := by
  by_cases lx : x.length = n
  · have leaf : z <+: x ↔ x = z :=
      ⟨fun h => (h.eq_of_length (len.trans lx.symm)).symm, by rintro rfl; exact List.prefix_rfl⟩
    simp only [spike, weight, lx, ↓reduceIte]
    induction m with
    | zero => simp [hits]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, hits, ih]
      simp only [leaf]
      split <;> omega
  simp [weight, lx]

/-- Accept the same leaf m times from the uniform (m+1)-lie game. -/
theorem spike_reachable (len : z.length = n) :
    (fun w => update cut w z True)^[m] (initial {x : Word | x.length = n} (m+1)) =
      weight n (spike z m) := by
  funext x
  have repeat_test (u : Word → ℕ) (i : ℕ) :
      (fun v => update cut v z True)^[i] u x = if z <+: x then u x else u x - i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', update, ih]
      by_cases hit : z <+: x <;> simp [cut, hit]
      omega
  rw [repeat_test, spike_weight len]
  by_cases lx : x.length = n
  · have leaf : z <+: x ↔ x = z :=
      ⟨fun h => (h.eq_of_length (len.trans lx.symm)).symm, by rintro rfl; exact List.prefix_rfl⟩
    simp [initial, lx, leaf]
    split <;> omega
  simp [initial, lx]

theorem spike_wins (len : z.length = n) (room : n ≤ m) :
    Wins cut (m+n+3) 0 (weight n (spike z m)) := by
  have live (x) (hx : 0 < weight n (spike z m) x) : x ∈ extensions [] n := by
    rw [extensions_nil]
    by_contra out
    simp [weight, show x.length ≠ n from out] at hx
  rw [show m+n+3 = m+2+n+1 by omega]
  refine one_exception len (r := []) (p := []) (a := n) (by simp) (by simp) le_rfl (by omega)
    (show n+2 ≤ m+2 by omega) ?_ (.inl ⟨List.nil_prefix, List.nil_prefix⟩) ?_ ?_ ?_
  · simp [spike_weight len, len]
  · intro x ne
    rw [spike_weight len]
    simp [ne]
    split <;> decide
  · exact fun x _ hx => live x hx
  exact fun x _ hx => live x (by omega)

/-- A probe splitting the one-lie block misses the exterior point.
At height one the three survivors force the full sum minus one. -/
theorem outsider_lower {A Q : Type*} {ask : Q → A → Prop} {v : A → ℕ} {s : Set A}
    {y : A} (tree : BatchedProbes.Tree ask h s) (pos : 0 < h)
    (fresh : ∀ x ∈ s, 1 < v x) (out : y ∉ s)
    (apart : ∀ q, ask q y → (∃ x ∈ s, ask q x) → ∀ x ∈ s, ask q x)
    (win : Wins ask k 0 v) : h + v y + 2 ≤ k := by
  induction k generalizing h s v with
  | zero =>
    have := (weighted tree fresh win).1
    omega
  | succ k ih =>
    rcases win with stop | ⟨q, _, more⟩
    · have := (weighted tree fresh (k := 0) stop).1
      omega
    by_cases endgame : h = 1
    · subst h
      by_cases live : 0 < v y
      · obtain ⟨l, r, ls, rs, dis, tl, tr, _⟩ := tree
        obtain ⟨a, ha⟩ := nonempty tl
        obtain ⟨b, hb⟩ := nonempty tr
        have pa := fresh a (ls ha)
        have pb := fresh b (rs hb)
        have bound := HarmonicLiftThreeSurvivors.three_necessary (x := a) (y := b) (z := y)
          (fun eq => Set.disjoint_left.mp dis ha (eq.symm ▸ hb))
          (fun eq => out (eq ▸ ls ha)) (fun eq => out (eq ▸ rs hb))
          (by omega) (by omega) live (step q more)
        omega
      have bound := (weighted tree fresh (step q more)).2
      rw [Nat.add_sub_cancel] at bound
      by_contra! low
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [capacity] at bound
    rcases query tree q with ⟨u, us, tu, b, same⟩ |
      ⟨j, rfl, u, t, us, ts, _, tu, _, miss, x, hx, hit⟩
    · have next := ih tu pos (fun x hx => by
        rw [update, if_pos (same x hx)]
        exact fresh x (us hx)) (fun hy => out (us hy))
        (fun p yes ex x hx => apart p yes (ex.imp fun _ a => ⟨us a.1, a.2⟩) x (us hx)) (more b)
      rw [update] at next
      split at next <;> omega
    obtain ⟨a, ha⟩ := nonempty tu
    have no : ¬ask q y := fun yes => miss a ha (apart q yes ⟨x, ts hx, hit⟩ a (us ha))
    have next := ih tu (by omega) (fun b hb => by
      simpa [update, miss b hb] using fresh b (us hb)) (fun hy => out (us hy))
      (fun p yes ex b hb => apart p yes (ex.imp fun _ c => ⟨us c.1, c.2⟩) b (us hb))
      (more False)
    simp [update, no] at next
    omega

/-- The opposite half supplies the matching lower bound. -/
theorem spike_lower (len : z.length = n) (two : 2 ≤ n)
    (win : Wins cut k 0 (weight n (spike z m))) : m+n+3 ≤ k := by
  cases z with
  | nil => simp at len; omega
  | cons b z =>
    have fit : [!b].length + (n-1) = n := by simp; omega
    have tree := HarmonicLiftBatches.tree [!b] (n-1) (ask := cut)
      (by rw [fit]; exact prefix_represented n)
    have out : b :: z ∉ extensions [!b] (n-1) := by
      rintro ⟨u, _, eq⟩
      cases b <;> simp at eq
    have fresh (x) (hx : x ∈ extensions [!b] (n-1)) : 1 < weight n (spike (b :: z) m) x := by
      have ne : x ≠ b :: z := fun eq => out (eq ▸ hx)
      obtain ⟨u, hu, rfl⟩ := hx
      rw [spike_weight len, if_pos (by simp [hu]; omega), if_neg ne]
      decide
    have bound := outsider_lower tree (by omega) fresh out (by
      rintro (_ | ⟨c,q⟩) hit ⟨x, ⟨u, _, rfl⟩, other⟩ a _
      · exact List.nil_prefix
      cases b <;> simp [cut] at hit other <;> simp_all) win
    rw [spike_weight len, if_pos len, if_pos rfl] at bound
    omega

theorem spike_iff (len : z.length = n) (two : 2 ≤ n) (room : n ≤ m) (u : ℕ) :
    Wins cut k u (weight n (spike z m)) ↔ m+n+3+u ≤ k :=
  (spike_wins len room).price (fun win => by have := spike_lower len two win; omega) k u

/-- Every additive loss occurs exactly, at a triangular height. -/
theorem exact_gap (d : ℕ) :
    ∃ (n k : ℕ) (z : Word), z.length = n ∧ Nested n (spike z n) ∧
      (∀ l, Wins cut l 0 (weight n (spike z n)) ↔ k ≤ l) ∧
      (∀ l, Plan (heights n (spike z n)) l ↔ k+d ≤ l) := by
  let n := capacity (d+3)
  let z : Word := List.replicate n false
  have len : z.length = n := List.length_replicate
  have size : n = capacity (d+2) + (d+2) := rfl
  have two : 2 ≤ n := by omega
  refine ⟨n, n+n+3, z, len, spike_nested len, fun _ => spike_iff len two le_rfl 0, ?_⟩
  intro l
  rw [spike_heights len]
  have iff := fun k => leaf_pair_iff (k := k) (m := n) (n := n) (by omega)
  constructor
  · intro plan
    by_contra! low
    have smaller := (iff (n+n+2+d)).mp (plan.pad (by omega))
    rw [show n+n+2+d-n-n = d+2 by omega] at smaller
    omega
  intro enough
  apply Plan.pad _ enough
  rw [iff, show n+n+3+d-n-n = d+3 by omega]

/-- Even at reachable states no fixed additive allowance makes plans complete. -/
theorem unbounded_gap (d : ℕ) :
    ∃ (n k : ℕ) (z : Word), z.length = n ∧ Nested n (spike z n) ∧
      Wins cut k 0 (weight n (spike z n)) ∧ ¬ Plan (heights n (spike z n)) (k+d) := by
  obtain ⟨n, k, z, len, nested, win, plan⟩ := exact_gap (d+1)
  exact ⟨n, k, z, len, nested, (win k).mpr le_rfl, fun h => by have := (plan _).mp h; omega⟩

end Max.PrefixChain
