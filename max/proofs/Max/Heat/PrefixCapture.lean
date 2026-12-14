import Max.Generated.PrefixSource
import Max.Heat.HarmonicLiftFrontierPolicy

/-!
# Refinement of the bounded truthful prefix summary

The budget scan finds the least dyadic capacity containing both demands.
The merge scan trades remaining capacity for reserved slots. Neither
scan needs a tree representation or an allocation.
-/

namespace Max.PrefixCapture

open Aeneas Aeneas.Std Result WP MaxPrefixSource.«prefix»
open HarmonicLiftFrontier HarmonicLiftBatches

set_option autoImplicit false

private theorem fits_word {k : ℕ} (h : k ≤ 63) : 2^k ≤ U64.max :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (by rw [U64.max_eq]; decide)

private theorem next (p : U32) (h : p.val < 63) :
    ∃ q, p + 1#u32 = ok q ∧ q.val = p.val+1 := by
  obtain ⟨q, run, eq⟩ := spec_imp_exists (U32.add_spec (x := p) (y := 1#u32) (by scalar_tac))
  exact ⟨q,run,eq⟩

private theorem budget_spec (n c : U64) (p : U32) (cap : c.val = 2^p.val)
    (bound : n.val ≤ 2^63) (small : ∀ i, n.val ≤ 2^i → p.val ≤ i) :
    ∃ k w, budget_loop n p c = ok (k,w) ∧ w.val = 2^k.val ∧
      ∀ i, k.val ≤ i ↔ n.val ≤ 2^i := by
  change ∃ k w, loop _ (p,c) = ok (k,w) ∧ _
  rw [loop.eq_1]
  simp only [budget_loop.body, UScalar.lt_equiv]
  by_cases lt : c.val < n.val
  · have larger (i : ℕ) (hi : n.val ≤ 2^i) : p.val < i :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (cap ▸ lt.trans_le hi)
    have limit := larger 63 bound
    obtain ⟨q, inc, qv⟩ := next p limit
    have wide : c.val * (2#u64).val ≤ U64.max := by
      rw [cap, show (2#u64).val = 2 from rfl, ← Nat.pow_succ]
      exact fits_word limit
    obtain ⟨d, mul, dv⟩ := spec_imp_exists (U64.mul_spec wide)
    have eq : d.val = 2^q.val := by rw [dv,cap,qv,Nat.pow_succ]; rfl
    obtain ⟨k,w,run,spec⟩ := budget_spec n d q eq bound
      (fun i hi => qv.symm ▸ larger i hi)
    simp only [lt, if_true, mul, inc, bind_tc_ok]
    exact ⟨k,w,run,spec⟩
  simp only [lt, if_false]
  exact ⟨p,c,rfl,cap,fun i => ⟨fun le => (le_of_not_gt lt).trans
    (cap.trans_le (Nat.pow_le_pow_right (by decide) le)),small i⟩⟩
termination_by 63 - p.val
decreasing_by omega

private theorem halve (c : U64) {i : ℕ} (cap : c.val = 2^(i+1)) :
    ∃ d, c / 2#u64 = ok d ∧ d.val = 2^i := by
  obtain ⟨d,run,dv⟩ := spec_imp_exists (U64.div_spec c (y := 2#u64) (by decide))
  exact ⟨d,run,by rw [dv,cap,Nat.pow_succ,show (2#u64).val = 2 from rfl]; omega⟩

private theorem merge_spec (i : ℕ) (c x y z : U64) (cap : c.val = 2^i)
    (room : x.val + y.val ≤ c.val) (bound : z.val + c.val ≤ U64.max) :
    ∃ r, merge_loop c x y z = ok r ∧ r.val = z.val + HarmonicLiftFrontier.merge i x.val y.val := by
  induction i generalizing c x y z with
  | zero =>
    obtain ⟨s, add, sv⟩ := spec_imp_exists (U64.add_spec (x := x) (y := y) (by omega))
    obtain ⟨r, finish, rv⟩ := spec_imp_exists (U64.add_spec (x := z) (y := s) (by omega))
    refine ⟨r,?_, by rw [rv, sv, HarmonicLiftFrontier.merge]⟩
    change loop _ (c,x,y,z) = _
    rw [loop.eq_1]
    simp only [merge_loop.body, gt_iff_lt, UScalar.lt_equiv, cap, pow_zero,
      show (1#u64).val = 1 from rfl, lt_self_iff_false, if_false, add, bind_tc_ok, finish]
  | succ i ih =>
    obtain ⟨d,half,dv⟩ := halve c cap
    rw [Nat.pow_succ] at cap
    have pos := Nat.two_pow_pos i
    have large : (1#u64).val < c.val := by change 1 < _; omega
    obtain ⟨s, add, sv⟩ := spec_imp_exists (U64.add_spec (x := x) (y := y) (by omega))
    change ∃ r, loop _ (c,x,y,z) = ok r ∧ _
    rw [loop.eq_1, HarmonicLiftFrontier.merge]
    simp only [merge_loop.body, gt_iff_lt, UScalar.lt_equiv, large, if_true, half, add,
      bind_tc_ok, sv, dv]
    by_cases fit : x.val + y.val ≤ 2^i
    · simp only [fit, if_true, not_lt.mpr fit, if_false]
      exact ih d x y z dv (by omega) (by omega)
    obtain ⟨a, take, av⟩ := spec_imp_exists (U64.add_spec (x := z) (y := d) (by omega))
    simp only [fit, if_false, lt_of_not_ge fit, if_true, take, bind_tc_ok, ge_iff_le,
      UScalar.le_equiv, dv]
    by_cases l : 2^i ≤ x.val
    · obtain ⟨u, sub, uv, -⟩ := spec_imp_exists (U64.sub_spec (x := x) (y := d) (by omega))
      obtain ⟨r, run, rv⟩ := ih d u y a dv (by omega) (by omega)
      simp only [l, if_true, sub, bind_tc_ok]
      exact ⟨r,run,by rw [rv,av,uv,dv,Nat.add_assoc]⟩
    by_cases h : 2^i ≤ y.val
    · obtain ⟨v, sub, vv, -⟩ := spec_imp_exists (U64.sub_spec (x := y) (y := d) (by omega))
      obtain ⟨r, run, rv⟩ := ih d x v a dv (by omega) (by omega)
      simp only [l, if_false, h, if_true, sub, bind_tc_ok]
      exact ⟨r,run,by rw [rv,av,vv,dv,Nat.add_assoc]⟩
    let t := if x.val < y.val then x else y
    have tv : t.val = min x.val y.val := by unfold t; split <;> omega
    obtain ⟨r, finish, rv⟩ := spec_imp_exists (U64.add_spec (x := a) (y := t) (by omega))
    simp only [l, h, if_false, show (if x.val < y.val then ok x else ok y) = ok t by
      unfold t; split <;> rfl, bind_tc_ok, finish]
    exact ⟨r,rfl,by omega⟩

/-- All public observations of a subtree of height m and demand x. -/
structure Summary (m x : ℕ) (a : PrefixDemand) : Prop where
  limit : m ≤ 63
  height : a.height.val = m
  slots : a.slots.val = x
  room : x ≤ 2^m
  probes : ∀ i, a.probes.val ≤ i ↔ x ≤ 2^i

variable {m n k x y : ℕ} {a b : PrefixDemand}

/-- At budget k+1, descend until the larger child fits in k. -/
def action (x y : ℕ) : ℕ → PrefixStep
  | 0 => .Done
  | k+1 =>
    let bit := decide (x < y)
    if max x y ≤ 2^k then .Ask bit else .Descend bit

theorem uniform_limit (h : U32) (live : Bool) (lt : 63 < h.val) :
    PrefixDemand.uniform h live = ok (.Err .HeightLimit) := by
  simp only [PrefixDemand.uniform, gt_iff_lt, UScalar.lt_equiv, show (63#u32).val = 63 from rfl,
    lt, if_true]

theorem uniform_spec (h : U32) (live : Bool) (le : h.val ≤ 63) :
    ∃ a, PrefixDemand.uniform h live = ok (.Ok a) ∧
      Summary h.val (if live then 2^h.val else 0) a := by
  simp only [PrefixDemand.uniform, gt_iff_lt, UScalar.lt_equiv, show (63#u32).val = 63 from rfl,
    not_lt.mpr le, if_false]
  cases live
  · exact ⟨⟨h,0#u64,0#u32⟩,rfl,le,rfl,rfl,Nat.zero_le _,fun i =>
      iff_of_true (Nat.zero_le i) (Nat.zero_le _)⟩
  obtain ⟨w,run,wv,-⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 h (by omega))
  have bound : 2^h.val < U64.size := by
    rw [U64.size_eq]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (show h.val < 64 by omega)
  rw [Nat.shiftLeft_eq, show (1#u64).val = 1 from rfl, one_mul, Nat.mod_eq_of_lt bound] at wv
  simp only [if_true,run,bind_tc_ok]
  exact ⟨⟨h,w,h⟩,rfl,le,rfl,wv,le_rfl,
    fun _ => (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).symm⟩

theorem unequal (ne : a.height ≠ b.height) :
    a.join b = ok (.Err .UnequalHeights) := by
  simp [PrefixDemand.join, ne]

theorem join_limit (eq : a.height = b.height) (h : a.height.val = 63) :
    a.join b = ok (.Err .HeightLimit) := by
  have e : a.height = 63#u32 := (UScalar.eq_equiv ..).mpr h
  simp only [PrefixDemand.join, ← eq, bne_self_eq_false, Bool.false_eq_true, if_false, e, if_true]

private theorem merge_fits (room : x+y ≤ 2^m) (i : ℕ) :
    HarmonicLiftFrontier.merge m x y ≤ 2^i ↔ x+y ≤ 2^i := by
  refine ⟨fun h => (merge_bounds room).1.trans h,fun le => ?_⟩
  rw [merge_invariant room le]
  exact (merge_bounds le).2

/-- Joining valid siblings produces the exact score, minimum budget and
the first decision of the larger-child policy. -/
theorem join_spec (l : Summary m x a) (r : Summary m y b) (lt : m < 63) :
    ∃ d, a.join b = ok (.Ok (d, action x y d.probes.val)) ∧
      Summary (m+1) (HarmonicLiftFrontier.merge (m+1) x y) d := by
  have room : x+y ≤ 2^(m+1) := by rw [Nat.pow_succ]; have := l.room; have := r.room; omega
  have small := room.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ 63 from lt))
  obtain ⟨s, add, sv⟩ := spec_imp_exists (U64.add_spec (x := a.slots) (y := b.slots)
    (by rw [l.slots, r.slots]; exact room.trans (fits_word lt)))
  rw [l.slots, r.slots] at sv
  obtain ⟨p,c,run,cap,least⟩ := budget_spec s 1#u64 0#u32 rfl (sv ▸ small) (fun _ _ => Nat.zero_le _)
  rw [sv] at least
  have enough := (least p.val).mp le_rfl
  obtain ⟨h,inc,hv⟩ := next a.height (l.height ▸ lt)
  obtain ⟨w,mergeRun,wv⟩ := merge_spec p.val c a.slots b.slots 0#u64 cap
    (by rw [l.slots,r.slots,cap]; exact enough)
    (by rw [cap,show (0#u64).val = 0 from rfl,zero_add]; exact fits_word ((least 63).mpr small))
  rw [show (0#u64).val = 0 from rfl, zero_add, l.slots,r.slots,merge_invariant enough room] at wv
  refine ⟨⟨h,w,p⟩,?_,lt,hv.trans (by rw [l.height]),wv,(merge_bounds room).2,
    fun i => (least i).trans (merge_fits room i).symm⟩
  have eq : b.height = a.height := (UScalar.eq_equiv ..).mpr (r.height.trans l.height.symm)
  have ne : a.height.val ≠ (63#u32).val := by rw [l.height]; exact lt.ne
  simp only [PrefixDemand.join, eq, bne_self_eq_false, Bool.false_eq_true, if_false,
    UScalar.eq_equiv, ne, add, bind_tc_ok, budget, run, inc, MaxPrefixSource.«prefix».merge,
    Aeneas.Std.uncurry, mergeRun, UScalar.lt_equiv, l.slots, r.slots]
  cases hp : p.val with
  | zero => split <;> simp [action]
  | succ k =>
    rw [hp] at cap
    obtain ⟨half,div,v⟩ := halve c cap
    simp only [action]
    split
    · rename_i hxy
      simp only [bind_tc_ok, Aeneas.Std.uncurry, show (0#u32).val = 0 from rfl, Nat.succ_ne_zero, if_false,
        div, UScalar.le_equiv, r.slots, v, max_eq_right hxy.le, hxy,
        decide_true]
      split <;> rfl
    · rename_i hxy
      simp only [bind_tc_ok, Aeneas.Std.uncurry, show (0#u32).val = 0 from rfl, Nat.succ_ne_zero, if_false,
        div, UScalar.le_equiv, l.slots, v, max_eq_left (not_lt.mp hxy),
        hxy, decide_false]
      split <;> rfl

open AdaptiveProbes

variable {live : Word → Bool} {p : Word} {q u : Option Word}

/-- A cached summary and the query reconstructed from its actions.
The empty and singleton supports both need zero probes. -/
structure Plan (live : Word → Bool) (p : Word) (m : ℕ) (a : PrefixDemand) (q : Option Word)
    : Prop extends Summary m (demand live p m) a where
  done : a.probes.val = 0 → q = none
  query : ∀ k, a.probes.val = k+1 → q = some (choose (demand live) k p m)

/-- Follow only the selected child's cached action on a descent. -/
def follow (p : Word) (l r : Option Word) : PrefixStep → Option Word
  | .Done => none
  | .Ask bit => some (p ++ [bit])
  | .Descend bit => if bit then r else l

theorem Summary.observations (h : Summary m x a) :
    PrefixDemand.impl.height a = ok a.height ∧ a.height.val = m ∧
    PrefixDemand.impl.slots a = ok a.slots ∧ a.slots.val = x ∧
    PrefixDemand.impl.probes a = ok a.probes ∧ (∀ i, a.probes.val ≤ i ↔ x ≤ 2^i) :=
  ⟨rfl,h.height,rfl,h.slots,rfl,h.probes⟩

private theorem Summary.level (h : Summary m x a) (eq : a.probes.val = k+1) :
    2^k < x ∧ x ≤ 2^(k+1) := by
  have := h.probes k
  exact ⟨by omega, (h.probes _).mp eq.le⟩

private theorem Summary.same_level (h : Summary m x a) (lo : 2^k < x) (hi : x ≤ 2^(k+1)) :
    a.probes.val = k+1 := by
  have := h.probes k
  have := (h.probes _).mpr hi
  omega

/-- Compression is sound when every leaf of the block agrees. -/
theorem uniform_plan (h : U32) (le : h.val ≤ 63) (bit : Bool)
    (same : ∀ w ∈ extensions p h.val, live w = bit) :
    ∃ a, PrefixDemand.uniform h bit = ok (.Ok a) ∧
      Plan live p h.val a (if bit ∧ 0 < h.val then some (p ++ [false]) else none) := by
  obtain ⟨a,run,s⟩ := uniform_spec h bit le
  rw [← uniform same] at s
  refine ⟨a,run,s,fun zero => ?_,fun k eq => ?_⟩
  · have small := (s.probes 0).mp zero.le
    rw [uniform same] at small
    split
    · rename_i t
      rw [if_pos t.1, pow_zero] at small
      exact absurd small (not_le.mpr (one_lt_pow₀ (by decide) t.2.ne'))
    rfl
  obtain ⟨lo,hi⟩ := s.level eq
  rw [uniform same] at lo hi
  cases bit
  · simp at lo
  simp only [if_true] at lo hi
  have len : h.val = k+1 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lo
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi
    omega
  rw [len] at same ⊢
  have full (b : Bool) : demand live (p ++ [b]) k = 2^k := by
    simpa using uniform (b := true) (p := p ++ [b]) (m := k)
      (fun w hw => same w (child p k b hw))
  simp [choose, larger, full]

/-- The chosen branch has the parent's budget on descent, so cached
actions compose without passing a new budget down the tree. -/
theorem join_plan (l : Plan live (p ++ [false]) m a q) (r : Plan live (p ++ [true]) m b u)
    (lt : m < 63) :
    ∃ d step, a.join b = ok (.Ok (d,step)) ∧ Plan live p (m+1) d (follow p q u step) := by
  obtain ⟨d, run, s⟩ := join_spec l.toSummary r.toSummary lt
  refine ⟨d,_,run,?_,fun zero => ?_,fun k eq => ?_⟩
  · rw [demand]
    exact s
  · rw [zero, action, follow]
  have bound := (s.level eq).2
  have room := (merge_bounds (x := demand live (p ++ [false]) m)
    (y := demand live (p ++ [true]) m) (i := m+1) (by
      have := l.room
      have := r.room
      rw [Nat.pow_succ]
      omega)).1.trans bound
  rw [eq, action, choose, larger]
  by_cases h : demand live (p ++ [false]) m < demand live (p ++ [true]) m
  · simp only [h, decide_true, max_eq_right h.le]
    split
    · rfl
    rename_i high
    exact r.query k (r.toSummary.same_level (lt_of_not_ge high) (by omega))
  simp only [h, decide_false, max_eq_left (not_lt.mp h)]
  split
  · rfl
  rename_i high
  exact l.query k (l.toSummary.same_level (lt_of_not_ge high) (by omega))

variable {Q : Type*} {ask : Q → Word → Prop}

theorem Plan.optimal (h : Plan live p m a q) (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) :
    Solves ask k (region live p m) ↔ a.probes.val ≤ k := by
  rw [exact_budget model sel len, h.probes]

/-- A reconstructed question names a legal probe, and both resulting
games fit in the remaining budget. -/
theorem Plan.winning (h : Plan live p m a q) (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (eq : a.probes.val = k+1) :
    ∃ w test, q = some w ∧
      (∀ v : Word, v.length = n → (ask test v ↔ v.take w.length = w)) ∧
      ∀ reply, Wins ask k 0 (update ask (initial (region live p m) 0) test reply) := by
  obtain ⟨lo,hi⟩ := h.toSummary.level eq
  obtain ⟨t,spec,ok⟩ := next_probe model sel len (read := demand live)
    (fun _ _ => rfl) lo hi
  exact ⟨_,t,h.query k eq,spec,ok⟩

end Max.PrefixCapture
