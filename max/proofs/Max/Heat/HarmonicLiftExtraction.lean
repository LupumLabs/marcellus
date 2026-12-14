import Max.Heat.HarmonicLiftConsecutive
import Max.Heat.HarmonicLiftDesignConverse
import Max.Heat.RollingRecheck

/-!
# Extracting checkpoints from arbitrary prefix policies

Use lower witnesses only. After guessing r-s digits from a height-r
checkpoint, it suffices to retain a live tree of height m, a heavy tree
of height r and a fresh tree of height s. A probe that is constant on
the fresh tree can pay for a checkpoint either now or one guess earlier.
The only delicate case is a probe inside the sibling of the fresh tree.
-/

namespace Max.HarmonicLiftExtraction

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftDesign
open HarmonicLiftRolling TreeLies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k : ℕ} {q : Q} {w : Word → ℕ}

/-- A physical prefix together with its remaining height. -/
structure Block (n : ℕ) where
  p : Word
  h : ℕ
  size : p.length + h = n

namespace Block

variable {A B C : Block n} {x : Word} {a : ℕ}

def leaves (A : Block n) := extensions A.p A.h

def Holds (A : Block n) (a : ℕ) (w : Word → ℕ) := ∀ x ∈ A.leaves, a < w x

theorem len (hx : x ∈ A.leaves) : x.length = n := by
  obtain ⟨v, hv, rfl⟩ := hx
  simp [hv, A.size]

theorem pre (hx : x ∈ A.leaves) : A.p <+: x := by
  obtain ⟨v, _, rfl⟩ := hx
  exact List.prefix_append ..

theorem mem (lx : x.length = n) (px : A.p <+: x) : x ∈ A.leaves :=
  (prefix_iff (lx.trans A.size.symm)).mp (List.prefix_iff_eq_take.mp px).symm

theorem sub (ab : A.p <+: B.p) : B.leaves ⊆ A.leaves :=
  fun _ hx => mem (len hx) (ab.trans (pre hx))

theorem height (ab : A.p <+: B.p) : B.h ≤ A.h := by
  have := ab.length_le
  have := A.size
  have := B.size
  omega

theorem Holds.lower (ha : A.Holds (a+1) w) : A.Holds a w :=
  fun x hx => Nat.lt_trans (Nat.lt_succ_self _) (ha x hx)

theorem Holds.pay (ha : A.Holds (a+1) w) (q : Q) (b : Prop) :
    A.Holds a (update ask w q b) := by
  intro x hx
  have := ha x hx
  unfold update
  split <;> omega

theorem Holds.keep {b : Prop} (ha : A.Holds a w)
    (same : ∀ x ∈ A.leaves, ask q x = b) : A.Holds a (update ask w q b) := by
  intro x hx
  rw [update, if_pos (same x hx)]
  exact ha x hx

theorem exists_leaf (A : Block n) : A.leaves.Nonempty :=
  ⟨_, List.replicate A.h false, List.length_replicate .., rfl⟩

/-- The next ancestor of a proper descendant, still within the old block. -/
theorem parent (ab : A.p <+: B.p) (lt : B.h < A.h) :
    ∃ C : Block n, A.p <+: C.p ∧ C.p <+: B.p ∧ C.h = B.h+1 := by
  have := A.size
  have := B.size
  let c := B.p.take (B.p.length-1)
  have size : c.length = B.p.length-1 := List.length_take_of_le (Nat.sub_le ..)
  have cb : c <+: B.p := List.take_prefix ..
  exact ⟨⟨c, B.h+1, by omega⟩,
    List.prefix_of_prefix_length_le ab cb (show A.p.length ≤ c.length by omega), cb, rfl⟩

/-- Split along the given descendant, keeping the other half too. -/
theorem fork (ab : A.p <+: B.p) (lt : B.h < A.h) :
    ∃ L R : Block n, A.p <+: L.p ∧ A.p <+: R.p ∧ L.p <+: B.p ∧
      L.h+1 = A.h ∧ R.h+1 = A.h ∧ Disjoint L.leaves R.leaves ∧
      A.leaves ⊆ L.leaves ∪ R.leaves := by
  have := A.size
  have := B.size
  obtain ⟨u, hu⟩ := ab
  cases u with
  | nil =>
    have eq : A.p = B.p := by simpa using hu
    have := congrArg List.length eq
    omega
  | cons b u =>
    let child (i : Bool) : Block n := ⟨A.p ++ [i], A.h-1, by simp; omega⟩
    refine ⟨child b, child (!b), List.prefix_append .., List.prefix_append ..,
      ⟨u, by simp [child, hu]⟩, ?_, ?_, ?_, ?_⟩
    · simp [child]; omega
    · simp [child]; omega
    · apply Set.disjoint_left.mpr
      rintro _ ⟨v, _, rfl⟩ ⟨z, _, eq⟩
      simp [child] at eq
    rintro _ ⟨v, hv, rfl⟩
    cases v with
    | nil => simp at hv; omega
    | cons i v =>
      simp only [List.length_cons] at hv
      have h : A.p ++ i :: v ∈ (child i).leaves := ⟨v, by simp [child]; omega, by simp [child]⟩
      rcases show i = b ∨ i = !b by cases i <;> cases b <;> decide with rfl | rfl
      · exact .inl h
      exact .inr h

/-- A query is constant on the block or is confined to a strictly
smaller block. This includes silent probes. -/
theorem cut (model : Represented ask n) (A : Block n) (q : Q) :
    (∃ b : Prop, ∀ x ∈ A.leaves, ask q x = b) ∨
    ∃ C : Block n, A.p <+: C.p ∧ C.h < A.h ∧
      ∀ x : Word, x.length = n → (ask q x ↔ x ∈ C.leaves) := by
  by_cases hit : ∃ x ∈ A.leaves, ask q x
  case neg => exact .inl ⟨False, fun x hx => eq_false fun yes => hit ⟨x, hx, yes⟩⟩
  obtain ⟨x, hx, yes⟩ := hit
  obtain ⟨c, le, region⟩ := positive_eq_region model q ⟨x, len hx, yes⟩
  have test (y : Word) (ly : y.length = n) : ask q y ↔ c <+: y := by
    have eq := Set.ext_iff.mp region y
    simpa [positive, PrefixDesign.Design.region, ly, List.prefix_iff_eq_take, eq_comm] using eq
  have cx := (test x (len hx)).mp yes
  by_cases short : c.length ≤ A.p.length
  · have ca := List.prefix_of_prefix_length_le cx (pre hx) short
    exact .inl ⟨True, fun y hy => eq_true ((test y (len hy)).mpr (ca.trans (pre hy)))⟩
  let C : Block n := ⟨c, n-c.length, by omega⟩
  have := A.size
  exact .inr ⟨C, List.prefix_of_prefix_length_le (pre hx) cx (show A.p.length ≤ c.length by omega),
    by simp [C]; omega, fun y ly => (test y ly).trans ⟨mem (A := C) ly, pre⟩⟩

end Block

open Block

variable {M R S : Block n}

private theorem opposite {x : Word} (_mr : M.p <+: R.p) (lt : R.h < M.h)
    (hx : x ∈ R.leaves) : x.take (M.p.length+1) = R.p.take (M.p.length+1) := by
  have := M.size
  have := R.size
  obtain ⟨v, rfl⟩ := pre hx
  exact List.take_append_of_le_length (by omega)

/-- Any fresh leaf adds two questions to the height of a live block.
If a probe splits the opposite half, rejection preserves the fresh
side. Otherwise a constant answer preserves the opposite half. -/
theorem fresh_cost (model : Represented ask n) (mr : M.p <+: R.p)
    (pos : 0 < M.h) (live : M.Holds 0 w) (fresh : R.Holds 2 w)
    (win : Wins ask k 0 w) : M.h+2 ≤ k := by
  induction k generalizing M R w with
  | zero =>
    have := (HarmonicLiftMixed.necessary model M.size R.size mr pos live fresh.lower win).1
    omega
  | succ k ih =>
    rcases win with stop | ⟨q, _, next⟩
    · have := (HarmonicLiftMixed.necessary model M.size R.size mr pos live fresh.lower
        (k := 0) stop).1
      omega
    obtain ⟨z, hz⟩ := R.exists_leaf
    let Z : Block n := ⟨z, 0, len hz⟩
    have mz : M.p <+: Z.p := mr.trans (pre hz)
    have tall : Z.h < M.h := pos
    obtain ⟨L, T, ml, mt, lz, lh, th, dis, cover⟩ := fork mz tall
    have atZ : Z.Holds 2 w := fun x hx => fresh x (sub (show R.p <+: Z.p from pre hz) hx)
    rcases cut model T q with ⟨b, same⟩ | ⟨C, tc, small, test⟩
    · have outside (x) (hx : x ∈ M.leaves)
          (diff : x.take (M.p.length+1) ≠ Z.p.take (M.p.length+1)) :
          0 < update ask w q b x := by
        have other : x ∈ T.leaves := (cover hx).resolve_left fun h =>
          diff ((opposite ml (by omega) h).trans (opposite ml (by omega)
            (show Z.p ∈ L.leaves from mem (len hz) lz)).symm)
        rw [update, if_pos (same x other)]
        exact live x hx
      have := (HarmonicLiftMixed.necessary_opposite model M.size Z.size mz pos outside
        (atZ.pay q b) (next b)).1
      omega
    have miss (x) (hx : x ∈ L.leaves) : ask q x = False :=
      eq_false fun h => Set.disjoint_left.mp dis hx (sub tc ((test x (len hx)).mp h))
    have rest : L.Holds 0 w := fun x hx => live x (sub ml hx)
    have := ih lz (by omega) (rest.keep miss)
      (atZ.keep fun x hx => miss x (sub lz hx)) (next False)
    omega

private theorem grow {h e m : ℕ} (pos : 0 < e) (base : h ≤ capacity (e-1))
    (room : m+1 ≤ h+e) : m ≤ capacity e := by
  cases e with
  | zero => omega
  | succ e =>
    rw [Nat.succ_sub_one] at base
    rw [capacity]
    omega

/-- A uniform schedule's first positive guess and its check cost two
questions beyond the mixed threshold. The empty word needs neither. -/
private theorem uniform {h : ℕ} (plan : Recheck h h k) : h ≤ capacity (k-h-2) := by
  cases plan with
  | stop => exact Nat.zero_le _
  | last => exact Nat.zero_le _
  | @step m h k d e pos proper le room outer inner next =>
    rw [← twice_capacity] at room
    have := Nat.mul_le_mul (show e ≤ k-h-2 by omega) (show e-1 ≤ k-h-2-1 by omega)
    rw [← twice_capacity, ← twice_capacity] at this
    omega

private theorem mixed (model : Represented ask n) (mr : M.p <+: R.p) (pos : 0 < M.h)
    (live : M.Holds 0 w) (heavy : R.Holds 1 w) (win : Wins ask k 0 w) :
    M.h ≤ capacity (k-R.h) := by
  have := (HarmonicLiftMixed.necessary model M.size R.size mr pos live heavy win).2
  rw [← twice_capacity] at this
  omega

/-- Policy extraction only uses three nested lower witnesses. -/
def Extract (ask : Q → Word → Prop) (n k : ℕ) : Prop :=
  ∀ {M R S : Block n} {w : Word → ℕ}, M.p <+: R.p → R.p <+: S.p →
    M.Holds 0 w → R.Holds 1 w → S.Holds 2 w → Wins ask k 0 w →
    Recheck M.h R.h (k+(R.h-S.h))

/-- The sibling of S within P may be entirely truthful. All other leaves
of R outside P are heavy. Even with that dent, the full mixed lower
bound for R is necessary. -/
def Dent (ask : Q → Word → Prop) (n k : ℕ) : Prop :=
  ∀ {M R P S : Block n} {w : Word → ℕ}, M.p <+: R.p → R.p <+: P.p →
    P.p <+: S.p → P.h = S.h+1 → M.Holds 0 w →
    (∀ x ∈ R.leaves, x ∉ P.leaves → 1 < w x) → S.Holds 2 w →
    Wins ask k 0 w → M.h ≤ capacity (k-R.h)

private theorem outsider {T : Block n} (model : Represented ask n)
    (dis : Disjoint T.leaves S.leaves) (heavy : T.Holds 1 w) (live : S.Holds 0 w)
    (win : Wins ask k 0 w) : T.h+1 ≤ capacity (k-T.h) := by
  obtain ⟨z, hz⟩ := S.exists_leaf
  have sep := HarmonicLiftMixed.apart model T.size S.size dis
  have single : Apart ask T.leaves {z} := by
    have inc : {z} ⊆ S.leaves := Set.singleton_subset_iff.mpr hz
    refine ⟨dis.mono_right inc, fun q left right x hx => ?_⟩
    exact sep.2 q left (right.imp fun _ h => ⟨inc h.1, h.2⟩) x
      (Set.union_subset_union Set.Subset.rfl inc hx)
  exact (HarmonicLiftConsecutive.outsider (tree T.p T.h (by rwa [T.size]))
    single heavy (live z hz) win).2

/-- The proof descends through the outer heavy siblings. A probe inside
one loses that sibling and one unit of budget. A probe on the other
side leaves the entire sibling heavy. -/
private theorem dent_step (model : Represented ask n)
    (plans : Extract ask n (k+1)) (previous : Dent ask n k) : Dent ask n (k+1) := by
  intro M R P S w mr rp ps ph live heavy fresh win
  have rm := height mr
  have pr := height rp
  have ms := mr.trans (rp.trans ps)
  have cost := fresh_cost model ms (by omega) live fresh win
  by_cases base : R.h = P.h
  · have ss : S.p <+: S.p := List.prefix_rfl
    have bound := uniform (plans ss ss fresh.lower.lower fresh.lower fresh win)
    simp only [Nat.sub_self, Nat.add_zero] at bound
    exact grow (h := S.h) (by omega) (by rwa [show k+1-R.h-1 = k+1-S.h-2 by omega])
      (by omega)
  obtain ⟨L, T, rl, rt, lp, lh, th, dis, cover⟩ := fork rp (by omega)
  have ls := lp.trans ps
  have other : T.Holds 1 w := fun x hx => heavy x (sub rt hx)
    (fun h => Set.disjoint_left.mp dis (sub lp h) hx)
  rcases win with stop | ⟨q, _, next⟩
  · have := fresh_cost model ms (by omega) live fresh (k := 0) stop
    omega
  rcases cut model R q with ⟨b, same⟩ | ⟨C, rc, small, test⟩
  · have localLive : R.Holds 0 w := fun x hx => live x (sub mr hx)
    have localHeavy (x) (hx : x ∈ R.leaves) (out : x ∉ P.leaves) :
        1 < update ask w q b x := by
      rw [update, if_pos (same x hx)]
      exact heavy x hx out
    have bound := previous List.prefix_rfl rp ps ph (localLive.keep same) localHeavy
      (fresh.keep fun x hx => same x (sub (rp.trans ps) hx)) (next b)
    exact grow (h := R.h) (by omega) (by rwa [show k+1-R.h-1 = k-R.h by omega])
      (by omega)
  by_cases hit : ∃ x ∈ T.leaves, ask q x
  · obtain ⟨x, hx, yes⟩ := hit
    have tc := List.prefix_of_prefix_length_le (pre hx) (pre ((test x (len hx)).mp yes))
      (by have := T.size; have := C.size; omega)
    have miss (y) (hy : y ∈ L.leaves) : ask q y = False :=
      eq_false fun h => Set.disjoint_left.mp dis hy (sub tc ((test y (len hy)).mp h))
    have all : M.Holds 0 (update ask w q False) := by
      intro y hy
      by_cases a : ask q y
      · exact other.pay q False y (sub tc ((test y (len hy)).mp a))
      simpa [update, a] using live y hy
    have left (y) (hy : y ∈ L.leaves) (out : y ∉ P.leaves) :
        1 < update ask w q False y := by
      rw [update, if_pos (miss y hy)]
      exact heavy y (sub rl hy) out
    have bound := previous (mr.trans rl) lp ps ph all left
      (fresh.keep fun y hy => miss y (sub ls hy)) (next False)
    rwa [show k+1-R.h = k-L.h by omega]
  have keep := other.keep (q := q) (ask := ask) (b := False)
    (fun x hx => eq_false fun a => hit ⟨x, hx, a⟩)
  rw [show k+1-R.h = k-T.h by omega]
  by_cases root : M.h = R.h
  · rw [root, ← th]
    exact outsider model (dis.symm.mono_right (sub ls)) keep
      (fresh.pay q False).lower (next False)
  have outside (x) (hx : x ∈ M.leaves)
      (diff : x.take (M.p.length+1) ≠ T.p.take (M.p.length+1)) :
      0 < update ask w q False x := by
    have no : ¬ask q x := by
      intro yes
      have eq := opposite mr (by omega) (sub rc ((test x (len hx)).mp yes))
      have eq' : T.p.take (M.p.length+1) = R.p.take (M.p.length+1) := by
        obtain ⟨v, hv⟩ := rt
        rw [← hv]
        exact List.take_append_of_le_length (by have := M.size; have := R.size; omega)
      exact diff (eq.trans eq'.symm)
    simpa [update, no] using live x hx
  have bound := (HarmonicLiftMixed.necessary_opposite model M.size T.size (mr.trans rt)
    (by omega) outside keep (next False)).2
  rw [← twice_capacity] at bound
  omega

/-- If the probe cuts the fresh tree, keep an untouched child. All
leaves hit by the probe were fresh and therefore stay heavy. -/
private theorem descend {C : Block n} (previous : Extract ask n k)
    (mr : M.p <+: R.p) (rs : R.p <+: S.p) (live : M.Holds 0 w)
    (heavy : R.Holds 1 w) (fresh : S.Holds 2 w)
    (sc : S.p <+: C.p) (lt : C.h < S.h)
    (test : ∀ x : Word, x.length = n → (ask q x ↔ x ∈ C.leaves))
    (no : Wins ask k 0 (update ask w q False)) :
    Recheck M.h R.h (k+1+(R.h-S.h)) := by
  obtain ⟨L, T, _, st, lc, _, th, dis, _⟩ := fork sc lt
  have preserve (A : Block n) (a : ℕ) (low : a ≤ 1) (old : A.Holds a w) :
      A.Holds a (update ask w q False) := by
    intro x hx
    by_cases yes : ask q x
    · exact lt_of_le_of_lt low (fresh.pay q False x (sub sc ((test x (len hx)).mp yes)))
    simpa [update, yes] using old x hx
  have keep : T.Holds 2 w := fun x hx => fresh x (sub st hx)
  have away (x) (hx : x ∈ T.leaves) : ask q x = False :=
    eq_false fun h => Set.disjoint_left.mp dis (sub lc ((test x (len hx)).mp h)) hx
  exact (previous mr (rs.trans st) (preserve M 0 (by decide) live)
    (preserve R 1 le_rfl heavy) (keep.keep away) no).pad (by omega)

/-- When no digit has been guessed, a constant reply on the tentative
block permits a zero check. At the uniform start simply omit the probe. -/
private theorem reset (previous : Extract ask n k)
    (mr : M.p <+: R.p) (pos : 0 < R.h) (cost : M.h+2 ≤ k+1)
    {v : Word → ℕ} (fresh : R.Holds 2 v) (next : Wins ask k 0 v) :
    Recheck M.h R.h (k+1) := by
  have plan := previous List.prefix_rfl List.prefix_rfl fresh.lower.lower fresh.lower fresh next
  simp only [Nat.sub_self, Nat.add_zero] at plan
  have rm := height mr
  by_cases root : M.h = R.h
  · rw [root]
    exact plan.pad (by omega)
  have bound := uniform plan
  have low : R.h ≤ capacity (k-R.h-1) := by
    have := Nat.mul_le_mul (show k-R.h-2 ≤ k-R.h-1 by omega)
      (show k-R.h-2-1 ≤ k-R.h-1-1 by omega)
    rw [← twice_capacity, ← twice_capacity] at this
    omega
  have smaller := grow (m := M.h) (h := R.h) (e := k-R.h) (by omega) low (by omega)
  refine .step (c := 0) (e := k-R.h) pos (.inr (by omega)) (by omega)
    ?_ (by omega) (by omega) (plan.pad (by omega))
  rw [← twice_capacity]
  omega

private theorem extract_step (model : Represented ask n)
    (previous : Extract ask n k) (dent : Dent ask n k) : Extract ask n (k+1) := by
  intro M R S w mr rs live heavy fresh win
  have rm := height mr
  have sr := height rs
  by_cases zero : M.h = 0
  · rw [zero, show R.h = 0 by omega]
    exact .stop
  have cost := fresh_cost model (mr.trans rs) (by omega) live fresh win
  by_cases last : R.h = 0
  · rw [last]
    exact .last (by omega)
  have before := mixed model mr (by omega) live heavy win
  rcases win with stop | ⟨q, _, next⟩
  · have := fresh_cost model (mr.trans rs) (by omega) live fresh (k := 0) stop
    omega
  rcases cut model S q with ⟨b, same⟩ | ⟨C, sc, small, test⟩
  case inr => exact descend previous mr rs live heavy fresh sc small test (next False)
  by_cases restart : R.h = S.h
  · have eq : R.p = S.p := rs.eq_of_length (by have := R.size; have := S.size; omega)
    have equal : R = S := by cases R; cases S; congr
    subst S
    rw [Nat.sub_self, Nat.add_zero]
    exact reset previous mr (by omega) cost (fresh.keep same) (next b)
  obtain ⟨P, rp, ps, ph⟩ := parent rs (by omega)
  have pr := height rp
  rcases cut model P q with ⟨a, full⟩ | ⟨C, pc, small, test⟩
  · -- One saved guess pays for using the pre-probe mixed bound.
    have old : P.Holds 1 w := fun x hx => heavy x (sub rp hx)
    have suffix := previous rp ps (heavy.pay q a) (old.keep full)
      (fresh.keep fun x hx => full x (sub ps hx)) (next a)
    by_cases vacuous : M.h = R.h ∧ R.h = P.h
    · rw [vacuous.1, vacuous.2]
      rw [vacuous.2] at suffix
      exact suffix.pad (by omega)
    refine .step (c := R.h-P.h) (e := k+1-R.h) (by omega) (by omega) (by omega)
      ?_ (by omega) (by omega) ?_
    · rw [← twice_capacity]
      omega
    rw [show R.h-(R.h-P.h) = P.h by omega]
    exact suffix.pad (by omega)
  have all : M.Holds 0 (update ask w q False) := by
    intro x hx
    by_cases yes : ask q x
    · exact heavy.pay q False x (sub (rp.trans pc) ((test x (len hx)).mp yes))
    simpa [update, yes] using live x hx
  have kept (x) (hx : x ∈ R.leaves) (out : x ∉ P.leaves) :
      1 < update ask w q False x := by
    have no : ¬ask q x := fun h => out (sub pc ((test x (len hx)).mp h))
    simpa [update, no] using heavy x hx
  have charge : M.h ≤ capacity (k-R.h) := by
    by_cases yes : b
    · obtain ⟨x, hx⟩ := S.exists_leaf
      have cx := (test x (len hx)).mp ((same x hx).mpr yes)
      have sc := List.prefix_of_prefix_length_le (pre hx) (pre cx)
        (by have := S.size; have := C.size; omega)
      apply mixed model mr (by omega) all _ (next False)
      intro y hy
      by_cases hit : ask q y
      · exact fresh.pay q False y (sub sc ((test y (len hy)).mp hit))
      simpa [update, hit] using heavy y hy
    rw [eq_false yes] at same
    exact dent mr rp ps ph all kept (fresh.keep same) (next False)
  have suffix := previous rs List.prefix_rfl (heavy.pay q b)
    (fresh.keep same).lower (fresh.keep same) (next b)
  refine .step (c := R.h-S.h) (e := k-R.h) (by omega) (.inl (by omega)) (by omega)
    ?_ (by omega) (by omega) ?_
  · rw [← twice_capacity]
    omega
  rw [show R.h-(R.h-S.h) = S.h by omega]
  exact suffix.pad (by omega)

private theorem both (model : Represented ask n) (k : ℕ) :
    Extract ask n k ∧ Dent ask n k := by
  induction k with
  | zero =>
    constructor
    · intro M R S w mr rs live heavy fresh win
      have := height mr
      by_cases zero : M.h = 0
      · rw [zero, show R.h = 0 by omega]
        exact .stop
      have := fresh_cost model (mr.trans rs) (by omega) live fresh win
      omega
    intro M R P S w mr rp ps ph live heavy fresh win
    have := height mr
    have := height rp
    have := fresh_cost model (mr.trans (rp.trans ps)) (by omega) live fresh win
    omega
  | succ k ih =>
    have plans : Extract ask n (k+1) := extract_step model ih.1 ih.2
    exact ⟨plans, dent_step model plans ih.2⟩

/-- No first-move reduction is assumed. The allowance R.h-S.h charges
only the guesses already made since the previous check. -/
theorem extract (model : Represented ask n) (k : ℕ) : Extract ask n k :=
  (both model k).1

/-- A fresh child pays for the complete loss of heavy status in its
sibling, even if there are arbitrarily many larger heavy siblings. -/
theorem dent (model : Represented ask n) (k : ℕ) : Dent ask n k :=
  (both model k).2

/-- Lower witnesses at a checkpoint need no cap and allow additional
live leaves. They can also occur strictly below the original root. -/
theorem necessary {m h : ℕ} {r p : Word} (model : Represented ask n)
    (outer : r.length + m = n) (inner : p.length + h = n) (nested : r <+: p)
    (live : ∀ x ∈ extensions r m, 0 < w x) (fresh : ∀ x ∈ extensions p h, 2 < w x)
    (win : Wins ask k 0 w) : Recheck m h k := by
  let M : Block n := ⟨r, m, outer⟩
  let R : Block n := ⟨p, h, inner⟩
  have high : R.Holds 2 w := fresh
  simpa [M, R] using extract model k (M := M) (R := R) (S := R)
    nested List.prefix_rfl live high.lower high win

end Max.HarmonicLiftExtraction
