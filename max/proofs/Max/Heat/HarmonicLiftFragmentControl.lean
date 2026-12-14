import Mathlib.Data.Fintype.Prod
import Max.Heat.HarmonicLiftFragmentExact
import Max.Heat.HarmonicLiftFrontier
import Max.Heat.PrefixExchange

/-!
# Equal populations, different adaptive costs

Both states have sixteen live words, twelve of them heavy, spanning
both halves. The fragmented state costs eight. Distributing the heavy
words six per half drops the cost to seven.
-/

namespace Max.HarmonicLiftFragmentControl

open AdaptiveProbes HarmonicLiftAdaptive HarmonicLiftBatches HarmonicLiftLocalization
open HarmonicLiftRolling HarmonicLiftRobust
open PrefixExchange (demand demand_le)

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {k : ℕ} {w : Word → ℕ}

/-- In each half only the last two words are truthful. -/
def balanced : Word → ℕ
  | [_, b, c, _] => if b && c then 1 else 2
  | _ => 0

noncomputable abbrev fragmented := HarmonicLiftFragment.weight 4 4 2 3

abbrev Bits := Bool × Bool × Bool × Bool

def word (x : Bits) : Word := [x.1, x.2.1, x.2.2.1, x.2.2.2]

private theorem four {x : Word} (len : x.length = 4) : ∃ i, x = word i := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ := x <;> simp at len
  exact ⟨(a,b,c,d), rfl⟩

private theorem word_injective : Function.Injective word := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,i⟩
  simp [word]

private theorem count (w : Word → ℕ) (a : ℕ) :
    ((words 4).filter fun x => a < w x).card =
      (Finset.univ.filter fun i => a < (w ∘ word) i).card := by
  have eq : words 4 = Finset.univ.image word := by
    ext x
    rw [mem_words, Finset.mem_image]
    constructor
    · intro len
      obtain ⟨i, rfl⟩ := four len
      exact ⟨i, Finset.mem_univ _, rfl⟩
    rintro ⟨i, _, rfl⟩
    rfl
  rw [eq, Finset.filter_image, Finset.card_image_of_injective _ word_injective]
  rfl

private theorem live : ∀ x : Word, 0 < balanced x ↔ x.length = 4 := by
  intro x
  unfold balanced
  split
  · split <;> simp
  rename_i other
  simp only [lt_self_iff_false, false_iff]
  intro len
  obtain ⟨⟨a,b,c,d⟩, rfl⟩ := four len
  exact other a b c d rfl

private theorem ancestor : HeavyLCA [] balanced := by
  have left : 1 < balanced [false,false,false,false] := by decide
  have right : 1 < balanced [true,false,false,false] := by decide
  refine ⟨⟨_, left⟩, fun _ _ => List.nil_prefix, ?_⟩
  intro c all
  cases c with
  | nil => exact List.nil_prefix
  | cons a c =>
    obtain ⟨u, h⟩ := all _ left
    obtain ⟨v, g⟩ := all _ right
    simp at h g
    simp [h.1] at g

private theorem values : fragmented ∘ word = fun x =>
    if !x.1 && x.2.1 then 1 else 2 := by
  funext x
  have mem (j : ℕ) (le : j ≤ 4) :
      word x ∈ HarmonicLiftFragment.block 4 j ↔
        (word x).take (4-j) = List.replicate (4-j) false := by
    simpa [HarmonicLiftFragment.block, HarmonicLiftFragment.spine] using
      (prefix_iff (show (word x).length = (HarmonicLiftFragment.spine 4 j).length + j from
        (HarmonicLiftFragment.size le).symm)).symm
  simp only [Function.comp_apply, fragmented, HarmonicLiftFragment.weight,
    show (word x).length = 4 from rfl, if_true, HarmonicLiftFragment.Heavy, Set.mem_union,
    Set.mem_sdiff, mem 4 (by decide), mem 3 (by decide), mem 2 (by decide)]
  obtain ⟨a,b,c,d⟩ := x
  cases a <;> cases b <;> simp [word, List.replicate]

/-- Counts and transcript demand are taken on the sixteen four-bit words. -/
def Profile (w : Word → ℕ) : Prop :=
  (∀ x : Word, 0 < w x ↔ x.length = 4) ∧ HeavyLCA [] w ∧
    (∀ x, w x ≤ 2) ∧ ((words 4).filter fun x => 0 < w x).card = 16 ∧
    ((words 4).filter fun x => 1 < w x).card = 12 ∧
    demand 7 (w ∘ word) = 100

theorem same_profile : Profile balanced ∧ Profile fragmented := by
  constructor
  · refine ⟨live, ancestor, ?_, ?_⟩
    · intro x
      unfold balanced
      split
      · split <;> decide
      decide
    rw [count, count]
    decide +kernel
  refine ⟨HarmonicLiftFragment.full 4 4 2 3,
    HarmonicLiftFragment.lca (by decide : 2 < 3) (by decide : 3 < 4) (by decide : 4 ≤ 4),
    HarmonicLiftFragment.cap 4 4 2 3, ?_⟩
  rw [count, count, values]
  decide +kernel

/-- Restricting any adaptive strategy to the four-bit words preserves
its probe budget. -/
private theorem lower (win : Wins ask k 0 w) : demand k (w ∘ word) ≤ 2^k := by
  let probe (q : Q) (x : Bits) := ask q (word x)
  have finish {v : Word → ℕ} (h : Done v) : Done (v ∘ word) := by
    intro x hx y hy
    exact word_injective (h (x := word x) (y := word y) hx hy)
  apply demand_le (probe := probe)
  induction k generalizing w with
  | zero => exact finish win
  | succ k ih =>
    rcases win with h | ⟨q, _, next⟩
    · exact done (finish h)
    exact step q fun b => ih (next b)

private def child (w : Word → ℕ) (p : Word) (b : Bool) (x : Word) : ℕ :=
  if decide (x.take p.length = p) = b then w x else w x - 1

private def Supported (w : Word → ℕ) := ∀ x : Word, 0 < w x → x.length = 4

private theorem Supported.child {p : Word} {b : Bool} (ok : Supported w) :
    Supported (child w p b) := by
  intro x hx
  apply ok
  unfold HarmonicLiftFragmentControl.child at hx
  split at hx <;> omega

/-- One executable update at a selected physical prefix. -/
private theorem probe (sel : Selects ask 4) (ok : Supported w) (p : Word) (len : p.length ≤ 4)
    (next : ∀ b, Wins ask k 0 (child w p b)) : Wins ask (k+1) 0 w := by
  obtain ⟨q, test⟩ := sel p len
  have eq (b : Bool) : update ask w q (b = true) = child w p b := by
    funext x
    by_cases hx : 0 < w x
    · by_cases hit : x.take p.length = p <;> cases b <;>
        simp [child, update, test x (ok x hx), hit]
    simp [child, update, Nat.eq_zero_of_not_pos hx]
  apply step q
  intro ans
  by_cases yes : ans
  · rw [eq_true yes, show True = (true = true) by simp, eq]
    exact next true
  rw [eq_false yes, show False = (false = true) by simp, eq]
  exact next false

private abbrev Mixed (w : Word → ℕ) (b : Bool) (p : Word) :=
  ∀ i : Bits, w (word i) ≤ 2 ∧ (0 < w (word i) → (word i).take 1 = [b]) ∧
    (1 < w (word i) → (word i).take p.length = p)

private theorem mixed_win {b : Bool} {p : Word} {h : ℕ} (sel : Selects ask 4)
    (ok : Supported w) (len : p.length + h = 4) (le : h ≤ 3) (check : Mixed w b p) :
    Wins ask (max 4 (h+3)) 0 w := by
  apply mixed_budget sel (show [b].length + 3 = 4 from rfl) len le (by decide : 2*3 ≤ 3*(3-1))
  constructor
  · intro x
    by_cases hx : 0 < w x
    · obtain ⟨i, rfl⟩ := four (ok x hx)
      exact (check i).1
    omega
  · intro x hx
    obtain ⟨i, rfl⟩ := four (ok x hx)
    exact (prefix_iff (ok _ hx)).mp ((check i).2.1 hx)
  intro x hx
  obtain ⟨i, rfl⟩ := four (ok x (by omega))
  exact (prefix_iff (show (word i).length = p.length + h from len.symm)).mp ((check i).2.2 hx)

private def survivors (w : Word → ℕ) (x : Word) := decide (0 < w x)

private theorem truthful (model : Represented ask 4) (sel : Selects ask 4)
    (ok : Supported w) (cap : ∀ i, w (word i) ≤ 1)
    (slots : HarmonicLiftFrontier.demand (survivors w) [] 4 ≤ 2^3) : Wins ask 3 0 w := by
  apply ((HarmonicLiftFrontier.exact_budget model sel (by decide : [].length + 4 = 4)
    (survivors w)).mpr slots).weaken
  intro x
  by_cases hx : 0 < w x
  · have mem : x ∈ HarmonicLiftFrontier.region (survivors w) [] 4 := by
      simp [HarmonicLiftFrontier.region, extensions_nil, ok x hx, survivors, hx]
    rw [initial, if_pos mem]
    obtain ⟨i, rfl⟩ := four (ok x hx)
    exact cap i
  exact (Nat.eq_zero_of_not_pos hx).le.trans (Nat.zero_le _)

private def selected (b : Bool) := child balanced [false] (!b)

private def remaining (b : Bool) := child (selected b) [b,false] false

/-- Ask 0, then b0 in the half b selected by the first reply. If b0
is rejected, ask b. Rejection leaves six words in the other half and
the pair b10 in the selected half, all truthful. -/
theorem seven (model : Represented ask 4) (sel : Selects ask 4) :
    Wins ask 7 0 balanced := by
  have ok : Supported balanced := fun x => (live x).mp
  have half (b : Bool) : Wins ask 6 0 (selected b) := by
    have after : Supported (selected b) := ok.child
    apply probe sel after [b,false] (by simp)
    intro ans
    cases ans
    case true =>
      apply mixed_win (b := b) (p := [b,false]) (h := 2) sel after.child rfl (by decide)
      cases b <;> decide +kernel
    have rest : Supported (remaining b) := after.child
    apply probe sel rest [b] (by simp)
    intro ans
    cases ans
    case true =>
      apply mixed_win (b := b) (p := [b,true,false]) (h := 1) sel rest.child rfl (by decide)
      cases b <;> decide +kernel
    apply Wins.pad _ (by decide : 3 ≤ 4)
    apply truthful model sel rest.child <;> cases b <;> decide +kernel
  apply probe sel ok [false] (by decide)
  intro b
  simpa only [selected, Bool.not_not] using half (!b)

/-- Despite their equal profiles, the two costs differ by one. -/
theorem exact_budget (model : Represented ask 4) (sel : Selects ask 4) (k : ℕ) :
    (Wins ask k 0 balanced ↔ 7 ≤ k) ∧ (Wins ask k 0 fragmented ↔ 8 ≤ k) := by
  constructor
  · refine ⟨?_, (seven model sel).pad⟩
    intro win
    by_contra! small
    have bound := lower (win.pad (m := 6) (by omega))
    rw [show demand 6 (balanced ∘ word) = 88 by decide +kernel] at bound
    exact (by decide : ¬88 ≤ 2^6) bound
  have cost : FragmentPlan.budget 4 4 2 3 4 = 8 := by
    have lose : ¬ FragmentPlan.saves 4 4 2 3 4 := by
      simp [FragmentPlan.saves, TreeLies.capacity]
    rw [FragmentPlan.budget, if_neg lose]
    decide
  rw [← cost]
  exact HarmonicLiftFragment.exact_budget model sel (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem separation (model : Represented ask 4) (sel : Selects ask 4) :
    Profile balanced ∧ Profile fragmented ∧
      Wins ask 7 0 balanced ∧ ¬ Wins ask 7 0 fragmented :=
  ⟨same_profile.1, same_profile.2, seven model sel,
    fun win => (by decide : ¬8 ≤ 7) ((exact_budget model sel 7).2.mp win)⟩

end Max.HarmonicLiftFragmentControl
