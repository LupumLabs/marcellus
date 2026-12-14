import Max.Heat.HarmonicLiftThreshold

/-!
# Annulus descent before saturation

Keep one fresh child of the active prefix and the baseline weight on
all older siblings. After a split of the fresh child, rejecting the probe
preserves that baseline and leaves a fresh grandchild. At the last level,
either two apart trees survive or the baseline on the whole tree does.
-/

namespace Max.HarmonicLiftAnnulus

open AdaptiveProbes BatchedProbes TreeLies HarmonicLiftBatches HarmonicLiftRoot
open HarmonicLiftOutsider HarmonicLiftOutsideShift HarmonicLiftDensity

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n h t k d : ℕ} {s u v : Set A}
  {w : A → ℕ} {q : Q}

/-- Smallest child height at which the sibling can pay for the shift. -/
def height (t d : ℕ) : ℕ := max (t+d+2) (capacity (d+3))

/-- The older siblings restore the original height around any full
subtree of the active prefix. A probe splitting that prefix misses them. -/
private def Surround (ask : Q → A → Prop) (n h t : ℕ) (s : Set A) (w : A → ℕ) : Prop :=
  ∃ r, Rich r t w ∧
    (∀ q, (∃ x ∈ s, ask q x) → (∃ y ∈ s, ¬ask q y) → ¬∃ z ∈ r, ask q z) ∧
    ∀ a ⊆ s, Tree ask h a → Tree ask n (a ∪ r)

private theorem Surround.split (out : Surround ask n (h+1) t (s ∪ u) w)
    (other : Tree ask h u) (sep : Apart ask s u) (older : Rich u t w)
    (sub : v ⊆ s) (hit : ∃ x ∈ v, ask q x) (miss : ∃ y ∈ v, ¬ask q y) :
    Rich u t (update ask w q False) ∧ Surround ask n h t v (update ask w q False) := by
  obtain ⟨r, live, away, restore⟩ := out
  have off (p : Q) (yes : ∃ x ∈ v, ask p x) (no : ∃ y ∈ v, ¬ask p y) :
      ¬∃ z ∈ u ∪ r, ask p z := by
    obtain ⟨x, hx, ok⟩ := yes
    obtain ⟨y, hy, bad⟩ := no
    rintro ⟨z, hz | hz, good⟩
    · exact bad (sep.2 p ⟨x,sub hx,ok⟩ ⟨z,hz,good⟩ y (.inl (sub hy)))
    exact away p ⟨x,.inl (sub hx),ok⟩ ⟨y,.inl (sub hy),bad⟩ ⟨z,hz,good⟩
  have saved := (older.join live).miss (off q hit miss)
  refine ⟨saved.sub Set.subset_union_left, _, saved, off, ?_⟩
  intro a le tree
  rw [← Set.union_assoc]
  exact restore _ (Set.union_subset_union (le.trans sub) (Set.Subset.refl u))
    (merge tree other (restrict sep (le.trans sub) Set.Subset.rfl))

/-- A hit on either older arm leaves an apart reserve. A probe confined
to the fresh arm lets the whole tree restart with one fewer lie. -/
private theorem bottom (size : h = height (t+1) d)
    (prev : h + 4*(t+1) + d ≤ cost n t)
    (l : Tree ask h s) (r : Tree ask h u) (far : Tree ask (h+1) v)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (fresh : Rich s (t+1) w) (middle : Rich u t w) (older : Rich v t w)
    (out : Surround ask n (h+1) t (s ∪ u) w) (win : Wins ask k 0 w) :
    h + 4*(t+1) + d + 1 ≤ k := by
  obtain ⟨j,q,rfl,next⟩ := probe l r near fresh middle win
  have reserve {a : Set A} {b : Prop} (tr : Tree ask h a) (apart : Apart ask s a)
      (hi : Rich s (t+1) (update ask w q b)) (lo : Rich a t (update ask w q b)) :
      h + 4*(t+1) + d + 1 ≤ j+1 := by
    unfold height at size
    have := necessary_outside l tr apart hi lo (d := d) (by omega) le_rfl
      (by unfold threshold; omega) (next b)
    omega
  by_cases other : (∃ x ∈ u, ask q x) ∨ ∃ x ∈ v, ask q x
  · obtain ⟨b,a,_,tr,apart,hi,lo⟩ := spare r far near outer fresh middle older other
    exact reserve tr apart hi lo
  have mid := middle.miss (q := q) (ask := ask) fun hit => other (.inl hit)
  by_cases yes : ∃ x ∈ s, ask q x
  case neg => exact reserve r near (fresh.miss yes) mid
  obtain ⟨x,hx,hit⟩ := yes
  obtain ⟨y,hy⟩ := TreeLies.nonempty r
  obtain ⟨a,live,away,restore⟩ := out
  have off := away q ⟨x,.inl hx,hit⟩ ⟨y,.inr hy,fun h => other (.inl ⟨y,hy,h⟩)⟩
  have all := ((fresh.pay q False).join mid).join (live.miss off)
  have := cost_le.mpr (game_of_tree (restore _ Set.Subset.rfl (merge l r near)) all (next False))
  omega

private theorem descend (prev : height (t+1) d + 4*(t+1) + d ≤ cost n t)
    (room : height (t+1) d + 1 ≤ h) (l : Tree ask h s) (r : Tree ask h u)
    (sep : Apart ask s u) (fresh : Rich s (t+1) w) (older : Rich u t w)
    (out : Surround ask n (h+1) t (s ∪ u) w) (win : Wins ask k 0 w) :
    h + 4*(t+1) + d + 1 ≤ k := by
  induction h generalizing s u w k with
  | zero => omega
  | succ h ih =>
    obtain ⟨j,q,rfl,next⟩ := probe l r sep fresh older win
    rcases query l q with ⟨a,sub,tr,b,same⟩ |
      ⟨i,eq,a,b,asub,bsub,near,ta,tb,no,y,hy,hit⟩
    · unfold height at room
      have := necessary_tree tr (d := d) (by unfold threshold; omega) (by omega : 0 < t+1)
        ((fresh.sub sub).keep same) (next b)
      omega
    obtain rfl : h = i := by omega
    obtain ⟨x,hx⟩ := TreeLies.nonempty ta
    have sub := Set.union_subset asub bsub
    obtain ⟨far,saved⟩ := out.split r sep older sub
      ⟨y,.inr hy,hit⟩ ⟨x,.inl hx,no x hx⟩
    have hi := (fresh.sub asub).keep (q := q) (b := False) fun z hz => eq_false (no z hz)
    have lo := (fresh.sub bsub).pay (ask := ask) q False
    by_cases last : h = height (t+1) d
    · have := bottom last (by rwa [last]) ta tb r near (restrict sep sub Set.Subset.rfl)
        hi lo far saved (next False)
      omega
    have := ih (by omega) ta tb near hi lo saved (next False)
    omega

/-- The preceding allowance only has to pay for the last pair of trees.
The descent charges one question per level above them. -/
theorem descent (tp : 0 < t) (room : height t d + 2 ≤ n)
    (prev : height t d + 4*t + d ≤ cost n (t-1)) :
    n + 4*t + d + 1 ≤ cost n t := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1, by omega⟩
  have half : Half HarmonicLiftOrbit.cut i j 0 (i+1 + 4*(j+1) + d + 1) := by
    intro s u w k l r sep fresh older _ win
    have out : Surround HarmonicLiftOrbit.cut (i+1) (i+1) j (s ∪ u) w := by
      refine ⟨∅, by simp [Rich], by simp, ?_⟩
      intro a _ tr
      simpa using tr
    have := descend prev (by omega) l r sep fresh older out win
    omega
  have win := attained (i+1) (j+1)
  unfold Game at win
  rw [← extensions_nil] at win
  exact full_step half (fun h => (Nat.lt_irrefl 0 h).elim)
    (tree [] (i+1) (by simpa using prefix_represented (i+1)))
    (fun x hx => by simp [initial,hx]) (.inl rfl) win

/-- From the fourth height of each triangular plateau, improve the
uniform shift by one for allowances two through n - E(n) - 1.
Here the one-lie overhead E(n) is shift n + 4. -/
theorem plateau (offset : capacity (shift n+3) + 4 ≤ n)
    (lo : 2 ≤ t) (hi : t + shift n + 5 ≤ n) :
    n + 4*t + shift n + 1 ≤ cost n t := by
  induction t, lo using Nat.le_induction with
  | base =>
    have pos : 1 ≤ shift n := (shift_iff (by omega : 4 ≤ n)).mpr
      (by rw [show capacity (1+3) = 6 by decide]; omega)
    have size : shift n + 4 ≤ capacity (shift n+3) := by
      cases eq : shift n with
      | zero => omega
      | succ d =>
        have step := threshold_succ d
        have low := tall_enough d
        unfold threshold at step low
        omega
    apply descent (by decide) (by unfold height; omega)
    rw [show 2-1 = 1 by decide, one_price (by omega)]
    unfold height
    omega
  | succ t lo ih =>
    have := ih (by omega)
    apply descent (by omega) (by unfold height; omega)
    rw [Nat.add_sub_cancel]
    unfold height
    omega

private theorem ten (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ 4) : 10 + 4*t + 2 ≤ cost 10 t := by
  have test (d : ℕ) := shift_iff (d := d) (by decide : 4 ≤ 10)
  have low := (test 1).mpr (by decide)
  have high := mt (test 2).mp (by decide)
  have eq : shift 10 = 1 := by omega
  have := plateau (n := 10) (by rw [eq]; decide) lo (by omega)
  omega

theorem ten_two : 20 ≤ cost 10 2 := ten 2 (by decide) (by decide)

theorem ten_three : 24 ≤ cost 10 3 := ten 3 (by decide) (by decide)

theorem ten_four : 28 ≤ cost 10 4 := ten 4 (by decide) (by decide)

end Max.HarmonicLiftAnnulus
