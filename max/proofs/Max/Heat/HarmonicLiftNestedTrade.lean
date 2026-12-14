import Max.Heat.HarmonicLiftDensity

/-! # Trading a second digit against a lie

Keep the reserve across two nested fresh halves. If the inner split
is followed by a probe confined to its fresh side, the other half of
the original tree can supply the missing credit. -/

namespace Max.HarmonicLiftNestedTrade

open AdaptiveProbes BatchedProbes HarmonicLiftRoot HarmonicLiftOutsider
open HarmonicLiftDensity HarmonicLiftBatches TreeLies

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n t k L : ℕ} {s u v : Set A}
  {w : A → ℕ} {q : Q}

private theorem off (sep : Apart ask s u) (hit : ∃ x ∈ s, ask q x)
    (miss : ∃ y ∈ s, ¬ask q y) : ¬∃ z ∈ u, ask q z := by
  obtain ⟨y,hy,no⟩ := miss
  exact fun yes => no (sep.2 q hit yes y (.inl hy))

/-- One quarter is fresh. The other two blocks have paid once and
twice in either order. Two more questions either retain a smaller game or
restore the original half-game with one fewer lie. -/
private theorem quarter (small : L ≤ cost (n+1) (t+2) + 1)
    (low : L ≤ cost (n+3) (t+1) + 1)
    (l : Tree ask (n+1) s) (r : Tree ask (n+1) u) (far : Tree ask (n+2) v)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (fresh : Rich s (t+2) w) (middle : Rich u t w) (older : Rich v t w)
    (strong : Rich u (t+1) w ∨ Rich v (t+1) w)
    (win : Wins ask k 0 w) : L ≤ k := by
  obtain ⟨j,p,rfl,next⟩ := probe l r near fresh middle win
  rcases query l p with ⟨a,sub,tr,b,same⟩ | ⟨i,eq,a,b,ls,rs,sep,ta,tb,no,y,hy,hit⟩
  · have := cost_le.mpr (game_of_tree tr ((fresh.sub sub).keep same) (next b))
    omega
  obtain rfl : n = i := by omega
  obtain ⟨x,hx⟩ := TreeLies.nonempty ta
  have yes : ∃ z ∈ s, ask p z := ⟨y, rs hy, hit⟩
  have miss : ∃ z ∈ s, ¬ask p z := ⟨x, ls hx, no x hx⟩
  have high := (fresh.sub ls).keep (q := p) (b := False) fun z hz => eq_false (no z hz)
  have mid := (fresh.sub rs).pay (ask := ask) p False
  have missU := off near yes miss
  have missV := off (restrict outer Set.subset_union_left Set.Subset.rfl) yes miss
  have sub := Set.union_subset ls rs
  have across := restrict near sub (Set.Subset.refl u)
  have edge := restrict outer (Set.union_subset_union sub (Set.Subset.refl u)) (Set.Subset.refl v)
  obtain ⟨i,q,rfl,more⟩ := probe ta tb sep high mid (next False)
  by_cases hitB : ∃ z ∈ b, ask q z
  · have arm : ∃ z, Tree ask (n+1) z ∧ Apart ask (a ∪ b) z ∧
        Rich z (t+1) (update ask w p False) := by
      rcases strong with strong | strong
      · exact ⟨u, r, across, strong.miss missU⟩
      obtain ⟨z, _, zs, _, _, tz, _, _⟩ := far
      exact ⟨z, tz, restrict outer (sub.trans Set.subset_union_left) zs,
        (strong.miss missV).sub zs⟩
    obtain ⟨z,tz,apart,live⟩ := arm
    obtain ⟨ans,c,_,tc,ac,hi,lo⟩ := spare tb tz sep apart high mid live (.inl hitB)
    have h : cost (n+1) (t+2) ≤ i+1 := cost_le.mpr (game_of_half ta tc ac hi lo (more ans))
    omega
  by_cases hitA : ∃ z ∈ a, ask q z
  · have missB : ¬ask q y := fun h => hitB ⟨y,hy,h⟩
    have offU := off across (q := q) (hitA.imp fun _ h => ⟨.inl h.1,h.2⟩)
      ⟨y,.inr hy,missB⟩
    have offV := off edge (q := q) (hitA.imp fun _ h => ⟨.inl (.inl h.1),h.2⟩)
      ⟨y,.inl (.inr hy),missB⟩
    have block := merge (merge ta tb sep) r across
    have live := (high.pay (ask := ask) q False).join (mid.miss hitB)
    have h : cost (n+3) (t+1) ≤ i+1 := by
      rcases strong with strong | strong
      · exact cost_le.mpr (game_of_half block far edge
          (live.join ((strong.miss missU).miss offU)) ((older.miss missV).miss offV) (more False))
      have rev : Apart ask v ((a ∪ b) ∪ u) :=
        ⟨edge.1.symm, fun p h₁ h₂ z hz => edge.2 p h₂ h₁ z (by rwa [Set.union_comm])⟩
      have weak : Rich (a ∪ b) t (update ask (update ask w p False) q False) :=
        fun z hz => Nat.lt_of_succ_lt (live z hz)
      exact cost_le.mpr (game_of_half far block rev ((strong.miss missV).miss offV)
        (weak.join ((middle.miss missU).miss offU)) (more False))
    omega
  have h : cost (n+1) (t+2) ≤ i+1 :=
    cost_le.mpr (game_of_half ta tb sep (high.miss hitA) (mid.miss hitB) (more False))
  omega

private theorem half (small : L ≤ cost (n+1) (t+2) + 1)
    (medium : L ≤ cost (n+2) (t+2)) (low : L ≤ cost (n+3) (t+1))
    (l : Tree ask (n+2) s) (far : Tree ask (n+2) v) (sep : Apart ask s v)
    (fresh : Rich s (t+2) w) (older : Rich v t w)
    (win : Wins ask k 0 w) : L+1 ≤ k := by
  obtain ⟨j,p,rfl,next⟩ := probe l far sep fresh older win
  rcases query l p with ⟨a,sub,tr,b,same⟩ | ⟨i,eq,a,b,ls,rs,near,ta,tb,no,y,hy,hit⟩
  · have := cost_le.mpr (game_of_tree tr ((fresh.sub sub).keep same) (next b))
    omega
  obtain rfl : i = n+1 := by omega
  obtain ⟨x,hx⟩ := TreeLies.nonempty ta
  have miss := off sep (q := p) ⟨y,rs hy,hit⟩ ⟨x,ls hx,no x hx⟩
  have high := (fresh.sub ls).keep (q := p) (b := False) fun z hz => eq_false (no z hz)
  exact Nat.succ_le_succ (quarter small (by omega) ta tb far near
    (restrict sep (Set.union_subset ls rs) Set.Subset.rfl) high
    (fun z hz => Nat.lt_of_succ_lt ((fresh.sub rs).pay p False z hz))
    (older.miss miss) (.inl ((fresh.sub rs).pay p False)) (next False))

/-- A third probe either leaves a quarter with its reserve, exposes the
fresh block beside an untouched far half, or restores the whole tree. -/
private theorem third (small : L ≤ cost (n+1) (t+2) + 1)
    (low : L ≤ cost (n+3) (t+1))
    (l : Tree ask (n+1) s) (r : Tree ask (n+1) u) (far : Tree ask (n+2) v)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (fresh : Rich s (t+2) w) (middle : Rich u (t+1) w) (older : Rich v (t+1) w)
    (win : Wins ask k 0 w) : L+1 ≤ k := by
  obtain ⟨j,p,rfl,next⟩ := probe l r near fresh middle win
  have both (b : Prop) (same : ∀ x ∈ s ∪ u, ask p x = b) : L+1 ≤ j+1 :=
    Nat.succ_le_succ (quarter small (by omega) l r far near outer
      (fresh.keep fun x h => same x (.inl h)) (middle.pay p b)
      (older.pay p b) (.inl (middle.keep fun x h => same x (.inr h))) (next b))
  by_cases outside : ∃ x ∈ v, ask p x
  · by_cases inside : ∃ x ∈ s ∪ u, ask p x
    · exact both True fun x hx => eq_true (outer.2 p inside outside x (.inl hx))
    exact both False fun x hx => eq_false fun yes => inside ⟨x,hx,yes⟩
  by_cases mid : ∃ x ∈ u, ask p x
  · by_cases hit : ∃ x ∈ s, ask p x
    · exact both True fun x hx => eq_true (near.2 p hit mid x hx)
    exact Nat.succ_le_succ (quarter small (by omega) l r far near outer
      (fresh.miss hit) (middle.pay p False) (older.pay p False)
      (.inr (older.miss outside)) (next False))
  have all := ((fresh.pay (ask := ask) p False).join (middle.miss mid)).join (older.miss outside)
  exact Nat.succ_le_succ (low.trans (cost_le.mpr (game_of_tree
    (merge (merge l r near) far outer) all (next False))))

/-- The first cut leaves one whole fresh child on some answer. -/
theorem height_step (n t : ℕ) : cost n (t+1) + 1 ≤ cost (n+1) (t+1) := by
  have half : Half HarmonicLiftOrbit.cut n t 0 (cost n (t+1) + 1) := by
    intro s u w k l _ _ fresh _ _ win
    exact Nat.succ_le_succ (cost_le.mpr (game_of_tree l fresh win))
  have win := attained (n+1) (t+1)
  unfold Game at win
  rw [← extensions_nil] at win
  exact full_step half (fun h => (Nat.lt_irrefl 0 h).elim)
    (tree [] (n+1) (prefix_represented _)) (fun x hx => by simp [initial,hx]) (.inl rfl) win

private theorem bound (small : L ≤ cost (n+1) (t+2) + 1)
    (low : L ≤ cost (n+3) (t+1)) : L+3 ≤ cost (n+3) (t+2) := by
  have medium : L ≤ cost (n+2) (t+2) := small.trans (height_step (n+1) (t+1))
  have start : Half HarmonicLiftOrbit.cut (n+2) (t+1) 0 (L+3) := by
    intro s v w k l far sep fresh older _ win
    obtain ⟨j,p,rfl,next⟩ := probe l far sep fresh older win
    rcases query l p with ⟨a,sub,tr,b,same⟩ | ⟨i,eq,a,b,ls,rs,near,ta,tb,no,y,hy,hit⟩
    · have := half small medium low tr far (restrict sep sub Set.Subset.rfl)
        ((fresh.sub sub).keep same) (older.pay p b) (next b)
      omega
    obtain rfl : i = n+1 := by omega
    obtain ⟨x,hx⟩ := TreeLies.nonempty ta
    have miss := off sep (q := p) ⟨y,rs hy,hit⟩ ⟨x,ls hx,no x hx⟩
    have high := (fresh.sub ls).keep (q := p) (b := False) fun z hz => eq_false (no z hz)
    have := third small low ta tb far near
      (restrict sep (Set.union_subset ls rs) Set.Subset.rfl) high
      ((fresh.sub rs).pay p False) (older.miss miss) (next False)
    omega
  have win := attained (n+3) (t+2)
  unfold Game at win
  rw [← extensions_nil] at win
  exact full_step start (fun h => (Nat.lt_irrefl 0 h).elim)
    (tree [] (n+3) (prefix_represented _)) (fun x hx => by simp [initial,hx]) (.inl rfl) win

/-- Every winning budget permits either four fewer probes at two fewer
digits or three fewer probes at one fewer lie. -/
theorem trade (large : 3 ≤ n) (pos : 2 ≤ t) :
    min (cost (n-2) t + 4) (cost n (t-1) + 3) ≤ cost n t := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i+3 := ⟨n-3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, t = j+2 := ⟨t-2, by omega⟩
  rw [show i+3-2 = i+1 by omega, show j+2-1 = j+1 by omega]
  have := bound (n := i) (t := j)
    (L := min (cost (i+1) (j+2) + 1) (cost (i+3) (j+1))) (min_le_left ..) (min_le_right ..)
  omega

end Max.HarmonicLiftNestedTrade
