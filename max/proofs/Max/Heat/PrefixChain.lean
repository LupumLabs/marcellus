import Max.Heat.HarmonicLiftReset

/-! # A nested cover for weighted prefix search

Each prefix contributes one unit to every word below it. Track the
remaining heights from the innermost prefix outwards. An affirmative
reply can discard the outermost layer because every miss pays one. -/

namespace Max.PrefixChain

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open scoped Classical

set_option autoImplicit false

/-- Confirm the innermost prefix or split it at its next bit. -/
inductive Plan : List ℕ → ℕ → Prop where
  | stop {hs : List ℕ} {k : ℕ} (zero : ∀ h ∈ hs, h = 0) : Plan hs k
  | confirm {h k : ℕ} {hs : List ℕ}
      (no : Plan hs k) (yes : Plan (h :: (h :: hs).dropLast) k) :
      Plan (h :: hs) (k+1)
  | split {h k : ℕ} {hs : List ℕ}
      (no : Plan (h :: hs) k) (yes : Plan (h :: ((h+1) :: hs).dropLast) k) :
      Plan ((h+1) :: hs) (k+1)

variable {n t k : ℕ} {p q x : Word} {ps : List Word}

theorem Plan.pad {hs : List ℕ} {m : ℕ} (plan : Plan hs k) (le : k ≤ m) : Plan hs m := by
  induction plan generalizing m with
  | stop zero => exact .stop zero
  | confirm _ _ no yes =>
    cases m with
    | zero => omega
    | succ m => exact .confirm (no (by omega)) (yes (by omega))
  | split _ _ no yes =>
    cases m with
    | zero => omega
    | succ m => exact .split (no (by omega)) (yes (by omega))

def Nested (n : ℕ) (ps : List Word) : Prop :=
  (∀ p ∈ ps, p.length ≤ n) ∧ ps.Pairwise fun p q => q <+: p

def heights (n : ℕ) (ps : List Word) := ps.map fun p => n - p.length

def hits (x : Word) : List Word → ℕ
  | [] => 0
  | p :: ps => hits x ps + if p <+: x then 1 else 0

/-- Repeated prefixes count with multiplicity. -/
def weight (n : ℕ) (ps : List Word) (x : Word) :=
  if x.length = n then hits x ps else 0

private theorem Nested.tail (s : Nested n (p :: ps)) : Nested n ps :=
  ⟨fun q h => s.1 q (by simp [h]), (List.pairwise_cons.mp s.2).2⟩

private theorem Nested.push (s : Nested n (p :: ps)) (ext : p <+: q)
    (fit : q.length ≤ n) : Nested n (q :: (p :: ps)) := by
  refine ⟨List.forall_mem_cons.mpr ⟨fit, s.1⟩, List.pairwise_cons.mpr ⟨?_, s.2⟩⟩
  exact List.forall_mem_cons.mpr ⟨ext, fun r hr =>
    ((List.pairwise_cons.mp s.2).1 r hr).trans ext⟩

private theorem Nested.sub {qs : List Word} (s : Nested n ps) (le : qs.Sublist ps) :
    Nested n qs :=
  ⟨fun q h => s.1 q (le.subset h), s.2.sublist le⟩

private theorem discard (x : Word) (ps : List Word) :
    hits x ps ≤ hits x ps.dropLast + 1 := by
  induction ps with
  | nil => simp [hits]
  | cons p ps ih =>
    cases ps with
    | nil => simp [hits]; split <;> decide
    | cons q qs => simp only [List.dropLast_cons_cons, hits] at *; omega

private theorem accept (n : ℕ) (ps : List Word) (q : Word) :
    update cut (weight n ps) q True ≤ weight n (q :: ps.dropLast) := by
  intro x
  have := discard x ps
  by_cases len : x.length = n
  · by_cases hit : q <+: x <;> simp [update, cut, weight, hits, len, hit] <;> omega
  simp [update, weight, len]

private theorem reject (n : ℕ) (p : Word) (ps : List Word) :
    update cut (weight n (p :: ps)) p False ≤ weight n ps := by
  intro x
  by_cases hit : p <+: x <;> by_cases len : x.length = n <;>
    simp [update, cut, weight, hits, len, hit]

private theorem other (room : p.length < n) (ps : List Word) :
    update cut (weight n (p :: ps)) (p ++ [true]) False ≤
      weight n ((p ++ [false]) :: ps) := by
  intro x
  by_cases len : x.length = n
  · by_cases hit : p <+: x
    · obtain ⟨s, rfl⟩ := hit
      cases s with
      | nil => simp at len; omega
      | cons b s => cases b <;> simp [update, cut, weight, len, hits, List.IsPrefix]
    apply (update_le _ _ _).trans
    simp [weight, hits, len, hit]
  simp [update, weight, len]

private theorem terminal (s : Nested n ps) (zero : ∀ h ∈ heights n ps, h = 0) :
    Done (weight n ps) := by
  cases ps with
  | nil => simp [Done, weight, hits]
  | cons p ps =>
    have full (q : Word) (hq : q ∈ p :: ps) : q.length = n := by
      have := zero _ (List.mem_map_of_mem (f := fun r : Word => n - r.length) hq)
      have := s.1 q hq
      omega
    have unique (x : Word) (pos : 0 < weight n (p :: ps) x) : x = p := by
      simp only [weight, apply_ite (0 < ·), lt_self_iff_false, if_false_right] at pos
      have witness (qs : List Word) (live : 0 < hits x qs) : ∃ q ∈ qs, q <+: x := by
        induction qs with
        | nil => simp [hits] at live
        | cons q qs ih =>
          by_cases h : q <+: x
          · exact ⟨q, by simp, h⟩
          simp [hits, h] at live
          obtain ⟨r, hr, hit⟩ := ih live
          exact ⟨r, by simp [hr], hit⟩
      obtain ⟨q, hq, hit⟩ := witness _ pos.2
      have pre : q <+: p := (List.forall_mem_cons.mpr
        ⟨List.prefix_rfl, (List.pairwise_cons.mp s.2).1⟩ : ∀ q ∈ p :: ps, q <+: p) q hq
      exact (hit.eq_of_length ((full q hq).trans pos.1.symm)).symm.trans
        (pre.eq_of_length ((full q hq).trans (full p (by simp)).symm))
    exact fun x hx y hy => (unique x hx).trans (unique y hy).symm

/-- The same height plan works in every physical orientation of the chain. -/
theorem Plan.wins {hs : List ℕ} (plan : Plan hs k) (s : Nested n ps)
    (shape : heights n ps = hs) : Wins cut k 0 (weight n ps) := by
  induction plan generalizing ps with
  | stop zero => exact done (terminal s (shape.symm ▸ zero))
  | @confirm h k hs _ _ no yes =>
    cases ps with
    | nil => simp [heights] at shape
    | cons p ps =>
      simp only [heights, List.map_cons, List.cons.injEq] at shape
      apply step p
      intro b
      by_cases hb : b
      · rw [eq_true hb]
        apply Wins.weaken _ (accept n (p :: ps) p)
        apply yes ((s.push List.prefix_rfl (s.1 p (by simp))).sub
          ((List.dropLast_sublist _).cons_cons p))
        simp only [heights, List.map_cons, List.map_dropLast, shape.1, shape.2]
      rw [eq_false hb]
      exact (no s.tail shape.2).weaken (reject n p ps)
  | @split h k hs _ _ no yes =>
    cases ps with
    | nil => simp [heights] at shape
    | cons p ps =>
      simp only [heights, List.map_cons, List.cons.injEq] at shape
      have room : p.length < n := by omega
      have len : n - (p.length + 1) = h := by omega
      have child (b : Bool) := s.push (List.prefix_append p [b]) (by simp; omega)
      apply step (p ++ [true])
      intro b
      by_cases hb : b
      · rw [eq_true hb]
        apply Wins.weaken _ (accept n (p :: ps) _)
        apply yes ((child true).sub ((List.dropLast_sublist _).cons_cons _))
        simp only [heights, List.map_cons, List.map_dropLast, List.length_append,
          List.length_singleton, len, shape.1, shape.2]
      rw [eq_false hb]
      apply Wins.weaken _ (other room ps)
      apply no ((child false).sub ((List.Sublist.refl ps).cons p |>.cons_cons _))
      simp [heights, len, shape.2]

private theorem roots (n t : ℕ) : Nested n (List.replicate t []) := by
  induction t with
  | zero => simp [Nested]
  | succ t ih =>
    rw [List.replicate_succ]
    exact ⟨List.forall_mem_cons.mpr ⟨Nat.zero_le _, ih.1⟩, List.pairwise_cons.mpr
      ⟨fun q h => by simp [List.eq_of_mem_replicate h], ih.2⟩⟩

private theorem hits_roots (x : Word) (t : ℕ) : hits x (List.replicate t []) = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, hits, ih]

theorem Plan.game (plan : Plan (List.replicate (t+1) n) k) : Game n t k := by
  have eq : initial {x : Word | x.length = n} t = weight n (List.replicate (t+1) []) := by
    funext x
    simp [initial, weight, hits_roots]
  rw [Game, Sequential, eq]
  exact plan.wins (roots ..) (by simp [heights])

/-- The accepted block has two extra layers over the whole-tree baseline. -/
theorem Plan.accepted {r : ℕ} (fit : r ≤ n) (pos : 0 < t)
    (plan : Plan ((n-r) :: (n-r) :: List.replicate (t-1) n) k) :
    HarmonicLiftReset.Accepted n r t k := by
  let p := List.replicate r false
  let ps := List.replicate (t-1) ([] : Word)
  have len : p.length ≤ n := by simpa [p]
  have single : Nested n (p :: ps) :=
    ⟨List.forall_mem_cons.mpr ⟨len, (roots n (t-1)).1⟩, List.pairwise_cons.mpr
      ⟨fun q h => by simp [List.eq_of_mem_replicate h], (roots n (t-1)).2⟩⟩
  have eq : HarmonicLiftReset.accepted n p t = weight n (p :: p :: ps) := by
    funext x
    by_cases hit : p <+: x <;>
      simp [HarmonicLiftReset.accepted, weight, hits, hit, ps, hits_roots, Nat.sub_add_cancel pos]
  unfold HarmonicLiftReset.Accepted
  rw [eq]
  exact plan.wins (single.push List.prefix_rfl len) (by simp [heights, ps, p])

end Max.PrefixChain
