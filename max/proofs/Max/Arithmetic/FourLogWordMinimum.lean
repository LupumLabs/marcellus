import Max.Arithmetic.FourLogWordCuts

/-! Exact six-minor word feasibility on an entire integer family. -/

namespace Max.Arithmetic.FourLogSeed

open FourLogProjection FourLogDescent FourLogProducer FourLogMinors FourLogSaturation
open FourLogReplay FourLogWordCuts FourLogPinned

set_option autoImplicit false

variable {p q c : Vector4} {E : ℕ} {h : Fin 4 → ℕ} {f : Family} {t : Terms}

theorem Fits.swap (ht : Fits p q c E t) : Fits p q c E t.swap := by
  obtain ⟨⟨span, basis, eq, hx, hy, hg⟩, hb⟩ := ht
  refine ⟨⟨?_, ?_, ?_, hy, hx, (Int.gcd_comm _ _).trans hg⟩, (max_comm _ _).le.trans hb⟩
  · intro z
    rw [span]
    have exch (a b : ℤ) : combine t.v t.u a b = combine t.u t.v b a := by
      funext i
      exact add_comm _ _
    exact ⟨fun ⟨a, b, he⟩ => ⟨b, a, he.trans (exch b a).symm⟩,
      fun ⟨a, b, he⟩ => ⟨b, a, he.trans (exch a b)⟩⟩
  · exact ((Rebased.swap (.refl t.swap) : Rebased t t.swap).content_eq).trans basis
  · exact ((Rebased.swap (.refl t.swap) : Rebased t t.swap).relation).trans eq

def Family.swap (f : Family) : Family := ⟨f.b, f.a, f.v, f.u, f.y, f.x⟩

theorem Family.eval_swap (f : Family) (k : ℤ) : f.swap.eval k = (f.eval k).swap := rfl

/-- Choose a single order for the entire line. The signed minor differences
are shift invariant, and all other range checks are symmetric. -/
def Family.orient (f : Family) : Family :=
  if Ordered (f.eval 0) then f else f.swap

theorem Family.fixed_orient (hf : Fixed f) : Fixed f.orient := by
  unfold orient
  split
  · exact hf
  · intro k i j
    have rev (r : ℤ) : minor (f.swap.eval r).u (f.swap.eval r).v i j =
        - minor (f.eval r).u (f.eval r).v i j := by
      simp only [eval_swap, Terms.swap, minor]
      ring
    rw [rev, rev, hf]

theorem Family.fits_orient {k : ℤ} (ht : Fits p q c E (f.eval k)) :
    Fits p q c E (f.orient.eval k) := by
  unfold orient
  split
  · exact ht
  · exact ht.swap

theorem Family.orient_covers {k : ℤ} (hf : Fixed f) (hr : Ready h t)
    (he : t = f.eval k ∨ t = (f.eval k).swap) :
    Ready h (f.orient.eval k) ∧ (f.orient.eval k).product h = t.product h := by
  unfold orient
  split
  · rename_i hd
    rcases he with rfl | rfl
    · exact ⟨hr, rfl⟩
    · exact ⟨hr.swap ((fixed_order hf k).mpr hd), (swap_product _ _).symm⟩
  · rename_i hd
    rcases he with rfl | rfl
    · exact absurd ((fixed_order hf k).mp hr.safe.det) hd
    · exact ⟨hr, rfl⟩

/-- Count includes duplicates and shifts that fail the range checks. -/
def Family.candidates (f : Family) (h : Fin 4 → ℕ) :=
  shifts f.a f.b f.u f.v ++ edges h f

theorem Family.candidates_length (f : Family) (h : Fin 4 → ℕ) :
    (f.candidates h).length ≤ 129 := by
  rw [candidates, List.length_append]
  exact Nat.add_le_add (shifts_length ..) (edges_length ..)

def Family.pool (f : Family) (h : Fin 4 → ℕ) (short : Bool) : List ℤ :=
  if short then shifts f.a f.b f.u f.v else f.candidates h

private def Family.allowed (f : Family) (h : Fin 4 → ℕ) (short : Bool) : List ℤ :=
  (f.pool h short).eraseDups.filter fun k => decide (Ready h (f.eval k))

private lemma Family.mem_allowed {short : Bool} (k : ℤ) :
    k ∈ f.allowed h short ↔ k ∈ f.pool h short ∧ Ready h (f.eval k) := by
  simp [allowed]

lemma Family.covers (hf : Fixed f) {k : ℤ} (hr : Ready h (f.eval k)) :
    ∃ j ∈ f.candidates h, Ready h (f.eval j) ∧ (f.eval j).product h ≤ (f.eval k).product h := by
  obtain ⟨j, hj, hready, le⟩ := restricted h f.a f.b f.u f.v (fun m => Ready h (f.eval m))
    (edges h f) (fun _ ok out => ⟨ready_inside hf ok out (.inl rfl),
      ready_inside hf ok out (.inr rfl)⟩) hr
  exact ⟨j, hj, hready, le⟩

/-- Try the unconstrained minimizer before computing any word crossings.
For a family with fixed minors, a failed order rules out the entire line. -/
def Family.bestOn (f : Family) (h : Fin 4 → ℕ) (short : Bool) : Option Terms :=
  if Ordered (f.eval 0) then
    let t := f.eval (bestShift h f.a f.b f.u f.v)
    if Ready h t then some t else
      match f.allowed h short with
      | [] => none
      | k :: ks => some (f.eval ((k :: ks).minOn (fun i => (f.eval i).product h)
          (List.cons_ne_nil _ _)))
  else none

theorem Family.bestOn_spec (hf : Fixed f) {short : Bool} (P : ℤ → Prop)
    (cover : ∀ k, Ready h (f.eval k) → P k →
      ∃ j ∈ f.pool h short, Ready h (f.eval j) ∧ (f.eval j).product h ≤ (f.eval k).product h) :
    match f.bestOn h short with
    | none => ∀ k, Ready h (f.eval k) → ¬ P k
    | some t => (∃ k, t = f.eval k ∧ Ready h t) ∧
        ∀ k, Ready h (f.eval k) → P k → t.product h ≤ (f.eval k).product h := by
  unfold bestOn
  by_cases hd : Ordered (f.eval 0)
  case neg =>
    rw [if_neg hd]
    exact fun k hr _ => hd ((fixed_order hf k).mp hr.safe.det)
  rw [if_pos hd]
  dsimp only
  by_cases hr : Ready h (f.eval (bestShift h f.a f.b f.u f.v))
  · rw [if_pos hr]
    exact ⟨⟨_, rfl, hr⟩, fun k _ _ => bestShift_min h _ _ _ _ k⟩
  rw [if_neg hr]
  cases ck : f.allowed h short with
  | nil =>
    intro k hk hp
    obtain ⟨j, hj, hr, _⟩ := cover k hk hp
    have hm := (mem_allowed (f := f) (h := h) (short := short) j).mpr ⟨hj, hr⟩
    rw [ck] at hm
    contradiction
  | cons k ks =>
    let fee := fun i => (f.eval i).product h
    have hm : (k :: ks).minOn fee (List.cons_ne_nil _ _) ∈ f.allowed h short := by
      rw [ck]
      exact List.minOn_mem ..
    refine ⟨⟨_, rfl, ((mem_allowed _).mp hm).2⟩, ?_⟩
    intro j hj hp
    obtain ⟨i, hm, hi, le⟩ := cover j hj hp
    have hi := (mem_allowed (f := f) (h := h) (short := short) i).mpr ⟨hm, hi⟩
    rw [ck] at hi
    exact (List.apply_minOn_le_of_mem (f := fee) hi).trans le

/-- Minimum among all ready shifts when the minors are fixed. -/
def Family.best (f : Family) (h : Fin 4 → ℕ) : Option Terms := f.bestOn h false

theorem Family.best_spec (hf : Fixed f) (h : Fin 4 → ℕ) :
    match f.best h with
    | none => ∀ k, ¬ Ready h (f.eval k)
    | some t => (∃ k, t = f.eval k ∧ Ready h t) ∧
        ∀ k, Ready h (f.eval k) → t.product h ≤ (f.eval k).product h := by
  have spec := Family.bestOn_spec (h := h) (short := false) hf (fun _ => True)
    (fun _ hr _ => Family.covers hf hr)
  unfold best
  cases eq : f.bestOn h false <;> rw [eq] at spec <;> simpa using spec

open FourLogExponentScan

/-- Cover both orientations with a single one-dimensional minimization. -/
def Seed.wordPair (s : Seed p q c) (h : Fin 4 → ℕ) (x y : ℤ) :=
  (s.family x y).orient.best h

variable (s : Seed p q c)

theorem Seed.wordPair_sound {x y : ℤ} (he : Eligible E x y) (ht : s.wordPair h x y = some t) :
    Fits p q c E t ∧ Ready h t := by
  have spec := Family.best_spec (Family.fixed_orient (family_fixed s x y)) h
  unfold wordPair at ht
  rw [ht] at spec
  obtain ⟨⟨k, rfl, hr⟩, _⟩ := spec
  exact ⟨Family.fits_orient (s.family_spec he k), hr⟩

theorem Seed.wordPair_covers (ht : Fits p q c E t) (hr : Ready h t) :
    ∃ x y w, Eligible E x y ∧ s.wordPair h x y = some w ∧ w.product h ≤ t.product h := by
  obtain ⟨x, y, k, he, eq⟩ := s.realizes ht.1 ht.2
  obtain ⟨hs, hp⟩ := Family.orient_covers (family_fixed s x y) hr eq
  have spec := Family.best_spec (Family.fixed_orient (family_fixed s x y)) h
  cases hw : (s.family x y).orient.best h with
  | none => rw [hw] at spec; exact absurd hs (spec k)
  | some w =>
    rw [hw] at spec
    exact ⟨x, y, w, he, hw, (spec.2 k hs).trans_eq hp⟩

end Max.Arithmetic.FourLogSeed
