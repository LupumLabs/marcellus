import Max.Heat.HarmonicLiftNestedTrade
import Max.Heat.HarmonicLiftResetWidth

/-! # Recovering a reset from unrestricted prefix search

Follow rejections down a fresh block. The first probe constant on it can
supply an accepted continuation. One level past the last affordable reset,
a probe on the adjacent sibling instead gives a game one digit shorter.
-/

namespace Max.HarmonicLiftDiagonal

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open HarmonicLiftDensity HarmonicLiftReset
open scoped Classical

set_option autoImplicit false

variable {n r k t e : ℕ} {p q x : Word}

/-- Weights before the checkpoint, with the exterior generalized to e. -/
noncomputable def block (n : ℕ) (p : Word) (t e : ℕ) (x : Word) :=
  if x.length = n then (if p <+: x then t+1 else e) else 0

private theorem child (room : p.length < x.length) (hit : p <+: x) :
    p ++ [false] <+: x ↔ ¬ p ++ [true] <+: x := by
  obtain ⟨s, rfl⟩ := hit
  cases s with
  | nil => simp at room
  | cons b s => cases b <;> simp [List.IsPrefix]

private theorem symm (rp : p <+: q) {a : Word} (ra : p <+: a) (eq : q.length = a.length)
    (b : Prop) (win : Wins cut k 0 (update cut (block n p t e) q b)) :
    Wins cut k 0 (update cut (block n p t e) a b) := by
  refine (equivalent (n := n) ?_ ?_ rp ra eq b).mp win
  · intro y pos
    by_contra bad
    simp [block,bad] at pos
  intro y z yl zl hy hz
  simp [block,yl,zl,hy,hz]

/-- A negative reply on one child suffices to pay for the whole split. -/
private theorem unsplit (room : p.length < n)
    (no : Wins cut k 0 (update cut (block n p t e) (p ++ [true]) False)) :
    Wins cut (k+1) 0 (block n p t e) := by
  apply step (p ++ [true])
  intro b
  by_cases yes : b
  · rw [eq_true yes]
    apply symm (q := p ++ [false]) (List.prefix_append ..) (List.prefix_append ..) (by simp)
    apply no.weaken
    intro y
    by_cases len : y.length = n
    · by_cases hit : p <+: y
      · simp [update,cut,child (room.trans_eq len.symm) hit]
      have off (b : Bool) : ¬ p ++ [b] <+: y := fun h => hit ((List.prefix_append ..).trans h)
      simp [update,cut,off]
    simp [update,block,len]
  rwa [eq_false yes]

private theorem before_split (room : p.length < n) :
    update cut (block n p t t) (p ++ [true]) False = block n (p ++ [false]) t t := by
  funext y
  by_cases len : y.length = n
  · by_cases hit : p <+: y
    · simp [update,cut,block,len,hit,child (room.trans_eq len.symm) hit]
    have off (b : Bool) : ¬ p ++ [b] <+: y := fun h => hit ((List.prefix_append ..).trans h)
    simp [update,cut,block,len,hit,off]
  simp [update,block,len]

private theorem root : block n [] t t = initial {x | x.length = n} t := by
  funext y
  simp [block,initial]

private abbrev zero (r : ℕ) : Word := List.replicate r false

private theorem shorter (fit : r ≤ n) (win : Wins cut k 0 (block n (zero r) t t)) :
    Game n t (k+r) := by
  induction r generalizing k with
  | zero => rwa [show zero 0 = [] by rfl,root] at win
  | succ r ih =>
    have room : (zero r).length < n := by simpa [zero] using fit
    rw [show zero (r+1) = zero r ++ [false] by exact List.replicate_succ', ← before_split room] at win
    rw [show k+(r+1) = k+1+r by omega]
    exact ih (by omega) (unsplit room win)

private theorem probe {w : Word → ℕ} (win : Wins cut (k+1) 0 w) :
    ∃ q, ∀ b, Wins cut k 0 (update cut w q b) := by
  rcases win with stop | ⟨q,_,more⟩
  · exact ⟨[], fun b => (done stop : Wins cut k 0 w).weaken (update_le [] b)⟩
  exact ⟨q,more⟩

private theorem classify (p q : Word) :
    (∃ b : Prop, ∀ x : Word, p <+: x → cut q x = b) ∨
    ∃ (b : Bool) (s : Word), q = p ++ (b :: s) := by
  by_cases up : q <+: p
  · exact .inl ⟨True,fun _ h => eq_true (up.trans h)⟩
  by_cases down : p <+: q
  · obtain ⟨s,rfl⟩ := down
    cases s with
    | nil => simp at up
    | cons b s => exact .inr ⟨b,s,rfl⟩
  exact .inl ⟨False,fun _ h => eq_false fun yes =>
    down ((List.prefix_or_prefix_of_prefix yes h).resolve_left up)⟩

private theorem advance (room : p.length < n)
    (win : Wins cut (k+1) 0 (block n p t t)) :
    Wins cut k 0 (accepted n p t) ∨ Wins cut k 0 (block n (p ++ [false]) t t) := by
  obtain ⟨q,more⟩ := probe win
  rcases classify p q with ⟨b,same⟩ | ⟨b,s,rfl⟩
  · left
    apply (more b).weaken
    intro y
    by_cases hit : p <+: y
    · simp [accepted,update,block,same y hit,hit]
    by_cases len : y.length = n <;> simp [accepted,update,block,len,hit]
    split <;> omega
  right
  rw [← before_split room]
  have deep := symm (List.prefix_append ..) (a := p ++ (true :: s)) (List.prefix_append ..)
    (by simp) False (more False)
  apply deep.weaken
  intro y
  have sub : cut (p ++ (true :: s)) y → cut (p ++ [true]) y :=
    (show p ++ [true] <+: p ++ (true :: s) from ⟨s, by simp⟩).trans
  by_cases hit : cut (p ++ (true :: s)) y
  · simp [update,hit,sub hit]
  simp [update,hit]
  split <;> omega

-- Insert the fixed bit at the same depth on every path.
private def insert : ℕ → Word → Word
  | 0, x => false :: x
  | _+1, [] => []
  | r+1, b :: x => b :: insert r x

private theorem length (fit : r ≤ x.length) : (insert r x).length = x.length + 1 := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    cases x with
    | nil => simp at fit
    | cons b x => simp [insert,ih (x := x) (by simpa using fit)]

private theorem inject (r : ℕ) : Function.Injective (insert r) := by
  induction r with
  | zero => exact fun _ _ h => (List.cons.inj h).2
  | succ r ih =>
    rintro (_ | ⟨a,x⟩) (_ | ⟨b,y⟩) eq <;> simp [insert] at eq ⊢
    exact ⟨eq.1,ih eq.2⟩

private theorem read (r : ℕ) (q : Word) :
    ∃ u : Word, ∃ b : Prop, ∀ y : Word, r ≤ y.length → (q <+: insert r y ↔ b ∧ u <+: y) := by
  induction r generalizing q with
  | zero =>
    cases q with
    | nil => exact ⟨[],True,fun _ _ => by simp⟩
    | cons b q => exact ⟨q,b = false, fun _ _ => List.cons_prefix_cons⟩
  | succ r ih =>
    cases q with
    | nil => exact ⟨[],True,fun _ _ => by simp⟩
    | cons a q =>
      obtain ⟨u,b,test⟩ := ih q
      refine ⟨a :: u,b,?_⟩
      rintro (_ | ⟨c,y⟩) fit
      · simp at fit
      simp only [insert,List.cons_prefix_cons,test y (by simpa using fit)]
      exact and_left_comm

private theorem inserted (fit : p.length ≤ x.length) (b : Bool) :
    p ++ [b] <+: insert p.length x ↔ p <+: x ∧ b = false := by
  induction p generalizing x with
  | nil => simp [insert,List.cons_prefix_cons]
  | cons a p ih =>
    cases x with
    | nil => simp at fit
    | cons c x => simp [insert,List.cons_prefix_cons,ih (x := x) (by simpa using fit),and_assoc]

-- The weight of the adjacent sibling does not enter the compression.
private noncomputable def flank (n : ℕ) (p : Word) (t e : ℕ) (x : Word) :=
  if x.length = n then
    (if p ++ [false] <+: x then t+1 else if p <+: x then e else t) else 0

private theorem suppress (fit : p.length ≤ n)
    (win : Wins cut k 0 (flank (n+1) p t e)) : Wins cut k 0 (block n p t t) := by
  apply simulate (insert p.length) (inject _).injOn _ _ win
  · intro y
    by_cases len : y.length = n
    · have room := fit.trans_eq len.symm
      have parent : p <+: insert p.length y → p <+: y := by
        intro h
        have hi := child (show p.length < (insert p.length y).length by rw [length room]; omega) h
        simp [inserted room] at hi
        exact hi
      by_cases hit : p <+: y
      · simp [block,flank,inserted room,hit,length room,len]
      simp [block,flank,inserted room,hit,length room,len,mt parent hit]
    simp [block,len]
  intro q
  obtain ⟨u,b,test⟩ := read p.length q
  refine ⟨u,fun a => b ∧ a,fun y hy => propext (test y ?_)⟩
  by_contra bad
  have ne : y.length ≠ n := by omega
  simp [block,ne] at hy

private theorem adjacent {w : Word → ℕ} (s : Word)
    (bound : flank n p t e ≤ w)
    (win : Wins cut k 0 (update cut w (p ++ (true :: s)) False)) :
    Wins cut k 0 (flank n p t (e-1)) := by
  apply win.weaken
  intro y
  have le := bound y
  by_cases yes : cut (p ++ (true :: s)) y
  · obtain ⟨z,rfl⟩ := yes
    simp [flank,update,cut,List.IsPrefix] at le ⊢
    split_ifs at * <;> omega
  rw [update,if_pos (eq_false yes)]
  unfold flank at le ⊢
  split_ifs at le ⊢ <;> first | exact le | exact le_trans (Nat.sub_le ..) le

private theorem extra (fit : r ≤ n) (pos : 0 < t)
    (win : Wins cut (k+1) 0 (block (n+1) (zero (r+1)) t t)) :
    Accepted (n+1) r t (k+1) ∨ Wins cut k 0 (flank (n+1) (zero r) t (t-1)) ∨
      Game (n+1) (t-1) k := by
  let p := zero r
  have room : p.length ≤ n := by simpa [p,zero]
  rw [show zero (r+1) = p ++ [false] from List.replicate_succ'] at win
  obtain ⟨q,more⟩ := probe win
  rcases classify p q with ⟨b,same⟩ | ⟨b,s,rfl⟩
  · left
    change Wins cut (k+1) 0 (block (n+1) p t (t-1))
    apply unsplit (by omega)
    apply (more b).weaken
    intro y
    by_cases len : y.length = n+1
    · by_cases hit : p <+: y
      · have h := child (show p.length < y.length by omega) hit
        rw [update,update,if_pos (same y hit)]
        simp [block,len,hit,cut,h]
      have off (c : Bool) : ¬ p ++ [c] <+: y := fun h => hit ((List.prefix_append ..).trans h)
      simp [block,update,len,hit,cut,off]
      split <;> omega
    simp [block,update,len]
  cases b with
  | true =>
    right; left
    apply adjacent (e := t) s _ (more False)
    intro y
    simp [flank,block,p]
  | false =>
    right; right
    apply (more False).weaken
    intro y
    by_cases len : y.length = n+1
    · by_cases hit : p ++ [false] <+: y
      · simp [update,block,initial,hit,len,Nat.sub_add_cancel pos]
        split <;> omega
      have off : ¬cut (p ++ (false :: s)) y :=
        fun h => hit ((show p ++ [false] <+: p ++ (false :: s) from ⟨s,by simp⟩).trans h)
      simp [update,block,initial,hit,len,off,Nat.sub_add_cancel pos]
    simp [initial,len]

/-- After one more split than the proposed reset width, a probe either
supplies the accepted continuation, loses a digit, or loses a lie. -/
theorem fourth (fit : r ≤ n) (pos : 0 < t)
    (win : Wins cut (k+1) 0 (block (n+1) (List.replicate (r+1) false) t t)) :
    Accepted (n+1) r t (k+1) ∨ Game n t (k+r) ∨ Game (n+1) (t-1) k := by
  rcases extra fit pos win with yes | side | low
  · exact .inl yes
  · exact .inr (.inl (shorter fit (suppress (by simpa [zero]) side)))
  exact .inr (.inr low)

private theorem orient (len : p.length = r)
    (win : Wins cut k 0 (block n p t e)) : Wins cut k 0 (block n (zero r) t e) := by
  obtain ⟨f,inv,size,pref,_,move⟩ := swap (p := zero r) (q := p)
    List.nil_prefix List.nil_prefix (by simp [zero,len])
  apply (wins_swap inv pref ?_).mp win
  intro x
  have eq : p <+: f x ↔ zero r <+: x := by
    rw [← move]
    exact ⟨fun h => by simpa only [inv (zero r),inv x] using pref _ _ h,pref _ _⟩
  simp only [block,size,eq]

private theorem spare (wide : 2 ≤ r) (q : Word) :
    ∃ u : Word, u.length = r ∧ (∀ x, u <+: x → ¬zero r <+: x) ∧
      ∃ b : Prop, ∀ x, u <+: x → cut q x = b := by
  obtain ⟨i,rfl⟩ : ∃ i, r = i+2 := ⟨r-2,by omega⟩
  let arm (b : Bool) : Word := true :: b :: zero i
  have off (b : Bool) (x : Word) (hit : arm b <+: x) : ¬zero (i+2) <+: x := by
    obtain ⟨z,rfl⟩ := hit
    simp [arm,zero,List.replicate_succ,List.cons_prefix_cons]
  rcases classify (arm false) q with same | ⟨b,s,rfl⟩
  · exact ⟨_,by simp [arm,zero],off false,same⟩
  refine ⟨_,by simp [arm,zero],off true,False,?_⟩
  rintro _ ⟨z,rfl⟩
  simp [cut,arm,List.cons_prefix_cons]

private theorem double (wide : 2 ≤ r) (fit : r < n) (pos : 0 < t)
    (constant : ∃ b : Prop, ∀ y, zero r <+: y → cut q y = b)
    (more : ∀ b, Wins cut k 0 (update cut (flank n (zero r) t (t-1)) q b)) :
    Accepted n r t (k+2) := by
  apply Accepted.double fit pos
  · obtain ⟨b,eq⟩ := constant
    rw [Accepted,List.replicate_succ']
    apply (more b).weaken
    intro y
    by_cases len : y.length = n
    · by_cases hit : zero r <+: y
      · rw [update,if_pos (eq y hit)]
        change accepted n (zero r ++ [false]) t y ≤ _
        simp [flank,accepted,len,hit]
      have off : ¬ zero r ++ [false] <+: y := fun h => hit ((List.prefix_append ..).trans h)
      change accepted n (zero r ++ [false]) t y ≤ _
      simp [flank,update,accepted,len,hit,off]
      split <;> omega
    simp [accepted,len]
  obtain ⟨u,len,away,b,eq⟩ := spare wide q
  apply orient (t := t-1) (e := t-1-1) len
  apply (more b).weaken
  intro y
  by_cases size : y.length = n
  · by_cases hit : u <+: y
    · rw [update,if_pos (eq y hit)]
      simp [flank,block,hit,size,away y hit,Nat.sub_add_cancel pos]
      split <;> omega
    simp [block,flank,update,size,hit]
    split_ifs <;> omega
  simp [block,size]

private theorem restore (wide : 2 ≤ r) (pos : 0 < t) (s : Word)
    (win : Wins cut k 0 (update cut (flank (n+1) (zero r) t (t-1))
      (zero r ++ (false :: s)) False)) : Game (n+1) (t-1) (k+1) := by
  apply shorter (r := 1) (by omega)
  apply orient (p := [true]) rfl
  apply win.weaken
  intro y
  by_cases len : y.length = n+1
  · by_cases hit : [true] <+: y
    · have off : ¬zero r <+: y := by
        obtain ⟨z,rfl⟩ := hit
        cases r with
        | zero => omega
        | succ r => simp [zero,List.replicate_succ,List.cons_prefix_cons]
      have miss (q : Word) : ¬zero r ++ q <+: y := fun h => off ((List.prefix_append ..).trans h)
      simp [block,flank,update,cut,len,hit,off,miss,Nat.sub_add_cancel pos]
    by_cases yes : cut (zero r ++ (false :: s)) y
    · have fresh : zero r ++ [false] <+: y :=
        (show zero r ++ [false] <+: zero r ++ (false :: s) from ⟨s,by simp⟩).trans yes
      simp [block,flank,update,len,hit,yes,fresh]
    simp [block,flank,update,len,hit,yes]
    split_ifs <;> omega
  simp [block,len]

/-- Two consecutive probes at the adjacent sibling cost a second question
on the same shorter game. Changing sides instead restores the older half
or pays for both continuations of a repeated child test. -/
theorem fifth (wide : 2 ≤ r) (fit : r ≤ n) (pos : 0 < t)
    (win : Wins cut (k+2) 0 (block (n+1) (List.replicate (r+1) false) t t)) :
    Accepted (n+1) r t (k+2) ∨ Game n t (k+r) ∨ Game (n+1) (t-1) (k+1) := by
  rcases extra fit pos win with yes | side | low
  · exact .inl yes
  · obtain ⟨q,more⟩ := probe side
    rcases classify (zero r) q with same | ⟨b,s,rfl⟩
    · exact .inl (double wide (by omega) pos same more)
    cases b with
    | false => exact .inr (.inr (restore wide pos s (more False)))
    | true =>
      have twice := adjacent (e := t-1) s le_rfl (more False)
      exact .inr (.inl (shorter fit (suppress (by simpa [zero]) twice)))
  exact .inr (.inr low)

private theorem first (n t : ℕ) (win : Game (n+1) t (k+1)) :
    Wins cut k 0 (block (n+1) (zero 1) t t) := by
  rw [Game,Sequential,← root] at win
  rcases advance (by simp) win with early | later
  · apply early.weaken
    intro y
    simp [block,accepted]
    split_ifs <;> omega
  exact later

private theorem leaf (eq : p.length = n)
    (win : Wins cut (k+1) 0 (block n p t t)) :
    Wins cut k 0 (accepted n p t) := by
  obtain ⟨q,more⟩ := probe win
  apply (more (cut q p)).weaken
  intro y
  by_cases len : y.length = n
  · by_cases hit : p <+: y
    · obtain rfl := hit.eq_of_length (eq.trans len.symm)
      simp [accepted,update,block]
    simp [accepted,update,block,len,hit]
    split <;> omega
  simp [accepted,len]

private theorem walk (pos : 0 < t) (start : 1 ≤ r) (fit : r ≤ n+1)
    (prev : cost (n+1) (t-1) ≤ k+1) (short : k+r ≤ cost n t)
    (seed : cost (n+1) (t-1) + 3 ≤ k+2+r)
    (win : Wins cut (k+2) 0 (block (n+1) (zero r) t t)) :
    ∃ s j, 1 ≤ s ∧ s ≤ n+1 ∧ s+1+j = k+2+r ∧ Opening (n+1) s t j := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    have finish (yes : Accepted (n+1) r t (k+1)) :
        ∃ s j, 1 ≤ s ∧ s ≤ n+1 ∧ s+1+j = k+2+r ∧ Opening (n+1) s t j :=
      ⟨r,_,start,fit,by omega,(opening_iff fit pos).mpr ⟨cost_le.mp prev,yes⟩⟩
    by_cases last : r = n+1
    · exact finish (leaf (by simp [last]) win)
    rcases advance (by simp [zero]; omega) win with yes | next
    · exact finish yes
    rw [show zero r ++ [false] = zero (r+1) from List.replicate_succ'.symm] at next
    by_cases tight : cost (n+1) (t-1) = k+1
    · have wide : 2 ≤ r := by omega
      have lower := HarmonicLiftThreeSurvivors.necessary (by omega : 2 ≤ n+1) (attained (n+1) (t-1))
      obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      rcases fifth wide (by omega : r ≤ n) pos next with yes | small | low
      · exact finish yes
      · have := cost_le.mpr small
        omega
      have := cost_le.mpr low
      omega
    have large : 0 < k := by
      by_contra! bad
      have stop : Done (initial {x : Word | x.length = n+1} (t-1)) :=
        cost_le.mp (show cost (n+1) (t-1) ≤ 0 by omega)
      have live (b : Bool) : 0 < initial {x : Word | x.length = n+1} (t-1) (b :: zero n) := by
        simp [initial,zero]
      have := stop (live false) (live true)
      simp at this
    rw [show k+2+r = k-1+2+(r+1) by omega]
    apply ih (k-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show k-1+2 = k+1 by omega]

/-- A three-question gap from the preceding allowance allows the shorter
game to fit exactly after two questions. A third question must break it. -/
theorem reset3 (large : 2 ≤ n) (pos : 0 < t) (short : k < cost (n-1) t + 3)
    (prev : cost n (t-1) + 3 ≤ k) (win : Game n t k) :
    ∃ r j, 1 ≤ r ∧ r ≤ n ∧ r+1+j = k ∧ Opening n r t j := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  rw [Nat.add_sub_cancel] at short
  exact walk (n := i) (r := 1) (k := j) pos le_rfl (by omega)
    (by omega) (by omega) prev (first _ _ win)

/-- Unless the shorter game fits after two questions, every unrestricted
win can be replaced by a fixed positive width and a checkpoint. -/
theorem reset (large : 2 ≤ n) (pos : 0 < t) (short : k < cost (n-1) t + 2)
    (win : Game n t k) : ∃ r j, 1 ≤ r ∧ r ≤ n ∧ r+1+j = k ∧ Opening n r t j := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  obtain ⟨a,rfl⟩ : ∃ a, t = a+1 := ⟨t-1,by omega⟩
  rw [show i+2-1 = i+1 by omega] at short
  rcases win.trade with ⟨j,rfl,small⟩ | ⟨j,rfl,low⟩
  · have := cost_le.mpr small
    omega
  apply reset3 large pos (by rw [show i+2-1 = i+1 by omega]; omega) _ win
  rw [Nat.add_sub_cancel]
  exact Nat.add_le_add_right (cost_le.mpr low) 3

/-- At the root-two budget minus one, saturation one height below is
enough to make the reset test exact. -/
theorem saving (large : 3 ≤ n) (pos : 0 < t)
    (short : cost (n-1) t = 2*(n-1) + 3*t - 3) :
    Game n t (2*n + 3*t - 4) ↔ Saving n t := by
  refine ⟨fun win => ?_,Saving.game⟩
  obtain ⟨r,j,p,h,eq,openAt⟩ := reset (by omega) pos (by omega) win
  exact ⟨r,j,p,h,openAt,eq.le⟩

open HarmonicLiftOutsideShift TreeLies

/-- A two-digit restriction rules out every non-reset advantage strictly
below its price plus four. -/
theorem reset_iff (large : 3 ≤ n) (pos : 0 < t) (short : k < cost (n-2) t + 4) :
    Game n t k ↔ ∃ r j, 1 ≤ r ∧ r ≤ n ∧ r+1+j = k ∧ Opening n r t j := by
  constructor
  · intro win
    have step : cost (n-2) t + 1 ≤ cost (n-1) t := by
      obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2, by omega⟩
      obtain ⟨a,rfl⟩ : ∃ a, t = a+1 := ⟨t-1, by omega⟩
      exact HarmonicLiftNestedTrade.height_step _ _
    apply reset3 (by omega) pos (by omega) _ win
    by_cases one : t = 1
    · subst t
      have cheap : cost n 0 ≤ n :=
        cost_le.mpr ((truthful (prefix_selects n) (by omega)).mpr le_rfl)
      have := HarmonicLiftThreeSurvivors.necessary (by omega : 2 ≤ n) win
      rw [Nat.sub_self]
      omega
    have := HarmonicLiftNestedTrade.trade large (by omega : 2 ≤ t)
    have := cost_le.mpr win
    omega
  rintro ⟨_,_,_,_,rfl,opening⟩
  exact opening.game

private theorem edge_info (large : 5 ≤ n) (edge : t + shift n + 4 = n) :
    0 < t ∧ (t = 1 → n = 5) ∧ cost (n-2) t = 2*(n-2) + 3*t - 3 := by
  have fit : threshold (shift n) ≤ n :=
    (shift_iff (by omega : 4 ≤ n)).mp le_rfl
  have enough : 0 < t ∧ (t = 1 → n = 5) ∧ shift n ≤ shift (n-2) + 1 := by
    cases eq : shift n with
    | zero => omega
    | succ d =>
      rw [eq, threshold_succ] at fit
      have := tall_enough d
      have le : d ≤ shift (n-2) := (shift_iff (by omega : 4 ≤ n-2)).mpr
        (by unfold threshold at fit; omega)
      omega
  exact ⟨enough.1, enough.2.1, price (by omega) (by omega)⟩

/-- At the last-saving allowance, every strict improvement has a reset
at the same budget. Only three widths can fit. Width one requires a
jump in the one-lie overhead. -/
theorem edge_iff (large : 5 ≤ n) (edge : t + shift n + 4 = n)
    (saving : k < 2*n + 3*t - 3) :
    Game n t k ↔ ∃ r j, 1 ≤ r ∧ r ≤ 3 ∧ (r = 1 → shift (n-1) < shift n) ∧
      r+1+j = k ∧ Game n (t-1) j ∧ Accepted n r t j := by
  obtain ⟨pos, first, small⟩ := edge_info large edge
  rw [reset_iff (by omega) pos (by omega)]
  constructor
  · rintro ⟨r,j,start,fit,size,opening⟩
    obtain ⟨no,yes⟩ := (opening_iff fit pos).mp opening
    refine ⟨r,j,start,?_,?_,size,no,yes⟩
    · by_cases one : t = 1
      · obtain rfl := first one
        subst t
        have := (truthful (prefix_selects 5) (by decide)).mp no
        omega
      have := lower (n := n) (by omega) (by omega : 0 < t-1)
      have := cost_le.mpr no
      omega
    intro one
    subst r
    have := lower (by omega : 4 ≤ n-1) pos
    have := cost_le.mpr (yes.inside fit)
    omega
  rintro ⟨r,j,start,fit,_,size,no,yes⟩
  exact ⟨r,j,start,by omega,size,(opening_iff (by omega) pos).mpr ⟨no,yes⟩⟩

theorem edge_saving (large : 5 ≤ n) (edge : t + shift n + 4 = n) :
    Game n t (2*n + 3*t - 4) ↔ Saving n t := by
  refine ⟨fun win => ?_, Saving.game⟩
  obtain ⟨r,j,start,fit,_,size,no,yes⟩ := (edge_iff large edge (by omega)).mp win
  exact ⟨r,j,start,by omega,(opening_iff (by omega) (edge_info large edge).1).mpr
    ⟨no,yes⟩,size.le⟩

/-- On the fourth and later heights of a triangular plateau the only
possible saving at the boundary is the two-digit reset. -/
theorem boundary (offset : capacity (shift n+3) + 4 ≤ n) (edge : t + shift n + 4 = n) :
    Game n t (2*n + 3*t - 4) ↔
      cost n (t-1) = 2*n + 3*t - 7 ∧ Accepted n 2 t (2*n + 3*t - 7) := by
  have h := tall_enough (shift n)
  unfold threshold at h
  exact (edge_saving (by omega) edge).trans
    (saving_iff offset edge)

/-- The unrestricted height-fourteen decision has exactly two tests.
The previous allowance and the accepted state each need at least 45. -/
theorem fourteen :
    cost 14 8 = 48 ↔ cost 14 7 = 45 ∧ Accepted 14 2 8 45 := by
  have low := (shift_iff (d := 2) (by decide : 4 ≤ 14)).mpr (by decide)
  have high := mt (shift_iff (d := 3) (by decide : 4 ≤ 14)).mp (by decide)
  have edge : 8 + shift 14 + 4 = 14 := by omega
  have bound := lower (by decide : 4 ≤ 14) (by decide : 0 < 8)
  rw [← HarmonicLiftReset.fourteen, ← edge_saving (by decide) edge, ← cost_le]
  omega

theorem fifteen : Game 15 9 53 ↔ cost 15 8 = 50 ∧ Accepted 15 2 9 50 := by
  have low := (shift_iff (d := 2) (by decide : 4 ≤ 15)).mpr (by decide)
  have high := mt (shift_iff (d := 3) (by decide : 4 ≤ 15)).mp (by decide)
  have eq : shift 15 = 2 := by omega
  exact boundary (n := 15) (t := 9) (by rw [eq]; decide) (by omega)

end Max.HarmonicLiftDiagonal
