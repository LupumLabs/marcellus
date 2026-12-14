import Max.Fracture.CollectiveFractureRetainGeometry
import Mathlib.Data.Finset.Card

/-! # Ordered addition of full-line fracture envelopes

A cover stores the winner on the left tail and the winner starting at each
finite cut. Exact merging advances both inputs at a coincident cut. The
reference Cartesian envelope appears in proofs of provenance and equality.
The merged cover and its retained envelope use the responses encountered
during the sweep.
-/

namespace Max.CollectiveFracture.OrderedCover

set_option autoImplicit false

noncomputable section

open scoped Classical

/-- A left-tail response followed by coordinates and their succeeding responses. -/
structure Cover where
  first : Response
  cuts : List (ℝ × Response)

namespace Cover

def Ordered (c : Cover) : Prop := (c.cuts.map Prod.fst).Pairwise (· < ·)

def encountered (c : Cover) : Envelope := ⟨c.first, c.cuts.map Prod.snd⟩

private def winnerFrom (first : Response) (cuts : List (ℝ × Response)) (x : ℝ) : Response :=
  match cuts with
  | [] => first
  | (t, next) :: rest => if x < t then first else winnerFrom next rest x

/-- At a cut, select the response on its right. -/
def winner (c : Cover) (x : ℝ) : Response := winnerFrom c.first c.cuts x

private theorem winnerFrom_mem (first : Response) (cuts : List (ℝ × Response)) (x : ℝ) :
    winnerFrom first cuts x ∈ first :: cuts.map Prod.snd := by
  induction cuts generalizing first with
  | nil => simp [winnerFrom]
  | cons step tail ih =>
    rcases step with ⟨t, next⟩
    by_cases h : x < t
    · simp [winnerFrom, h]
    · rw [winnerFrom, if_neg h, List.map_cons]
      exact List.mem_cons_of_mem _ (ih next)

theorem winner_mem (c : Cover) (x : ℝ) : c.winner x ∈ c.encountered.branches :=
  winnerFrom_mem c.first c.cuts x

private theorem winnerFrom_map (f : Response → Response) (first : Response)
    (cuts : List (ℝ × Response)) (x : ℝ) :
    winnerFrom (f first) (cuts.map (fun step => (step.1, f step.2))) x =
      f (winnerFrom first cuts x) := by
  induction cuts generalizing first with
  | nil => rfl
  | cons step tail ih =>
    rcases step with ⟨t, next⟩
    by_cases h : x < t <;> simp [winnerFrom, h, ih]

private def mergeCuts (a b : Response) (ls rs : List (ℝ × Response)) :
    List (ℝ × Response) :=
  match ls, rs with
  | [], rs => rs.map (fun step => (step.1, a.add step.2))
  | ls, [] => ls.map (fun step => (step.1, step.2.add b))
  | (s, p) :: ls, (t, q) :: rs =>
    if s < t then (s, p.add b) :: mergeCuts p b ls ((t, q) :: rs)
    else if t < s then (t, a.add q) :: mergeCuts a q ((s, p) :: ls) rs
    else (s, p.add q) :: mergeCuts p q ls rs
termination_by ls.length + rs.length
decreasing_by all_goals (simp_wf <;> omega)

/-- Sweep both ordered input covers. Equal cut coordinates produce one event. -/
def merge (a b : Cover) : Cover :=
  ⟨a.first.add b.first, mergeCuts a.first b.first a.cuts b.cuts⟩

private theorem winnerFrom_mergeCuts (a b : Response) (ls rs : List (ℝ × Response))
    (x : ℝ) :
    winnerFrom (a.add b) (mergeCuts a b ls rs) x =
      (winnerFrom a ls x).add (winnerFrom b rs x) := by
  induction a, b, ls, rs using mergeCuts.induct with
  | case1 a b rs =>
    simpa only [mergeCuts, winnerFrom] using winnerFrom_map (a.add ·) b rs x
  | case2 a b ls _ =>
    cases ls with
    | nil => simp [mergeCuts, winnerFrom]
    | cons step tail =>
      simpa only [mergeCuts, winnerFrom] using winnerFrom_map (·.add b) a (step :: tail) x
  | case3 a b s p ls t q rs first ih =>
    by_cases hx : x < s
    · simp [mergeCuts, first, winnerFrom, hx, hx.trans first]
    · simpa only [mergeCuts, if_pos first, winnerFrom, if_neg hx] using ih
  | case4 a b s p ls t q rs notFirst first ih =>
    by_cases hx : x < t
    · simp [mergeCuts, notFirst, first, winnerFrom, hx, hx.trans first]
    · simpa only [mergeCuts, if_neg notFirst, if_pos first, winnerFrom, if_neg hx] using ih
  | case5 a b s p ls t q rs notLeft notRight ih =>
    have same : s = t := le_antisymm (le_of_not_gt notRight) (le_of_not_gt notLeft)
    subst t
    by_cases hx : x < s
    · simp [mergeCuts, winnerFrom, hx]
    · simpa only [mergeCuts, lt_irrefl, if_false, winnerFrom, if_neg hx] using ih

theorem winner_merge (a b : Cover) (x : ℝ) :
    (a.merge b).winner x = (a.winner x).add (b.winner x) :=
  winnerFrom_mergeCuts a.first b.first a.cuts b.cuts x

private theorem mem_mergeCuts (a b : Response) (ls rs : List (ℝ × Response)) (x : ℝ) :
    x ∈ (mergeCuts a b ls rs).map Prod.fst ↔
      x ∈ ls.map Prod.fst ∨ x ∈ rs.map Prod.fst := by
  induction a, b, ls, rs using mergeCuts.induct with
  | case1 a b rs => simp [mergeCuts, List.map_map, Function.comp_def]
  | case2 a b ls _ =>
    cases ls with
    | nil => simp [mergeCuts]
    | cons step tail =>
      simp [mergeCuts, List.map_map, Function.comp_def]
  | case3 a b s p ls t q rs first ih =>
    simp only [mergeCuts, if_pos first, List.map_cons, List.mem_cons] at ih ⊢
    rw [ih]
    simp only [or_assoc]
  | case4 a b s p ls t q rs notFirst first ih =>
    simp only [mergeCuts, if_neg notFirst, if_pos first, List.map_cons, List.mem_cons] at ih ⊢
    rw [ih]
    simp only [or_assoc, or_left_comm]
  | case5 a b s p ls t q rs notLeft notRight ih =>
    have same : s = t := le_antisymm (le_of_not_gt notRight) (le_of_not_gt notLeft)
    subst t
    simp only [mergeCuts, lt_irrefl, if_false, List.map_cons, List.mem_cons] at ih ⊢
    rw [ih]
    simp only [or_assoc, or_left_comm, or_self_left]

/-- The refinement contains every input cut and introduces only input cuts. -/
theorem mem_cuts_merge (a b : Cover) (x : ℝ) :
    x ∈ (a.merge b).cuts.map Prod.fst ↔ x ∈ a.cuts.map Prod.fst ∨ x ∈ b.cuts.map Prod.fst :=
  mem_mergeCuts a.first b.first a.cuts b.cuts x

private theorem mergeCuts_ordered (a b : Response) (ls rs : List (ℝ × Response))
    (hl : (ls.map Prod.fst).Pairwise (· < ·)) (hr : (rs.map Prod.fst).Pairwise (· < ·)) :
    ((mergeCuts a b ls rs).map Prod.fst).Pairwise (· < ·) := by
  induction a, b, ls, rs using mergeCuts.induct with
  | case1 a b rs => simpa [mergeCuts, List.map_map, Function.comp_def] using hr
  | case2 a b ls _ =>
    cases ls with
    | nil => simp [mergeCuts]
    | cons step tail =>
      simpa [mergeCuts, List.map_map, Function.comp_def] using hl
  | case3 a b s p ls t q rs first ih =>
    rw [mergeCuts, if_pos first, List.map_cons, List.pairwise_cons]
    obtain ⟨orderedLeft, sortedLeft⟩ := List.pairwise_cons.mp hl
    obtain ⟨orderedRight, _⟩ := List.pairwise_cons.mp hr
    refine ⟨fun y hy => ?_, ih sortedLeft hr⟩
    rcases (mem_mergeCuts p b ls ((t, q) :: rs) y).mp hy with left | right
    · exact orderedLeft y left
    · rcases List.mem_cons.mp right with rfl | next
      · exact first
      · exact first.trans (orderedRight y next)
  | case4 a b s p ls t q rs notFirst first ih =>
    rw [mergeCuts, if_neg notFirst, if_pos first, List.map_cons, List.pairwise_cons]
    obtain ⟨orderedLeft, _⟩ := List.pairwise_cons.mp hl
    obtain ⟨orderedRight, sortedRight⟩ := List.pairwise_cons.mp hr
    refine ⟨fun y hy => ?_, ih hl sortedRight⟩
    rcases (mem_mergeCuts a q ((s, p) :: ls) rs y).mp hy with left | right
    · rcases List.mem_cons.mp left with rfl | next
      · exact first
      · exact first.trans (orderedLeft y next)
    · exact orderedRight y right
  | case5 a b s p ls t q rs notLeft notRight ih =>
    have same : s = t := le_antisymm (le_of_not_gt notRight) (le_of_not_gt notLeft)
    subst t
    rw [mergeCuts, if_neg (lt_irrefl s), if_neg (lt_irrefl s), List.map_cons, List.pairwise_cons]
    obtain ⟨orderedLeft, sortedLeft⟩ := List.pairwise_cons.mp hl
    obtain ⟨orderedRight, sortedRight⟩ := List.pairwise_cons.mp hr
    refine ⟨fun y hy => ?_, ih sortedLeft sortedRight⟩
    rcases (mem_mergeCuts p q ls rs y).mp hy with left | right
    · exact orderedLeft y left
    · exact orderedRight y right

theorem ordered_merge {a b : Cover} (ha : a.Ordered) (hb : b.Ordered) :
    (a.merge b).Ordered := mergeCuts_ordered a.first b.first a.cuts b.cuts ha hb

def cutSet (c : Cover) : Finset ℝ := (c.cuts.map Prod.fst).toFinset

theorem cutSet_merge (a b : Cover) : (a.merge b).cutSet = a.cutSet ∪ b.cutSet := by
  ext x
  simpa only [cutSet, Finset.mem_union, List.mem_toFinset] using mem_cuts_merge a b x

theorem cutSet_card {c : Cover} (h : c.Ordered) : c.cutSet.card = c.cuts.length := by
  unfold cutSet
  rw [List.toFinset_card_of_nodup (h.imp fun h => h.ne), List.length_map]

/-- One open cell before the first cut and one after each cut. -/
def cellCount (c : Cover) : ℕ := c.cuts.length + 1

/-- A shared cut costs one event in the refinement. This counts cells before
coalescing consecutive equal responses. -/
theorem cellCount_merge_add_common {a b : Cover} (ha : a.Ordered) (hb : b.Ordered) :
    (a.merge b).cellCount + (a.cutSet ∩ b.cutSet).card + 1 =
      a.cellCount + b.cellCount := by
  have sum := Finset.card_union_add_card_inter a.cutSet b.cutSet
  rw [← cutSet_merge, cutSet_card (ordered_merge ha hb), cutSet_card ha, cutSet_card hb] at sum
  unfold cellCount
  omega

theorem cellCount_merge_le {a b : Cover} (ha : a.Ordered) (hb : b.Ordered) :
    (a.merge b).cellCount ≤ a.cellCount + b.cellCount - 1 := by
  have exactCount := cellCount_merge_add_common ha hb
  omega

/-- Strict ordering makes every listed response the winner of some open cell,
including the two tails. -/
private theorem winnerFrom_hits_after (first : Response) (cuts : List (ℝ × Response))
    (low : ℝ) (ordered : (cuts.map Prod.fst).Pairwise (· < ·))
    (above : ∀ t ∈ cuts.map Prod.fst, low < t)
    {q : Response} (member : q ∈ first :: cuts.map Prod.snd) :
    ∃ x, low < x ∧ x ∉ cuts.map Prod.fst ∧ winnerFrom first cuts x = q := by
  induction cuts generalizing first low with
  | nil =>
    have same : q = first := by simpa using member
    exact ⟨low + 1, by linarith, by simp, same.symm⟩
  | cons step tail ih =>
    rcases step with ⟨t, next⟩
    obtain ⟨tailAbove, tailOrdered⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨x, lower, upper⟩ := exists_between (above t (by simp))
      refine ⟨x, lower, ?_, by simp [winnerFrom, upper]⟩
      intro cut
      rcases List.mem_cons.mp cut with eq | later
      · exact upper.ne eq
      · exact lt_asymm upper (tailAbove x later)
    · obtain ⟨x, past, off, hit⟩ := ih next t tailOrdered tailAbove later
      have noCut : x ∉ ((t, next) :: tail).map Prod.fst := by
        simpa only [List.map_cons, List.mem_cons, not_or] using And.intro past.ne' off
      exact ⟨x, (above t (by simp)).trans past, noCut,
        by simpa only [winnerFrom, if_neg (not_lt_of_ge past.le)] using hit⟩

theorem mem_encountered_iff {c : Cover} (ordered : c.Ordered) {q : Response} :
    q ∈ c.encountered.branches ↔ ∃ x, x ∉ c.cuts.map Prod.fst ∧ c.winner x = q := by
  refine ⟨?_, ?_⟩
  · intro member
    have lower : ∃ low : ℝ, ∀ t ∈ c.cuts.map Prod.fst, low < t := by
      cases cuts : c.cuts with
      | nil => exact ⟨0, by simp⟩
      | cons step tail =>
        have sorted : (step.1 :: tail.map Prod.fst).Pairwise (· < ·) := by
          simpa only [Ordered, cuts, List.map_cons] using ordered
        refine ⟨step.1 - 1, ?_⟩
        intro t mem
        rw [List.map_cons, List.mem_cons] at mem
        rcases mem with rfl | later
        · linarith
        · exact (sub_lt_self _ (by norm_num)).trans ((List.pairwise_cons.mp sorted).1 t later)
    obtain ⟨low, above⟩ := lower
    obtain ⟨x, _, off, hit⟩ := winnerFrom_hits_after c.first c.cuts low ordered above member
    exact ⟨x, off, hit⟩
  · rintro ⟨x, _, rfl⟩
    exact c.winner_mem x

/-- Each encountered sum has exact witnesses from both input covers. -/
theorem mem_encountered_merge {a b : Cover} (ha : a.Ordered) (hb : b.Ordered) {result : Response}
    (mem : result ∈ (a.merge b).encountered.branches) :
    ∃ p ∈ a.encountered.branches, ∃ q ∈ b.encountered.branches, result = p.add q := by
  obtain ⟨x, _, at_x⟩ := (mem_encountered_iff (ordered_merge ha hb)).mp mem
  exact ⟨a.winner x, a.winner_mem x, b.winner x, b.winner_mem x,
    at_x.symm.trans (winner_merge a b x)⟩

/-- Every displayed response is an actual full-line branch of the source.
The open-cell checks certify the selected branch away from the finite cuts. -/
structure IsCoverOf (c : Cover) (env : Envelope) : Prop where
  ordered : c.Ordered
  provenance : ∀ q ∈ c.encountered.branches, q ∈ env.branches
  wins : ∀ x, x ∉ c.cuts.map Prod.fst → (c.winner x).eval x = env.eval x

private theorem winnerFrom_right (first : Response) (cuts : List (ℝ × Response)) (x : ℝ)
    (ordered : (cuts.map Prod.fst).Pairwise (· < ·)) :
    ∃ r, x < r ∧ ∀ y, x < y → y < r →
      y ∉ cuts.map Prod.fst ∧ winnerFrom first cuts y = winnerFrom first cuts x := by
  induction cuts generalizing first with
  | nil =>
    exact ⟨x + 1, by linarith, by simp [winnerFrom]⟩
  | cons step tail ih =>
    rcases step with ⟨t, next⟩
    obtain ⟨tailAbove, tailOrdered⟩ := List.pairwise_cons.mp ordered
    by_cases left : x < t
    · refine ⟨t, left, fun y _ right => ⟨?_, by simp [winnerFrom, left, right]⟩⟩
      intro cut
      rcases List.mem_cons.mp cut with eq | later
      · exact right.ne eq
      · exact lt_asymm right (tailAbove y later)
    · obtain ⟨r, ltR, stable⟩ := ih next tailOrdered
      refine ⟨r, ltR, fun y low high => ?_⟩
      obtain ⟨off, same⟩ := stable y low high
      have past : t < y := (le_of_not_gt left).trans_lt low
      constructor
      · simpa only [List.map_cons, List.mem_cons, not_or] using And.intro past.ne' off
      · simpa only [winnerFrom, if_neg left, if_neg (not_lt_of_ge past.le)] using same

/-- Continuity gives the value of the selected branch at the cuts as well. -/
theorem IsCoverOf.winner_eval {c : Cover} {env : Envelope} (verified : c.IsCoverOf env)
    (x : ℝ) : (c.winner x).eval x = env.eval x := by
  obtain ⟨r, positive, stable⟩ := winnerFrom_right c.first c.cuts x verified.ordered
  have equal : Set.Ioo x r ⊆ {y : ℝ | (c.winner x).eval y = env.eval y} := by
    rintro y ⟨hl, hr⟩
    obtain ⟨off, same⟩ := stable y hl hr
    change c.winner y = c.winner x at same
    change (c.winner x).eval y = env.eval y
    rw [← same]
    exact verified.wins y off
  have closed : IsClosed {y : ℝ | (c.winner x).eval y = env.eval y} :=
    isClosed_eq (Envelope.singleton (c.winner x)).continuous_eval env.continuous_eval
  have endpoint : x ∈ closure (Set.Ioo x r) := by
    rw [closure_Ioo positive.ne]
    exact ⟨le_rfl, positive.le⟩
  exact closure_minimal equal closed endpoint

/-- Pruning to the witnessed branches preserves the envelope globally,
including every finite cut. -/
theorem IsCoverOf.eval_encountered {c : Cover} {env : Envelope} (verified : c.IsCoverOf env)
    (x : ℝ) : c.encountered.eval x = env.eval x := by
  have dense : Dense ((c.cutSet : Set ℝ)ᶜ) := by
    rw [Set.compl_eq_univ_sdiff]
    exact (dense_univ : Dense (Set.univ : Set ℝ)).sdiff_finset c.cutSet
  refine congrFun (Envelope.prune_eq_of_dense dense verified.provenance ?_) x
  intro y away q original
  have off : y ∉ c.cuts.map Prod.fst := by simpa [cutSet] using away
  refine ⟨c.winner y, c.winner_mem y, ?_⟩
  rw [verified.wins y off]
  exact env.eval_le_of_mem original y

/-- Every refined open cell takes the sum of the two input winners. The
reference envelope is used to state the certificate's provenance. -/
theorem isCoverOf_add {a b : Cover} {left right : Envelope}
    (ha : a.IsCoverOf left) (hb : b.IsCoverOf right) :
    (a.merge b).IsCoverOf (left.add right) := by
  refine ⟨ordered_merge ha.ordered hb.ordered, ?_, ?_⟩
  · intro sum mem
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_encountered_merge ha.ordered hb.ordered mem
    rw [Envelope.branches_add, List.mem_flatMap]
    exact ⟨p, ha.provenance p hp, List.mem_map.mpr ⟨q, hb.provenance q hq, rfl⟩⟩
  · intro x off
    have noInputCut := not_or.mp (mt (mem_cuts_merge a b x).mpr off)
    rw [winner_merge, Response.eval_add, ha.wins x noInputCut.1, hb.wins x noInputCut.2,
      Envelope.eval_add]

/-- The finite encountered sums give the pointwise sum on the whole real line. -/
theorem eval_merge {a b : Cover} {left right : Envelope}
    (ha : a.IsCoverOf left) (hb : b.IsCoverOf right) (x : ℝ) :
    (a.merge b).encountered.eval x = left.eval x + right.eval x :=
  ((isCoverOf_add ha hb).eval_encountered x).trans (Envelope.eval_add left right x)

/-- The merged cover is itself certified over the encountered family, so it
can be passed directly to another merge. -/
theorem isCoverOf_merge {a b : Cover} {left right : Envelope}
    (ha : a.IsCoverOf left) (hb : b.IsCoverOf right) :
    (a.merge b).IsCoverOf (a.merge b).encountered := by
  have verified := isCoverOf_add ha hb
  exact ⟨verified.ordered, fun _ mem => mem,
    fun x off => (verified.wins x off).trans (verified.eval_encountered x).symm⟩

/-- Retaining just the encountered responses gives the attained minimum
against the exact joined input at all child coordinates. -/
theorem retain_merge {a b : Cover} {left right : Envelope}
    (ha : a.IsCoverOf left) (hb : b.IsCoverOf right) (k : ℚ) (hk : 0 < k) (x : ℝ) :
    RetainGeometry.RetainedAt (fun y => left.eval y + right.eval y) (k : ℝ) x
      (((a.merge b).encountered.retain k hk).eval x) := by
  rw [← funext (eval_merge ha hb)]
  exact (a.merge b).encountered.retain_geometry k hk x

end Cover

namespace Controls

private def leftWell : Response := .quadratic 2 (-1) 0 (by decide +kernel)
private def rightWell : Response := .quadratic 2 1 0 (by decide +kernel)
private def wells : Cover := ⟨leftWell, [(0, rightWell)]⟩

private theorem wells_verified : wells.IsCoverOf wells.encountered := by
  refine ⟨by simp [wells, Cover.Ordered], fun _ mem => mem, ?_⟩
  intro x _
  change (wells.winner x).eval x = min (rightWell.eval x) (leftWell.eval x)
  by_cases neg : x < 0
  · rw [show wells.winner x = leftWell by simp [wells, Cover.winner, Cover.winnerFrom, neg]]
    apply (min_eq_right _).symm
    norm_num [leftWell, rightWell]
    nlinarith
  · rw [show wells.winner x = rightWell by simp [wells, Cover.winner, Cover.winnerFrom, neg]]
    apply (min_eq_left _).symm
    have nonnegative : 0 ≤ x := le_of_not_gt neg
    norm_num [leftWell, rightWell]
    nlinarith only [nonnegative]

private theorem wells_merge_cuts : (wells.merge wells).cuts = [(0, rightWell.add rightWell)] := by
  simp [wells, Cover.merge, Cover.mergeCuts]

/-- The cross sum ties at zero and is absent from both nonempty cells.
The shared event advances both covers, and the encountered sums give the
exact value at the cut. -/
theorem coincident_cut_control :
    (wells.merge wells).cellCount = 2 ∧
    leftWell.add rightWell ∉ (wells.merge wells).encountered.branches ∧
    (wells.merge wells).encountered.eval (0 : ℝ) = (leftWell.add rightWell).eval (0 : ℝ) := by
  have branches : (wells.merge wells).encountered.branches =
      [leftWell.add leftWell, rightWell.add rightWell] := by
    change (wells.merge wells).first :: (wells.merge wells).cuts.map Prod.snd = _
    rw [wells_merge_cuts]
    rfl
  refine ⟨by simp [Cover.cellCount, wells_merge_cuts], ?_, ?_⟩
  · rw [branches]
    decide +kernel
  · rw [Cover.eval_merge wells_verified wells_verified, ← wells_verified.winner_eval 0,
      Response.eval_add]
    norm_num [wells, Cover.winner, Cover.winnerFrom, leftWell, rightWell]

end Controls

end

end Max.CollectiveFracture.OrderedCover
