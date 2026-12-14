import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Setoid.Basic

/-!
# Exact rational outage receipts

The registered edges carry distinct identities, even when their endpoint pairs agree.
The response boundary sees only the induced equivalence relation on the labeled terminals.
-/

namespace Max.OutageReceipt

open Finset
open scoped BigOperators

abbrev Partition (T : Type*) := Setoid T

/-- A graph register associates each edge identifier with two undirected endpoints and
embeds the labeled terminals into the vertices. -/
structure EdgeRegister (T V E : Type*) where
  terminal : T ↪ V
  ends : E → V × V

namespace EdgeRegister

variable {T V E : Type*} (G : EdgeRegister T V E) (kept : Finset E)

/-- The simple graph underlying a retained mask. Parallel edges are merged only here,
after the retained edge identifiers have been selected. Loops do not affect reachability. -/
def retained : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ kept, G.ends e = (x, y) ∨ G.ends e = (y, x)
  symm.symm := by
    intro x y h
    obtain ⟨hne, e, he, hor⟩ := h
    exact ⟨Ne.symm hne, e, he, hor.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem retained_adj_iff (x y : V) :
    (G.retained kept).Adj x y ↔
      x ≠ y ∧ ∃ e ∈ kept, G.ends e = (x, y) ∨ G.ends e = (y, x) :=
  Iff.rfl

instance [DecidableEq V] : DecidableRel (G.retained kept).Adj := fun x y =>
  inferInstanceAs <| Decidable (x ≠ y ∧ ∃ e ∈ kept, G.ends e = (x, y) ∨ G.ends e = (y, x))

/-- The retained graph induces a partition only on the registered terminal labels. -/
abbrev partition : Partition T :=
  (G.retained kept).reachableSetoid.comap G.terminal

@[simp] theorem partition_rel (x y : T) :
    (G.partition kept).r x y ↔ (G.retained kept).Reachable (G.terminal x) (G.terminal y) :=
  Iff.rfl

/-- A checker for small retained masks using Mathlib's finite walk search. -/
def connectedBool [Fintype V] [DecidableEq V] (x y : V) : Bool :=
  decide ((G.retained kept).Reachable x y)

@[simp] theorem connectedBool_eq_true [Fintype V] [DecidableEq V] (x y : V) :
    G.connectedBool kept x y = true ↔ (G.retained kept).Reachable x y :=
  decide_eq_true_iff

end EdgeRegister

section Gluing

variable {T V W U : Type*}

/-- The two vertex embeddings agree at the registered terminals, and those are all
the identifications between the patches. -/
structure BoundaryGluing (p : T ↪ V) (q : T ↪ W) (U : Type*) where
  left : V ↪ U
  right : W ↪ U
  atTerminal : ∀ t, left (p t) = right (q t)
  onlyTerminal : ∀ {x y}, left x = right y → ∃ t, x = p t ∧ y = q t

namespace BoundaryGluing

variable {p : T ↪ V} {q : T ↪ W}
variable (g : BoundaryGluing p q U) (L : SimpleGraph V) (R : SimpleGraph W)

/-- The glued graph contains precisely the images of the two input edge relations. -/
def graph : SimpleGraph U := L.map g.left ⊔ R.map g.right

abbrev partition : Partition T := (g.graph L R).reachableSetoid.comap (g.left ∘ p)

/-- In a physical glue, each switch between left and right paths occurs at a terminal.
Consequently the glued terminal equivalence is exactly the ordinary partition join. -/
theorem partition_eq_join :
    g.partition L R = L.reachableSetoid.comap p ⊔ R.reachableSetoid.comap q := by
  let l := L.reachableSetoid.comap p
  let r := R.reachableSetoid.comap q
  let j := l ⊔ r
  have left_le : l ≤ j := le_sup_left
  have right_le : r ≤ j := le_sup_right
  apply le_antisymm
  · intro a b hab
    change (g.graph L R).Reachable (g.left (p a)) (g.left (p b)) at hab
    rw [SimpleGraph.reachable_iff_reflTransGen] at hab
    let fromLeft (v : U) := ∃ t x, j.r a t ∧ L.Reachable (p t) x ∧ g.left x = v
    let fromRight (v : U) := ∃ t y, j.r a t ∧ R.Reachable (q t) y ∧ g.right y = v
    have reach {v : U} (h : Relation.ReflTransGen (g.graph L R).Adj (g.left (p a)) v) :
        fromLeft v ∨ fromRight v := by
      induction h with
      | refl => exact .inl ⟨a, p a, j.iseqv.refl a, .rfl, rfl⟩
      | @tail v w _ hvw ih =>
        rcases (SimpleGraph.sup_adj ..).1 hvw with hl | hr
        · obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj g.left L v w).1 hl
          left
          rcases ih with ⟨t, x', hat, htx, h⟩ | ⟨t, x', hat, htx, h⟩
          · obtain rfl := g.left.injective h
            exact ⟨t, y, hat, htx.trans hxy.reachable, rfl⟩
          · obtain ⟨s, rfl, rfl⟩ := g.onlyTerminal h.symm
            exact ⟨s, y, j.iseqv.trans hat (right_le htx), hxy.reachable, rfl⟩
        · obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj g.right R v w).1 hr
          right
          rcases ih with ⟨t, x', hat, htx, h⟩ | ⟨t, x', hat, htx, h⟩
          · obtain ⟨s, rfl, rfl⟩ := g.onlyTerminal h
            exact ⟨s, y, j.iseqv.trans hat (left_le htx), hxy.reachable, rfl⟩
          · obtain rfl := g.right.injective h
            exact ⟨t, y, hat, htx.trans hxy.reachable, rfl⟩
    rcases reach hab with ⟨t, x, hat, htx, h⟩ | ⟨t, x, hat, htx, h⟩
    · obtain rfl := g.left.injective h
      exact j.iseqv.trans hat (left_le htx)
    · have hx : x = q b := g.right.injective (h.trans (g.atTerminal b))
      subst x
      exact j.iseqv.trans hat (right_le htx)
  · apply sup_le
    · intro a b h
      exact (SimpleGraph.Reachable.map (SimpleGraph.Embedding.map g.left L).toHom h).mono
        (le_sup_left : L.map g.left ≤ g.graph L R)
    · intro a b h
      have h' := (SimpleGraph.Reachable.map (SimpleGraph.Embedding.map g.right R).toHom h).mono
        (le_sup_right : R.map g.right ≤ g.graph L R)
      change (g.graph L R).Reachable (g.left (p a)) (g.left (p b))
      rw [g.atTerminal a, g.atTerminal b]
      exact h'

end BoundaryGluing

end Gluing

variable {T E : Type*}

instance [Finite T] : Finite (Partition T) :=
  Finite.of_injective (fun s : Partition T => s.r) (fun _ _ h => Setoid.eq_iff_rel_eq.mpr h)

/-- A mask weight multiplies exactly one retained or failed factor for every edge ID. -/
def maskWeight [Fintype E] [DecidableEq E] (p : E → ℚ) (kept : Finset E) : ℚ :=
  ∏ e, if e ∈ kept then p e else 1 - p e

theorem maskWeight_eq_products [Fintype E] [DecidableEq E] (p : E → ℚ) (kept : Finset E) :
    maskWeight p kept = (∏ e ∈ kept, p e) * ∏ e ∈ univ \ kept, (1 - p e) := by
  simp only [maskWeight, prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]

theorem sum_maskWeight [Fintype E] [DecidableEq E] (p : E → ℚ) :
    ∑ kept : Finset E, maskWeight p kept = 1 := by
  calc
    _ = ∑ kept ∈ (univ : Finset E).powerset,
        (∏ e ∈ kept, p e) * ∏ e ∈ univ \ kept, (1 - p e) := by
      simp only [powerset_univ, maskWeight_eq_products]
    _ = ∏ e : E, (p e + (1 - p e)) := (prod_add p (fun e => 1 - p e) univ).symm
    _ = 1 := by simp

theorem maskWeight_nonneg [Fintype E] [DecidableEq E] {p : E → ℚ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (kept : Finset E) : 0 ≤ maskWeight p kept := by
  apply prod_nonneg
  intro e _
  split
  · exact (hp e).1
  · exact sub_nonneg.mpr (hp e).2

theorem maskWeight_pos [Fintype E] [DecidableEq E] {p : E → ℚ}
    (hp : ∀ e, 0 < p e ∧ p e < 1) (kept : Finset E) : 0 < maskWeight p kept := by
  apply prod_pos
  intro e _
  split
  · exact (hp e).1
  · exact sub_pos.mpr (hp e).2

/-- All labeled terminals connect after applying the exterior wiring, with pairwise
connectivity vacuous on an empty boundary. -/
def wiringSuccess (σ π : Partition T) : Prop := σ ⊔ π = ⊤

@[simp] theorem wiringSuccess_bot (π : Partition T) : wiringSuccess ⊥ π ↔ π = ⊤ := by
  simp [wiringSuccess]

theorem wiringSuccess_iff_glued_reachable {V W U : Type*} {p : T ↪ V} {q : T ↪ W}
    (g : BoundaryGluing p q U) (L : SimpleGraph V) (R : SimpleGraph W) :
    wiringSuccess (L.reachableSetoid.comap p) (R.reachableSetoid.comap q) ↔
      ∀ a b, (g.graph L R).Reachable (g.left (p a)) (g.left (p b)) := by
  rw [wiringSuccess, ← g.partition_eq_join, Setoid.eq_top_iff]
  rfl

/-- The deterministic response row indexed by an exterior partition. -/
noncomputable def wiringIndicator (σ π : Partition T) : ℚ := by
  classical
  exact if wiringSuccess σ π then 1 else 0

@[simp] theorem wiringIndicator_top (π : Partition T) : wiringIndicator ⊤ π = 1 := by
  simp [wiringIndicator, wiringSuccess]

theorem wiringIndicator_join (σ τ π : Partition T) :
    wiringIndicator σ (π ⊔ τ) = wiringIndicator (σ ⊔ τ) π := by
  unfold wiringIndicator wiringSuccess
  rw [sup_comm π τ, ← sup_assoc]

section FiniteLaws

variable {V W U F : Type*}
variable [Fintype E] [DecidableEq E]

/-- Sum the mask masses with exactly the given induced terminal partition. -/
noncomputable def terminalMass (G : EdgeRegister T V E) (p : E → ℚ) (π : Partition T) : ℚ := by
  classical
  exact ∑ kept : Finset E with G.partition kept = π, maskWeight p kept

theorem terminalMass_nonneg (G : EdgeRegister T V E) {p : E → ℚ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (π : Partition T) : 0 ≤ terminalMass G p π := by
  classical
  exact sum_nonneg fun kept _ => maskWeight_nonneg hp kept

theorem terminalMass_eq_zero_of_unreachable (G : EdgeRegister T V E) (p : E → ℚ)
    (π : Partition T) (h : ∀ kept, G.partition kept ≠ π) : terminalMass G p π = 0 := by
  simp [terminalMass, h]

/-- Strictly interior retentions give positive mass to exactly the reachable partitions. -/
theorem terminalMass_pos_iff (G : EdgeRegister T V E) {p : E → ℚ}
    (hp : ∀ e, 0 < p e ∧ p e < 1) (π : Partition T) :
    0 < terminalMass G p π ↔ ∃ kept, G.partition kept = π := by
  classical
  constructor
  · intro hpos
    by_contra! h
    rw [terminalMass_eq_zero_of_unreachable G p π h] at hpos
    exact lt_irrefl _ hpos
  · rintro ⟨kept, hk⟩
    apply sum_pos' (fun mask _ => maskWeight_nonneg (fun e => ⟨(hp e).1.le, (hp e).2.le⟩) mask)
    exact ⟨kept, mem_filter.mpr ⟨mem_univ kept, hk⟩, maskWeight_pos hp kept⟩

/-- Read a deterministic exterior directly from the physical edge masks. -/
noncomputable def maskResponse (G : EdgeRegister T V E) (p : E → ℚ) (σ : Partition T) : ℚ :=
  ∑ kept : Finset E, maskWeight p kept * wiringIndicator σ (G.partition kept)

open Classical in
theorem maskResponse_eq_glued (G : EdgeRegister T V E) (p : E → ℚ)
    {q : T ↪ W} (g : BoundaryGluing G.terminal q U) (R : SimpleGraph W) :
    maskResponse G p (R.reachableSetoid.comap q) =
      ∑ kept : Finset E, maskWeight p kept *
        (if ∀ a b, (g.graph (G.retained kept) R).Reachable (g.left (G.terminal a))
          (g.left (G.terminal b)) then 1 else 0) := by
  apply sum_congr rfl
  intro kept _
  have hw : wiringSuccess (R.reachableSetoid.comap q) (G.partition kept) ↔
      ∀ a b, (g.graph (G.retained kept) R).Reachable (g.left (G.terminal a))
        (g.left (G.terminal b)) := by
    simpa only [wiringSuccess, sup_comm (G.partition kept) (R.reachableSetoid.comap q)]
      using wiringSuccess_iff_glued_reachable g (G.retained kept) R
  simp only [wiringIndicator, hw]

variable [Fintype (Partition T)]

private theorem sum_terminalMass_mul (G : EdgeRegister T V E) (p : E → ℚ)
    (f : Partition T → ℚ) :
    ∑ π, terminalMass G p π * f π = ∑ kept : Finset E, maskWeight p kept * f (G.partition kept) := by
  classical
  calc
    _ = ∑ π, ∑ kept : Finset E with G.partition kept = π,
        maskWeight p kept * f (G.partition kept) := by
      apply sum_congr rfl
      intro π _
      rw [terminalMass, sum_mul]
      apply sum_congr rfl
      intro kept hk
      rw [(mem_filter.mp hk).2]
    _ = _ := sum_fiberwise univ G.partition _

theorem sum_terminalMass (G : EdgeRegister T V E) (p : E → ℚ) :
    ∑ π, terminalMass G p π = 1 := by
  rw [← sum_maskWeight p]
  simpa only [mul_one] using sum_terminalMass_mul G p (fun _ => 1)

/-- Read a deterministic exterior on a terminal law. -/
noncomputable def lawResponse (μ : Partition T → ℚ) (σ : Partition T) : ℚ :=
  ∑ π, μ π * wiringIndicator σ π

theorem lawResponse_top (μ : Partition T → ℚ) (hμ : ∑ π, μ π = 1) : lawResponse μ ⊤ = 1 := by
  simpa [lawResponse] using hμ

theorem lawResponse_terminalMass (G : EdgeRegister T V E) (p : E → ℚ) (σ : Partition T) :
    lawResponse (terminalMass G p) σ = maskResponse G p σ :=
  sum_terminalMass_mul G p (wiringIndicator σ)

/-- Convolve two independent terminal laws by joining their partitions. -/
noncomputable def independentTerminalMass (μ η : Partition T → ℚ) (τ : Partition T) : ℚ := by
  classical
  exact ∑ σ, η σ * ∑ π, μ π * (if σ ⊔ π = τ then 1 else 0)

open Classical in
/-- Each coordinate of the join convolution is the mass of the corresponding physical
glued partition under independent masks. -/
theorem independentTerminalMass_eq_glued [Fintype F] [DecidableEq F]
    (G : EdgeRegister T V E) (H : EdgeRegister T W F) (p : E → ℚ) (q : F → ℚ)
    (g : BoundaryGluing G.terminal H.terminal U) (τ : Partition T) :
    independentTerminalMass (terminalMass G p) (terminalMass H q) τ =
      ∑ outside : Finset F, ∑ inside : Finset E, maskWeight q outside * maskWeight p inside *
        (if g.partition (G.retained inside) (H.retained outside) = τ then 1 else 0) := by
  rw [independentTerminalMass, sum_terminalMass_mul]
  apply sum_congr rfl
  intro outside _
  rw [sum_terminalMass_mul, mul_sum]
  apply sum_congr rfl
  intro inside _
  rw [mul_assoc, g.partition_eq_join, sup_comm (H.partition outside) (G.partition inside)]

/-- Product-law read for two independent terminal partitions. -/
noncomputable def independentResponse (μ η : Partition T → ℚ) : ℚ :=
  ∑ σ, η σ * lawResponse μ σ

theorem independentTerminalMass_top (μ η : Partition T → ℚ) :
    independentTerminalMass μ η ⊤ = independentResponse μ η := rfl

open Classical in
/-- The two marginal laws suffice when the patch and exterior masks have product weights. -/
theorem independentResponse_eq_glued [Fintype F] [DecidableEq F]
    (G : EdgeRegister T V E) (H : EdgeRegister T W F) (p : E → ℚ) (q : F → ℚ)
    (g : BoundaryGluing G.terminal H.terminal U) :
    independentResponse (terminalMass G p) (terminalMass H q) =
      ∑ outside : Finset F, ∑ inside : Finset E, maskWeight q outside * maskWeight p inside *
        (if ∀ a b, (g.graph (G.retained inside) (H.retained outside)).Reachable
          (g.left (G.terminal a)) (g.left (G.terminal b)) then 1 else 0) := by
  rw [← independentTerminalMass_top, independentTerminalMass_eq_glued G H p q g]
  simp only [Setoid.eq_top_iff]
  rfl

end FiniteLaws

section ClosedMenus

/-- The wiring retained from a history uses ordinary join, with no-wire as identity. -/
@[implicit_reducible] def historyWiring (history : List (Partition T)) : Partition T :=
  history.foldr (· ⊔ ·) ⊥

@[simp] theorem historyWiring_nil : historyWiring ([] : List (Partition T)) = ⊥ := rfl

@[simp] theorem historyWiring_cons (τ : Partition T) (history : List (Partition T)) :
    historyWiring (τ :: history) = τ ⊔ historyWiring history := rfl

/-- Every original query joined with any finite history of admitted elementary wirings. -/
def queryClosure (queries steps : Set (Partition T)) : Set (Partition T) :=
  {w | ∃ σ ∈ queries, ∃ history : List (Partition T),
    (∀ τ ∈ history, τ ∈ steps) ∧ w = σ ⊔ historyWiring history}

theorem queryClosure_contains (queries steps : Set (Partition T)) :
    queries ⊆ queryClosure queries steps := by
  intro σ hσ
  exact ⟨σ, hσ, [], by simp, by simp⟩

theorem queryClosure_join_mem {queries steps : Set (Partition T)} {w τ : Partition T}
    (hw : w ∈ queryClosure queries steps) (hτ : τ ∈ steps) :
    w ⊔ τ ∈ queryClosure queries steps := by
  obtain ⟨σ, hσ, history, hhistory, rfl⟩ := hw
  refine ⟨σ, hσ, τ :: history, ?_, ?_⟩
  · simpa using ⟨hτ, hhistory⟩
  · simp only [historyWiring_cons, sup_assoc, sup_comm τ (historyWiring history)]

theorem queryClosure_least {queries steps covered : Set (Partition T)}
    (hqueries : queries ⊆ covered)
    (hstep : ∀ {w τ}, w ∈ covered → τ ∈ steps → w ⊔ τ ∈ covered) :
    queryClosure queries steps ⊆ covered := by
  rintro w ⟨σ, hσ, history, hhistory, rfl⟩
  induction history with
  | nil => simpa using hqueries hσ
  | cons τ history ih =>
    have hτ : τ ∈ steps := hhistory τ List.mem_cons_self
    have htail : ∀ v ∈ history, v ∈ steps :=
      fun v hv => hhistory v (List.mem_cons_of_mem _ hv)
    simpa only [historyWiring_cons, sup_assoc, sup_comm τ (historyWiring history)] using
      hstep (ih htail) hτ

/-- The lookup is defined precisely for entries in the registered coverage. -/
noncomputable def menuRead {covered : Set (Partition T)} (read : covered → ℚ)
    (w : Partition T) : Option ℚ := by
  classical
  exact if h : w ∈ covered then some (read ⟨w, h⟩) else none

theorem menuRead_eq_none_iff {covered : Set (Partition T)} (read : covered → ℚ)
    (w : Partition T) : menuRead read w = none ↔ w ∉ covered := by
  by_cases hw : w ∈ covered <;> simp [menuRead, hw]

/-- A correct table on the physical query closure answers every admitted finite history
for every rational terminal law. The table is read at the accumulated wiring. -/
theorem closedHistory_sufficient [Fintype (Partition T)] (μ : Partition T → ℚ)
    {queries steps : Set (Partition T)} (read : queryClosure queries steps → ℚ)
    (hread : ∀ w, read w = lawResponse μ w.val) {σ : Partition T} (hσ : σ ∈ queries)
    (history : List (Partition T)) (hhistory : ∀ τ ∈ history, τ ∈ steps) :
    menuRead read (σ ⊔ historyWiring history) =
      some (∑ π, μ π * wiringIndicator σ (π ⊔ historyWiring history)) := by
  have hc : σ ⊔ historyWiring history ∈ queryClosure queries steps :=
    ⟨σ, hσ, history, hhistory, rfl⟩
  simp [menuRead, hc, hread, lawResponse, wiringIndicator_join]

end ClosedMenus

end Max.OutageReceipt
