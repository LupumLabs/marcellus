import Max.Heat.OutageReceipt
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Physical wiring receipts for registered reduced trees

The registration binds terminal paths to actual retained-edge connectivity using cuts and
walks. A witness terminal between any two cuts along a path certifies the relevant reduced-tree
condition. The rational decoder consumes one no-wire read and the registered pair-wire reads.
-/

namespace Max.OutageTreeReceipt

open Finset Max.OutageReceipt
open scoped BigOperators Matrix

variable {T V E Row : Type*}

/-- The wiring with the two indicated terminals in one block. -/
@[implicit_reducible]
def pairWire (i j : T) : Partition T :=
  Relation.EqvGen.setoid fun a b => a = i ∧ b = j

theorem pairWire_rel (i j : T) : (pairWire i j).r i j :=
  Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩

theorem pairWire_le_iff {i j : T} {σ : Partition T} : pairWire i j ≤ σ ↔ σ.r i j := by
  refine ⟨fun h => h (pairWire_rel i j), fun h => Setoid.eqvGen_le ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact h

section Topology

variable [Fintype E] {G : EdgeRegister T V E}

/-- The edges whose registered cuts separate the two terminals. -/
def separatingEdges (G : EdgeRegister T V E) (side : E → V → Bool) (i j : T) : Finset E :=
  univ.filter fun e => side e (G.terminal i) ≠ side e (G.terminal j)

private theorem mem_separatingEdges (side : E → V → Bool) (i j : T) (e : E) :
    e ∈ separatingEdges G side i j ↔ side e (G.terminal i) ≠ side e (G.terminal j) := by
  simp [separatingEdges]

/-- For two cuts crossed by a terminal path, this value agrees at the path's endpoints
and differs on the vertices between the two cuts. -/
def cutParity (side : E → V → Bool) (e f : E) (v : V) : Bool :=
  Bool.xor (side e v) (side f v)

/-- A reduced-tree registration on the terminal-bearing part of the graph. Each edge
crosses only its own cut, each cut separates terminals, and the separating edges admit
an actual walk between the corresponding terminals. The last check requires a terminal
between each pair of cuts along one terminal path. Vertices unused by all edges and
terminals are immaterial to the registration. -/
structure ReducedTree (G : EdgeRegister T V E) where
  side : E → V → Bool
  crossesOwnCut : ∀ e, side e (G.ends e).1 ≠ side e (G.ends e).2
  staysOnSide : ∀ e f, e ≠ f → side e (G.ends f).1 = side e (G.ends f).2
  separatesTerminals : ∀ e, ∃ i j, side e (G.terminal i) ≠ side e (G.terminal j)
  terminalWalk : ∀ i j, (G.partition (separatingEdges G side i j)).r i j
  middleTerminal : ∀ i j e f, e ≠ f →
    e ∈ separatingEdges G side i j → f ∈ separatingEdges G side i j →
    ∃ t, cutParity side e f (G.terminal t) ≠ cutParity side e f (G.terminal i)

namespace ReducedTree

variable (D : ReducedTree G)

def path (i j : T) : Finset E := separatingEdges G D.side i j

theorem mem_path (i j : T) (e : E) :
    e ∈ D.path i j ↔ D.side e (G.terminal i) ≠ D.side e (G.terminal j) :=
  mem_separatingEdges D.side i j e

private theorem reachable_preserves {H : SimpleGraph V} {X : Type*} {u v : V}
    (f : V → X) (step : ∀ x y, H.Adj x y → f x = f y) (h : H.Reachable u v) :
    f u = f v := by
  rw [H.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (step _ _ hadj)

private theorem absent_edge_preserves {kept : Finset E} {e : E} {u v : V}
    (he : e ∉ kept) (h : (G.retained kept).Reachable u v) : D.side e u = D.side e v := by
  refine reachable_preserves (D.side e) (fun x y hadj => ?_) h
  obtain ⟨_, f, hf, ends⟩ := (G.retained_adj_iff kept x y).mp hadj
  have hef : e ≠ f := fun h => he (h.symm ▸ hf)
  rcases ends with ends | ends
  · simpa [ends] using D.staysOnSide e f hef
  · simpa [ends] using (D.staysOnSide e f hef).symm

include D in
/-- Removing the edge crossing a cut disconnects its two endpoints. In particular the
retained-all graph is acyclic, including any isolated vertices in the register. -/
theorem retained_all_acyclic : (G.retained (univ : Finset E)).IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  obtain ⟨_, e, _, ends⟩ := (G.retained_adj_iff univ u v).mp huv
  have hcut : D.side e u ≠ D.side e v := by
    rcases ends with h | h
    · simpa [h] using D.crossesOwnCut e
    · simpa [h] using (D.crossesOwnCut e).symm
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  apply hcut
  refine D.absent_edge_preserves (kept := univ.erase e) (by simp) (hreach.mono ?_)
  intro x y hxy
  obtain ⟨hadj, hdeleted⟩ := SimpleGraph.deleteEdges_adj.mp hxy
  obtain ⟨hne, f, hf, hfends⟩ := (G.retained_adj_iff univ x y).mp hadj
  refine (G.retained_adj_iff _ x y).mpr ⟨hne, f, mem_erase.mpr ⟨?_, hf⟩, hfends⟩
  rintro rfl
  apply hdeleted
  rw [Set.mem_singleton_iff]
  rcases ends with h | h <;> rcases hfends with h' | h' <;>
    simp_all [Prod.mk.injEq]

/-- A retained terminal connection is exactly survival of the entire registered path. -/
theorem partition_rel_iff_path_subset (kept : Finset E) (i j : T) :
    (G.partition kept).r i j ↔ D.path i j ⊆ kept := by
  constructor
  · intro h e hp
    by_contra he
    exact (D.mem_path i j e).mp hp (D.absent_edge_preserves he h)
  · intro h
    refine SimpleGraph.Reachable.mono (fun x y hxy => ?_) (D.terminalWalk i j)
    obtain ⟨hne, e, he, ends⟩ := (G.retained_adj_iff (D.path i j) x y).mp hxy
    exact (G.retained_adj_iff kept x y).mpr ⟨hne, e, h he, ends⟩

include D in
/-- Every effective edge is required for a successful unwired mask. -/
theorem no_wire_success_iff (kept : Finset E) :
    wiringSuccess ⊥ (G.partition kept) ↔ kept = univ := by
  change ⊥ ⊔ G.partition kept = ⊤ ↔ _
  rw [bot_sup_eq, Setoid.eq_top_iff]
  constructor
  · intro h
    apply eq_univ_of_forall
    intro e
    obtain ⟨i, j, hcut⟩ := D.separatesTerminals e
    exact (D.partition_rel_iff_path_subset kept i j).mp (h i j) ((D.mem_path i j e).mpr hcut)
  · rintro rfl i j
    exact (D.partition_rel_iff_path_subset univ i j).mpr (subset_univ _)

private theorem wired_class_constant {X : Type*} {π : Partition T} {i j : T} {f : T → X}
    (hretained : π ≤ Setoid.ker f) (hwire : f i = f j)
    (hs : wiringSuccess (pairWire i j) π) (a b : T) : f a = f b := by
  have hle : pairWire i j ⊔ π ≤ Setoid.ker f :=
    sup_le (pairWire_le_iff.mpr hwire) hretained
  change pairWire i j ⊔ π = ⊤ at hs
  rw [hs] at hle
  exact hle (x := a) (y := b) trivial

private theorem xor_eq_of_both_ne {a b c d : Bool} (ha : a ≠ c) (hb : b ≠ d) :
    Bool.xor a b = Bool.xor c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem bool_eq_of_both_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A single exterior wire repairs exactly the masks with every off-path edge present
and at most one missing path edge. -/
theorem pair_wire_success_iff (kept : Finset E) (i j : T) :
    wiringSuccess (pairWire i j) (G.partition kept) ↔
      (∀ e, e ∉ kept → e ∈ D.path i j) ∧
      (∀ e f, e ∉ kept → f ∉ kept → e = f) := by
  constructor
  · intro hs
    have onPath (e : E) (he : e ∉ kept) : e ∈ D.path i j := by
      by_contra hepath
      have hw : D.side e (G.terminal i) = D.side e (G.terminal j) := by
        simpa only [D.mem_path, not_ne_iff] using hepath
      obtain ⟨a, b, hab⟩ := D.separatesTerminals e
      have hret : G.partition kept ≤ Setoid.ker (fun t => D.side e (G.terminal t)) := by
        intro _ _ h
        exact D.absent_edge_preserves he h
      exact hab (wired_class_constant hret hw hs a b)
    refine ⟨onPath, fun e f he hf => ?_⟩
    by_contra hef
    have hei := (D.mem_path i j e).mp (onPath e he)
    have hfi := (D.mem_path i j f).mp (onPath f hf)
    obtain ⟨a, ha⟩ := D.middleTerminal i j e f hef (onPath e he) (onPath f hf)
    have hret : G.partition kept ≤ Setoid.ker (fun t => cutParity D.side e f (G.terminal t)) := by
      intro b c hbc
      exact congrArg₂ Bool.xor (D.absent_edge_preserves he hbc) (D.absent_edge_preserves hf hbc)
    exact ha (wired_class_constant hret (xor_eq_of_both_ne hei hfi) hs a i)
  · rintro ⟨onPath, atMostOne⟩
    by_cases hfull : kept = univ
    · have h := (D.no_wire_success_iff kept).mpr hfull
      change ⊥ ⊔ G.partition kept = ⊤ at h
      change pairWire i j ⊔ G.partition kept = ⊤
      rw [bot_sup_eq] at h
      rw [h, sup_top_eq]
    have hex : ∃ e, e ∉ kept := by
      by_contra! h
      exact hfull (eq_univ_of_forall h)
    obtain ⟨e, he⟩ := hex
    let σ := pairWire i j ⊔ G.partition kept
    have hwire : pairWire i j ≤ σ := le_sup_left
    have hret : G.partition kept ≤ σ := le_sup_right
    have wire : σ.r i j := hwire (pairWire_rel i j)
    have attach (a b : T) (hab : D.side e (G.terminal a) = D.side e (G.terminal b)) :
        σ.r a b := by
      apply hret
      apply (D.partition_rel_iff_path_subset kept a b).mpr
      intro f hfp
      by_contra hf
      obtain rfl := atMostOne f e hf he
      exact (D.mem_path a b f).mp hfp hab
    have toFirst (a : T) : σ.r a i := by
      by_cases ha : D.side e (G.terminal a) = D.side e (G.terminal i)
      · exact attach a i ha
      · have hj := (D.mem_path i j e).mp (onPath e he)
        exact σ.trans' (attach a j (bool_eq_of_both_ne ha hj.symm)) (σ.symm' wire)
    exact Setoid.eq_top_iff.mpr (fun a b => σ.trans' (toFirst a) (σ.symm' (toFirst b)))

theorem pair_wire_success_iff_univ_or_erase [DecidableEq E] (kept : Finset E) (i j : T) :
    wiringSuccess (pairWire i j) (G.partition kept) ↔
      kept = univ ∨ ∃ e ∈ D.path i j, kept = univ.erase e := by
  rw [D.pair_wire_success_iff]
  constructor
  · rintro ⟨onPath, atMostOne⟩
    by_cases hx : ∃ e, e ∉ kept
    · obtain ⟨e, he⟩ := hx
      refine Or.inr ⟨e, onPath e he, Finset.ext (fun f => ?_)⟩
      constructor
      · intro hf
        exact mem_erase.mpr ⟨fun h => he (h ▸ hf), mem_univ f⟩
      · intro hf
        by_contra hn
        exact (mem_erase.mp hf).1 (atMostOne f e hn he)
    · exact Or.inl (eq_univ_of_forall (by simpa using hx))
  · rintro (rfl | ⟨e, he, rfl⟩)
    · simp
    · simpa using he

end ReducedTree
end Topology

section Arithmetic

/-- The weight of the all-retained mask. -/
def allRetained [Fintype E] (q : E → ℚ) : ℚ := ∏ e, q e

theorem allRetained_pos [Fintype E] (q : E → ℚ) (hq : ∀ e, 0 < q e) : 0 < allRetained q :=
  Finset.prod_pos (fun e _ => hq e)

/-- The probability of the pair-wire success masks for a checked path. -/
def pairFormula [Fintype E] (q : E → ℚ) (P : Finset E) : ℚ :=
  allRetained q * (1 + ∑ e ∈ P, (1 - q e) / q e)

structure Reads (Row : Type*) where
  noWire : ℚ
  pair : Row → ℚ

def formulaReads [Fintype E] (paths : Row → Finset E) (q : E → ℚ) : Reads Row :=
  ⟨allRetained q, fun r => pairFormula q (paths r)⟩

/-- The zero-one matrix of the registered paths, with physical pair reads as rows. -/
def incidence [DecidableEq E] (paths : Row → Finset E) : Matrix Row E ℚ :=
  Matrix.of fun r e => if e ∈ paths r then 1 else 0

/-- The exact inverse certificate is fixed with the paths, independently of the reads. -/
structure Decoder [Fintype Row] [DecidableEq E] (paths : Row → Finset E) where
  inverse : Matrix E Row ℚ
  leftInverse : inverse * incidence paths = 1

private def normalizedReads (paths : Row → Finset E) (reads : Reads Row) (r : Row) : ℚ :=
  reads.pair r / reads.noWire - 1 + (paths r).card

private def Decoder.candidateRetentions [Fintype Row] [DecidableEq E] {paths : Row → Finset E}
    (C : Decoder paths) (reads : Reads Row) (e : E) : ℚ :=
  (C.inverse.mulVec (normalizedReads paths reads) e)⁻¹

/-- Effective retentions on the strict probability domain of the tree receipt. -/
structure Retentions (E : Type*) where
  val : E → ℚ
  property : ∀ e, 0 < val e ∧ val e < 1

inductive DecodeError where
  | nonpositiveBase
  | invalidRetention
  | inconsistentReads
  deriving DecidableEq

/-- Recover a valid retention vector and replay every supplied read against it. -/
def Decoder.decode [Fintype E] [Fintype Row] [DecidableEq E] {paths : Row → Finset E}
    (C : Decoder paths) (reads : Reads Row) : Except DecodeError (Retentions E) :=
  if 0 < reads.noWire then
    let q := C.candidateRetentions reads
    if bounds : ∀ e, 0 < q e ∧ q e < 1 then
      if reads.noWire = allRetained q ∧ ∀ r, reads.pair r = pairFormula q (paths r) then
        .ok ⟨q, bounds⟩
      else .error .inconsistentReads
    else .error .invalidRetention
  else .error .nonpositiveBase

theorem Decoder.decode_nonpositiveBase [Fintype E] [Fintype Row] [DecidableEq E]
    {paths : Row → Finset E} (C : Decoder paths) (reads : Reads Row) (base : reads.noWire ≤ 0) :
    C.decode reads = .error .nonpositiveBase := by
  simp [decode, not_lt_of_ge base]

theorem Decoder.decode_sound [Fintype E] [Fintype Row] [DecidableEq E]
    {paths : Row → Finset E} (C : Decoder paths) {reads : Reads Row} {q : Retentions E}
    (check : C.decode reads = .ok q) : formulaReads paths q.val = reads := by
  unfold decode at check
  split at check
  next =>
    dsimp only at check
    split at check
    next =>
      split at check
      next agreement =>
        obtain rfl := Except.ok.inj check
        cases reads
        exact congrArg₂ Reads.mk agreement.1.symm (funext fun r => (agreement.2 r).symm)
      next => contradiction
    next => contradiction
  next => contradiction

private theorem normalizedReads_formula [Fintype E] [DecidableEq E] (paths : Row → Finset E)
    (q : E → ℚ) (hq : ∀ e, 0 < q e) :
    normalizedReads paths (formulaReads paths q) = (incidence paths).mulVec (fun e => (q e)⁻¹) := by
  funext r
  have hterm (e : E) : (1 - q e) / q e + 1 = (q e)⁻¹ := by
    field_simp [(hq e).ne']
    ring
  simp only [normalizedReads, formulaReads, pairFormula,
    mul_div_cancel_left₀ _ (allRetained_pos q hq).ne', add_sub_cancel_left, Matrix.mulVec,
    dotProduct, incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [show (univ.filter fun e => e ∈ paths r) = paths r by ext; simp,
    ← show ∑ _e ∈ paths r, (1 : ℚ) = (paths r).card by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e _ => hterm e)

theorem Decoder.decode_formulaReads [Fintype E] [Fintype Row] [DecidableEq E]
    {paths : Row → Finset E} (C : Decoder paths) (q : Retentions E) :
    C.decode (formulaReads paths q.val) = .ok q := by
  have positive (e : E) : 0 < q.val e := (q.property e).1
  have exactCandidate : C.candidateRetentions (formulaReads paths q.val) = q.val := by
    funext e
    rw [Decoder.candidateRetentions, normalizedReads_formula paths q.val positive, Matrix.mulVec_mulVec,
      C.leftInverse, Matrix.one_mulVec, inv_inv]
  have base : 0 < (formulaReads paths q.val).noWire := allRetained_pos q.val positive
  rw [decode, if_pos base]
  dsimp only
  rw [exactCandidate, dif_pos q.property, if_pos ⟨rfl, fun _ => rfl⟩]

end Arithmetic

section PhysicalReads

variable [Fintype E] [DecidableEq E] {G : EdgeRegister T V E}

private theorem maskWeight_univ (q : E → ℚ) : maskWeight q univ = allRetained q := by
  simp [maskWeight, allRetained]

private theorem maskWeight_erase (q : E → ℚ) (e : E) :
    maskWeight q (univ.erase e) = (∏ f ∈ univ.erase e, q f) * (1 - q e) := by
  rw [maskWeight_eq_products, ← Finset.compl_eq_univ_sdiff, ← Finset.compl_singleton,
    compl_compl, prod_singleton]

private theorem maskWeight_erase_eq_odds (q : E → ℚ) (e : E) (he : q e ≠ 0) :
    maskWeight q (univ.erase e) = allRetained q * ((1 - q e) / q e) := by
  rw [maskWeight_erase]
  have hprod := Finset.prod_erase_mul univ q (mem_univ e)
  change (∏ f ∈ univ.erase e, q f) * q e = allRetained q at hprod
  rw [← hprod]
  field_simp [he]

namespace ReducedTree

variable (D : ReducedTree G)

include D in
/-- The no-wire response is the all-retained product. -/
theorem no_wire_response (q : E → ℚ) : maskResponse G q ⊥ = allRetained q := by
  classical
  simp [maskResponse, wiringIndicator, D.no_wire_success_iff, mul_ite, maskWeight_univ]

/-- The pair-wire response sums the all-retained mask and each single failure on the path. -/
theorem pair_wire_response_sum (q : E → ℚ) (i j : T) :
    maskResponse G q (pairWire i j) = allRetained q +
      ∑ e ∈ D.path i j, maskWeight q (univ.erase e) := by
  classical
  let failures := (D.path i j).image fun e => (univ : Finset E).erase e
  have hall : (univ : Finset E) ∉ failures := by
    intro h
    obtain ⟨e, _, he⟩ := mem_image.mp h
    apply notMem_erase e univ
    rw [he]
    exact mem_univ e
  have chosen : (univ : Finset (Finset E)).filter
      (fun kept => wiringSuccess (pairWire i j) (G.partition kept)) = insert univ failures := by
    ext kept
    simp only [mem_filter, mem_univ, true_and, mem_insert, failures, mem_image,
      D.pair_wire_success_iff_univ_or_erase, eq_comm]
  simp only [maskResponse, wiringIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, chosen,
    sum_insert hall, maskWeight_univ]
  rw [show failures = (D.path i j).image (fun e => (univ : Finset E).erase e) from rfl,
    Finset.sum_image (fun e _ f _ h => (erase_inj univ (mem_univ e)).mp h)]

/-- The physical pair response is `T * (1 + sum ((1 - q e) / q e))`. -/
theorem pair_wire_response (q : E → ℚ) (hq : ∀ e, 0 < q e) (i j : T) :
    maskResponse G q (pairWire i j) = pairFormula q (D.path i j) := by
  rw [D.pair_wire_response_sum, pairFormula, mul_add, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun e _ => maskWeight_erase_eq_odds q e (hq e).ne')

def readPaths (rows : Row → T × T) (r : Row) : Finset E := D.path (rows r).1 (rows r).2

/-- One unwired response and one physical pair wire per registered row. Indexing the
rows by the edge type gives one plus the number of effective edges in reads. -/
noncomputable def physicalReads (G : EdgeRegister T V E) (rows : Row → T × T) (q : E → ℚ) :
    Reads Row := ⟨maskResponse G q ⊥, fun r => maskResponse G q (pairWire (rows r).1 (rows r).2)⟩

theorem physicalReads_eq_formula (rows : Row → T × T) (q : E → ℚ) (hq : ∀ e, 0 < q e) :
    physicalReads G rows q = formulaReads (D.readPaths rows) q := by
  simp only [physicalReads, formulaReads, D.no_wire_response, D.pair_wire_response q hq, readPaths]

/-- The receipt decoder recovers each effective retention from the physical reads. -/
theorem decode_physicalReads [Fintype Row] (rows : Row → T × T)
    (C : Decoder (D.readPaths rows)) (q : Retentions E) :
    C.decode (physicalReads G rows q.val) = .ok q := by
  have hq (e : E) : 0 < q.val e := (q.property e).1
  rw [D.physicalReads_eq_formula rows q.val hq, C.decode_formulaReads q]

/-- Recovered retentions answer any wiring on the same registered topology. -/
theorem decode_wiring_response [Fintype Row] (rows : Row → T × T)
    (C : Decoder (D.readPaths rows)) (q : Retentions E) (σ : Partition T) :
    (C.decode (physicalReads G rows q.val)).map (fun decoded => maskResponse G decoded.val σ) =
      .ok (maskResponse G q.val σ) := by
  rw [D.decode_physicalReads rows C q]
  rfl

end ReducedTree
end PhysicalReads

end Max.OutageTreeReceipt
