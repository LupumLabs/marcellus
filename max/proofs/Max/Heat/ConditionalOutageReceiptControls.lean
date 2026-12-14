import Max.Heat.ConditionalOutageReceipt

/-! # Exact controls for shared and partly observed failure environments -/

namespace Max.ConditionalOutageReceipt.Controls

open TwoTerminal
open scoped BigOperators
set_option autoImplicit false

def fair : Law Bool := bernoulli (1 / 2) (by norm_num) (by norm_num)

/-- The same edge has a strictly interior retention in either state. -/
def faded (high : Bool) : Law Bool :=
  if high then bernoulli (3 / 4) (by norm_num) (by norm_num)
  else bernoulli (1 / 4) (by norm_num) (by norm_num)

/-- Both patches have the complete Bernoulli-half marginal in every version.
The registered coupling changes their parallel service. -/
theorem same_marginals_different_service :
    (∀ p, (fair.mix faded).mass p = fair.mass p ∧
      (fair.mix (fun z => faded (!z))).mass p = fair.mass p) ∧
    service row fair id faded faded = 11 / 16 ∧
    service row fair id faded (fun _ => fair.mix faded) = 3 / 4 ∧
    service row fair id faded (fun z => faded (!z)) = 13 / 16 := by
  decide +kernel

def twoBits : Law (Bool × Bool) := fair.product fair

/-- Swapping the hidden bit changes both per-state kernels while preserving
every exterior response when only the first bit is visible. Revealing the
second bit permits an exterior to distinguish them. -/
theorem hidden_bit_observability :
    (∀ κ : Bool → Law Bool,
      service row twoBits Prod.fst (fun z => faded z.2) κ =
        service row twoBits Prod.fst (fun z => faded (!z.2)) κ) ∧
    service row twoBits id (fun z => faded z.2) (fun z => faded z.2) = 11 / 16 ∧
    service row twoBits id (fun z => faded (!z.2)) (fun z => faded z.2) = 13 / 16 := by
  constructor
  · apply (service_eq_iff_visibleMass row true (fun _ => rfl) row_separates ..).mpr
    intro c
    funext p
    exact (by decide +kernel : ∀ c p,
      visibleMass twoBits Prod.fst (fun z => faded z.2) c p =
        visibleMass twoBits Prod.fst (fun z => faded (!z.2)) c p) c p
  · decide +kernel

/-- Two fair bits select three edge regimes. Flipping `odd` switches the
parity of the three regime bits while preserving every pair. Conditional
retentions in each regime are one quarter or three quarters. -/
def parityEdge (odd : Bool) (i : Fin 3) (z : Bool × Bool) : Law Bool :=
  faded (if i = 0 then z.1 else if i = 1 then z.2 else (z.1.xor z.2).xor odd)

/-- All four outcomes of every pair have mass one quarter under both
mechanisms, including the pair involving the third patch. -/
theorem parity_pairwise_independent (odd : Bool) (i j : Fin 3) (distinct : i ≠ j) :
    sharedJoint twoBits id (parityEdge odd i) (parityEdge odd j) = fair.product fair := by
  apply Law.ext
  funext outcomes
  exact (by decide +kernel : ∀ (s : Bool) (a b : Fin 3), a ≠ b → ∀ outcomes,
    (sharedJoint twoBits id (parityEdge s a) (parityEdge s b)).mass outcomes =
      (fair.product fair).mass outcomes) odd i j distinct outcomes

def paritySchedule (odd : Bool) : List (Bool × Bool → Law Bool) :=
  [parityEdge odd 0, parityEdge odd 1, parityEdge odd 2]

/-- Three parallel edges distinguish even and odd regime parity despite all
pair laws and one-patch laws agreeing with the mutually independent system. -/
theorem parity_joint_service :
    (twoBits.mix (parallelSchedule (paritySchedule false))).mass true = 55 / 64 ∧
    (twoBits.mix (parallelSchedule [fun _ => fair, fun _ => fair, fun _ => fair])).mass true =
      7 / 8 ∧
    (twoBits.mix (parallelSchedule (paritySchedule true))).mass true = 57 / 64 := by
  simp only [parallelSchedule_service]
  decide +kernel

def thirds : Law (Fin 3) where
  mass _ := 1 / 3
  nonneg _ := by norm_num
  normalized := by norm_num

def middleLow (z : Fin 3) : Law Bool :=
  if z = 1 then bernoulli (1 / 4) (by norm_num) (by norm_num)
  else bernoulli (5 / 8) (by norm_num) (by norm_num)

def middleHigh (z : Fin 3) : Law Bool :=
  if z = 1 then bernoulli (3 / 4) (by norm_num) (by norm_num)
  else bernoulli (3 / 8) (by norm_num) (by norm_num)

def firstMoment (μ : Fin 3 → Law Bool) (p : Bool) : ℚ :=
  ∑ z, thirds.mass z * (z.val : ℚ) * (μ z).mass p

/-- The complete marginal and its first environment moment agree on both
patch outcomes. Fully wiring away from the middle state separates them. -/
theorem affine_moments_miss_middle :
    (∀ p, (thirds.mix middleLow).mass p = (thirds.mix middleHigh).mass p ∧
      firstMoment middleLow p = firstMoment middleHigh p) ∧
    service row thirds id middleLow (fun z => Law.point (decide (z ≠ 1))) = 3 / 4 ∧
    service row thirds id middleHigh (fun z => Law.point (decide (z ≠ 1))) = 11 / 12 := by
  decide +kernel

section SeriesExterior

open Finset OutageReceipt

/-- The two terminals are the endpoints of a path with one private vertex. -/
private def series : EdgeRegister Bool (Fin 3) Bool where
  terminal := ⟨fun b => if b then 2 else 0, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩
  ends e := if e then (1, 2) else (0, 1)

private def swapped (z e : Bool) : ℚ := if z = e then 1 / 2 else 1 / 3

private theorem swapped_bounds (z e : Bool) : 0 ≤ swapped z e ∧ swapped z e ≤ 1 := by
  cases z <;> cases e <;> decide +kernel

private theorem series_partition (k : Finset Bool) :
    series.partition k = partition (decide (k = univ)) := by
  have table : ∀ (kept : Finset Bool) (a b : Bool),
      (series.retained kept).Reachable (series.terminal a) (series.terminal b) ↔ kept = univ ∨ a = b := by
    decide +kernel
  apply Setoid.ext
  intro a b
  rw [EdgeRegister.partition_rel, table]
  by_cases h : k = univ
  · rw [show decide (k = univ) = true from decide_eq_true h]
    exact ⟨fun _ => trivial, fun _ => Or.inl h⟩
  · rw [show decide (k = univ) = false from decide_eq_false h]
    exact ⟨fun hab => hab.resolve_left h, Or.inr⟩

private theorem partition_injective : Function.Injective partition := by
  have ne : (⊥ : Setoid Bool) ≠ ⊤ := by
    intro h
    have impossible : false = true := Setoid.eq_top_iff.mp h false true
    contradiction
  intro a b h
  cases a <;> cases b <;> simp_all [partition]

private def sixth : Law Bool := bernoulli (1 / 6) (by norm_num) (by norm_num)

noncomputable local instance : Fintype (Partition Bool) := Fintype.ofFinite _

open Classical in
private noncomputable def seriesLaw : Law (Partition Bool) := sixth.map partition

private theorem series_law (z : Bool) :
    graphLaw series (swapped z) (swapped_bounds z) = seriesLaw := by
  classical
  apply Law.ext
  funext π
  obtain ⟨b, rfl⟩ := partition_surjective π
  simp only [graphLaw, terminalMass, sum_filter, series_partition, seriesLaw, Law.map,
    partition_injective.eq_iff, sum_ite_eq', mem_univ, if_true]
  exact (by decide +kernel : ∀ z b : Bool, (∑ k : Finset Bool,
    if decide (k = univ) = b then maskWeight (swapped z) k else 0) = sixth.mass b) z b

/-- The vectors `(1/2, 1/3)` and `(1/3, 1/2)` occur in one visible fiber.
Their complete physical terminal laws agree and put one sixth on connection. -/
theorem series_swapped_same_visible_law :
    ((swapped false false, swapped false true), (swapped true false, swapped true true)) =
        (((1 / 2 : ℚ), 1 / 3), (1 / 3, 1 / 2)) ∧ swapped false ≠ swapped true ∧
    (∀ z, graphLaw series (swapped z) (swapped_bounds z) = seriesLaw) ∧
    seriesLaw.mass ⊤ = 1 / 6 := by
  refine ⟨by decide +kernel, fun h => ?_, series_law, ?_⟩
  · exact (by decide +kernel : swapped false false ≠ swapped true false) (congrFun h false)
  · classical
    change seriesLaw.mass (partition true) = _
    simp [seriesLaw, Law.map, partition_injective.eq_iff, sixth, bernoulli]

private def seriesGlue : BoundaryGluing edgeRegister.terminal series.terminal (Fin 3) where
  left := series.terminal
  right := Function.Embedding.refl _
  atTerminal _ := rfl
  onlyTerminal := fun {x _} h => ⟨x, rfl, h.symm⟩

private theorem sum_map_mul {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D]
    (μ : Law A) (f : A → D) (g : D → ℚ) :
    (∑ d, (μ.map f).mass d * g d) = ∑ a, μ.mass a * g (f a) := by
  simp only [Law.map, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

open Classical in
/-- A half-retained edge is glued in parallel with the two-edge exterior.
Both the visible-law receipt and enumeration of the original hidden-state
mask weights give seven twelfths. -/
theorem series_swapped_glued_service :
    service wiringIndicator fair (fun _ => ())
        (fun _ => graphLaw edgeRegister (fun _ => 1 / 2) (fun _ => by norm_num)) (fun _ => seriesLaw) =
      7 / 12 ∧
    (∑ z, fair.mass z * ∑ outside : Finset Bool, ∑ inside : Finset Unit,
        maskWeight (swapped z) outside * maskWeight (fun _ => 1 / 2) inside *
          (if ∀ a b, (seriesGlue.graph (edgeRegister.retained inside) (series.retained outside)).Reachable
            (seriesGlue.left (edgeRegister.terminal a)) (seriesGlue.left (edgeRegister.terminal b))
            then 1 else 0)) = 7 / 12 := by
  have patch : graphLaw edgeRegister (fun _ => 1 / 2) (fun _ => by norm_num) = fair.map partition :=
    (bernoulli_eq_graphLaw _ (by norm_num) (by norm_num)).symm
  have receipt : service wiringIndicator fair (fun _ => ())
      (fun _ => graphLaw edgeRegister (fun _ => 1 / 2) (fun _ => by norm_num)) (fun _ => seriesLaw) =
      7 / 12 := by
    calc
      _ = service row fair (fun _ => ()) (fun _ => fair) (fun _ => sixth) := by
        simp only [service, response, patch, seriesLaw, sum_map_mul, ← row_eq_wiringIndicator]
      _ = _ := by decide +kernel
  refine ⟨receipt, ?_⟩
  have glued := graph_service_eq_glued fair (fun _ => ()) edgeRegister series
    (fun _ _ => 1 / 2) swapped (fun _ _ => by norm_num) swapped_bounds
    (fun _ => seriesLaw) series_law seriesGlue
  rw [receipt] at glued
  refine Eq.trans ?_ glued.symm
  apply sum_congr rfl
  intro z _
  apply congrArg (fair.mass z * ·)
  apply sum_congr rfl
  intro outside _
  apply sum_congr rfl
  intro inside _
  by_cases h : ∀ a b, (seriesGlue.graph (edgeRegister.retained inside) (series.retained outside)).Reachable
      (seriesGlue.left (edgeRegister.terminal a)) (seriesGlue.left (edgeRegister.terminal b))
  · simp only [if_pos h]
  · simp only [if_neg h]

end SeriesExterior

end Max.ConditionalOutageReceipt.Controls
