import Max.Heat.OutageReceiptWords
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact outage controls on the registered graphs -/

namespace Max.OutageReceipt.Controls

open scoped BigOperators

set_option autoImplicit false

variable {T V E W : Type*}

private def pairConnected [Fintype V] [DecidableEq V] (G : EdgeRegister T V E)
    (kept : Finset E) (i j : T) : Bool :=
  G.connectedBool kept (G.terminal i) (G.terminal j)

private def allConnected [Fintype T] [Fintype V] [DecidableEq V] (G : EdgeRegister T V E)
    (kept : Finset E) : Bool :=
  decide (∀ i j, pairConnected G kept i j = true)

private def withWires (G : EdgeRegister T V E) (wire : W → T × T) :
    EdgeRegister T V (E ⊕ W) where
  terminal := G.terminal
  ends := Sum.elim G.ends (fun e => Prod.map G.terminal G.terminal (wire e))

private def keepWires [Fintype W] (kept : Finset E) :
    Finset (E ⊕ W) :=
  kept.disjSum Finset.univ

private def wired [Fintype T] [Fintype V] [DecidableEq V] [Fintype W]
    (G : EdgeRegister T V E) (wire : W → T × T)
    (kept : Finset E) : Bool :=
  allConnected (withWires G wire) (keepWires kept)

private def wiringRegister (wire : W → T × T) : EdgeRegister T T W :=
  ⟨Function.Embedding.refl _, wire⟩

private def wireGluing (G : EdgeRegister T V E) :
    BoundaryGluing G.terminal (Function.Embedding.refl T) V where
  left := Function.Embedding.refl V
  right := G.terminal
  atTerminal := fun _ => rfl
  onlyTerminal := fun {_ y} equal => ⟨y, equal, rfl⟩

private theorem withWires_graph [Fintype W] (G : EdgeRegister T V E) (wire : W → T × T)
    (kept : Finset E) :
    (withWires G wire).retained (keepWires kept) =
      (wireGluing G).graph (G.retained kept) ((wiringRegister wire).retained Finset.univ) := by
  change _ = (G.retained kept).map id ⊔ ((wiringRegister wire).retained Finset.univ).map G.terminal
  rw [SimpleGraph.map_id]
  ext x y
  simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, EdgeRegister.retained_adj_iff]
  constructor
  · rintro ⟨different, edge, he, orient⟩
    cases edge with
    | inl e => exact Or.inl ⟨different, e, Finset.inl_mem_disjSum.mp he, orient⟩
    | inr e =>
      change Prod.map G.terminal G.terminal (wire e) = (x, y) ∨
        Prod.map G.terminal G.terminal (wire e) = (y, x) at orient
      have distinct : (wire e).1 ≠ (wire e).2 := by
        intro eq
        have same := congrArg G.terminal eq
        rcases orient with h | h
        · exact different ((congrArg Prod.fst h).symm.trans (same.trans (congrArg Prod.snd h)))
        · exact different ((congrArg Prod.snd h).symm.trans (same.symm.trans (congrArg Prod.fst h)))
      rcases orient with h | h
      · exact Or.inr ⟨(wire e).1, (wire e).2, ⟨distinct, e, Finset.mem_univ _, .inl rfl⟩,
          congrArg Prod.fst h, congrArg Prod.snd h⟩
      · exact Or.inr ⟨(wire e).2, (wire e).1, ⟨distinct.symm, e, Finset.mem_univ _, .inr rfl⟩,
          congrArg Prod.snd h, congrArg Prod.fst h⟩
  · rintro (⟨different, e, he, orient⟩ | ⟨a, b, ⟨different, e, _, orient⟩, rfl, rfl⟩)
    · exact ⟨different, Sum.inl e, Finset.inl_mem_disjSum.mpr he, orient⟩
    · exact ⟨G.terminal.injective.ne different, Sum.inr e, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _),
        orient.imp (congrArg (Prod.map G.terminal G.terminal)) (congrArg (Prod.map G.terminal G.terminal))⟩

private theorem withWires_partition [Fintype W] (G : EdgeRegister T V E) (wire : W → T × T)
    (kept : Finset E) :
    (withWires G wire).partition (keepWires kept) =
      G.partition kept ⊔ (wiringRegister wire).partition Finset.univ := by
  have same := (wireGluing G).partition_eq_join (G.retained kept) ((wiringRegister wire).retained Finset.univ)
  change ((wireGluing G).graph (G.retained kept) ((wiringRegister wire).retained Finset.univ)).reachableSetoid.comap
    G.terminal = _ at same
  rw [← withWires_graph] at same
  exact same

private theorem wired_classifies [Fintype T] [Fintype V] [DecidableEq V] [Fintype W]
    (G : EdgeRegister T V E) (wire : W → T × T) (kept : Finset E) :
    wired G wire kept = true ↔ wiringSuccess ((wiringRegister wire).partition Finset.univ) (G.partition kept) := by
  simp only [wired, allConnected, decide_eq_true_eq, pairConnected, EdgeRegister.connectedBool_eq_true]
  change (∀ i j, ((withWires G wire).partition (keepWires kept)).r i j) ↔ _
  rw [← Setoid.eq_top_iff, withWires_partition, wiringSuccess, sup_comm]

private def probability [Fintype E] [DecidableEq E] (words : E → RetentionWords)
    (event : Finset E → Bool) : ℚ :=
  (eventNumerator words Finset.univ.powerset event : ℚ) / commonDenominator words

private theorem probability_wired [Fintype T] [Fintype V] [DecidableEq V] [Fintype W]
    [Fintype E] [DecidableEq E] (G : EdgeRegister T V E) (wire : W → T × T)
    (words : E → RetentionWords) :
    probability words (wired G wire) =
      maskResponse G (fun e => (words e).probability) ((wiringRegister wire).partition Finset.univ) :=
  eventNumerator_eq_maskResponse G words _ _ (wired_classifies G wire)

private def star : EdgeRegister (Fin 3) (Fin 4) (Fin 3) where
  terminal := Fin.castSuccEmb
  ends e := (e.castSucc, 3)

private def triangle : EdgeRegister (Fin 3) (Fin 3) (Fin 3) where
  terminal := Function.Embedding.refl _
  ends := ![(0, 1), (0, 2), (1, 2)]

private def half : RetentionWords := ⟨1, 2, by decide, by decide⟩

private def negativeStar : Fin 3 → RetentionWords := ![half, half, ⟨53, 72, by decide, by decide⟩]

private def negativeTriangle : Fin 3 → RetentionWords :=
  ![⟨5, 32, by decide, by decide⟩, ⟨1, 3, by decide, by decide⟩, ⟨1, 3, by decide, by decide⟩]

private def positiveStar : Fin 3 → RetentionWords :=
  ![⟨2, 3, by decide, by decide⟩, ⟨2, 3, by decide, by decide⟩, ⟨5, 8, by decide, by decide⟩]

private def positiveTriangle : Fin 3 → RetentionWords :=
  ![⟨3, 8, by decide, by decide⟩, ⟨1, 3, by decide, by decide⟩, ⟨1, 3, by decide, by decide⟩]

private def oneWire {T : Type*} (u v : T) : Fin 1 → T × T := fun _ => (u, v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The three pair probabilities agree and the two service readings separate. -/
theorem star_triangle_pair_match :
    probability negativeStar (fun kept => pairConnected star kept 0 1) = 1 / 4 ∧
    probability negativeTriangle (fun kept => pairConnected triangle kept 0 1) = 1 / 4 ∧
    probability negativeStar (fun kept => pairConnected star kept 0 2) = 53 / 144 ∧
    probability negativeTriangle (fun kept => pairConnected triangle kept 0 2) = 53 / 144 ∧
    probability negativeStar (fun kept => pairConnected star kept 1 2) = 53 / 144 ∧
    probability negativeTriangle (fun kept => pairConnected triangle kept 1 2) = 53 / 144 ∧
    probability negativeStar (allConnected star) = 53 / 288 ∧
    probability negativeTriangle (allConnected triangle) = 52 / 288 ∧
    probability negativeStar (wired star (oneWire 0 1)) = 53 / 96 ∧
    probability negativeTriangle (wired triangle (oneWire 0 1)) = 5 / 9 := by
  decide +kernel

/-- The all-on star with arm conductance three has the same terminal map as
the all-on unit-conductance triangle. The center potential is determined by balance. -/
theorem star_triangle_nominal (v : Fin 3 → ℚ) :
    ∃ center : ℚ, (∑ i, 3 * (center - v i)) = 0 ∧
      ∀ i, 3 * (v i - center) = ∑ j, (v i - v j) := by
  refine ⟨(∑ i, v i) / 3, ?_, ?_⟩
  · simp only [Fin.sum_univ_three]
    ring
  · intro i
    simp only [Fin.sum_univ_three]
    ring

private def pairIndex : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

private def signature [Fintype V] [DecidableEq V] (G : EdgeRegister (Fin 3) V E)
    (kept : Finset E) (i : Fin 3) : Bool :=
  pairConnected G kept (pairIndex i).1 (pairIndex i).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The positive replacement agrees on every three-terminal relation pattern. -/
theorem star_triangle_full_law_words :
    ∀ sig : Fin 3 → Bool,
      probability positiveStar (fun kept => decide (signature star kept = sig)) =
        probability positiveTriangle (fun kept => decide (signature triangle kept = sig)) := by
  decide +kernel

private noncomputable def partitionSignature (π : Partition (Fin 3)) (i : Fin 3) : Bool := by
  classical
  exact decide (π.r (pairIndex i).1 (pairIndex i).2)

private theorem partitionSignature_injective : Function.Injective partitionSignature := by
  intro π ρ h
  have tests (i : Fin 3) : π.r (pairIndex i).1 (pairIndex i).2 ↔ ρ.r (pairIndex i).1 (pairIndex i).2 := by
    have he := congrArg (fun b : Bool => b = true) (congrFun h i)
    simpa [partitionSignature] using Iff.of_eq he
  have h01 : π.r 0 1 ↔ ρ.r 0 1 := tests 0
  have h02 : π.r 0 2 ↔ ρ.r 0 2 := tests 1
  have h12 : π.r 1 2 ↔ ρ.r 1 2 := tests 2
  apply Setoid.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact iff_of_true (π.refl' _) (ρ.refl' _)
  · exact h01
  · exact h02
  · exact π.comm'.trans (h01.trans ρ.comm')
  · exact iff_of_true (π.refl' _) (ρ.refl' _)
  · exact h12
  · exact π.comm'.trans (h02.trans ρ.comm')
  · exact π.comm'.trans (h12.trans ρ.comm')
  · exact iff_of_true (π.refl' _) (ρ.refl' _)

private theorem signature_classifies [Fintype V] [DecidableEq V]
    (G : EdgeRegister (Fin 3) V E) (π : Partition (Fin 3)) (kept : Finset E) :
    decide (signature G kept = partitionSignature π) = true ↔ G.partition kept = π := by
  have same : signature G kept = partitionSignature (G.partition kept) := by
    funext i
    exact Bool.eq_iff_iff.mpr (by simp [signature, partitionSignature, pairConnected])
  rw [decide_eq_true_eq, same, partitionSignature_injective.eq_iff]

/-- Equality of the actual terminal laws permits every exterior response to be reused. -/
theorem star_triangle_full_law :
    terminalMass star (fun e => (positiveStar e).probability) =
      terminalMass triangle (fun e => (positiveTriangle e).probability) := by
  funext π
  rw [← eventNumerator_eq_terminalMass star positiveStar π _ (signature_classifies star π),
    ← eventNumerator_eq_terminalMass triangle positiveTriangle π _ (signature_classifies triangle π)]
  exact star_triangle_full_law_words (partitionSignature π)

private def path (n : ℕ) : EdgeRegister (Fin (n + 1)) (Fin (n + 1)) (Fin n) where
  terminal := Function.Embedding.refl _
  ends e := (e.castSucc, e.succ)

private def firstInput : Fin 3 → RetentionWords := fun _ => half

private def secondInput : Fin 3 → RetentionWords :=
  ![⟨3, 5, by decide, by decide⟩, ⟨1, 16, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩]

private def bothWires : Fin 2 → Fin 4 × Fin 4 := ![(0, 2), (1, 3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The two elementary reads agree on the same graph. Their physical join separates. -/
theorem fixed_path_menu_collision :
    probability firstInput (wired (path 3) (oneWire 0 2)) = 3 / 8 ∧
    probability secondInput (wired (path 3) (oneWire 0 2)) = 3 / 8 ∧
    probability firstInput (wired (path 3) (oneWire 1 3)) = 3 / 8 ∧
    probability secondInput (wired (path 3) (oneWire 1 3)) = 3 / 8 ∧
    probability firstInput (wired (path 3) bothWires) = 7 / 8 ∧
    probability secondInput (wired (path 3) bothWires) = 17 / 20 := by
  decide +kernel

private abbrev crossFirst : Partition (Fin 4) := (wiringRegister (oneWire 0 2)).partition Finset.univ

private abbrev crossSecond : Partition (Fin 4) := (wiringRegister (oneWire 1 3)).partition Finset.univ

set_option maxRecDepth 4096 in
private theorem bothWires_partition :
    (wiringRegister bothWires).partition Finset.univ = crossFirst ⊔ crossSecond := by
  unfold crossFirst crossSecond
  rw [← withWires_partition (wiringRegister (oneWire 0 2)) (oneWire 1 3) Finset.univ]
  have pairwise : ∀ i j : Fin 4,
      pairConnected (wiringRegister bothWires) Finset.univ i j =
        pairConnected (withWires (wiringRegister (oneWire 0 2)) (oneWire 1 3)) (keepWires Finset.univ) i j := by
    decide +kernel
  apply Setoid.ext
  intro i j
  simpa [pairConnected] using Iff.of_eq (congrArg (fun b : Bool => b = true) (pairwise i j))

/-- The omitted composed query is separated in the same abstract receipt model. -/
theorem fixed_path_composed_receipt_fails :
    let p : Fin 3 → ℚ := fun e => (firstInput e).probability
    let q : Fin 3 → ℚ := fun e => (secondInput e).probability
    maskResponse (path 3) p crossFirst = maskResponse (path 3) q crossFirst ∧
    maskResponse (path 3) p crossSecond = maskResponse (path 3) q crossSecond ∧
    maskResponse (path 3) p (crossFirst ⊔ crossSecond) = 7/8 ∧
    maskResponse (path 3) q (crossFirst ⊔ crossSecond) = 17/20 := by
  have hs := fixed_path_menu_collision
  simp only [probability_wired] at hs
  rw [bothWires_partition] at hs
  exact ⟨hs.1.trans hs.2.1.symm, hs.2.2.1.trans hs.2.2.2.1.symm, hs.2.2.2.2⟩

private def bilinear (a b c d x y : ℚ) : ℚ := a + b * x + c * y + d * x * y

private def interior (x : ℚ) : Prop := 1 / 4 < x ∧ x < 3 / 4

/-- A midpoint perturbation perpendicular to the linear part gives a rational collision. -/
private theorem bilinear_collision (a b c d : ℚ) :
    ∃ x y x' y' : ℚ, interior x ∧ interior y ∧ interior x' ∧ interior y' ∧
      (x ≠ x' ∨ y ≠ y') ∧ bilinear a b c d x y = bilinear a b c d x' y' := by
  let g₁ := 2 * b + d
  let g₂ := 2 * c + d
  let u : ℚ := if g₁ = 0 ∧ g₂ = 0 then 1 else g₂
  let v : ℚ := if g₁ = 0 ∧ g₂ = 0 then 0 else -g₁
  have perp : g₁ * u + g₂ * v = 0 := by
    by_cases h : g₁ = 0 ∧ g₂ = 0
    · simp [u, v, h]
    · simp only [u, v, if_neg h]
      ring
  have nonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_cases h : g₁ = 0 ∧ g₂ = 0
    · exact Or.inl (by simp [u, h])
    · by_cases hz : g₂ = 0
      · have hg₁ : g₁ ≠ 0 := fun he => h ⟨he, hz⟩
        exact Or.inr (by simp [v, hg₁])
      · exact Or.inl (by simp [u, hz])
  let t : ℚ := 1 / (4 * (1 + |u| + |v|))
  have hden : 0 < 1 + |u| + |v| := by positivity
  have ht : 0 < t := by unfold t; positivity
  have bound (w : ℚ) (hw : |w| ≤ |u| + |v|) : |t * w| < 1 / 4 := by
    rw [abs_mul, abs_of_pos ht]
    calc
      _ < t * (1 + |u| + |v|) := mul_lt_mul_of_pos_left (by linarith) ht
      _ = 1 / 4 := by
        unfold t
        field_simp [hden.ne']
  have hu := abs_lt.mp (bound u (le_add_of_nonneg_right (abs_nonneg v)))
  have hv := abs_lt.mp (bound v (le_add_of_nonneg_left (abs_nonneg u)))
  refine ⟨1/2 + t*u, 1/2 + t*v, 1/2 - t*u, 1/2 - t*v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold interior; constructor <;> linarith
  · unfold interior; constructor <;> linarith
  · unfold interior; constructor <;> linarith
  · unfold interior; constructor <;> linarith
  · rcases nonzero with h | h
    · exact Or.inl fun he => mul_ne_zero ht.ne' h (by linarith)
    · exact Or.inr fun he => mul_ne_zero ht.ne' h (by linarith)
  · apply sub_eq_zero.mp
    calc
      _ = t * (g₁*u + g₂*v) := by dsimp [bilinear, g₁, g₂]; ring
      _ = 0 := by rw [perp, mul_zero]

private theorem two_masks :
    (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by
  decide +kernel

private theorem sum_two_masks (f : Finset (Fin 2) → ℚ) :
    (∑ kept ∈ (Finset.univ : Finset (Fin 2)).powerset, f kept) =
      f ∅ + f {0} + f {1} + f {0, 1} := by
  have he : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, {0, 1} } : Finset (Finset (Fin 2))) := by decide +kernel
  have h0 : ({0} : Finset (Fin 2)) ∉ ({ {1}, {0, 1} } : Finset (Finset (Fin 2))) := by decide +kernel
  have h1 : ({1} : Finset (Fin 2)) ∉ ({ {0, 1} } : Finset (Finset (Fin 2))) := by decide +kernel
  rw [two_masks, Finset.sum_insert he, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  ring

/-- A single linear summary of the actual retained partitions on the two-edge path. -/
def pathRow (row : Partition (Fin 3) → ℚ) (x y : ℚ) : ℚ :=
  ∑ kept ∈ (Finset.univ : Finset (Fin 2)).powerset,
    row ((path 2).partition kept) * maskWeight ![x, y] kept

private theorem pathRow_eq_polynomial (row : Partition (Fin 3) → ℚ) (x y : ℚ) :
    let a := row ((path 2).partition ∅)
    let b := row ((path 2).partition {0})
    let c := row ((path 2).partition {1})
    let d := row ((path 2).partition {0, 1})
    pathRow row x y = bilinear a (b-a) (c-a) (a-b-c+d) x y := by
  rw [pathRow, sum_two_masks]
  norm_num [maskWeight, Fin.prod_univ_two, bilinear]
  ring

/-- The success probability after adding one specified wire to the fixed path. -/
def pathWireRead (x y : ℚ) (i j : Fin 3) : ℚ :=
  ∑ kept ∈ (Finset.univ : Finset (Fin 2)).powerset,
    if wired (path 2) (oneWire i j) kept then maskWeight ![x, y] kept else 0

set_option maxRecDepth 4096 in
private theorem pathWireRead_eq (x y : ℚ) :
    pathWireRead x y 1 2 = x ∧ pathWireRead x y 0 1 = y := by
  have left : ∀ kept : Finset (Fin 2),
      wired (path 2) (oneWire 1 2) kept = decide (0 ∈ kept) := by decide +kernel
  have right : ∀ kept : Finset (Fin 2),
      wired (path 2) (oneWire 0 1) kept = decide (1 ∈ kept) := by decide +kernel
  constructor <;> rw [pathWireRead, sum_two_masks] <;>
    norm_num [left, right, maskWeight, Fin.prod_univ_two] <;> ring

/-- Even after the graph is fixed, every rational scalar row loses a supported wiring read. -/
theorem fixed_path_one_row_fails (row : Partition (Fin 3) → ℚ) :
    ∃ x y x' y' : ℚ, interior x ∧ interior y ∧ interior x' ∧ interior y' ∧
      pathRow row x y = pathRow row x' y' ∧
      (pathWireRead x y 1 2 ≠ pathWireRead x' y' 1 2 ∨
        pathWireRead x y 0 1 ≠ pathWireRead x' y' 0 1) := by
  obtain ⟨x, y, x', y', hx, hy, hx', hy', different, equal⟩ := bilinear_collision
    (row ((path 2).partition ∅))
    (row ((path 2).partition {0}) - row ((path 2).partition ∅))
    (row ((path 2).partition {1}) - row ((path 2).partition ∅))
    (row ((path 2).partition ∅) - row ((path 2).partition {0}) -
      row ((path 2).partition {1}) + row ((path 2).partition {0, 1}))
  refine ⟨x, y, x', y', hx, hy, hx', hy', ?_, ?_⟩
  · simpa only [pathRow_eq_polynomial] using equal
  · simpa only [(pathWireRead_eq x y).1, (pathWireRead_eq x' y').1,
      (pathWireRead_eq x y).2, (pathWireRead_eq x' y').2] using different

end Max.OutageReceipt.Controls
