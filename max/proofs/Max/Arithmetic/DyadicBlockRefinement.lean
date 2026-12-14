import Max.Arithmetic.BinaryInverseRefinement
import Max.Arithmetic.DyadicBlockCertificate
import Max.Arithmetic.DyadicDominance
import Max.Arithmetic.DyadicParityRefinement

/-! A captured raw block replay supplies a sharp threshold. Only the
slope-nine blocks are needed for a universal prefix. -/

namespace Max.Arithmetic.DyadicRowRefinement

open Aeneas Aeneas.Std Result MaxArithClosureSource CertVerdict
open DyadicEvaluation DyadicExchange DyadicBlock InterpolationJetRank

set_option autoImplicit false

variable {n K V : ℕ} {g U : ℤ}

/-- Bases are residues. Coordinates and exponents must be exact. -/
structure Generated (a b : U128) (x z : ℕ) (order : Fin (n * 3) → Index n)
    (column : Slice U128) : Prop where
  length : column.length = n * 3
  entries : ∀ i, ∃ X Z I L : U128,
    X.val = x ∧ Z.val = z ∧ I.val = (order i).1.val ∧ L.val = (order i).2.val ∧
      dyadic.dyadic_block_entry a b X Z I L = ok (column.val[i.val]?.getD 0#u128)

theorem Generated.represents [NeZero n] {a b : U128} {x z : ℕ}
    {order : Fin (n * 3) → Index n} {column : Slice U128}
    (gen : Generated a b x z order column)
    (ha : (a.val : ℤ) ≡ g [ZMOD 2 ^ 128]) (hb : (b.val : ℤ) ≡ U [ZMOD 2 ^ 128]) (y : ℕ) :
    Represents column (fun i => entry g U x y z (asRow (order i))) := by
  refine ⟨gen.length, fun i => ?_⟩
  obtain ⟨X, Z, I, L, hx, hz, hi, hl, he⟩ := gen.entries i
  obtain ⟨w, hw, hm⟩ := DyadicResidueRefinement.block_entry a b X Z I L
  rw [he, ok.injEq] at hw
  rw [hx, hz, hi, hl, ← hw] at hm
  have h := Int.natCast_modEq_iff.mpr hm
  push_cast at h
  simp only [entry, asRow, Fin.val_zero, pow_zero, mul_one]
  exact h.trans ((Int.ModEq.refl _).mul (((ha.pow x).mul (hb.pow z)).pow _))

/-- A replay binds both inverse checks to one transform and one rectangular
table. The chosen minor is indexed into that table. -/
structure BlockReplay (n : ℕ) (g U : ℤ) where
  order : Fin (n * 3) ≃ Index n
  a : U128
  b : U128
  slope : (a.val : ℤ) ≡ g [ZMOD 2 ^ 128]
  ordinate : (b.val : ℤ) ≡ U [ZMOD 2 ^ 128]
  transform : Square (n * 3)
  coefficients : Fin (n * 3) → Slice U128
  scales : Fin (n * 3) → U32
  columns : Fin (n * 3) → Fin 3 → Slice U128
  parity : Fin (n * 3) → Fin (n * 3) → Fin 3 → Bool
  selected : Fin (n * 3) → Fin (n * 3) × Fin 3
  invertible : BinaryDot.Accepted transform
  lifts : ∀ i, Represents (coefficients i) (transform i)
  generated : ∀ x z, Generated a b x.val z.val order (columns x z)
  checked : ∀ i x z, dyadic.verify_dyadic_row_parity (coefficients i) (columns x z) (scales i) =
    ok (Accept (parity i x z))
  minor : BinaryDot.Accepted (Matrix.of fun i j =>
    if parity i (selected j).1 (selected j).2 then 1 else (0 : ℤ))

def BlockReplay.total (r : BlockReplay n g U) := ∑ i, (r.scales i).val

theorem BlockReplay.threshold (r : BlockReplay n g U) (hn : 0 < n) (k : ℕ) :
    Bound n (unit g U) k ↔ k ≤ r.total := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨lower, hit⟩ := sharp_of_parity g U (asRow ∘ r.order) r.transform r.scales
    r.coefficients (fun x _ z => r.columns x z) (fun i x _ z => r.parity i x z)
    r.invertible.odd r.lifts
    (fun x y z => (r.generated x z).represents r.slope r.ordinate y)
    (fun i x _ z => r.checked i x z)
    (fun j => (r.selected j).1) (fun _ => 0) (fun j => (r.selected j).2) r.minor.odd
  exact sharp_iff r.order.bijective (a := fun j => (r.selected j).1.val)
    (b := fun j => (r.selected j).2.val) hit (fun x z => lower x (fun _ => 0) z)

/-- No certificate is required for another slope. Each order may use a
different permutation, transform and selected minor. -/
theorem universal_of_replays {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hv : 3 ≤ V) (hu : 1 < U) (he : depth (U - 1) = V)
    (rows : ι → Row K 3) (hr : Function.Bijective rows) (cost : ℕ → ℕ)
    (replay : ∀ n, 0 < n → n ≤ K → ∃ r : BlockReplay n 9 U, r.total = cost n) (k : ℕ) :
    DyadicThreeSlope.Universal rows V k ↔ k ≤ DyadicBlockSplit.depth K cost := by
  rw [DyadicThreeSlope.universal_prefix hv hu he rows hr, ← DyadicThreeSlope.prefix_iff
    (by decide) hu rows hr, DyadicThreeSlope.reorder rows hr]
  apply DyadicBlockSplit.threshold
  intro n hn hk t
  obtain ⟨r, ht⟩ := replay n hn hk
  rw [← ht]
  exact r.threshold hn t

#print axioms universal_of_replays

end Max.Arithmetic.DyadicRowRefinement
