import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirCone
import Max.Hypotheses.PolyMax.Resolution.HeightApolloniusDimension
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # Moment compression at several spatial centers

A single reweighting preserves the unsigned slope and every signed
moment of the inverted source locations through degree d at each
specified center. The nonnegative factors keep the sign of every
retained charge. Two additional scalar rows preserve the net and
keep at least one label even when the center list is empty.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirMoments

open Electrostatics Conditioned Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusJet RayPruneReservoirCone MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {n t d : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {c : Fin t → Space} {x : Space}

abbrev Multi (d : ℕ) := ↥(level d)
abbrev Slots (t d : ℕ) := Bool ⊕ (Fin t × Option (Multi d))

def price (t d : ℕ) := 2 + t * (Module.finrank ℝ (Low d) + 1)

theorem count (t d : ℕ) : Fintype.card (Slots t d) = price t d := by
  have size : Module.finrank ℝ (Low d) = Fintype.card (Multi d) := by
    have h : Module.finrank ℝ (Low d) = Nat.card (indices d) :=
      Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ (indices d))
    rw [h,Nat.card_congr (slack d),Nat.card_eq_fintype_card]
  simp [Slots,price,size]

def loc (x y : Space) (i : Fin 3) := (x-y) i / dist x y ^ 2

def mono (x y : Space) (u : Fin 3 →₀ ℕ) :=
  ∏ i ∈ u.support, loc x y i ^ u i

def moment (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (P : Poly) :=
  ∑ i, q i / dist x (p i) * eval (loc x (p i)) P

def rows (p : Fin n → Space) (q : Fin n → ℝ) (c : Fin t → Space) (d : ℕ)
    (i : Fin n) : Slots t d → ℝ :=
  Sum.elim (fun b => if b then q i else 1) fun a =>
    a.2.elim (|q i| / dist (c a.1) (p i) ^ 3)
      (fun u => q i / dist (c a.1) (p i) * mono (c a.1) (p i) ((slack d).symm u).val)

def Same (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) (d : ℕ) :=
  slope p Q x = slope p q x ∧
    ∀ P : Poly, P.totalDegree ≤ d → moment p Q x P = moment p q x P

theorem expansion (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (P : Poly) :
    moment p q x P = ∑ u ∈ P.support, coeff u P *
      ∑ i, q i / dist x (p i) * mono x (p i) u := by
  simp only [moment,MvPolynomial.eval_eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  unfold mono
  ring

theorem same {w : Fin n → ℝ} (nn : ∀ i, 0 ≤ w i)
    (eq : ∀ r, ∑ j, w j * rows p q c d j r = ∑ j, rows p q c d j r) (a : Fin t) :
    Same p q (fun j => w j * q j) (c a) d := by
  constructor
  · simpa [Conditioned.slope,rows,abs_mul,fun i => abs_of_nonneg (nn i),mul_div_assoc] using
      eq (.inr (a,none))
  intro P hP
  rw [expansion,expansion]
  refine sum_congr rfl fun u hu => congrArg (_ * ·) ?_
  let z : indices d := ⟨u,(le_totalDegree hu).trans hP⟩
  have h := eq (.inr (a,some (slack d z)))
  simpa [rows,z,mul_div_assoc,mul_assoc] using h

theorem reduce [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ)
    (c : Fin t → Space) (d : ℕ) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < (live w).card ∧
      (live w).card ≤ price t d ∧ (∑ i, w i * q i) = ∑ i, q i ∧
      ∀ a, Same p q (fun j => w j * q j) (c a) d := by
  obtain ⟨w,nn,len,eq⟩ := compress (rows p q c d)
  refine ⟨w,nn,?_,len.trans_eq (count t d),?_,same nn eq⟩
  · have add : ∑ i, w i = (n:ℝ) := by simpa [rows] using eq (.inl false)
    by_contra! low
    have zero (i) : w i = 0 := le_antisymm (by
      by_contra! pos
      exact low.not_gt (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,pos⟩⟩)) (nn i)
    simp [zero] at add
    exact (Nat.cast_pos.mpr (NeZero.pos n)).ne add
  simpa [rows] using eq (.inl true)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirMoments
