import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCost

/-! # A finite family of shifted rational models

Each chart and grid shift uses a choice of one signed denominator.
There are 2n nodes and 6n normalized positive moments. The three
rational anchor components need no extra probe, as they occur
exactly in the polynomial-ratio approximation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftModel

open Finset RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMoment RayShiftPivot
open RayRationalBuild RaySeriesPower RaySeriesCost
open RayRationalCost (half)
set_option autoImplicit false
noncomputable section

abbrev Slot (n : ℕ) := Token n ⊕ Row n

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {β : ℝ} {a : Key n}

def patch (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) :=
  {x | 0 < height p a.1 x ∧ 0 < pivot p q a x}

def probe (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) : Slot n → Space → ℝ
  | .inl l => node p a.1 (shift a) l
  | .inr r => fun x => moment p q a.1 (shift a) r x / pivot p q a x

def lead (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (d : ℕ)
    (k : Fin 3) (x : Space) :=
  RayShiftAnchor.anchor p q a.1 k x +
    ∑ l, coeff p q a.1 (shift a) k l x *
      Conditioned.InvCube.truncation (depth (2*n) d+1) (node p a.1 (shift a) l x)

def fee (n : ℕ) := 2*n*(16*n+16*n*(2*n))

def degree (n d : ℕ) := 2^20*n^2*(n+d+1)

theorem enough (n d : ℕ) : 16*n ≤ fee n ∧ fee n + fee n ≤ degree n d := by
  have lo : n ≤ n^2 := by nlinarith
  unfold degree fee
  constructor <;> ring_nf <;> omega

theorem complexity (n d : ℕ) :
    n*4 + 2*n*(16*n+16*n*(depth (2*n) d+1)) ≤ degree n d := by
  have lo : n ≤ n^2 := by nlinarith
  unfold degree depth
  ring_nf
  omega

theorem card (n : ℕ) : Fintype.card (Token n) = 2*n := by
  simp [Token,mul_comm]

theorem probes (n : ℕ) : Fintype.card (Slot n) = 8*n := by
  simp only [Slot,Row,Token,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_sum]
  omega

theorem choices (n : ℕ) : Fintype.card (Key n) = 36*n*(2*n+1)*(16*n^2+1) := by
  unfold Key Chart Label Row
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_sum]
  unfold RayShiftGrid.width
  ring

variable [NeZero n]

theorem moment_cost (sm : Small β) (r : Row n) :
    Build (half p f) (moment p q f β r) (fee n) := by
  have h := RayRationalBuild.sum fun l =>
    (RayShiftCost.amplitude (p := p) (q := q) (f := f) sm r.1 l).mul
      ((RayShiftCost.defect sm l).pow (r.2.val+1))
  rw [card] at h
  exact h.raise (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ r.2.isLt) _))

theorem item (sm : Small β) (i : Label n) :
    Build (half p f) (entry p q f β i) (fee n) := by
  rcases i with k|r
  · exact (RayShiftCost.anchor k).raise ((show n*4 ≤ 16*n by omega).trans (enough n 0).1)
  exact moment_cost sm r

theorem pivot_cost : Build (half p a.1) (pivot p q a) (fee n) :=
  ((fixed (RayDial.sign a.2.2.2)).mul (item (RayShiftGrid.small a.2.1) a.2.2.1)).raise
    (zero_add _).le

theorem source (d : ℕ) (k : Fin 3) :
    Build (half p a.1) (lead p q a d k) (degree n d) := by
  have sm : Small (shift a) := RayShiftGrid.small _
  have h := RayRationalBuild.sum fun l =>
    (RayShiftCost.amplitude (p := p) (q := q) (f := a.1) sm k l).mul
      (RayRationalCost.horner (RayShiftCost.defect sm l) (depth (2*n) d + 1)
        Conditioned.InvCube.coeff)
  rw [card] at h
  exact ((RayShiftCost.anchor k).add h).raise (complexity n d)

theorem test (d : ℕ) (i : Slot n) :
    Build (patch p q a) (probe p q a i) (degree n d) := by
  have sub : patch p q a ⊆ half p a.1 := fun _ h => h.1
  have sm : Small (shift a) := RayShiftGrid.small _
  rcases i with l|r
  · exact (RaySeriesModel.restrict (RayShiftCost.defect sm l) sub).raise
      ((enough n d).1.trans ((Nat.le_add_right ..).trans (enough n d).2))
  exact ((RaySeriesModel.restrict (moment_cost sm r) sub).div
    (RaySeriesModel.restrict pivot_cost sub)
    (fun _ hx => hx.2.ne')).raise (enough n d).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftModel
