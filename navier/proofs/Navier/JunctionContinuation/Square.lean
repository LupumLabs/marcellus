import Navier.FirstGateTransferSource.AffineFlow

/-! The four incident transverse sectors and their shared face normals. -/

namespace Navier.JunctionContinuation

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.FirstGateTransferSource.AffineFlow (directed)

/-- Positive sides are encoded by `true`, in transverse `y, z` order. -/
abbrev Sector := Bool × Bool

def Sector.opposite (s : Sector) : Sector := (!s.1, !s.2)

def Sector.Open (s : Sector) (y z : ℝ) : Prop :=
  0 < directed s.1 y ∧ 0 < directed s.2 z

def Sector.Closed (s : Sector) (y z : ℝ) : Prop :=
  0 ≤ directed s.1 y ∧ 0 ≤ directed s.2 z

theorem side_eq_of_directed_pos_nonneg {a b : Bool} {x : ℝ}
    (ha : 0 < directed a x) (hb : 0 ≤ directed b x) : a = b := by
  cases a <;> cases b <;> simp_all [directed] <;> linarith

theorem Sector.Open.eq_of_closed {s r : Sector} {y z : ℝ}
    (hs : s.Open y z) (hr : r.Closed y z) : s = r :=
  Prod.ext (side_eq_of_directed_pos_nonneg hs.1 hr.1)
    (side_eq_of_directed_pos_nonneg hs.2 hr.2)

theorem Sector.Open.closed {s : Sector} {y z : ℝ} (hs : s.Open y z) : s.Closed y z :=
  ⟨hs.1.le, hs.2.le⟩

theorem exists_open_sector {y z : ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ s : Sector, s.Open y z := by
  rcases hy.lt_or_gt with hy | hy <;> rcases hz.lt_or_gt with hz | hz
  · exact ⟨(false, false), by simp [Sector.Open, directed, hy, hz]⟩
  · exact ⟨(false, true), by simp [Sector.Open, directed, hy, hz]⟩
  · exact ⟨(true, false), by simp [Sector.Open, directed, hy, hz]⟩
  · exact ⟨(true, true), by simp [Sector.Open, directed, hy, hz]⟩

/-- Coordinates have been translated to the junction. Each normal is stored once,
indexed by the side of the other plane. Each cell still has its own slopes. -/
structure Square where
  yNormal : Bool → ℝ
  zNormal : Bool → ℝ
  ySlope : Sector → ℝ
  zSlope : Sector → ℝ

namespace Square

def flowY (square : Square) (s : Sector) : AffineFlow :=
  { intercept := square.yNormal s.2, slope := square.ySlope s }

def flowZ (square : Square) (s : Sector) : AffineFlow :=
  { intercept := square.zNormal s.1, slope := square.zSlope s }

@[simp] theorem rateY_zero (square : Square) (s : Sector) :
    (square.flowY s).rate 0 = square.yNormal s.2 := by
  simp [flowY, AffineFlow.rate]

@[simp] theorem rateZ_zero (square : Square) (s : Sector) :
    (square.flowZ s).rate 0 = square.zNormal s.1 := by
  simp [flowZ, AffineFlow.rate]

def StrictInward (square : Square) (s : Sector) : Prop :=
  0 < directed s.1 (square.yNormal s.2) ∧
  0 < directed s.2 (square.zNormal s.1)

def StrictOutward (square : Square) (s : Sector) : Prop :=
  directed s.1 (square.yNormal s.2) < 0 ∧
  directed s.2 (square.zNormal s.1) < 0

def Nonzero (square : Square) : Prop :=
  (∀ side, square.yNormal side ≠ 0) ∧ (∀ side, square.zNormal side ≠ 0)

/-- The two face paths from southwest to northeast have the same held potential
increment. The held lateral command cancels from this identity. -/
def PotentialCompatible (square : Square) : Prop :=
  square.yNormal false + square.zNormal true =
    square.zNormal false + square.yNormal true

theorem potentialCompatible_of_potential (square : Square) (potential : Sector → ℝ)
    (yLaw : ∀ side, square.yNormal side = potential (true, side) - potential (false, side))
    (zLaw : ∀ side, square.zNormal side = potential (side, true) - potential (side, false)) :
    square.PotentialCompatible := by
  unfold PotentialCompatible
  rw [yLaw, yLaw, zLaw, zLaw]
  linarith

/-- A square either forces one side and then the other, or it has two opposite
strict inward sectors and both other sectors point out along both axes. -/
inductive Orientation (square : Square) : Prop where
  | yFirst (s : Sector) (y : ∀ side, 0 < directed s.1 (square.yNormal side))
      (z : 0 < directed s.2 (square.zNormal s.1))
  | zFirst (s : Sector) (z : ∀ side, 0 < directed s.2 (square.zNormal side))
      (y : 0 < directed s.1 (square.yNormal s.2))
  | opposite (s : Sector) (inward : square.StrictInward s)
      (opposed : square.StrictInward s.opposite)
      (others : ∀ r : Sector, r ≠ s → r ≠ s.opposite → square.StrictOutward r)

private theorem away_from_opposites {square : Square} {s : Sector}
    (h : square.StrictOutward (s.1, !s.2) ∧ square.StrictOutward (!s.1, s.2)) :
    ∀ r : Sector, r ≠ s → r ≠ s.opposite → square.StrictOutward r := by
  rcases s with ⟨a, b⟩
  rintro ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Sector.opposite]

theorem orientation {square : Square} (nonzero : square.Nonzero)
    (potential : square.PotentialCompatible) : square.Orientation := by
  rcases (nonzero.1 false).lt_or_gt with south | south <;>
    rcases (nonzero.1 true).lt_or_gt with north | north <;>
    rcases (nonzero.2 false).lt_or_gt with west | west <;>
    rcases (nonzero.2 true).lt_or_gt with east | east
  all_goals
    first
      | refine .yFirst (false, false) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using west
      | refine .yFirst (false, true) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using west
      | refine .yFirst (true, false) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using east
      | refine .yFirst (true, true) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using east
      | refine .zFirst (false, false) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using south
      | refine .zFirst (true, false) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using south
      | refine .zFirst (false, true) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using north
      | refine .zFirst (true, true) (fun side => ?_) ?_
        · cases side <;> simpa [directed] using (by assumption : _)
        · simpa [directed] using north
      | refine .opposite (false, false) ?_ ?_ (away_from_opposites ?_)
        all_goals simp_all [StrictInward, StrictOutward, Sector.opposite, directed]
        done
      | refine .opposite (true, false) ?_ ?_ (away_from_opposites ?_)
        all_goals simp_all [StrictInward, StrictOutward, Sector.opposite, directed]
        done
      | unfold PotentialCompatible at potential
        linarith

theorem strictInward_eq_of_yFirst {square : Square} {s r : Sector}
    (hy : ∀ side, 0 < directed s.1 (square.yNormal side))
    (hz : 0 < directed s.2 (square.zNormal s.1)) (hr : square.StrictInward r) : r = s := by
  have side := side_eq_of_directed_pos_nonneg hr.1 (hy r.2).le
  exact Prod.ext side (side_eq_of_directed_pos_nonneg (side ▸ hr.2) hz.le)

theorem strictInward_eq_of_zFirst {square : Square} {s r : Sector}
    (hz : ∀ side, 0 < directed s.2 (square.zNormal side))
    (hy : 0 < directed s.1 (square.yNormal s.2)) (hr : square.StrictInward r) : r = s := by
  have side := side_eq_of_directed_pos_nonneg hr.2 (hz r.1).le
  exact Prod.ext (side_eq_of_directed_pos_nonneg (side ▸ hr.1) hy.le) side

theorem inward_inventory {square : Square} (nonzero : square.Nonzero)
    (potential : square.PotentialCompatible) :
    (∃ s : Sector, ∀ r, square.StrictInward r ↔ r = s) ∨
    (∃ s : Sector, s ≠ s.opposite ∧
      ∀ r, square.StrictInward r ↔ r = s ∨ r = s.opposite) := by
  rcases orientation nonzero potential with ⟨s, hy, hz⟩ | ⟨s, hz, hy⟩ | ⟨s, hs, ho, others⟩
  · exact Or.inl ⟨s, fun r => ⟨strictInward_eq_of_yFirst hy hz, fun h => h ▸ ⟨hy s.2, hz⟩⟩⟩
  · exact Or.inl ⟨s, fun r => ⟨strictInward_eq_of_zFirst hz hy, fun h => h ▸ ⟨hy, hz s.1⟩⟩⟩
  · refine Or.inr ⟨s, ?_, fun r => ⟨?_, ?_⟩⟩
    · rcases s with ⟨a, b⟩
      cases a <;> cases b <;> decide
    · intro h
      by_contra! excluded
      exact (others r excluded.1 excluded.2).1.not_gt h.1
    · rintro (rfl | h)
      · exact hs
      · exact h.symm ▸ ho

end Square
end Navier.JunctionContinuation
