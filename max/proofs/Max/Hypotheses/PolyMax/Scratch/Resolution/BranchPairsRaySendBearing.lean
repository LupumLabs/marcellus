import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRectangle

/-! # Genuine terminal positions on a common bearing

At the linear depth every row already passes the high-weight test
with threshold ⌊n/4⌋. For each good bearing in the paid aperture,
choose a reached point for every selected start. Orientation gives
injectivity within the chosen sign, without any further deletion.
A full-measure property can be required of the bearing.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBearing

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayBasin
open BranchPairsRayWeakWide BranchPairsRayWeakStrip BranchPairsRaySendZone
open BranchPairsRaySendPath BranchPairsRaySendLoss BranchPairsRaySendCommon
open BranchPairsRaySendShift BranchPairsRaySendRows BranchPairsRayWeakFloor
open Diagonal Level RayIntegral JointTailCensus JointWeakFloor
open scoped ENNReal Classical
open BranchPairsRaySendProduct BranchPairsRaySendWindow BranchPairsRaySendChoose
open BranchPairsRayWeakReplay BranchPairsRayWeakLevel BranchPairsRayWeakRoom
open JointWeakUse JointWeakDebit RaySurface MeasureTheory
open BranchPairsRaySendReceipt JointPolynomialCrowd JointPolynomialPrice
open BranchPairsRaySendBudget
open BranchPairsRaySendOppose BranchPairsRaySendLinear
open RayCount JointTailNamed BranchPairsRaySendCredit
open BranchPairsRaySendRectangle RayAngle RayDirection

set_option autoImplicit false
noncomputable section


variable {m n k : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {s ε η R h δ τ : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {u : Fin k → Space} {x y : Space}
  {σ : Bool} {w : Plane} {U : Finset Space}

theorem high (hn : 128 ≤ n) {W : ℝ≥0∞}
    (area : ENNReal.ofReal (1-width (debit n)) ≤ W) :
    (↑(n/4:ℕ):ℝ≥0∞) * (1-W) < 1 := by
  have gp := (BranchPairsRayWeakReplay.size (debit n)).1
  have diff : 1-W ≤ ENNReal.ofReal (width (debit n)) := by
    rw [ENNReal.ofReal_sub _ gp.le,ENNReal.ofReal_one] at area
    exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp area)
  apply lt_of_le_of_lt (mul_le_mul_right diff _)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_lt_one]
  have frac : (↑(n/4:ℕ):ℝ) * 4 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 4
  nlinarith [mul_le_mul_of_nonneg_right frac gp.le,BranchPairsRaySendBudget.cost hn]

def Contact [NeZero n] (v : Sample p q 0 u) (τ : ℝ) (w : Plane) (x y : Space) :=
  y ∈ BranchPairsRaySendTrace.trace p q
    (RayPruneSectionDebit.rest v τ (linear n) (bits n) (bits n)) x ∧ bearing p q y = w

theorem distinct [NeZero n] (v : Sample p q 0 u) (good : Good p q (dir w))
    {x' : Space} (hx : x ∈ rows v) (hy : x' ∈ rows v)
    (sx : side σ (fderiv ℝ (field p q) x).det) (sy : side σ (fderiv ℝ (field p q) x').det)
    (c : Contact v τ w x y) (d : Contact v τ w x' y) : x = x' := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have mem : y ∈ RayReached.ends v := c.1.1.1.1.1.1.1
  exact congrArg u (JointMixedParity.unique (σ := σ) v mem (c.2.symm ▸ good)
    (b := i) (c := j) c.1.2 d.1.2 sx sy)

theorem pick (b : Basin a z (bill (N m) s (linear (N m))) R h δ)
    (r : Receipt a z s ε η (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) R h δ b)
    (floor : Floor a.1 a.2 τ) {P : Plane → Prop} (ae : ∀ᵐ w ∂volume, P w) :
    ∃ w ∈ aperture b.sample τ (linear (N m)) (bits (N m)) (bits (N m)) (width (debit (N m))),
      Good a.1 a.2 (dir w) ∧ P w := by
  obtain ⟨A⟩ := RayAtlas.exists_atlas r.eligible.1 r.eligible.2 0
  have mass := (r.all τ floor).window
  have lt := (BranchPairsRayWeakReplay.size (debit (N m))).2
  have pos : ENNReal.ofReal (1-width (debit (N m))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (mass.trans_ne pos)
    (ae_restrict_of_ae ((RayPanels.generic A).and ae))

theorem lift (b : Basin a z (bill (N m) s (linear (N m))) R h δ)
    (r : Receipt a z s ε η (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) R h δ b)
    (floor : Floor a.1 a.2 τ) (block : Block b.sample η U σ)
    (angle : w ∈ aperture b.sample τ (linear (N m)) (bits (N m)) (bits (N m))
      (width (debit (N m)))) (good : Good a.1 a.2 (dir w)) :
    ∃ f : Space → Space, Set.InjOn f U ∧ ∀ x ∈ U, Contact b.sample τ w x (f x) := by
  have found (x) (hx : x ∈ U) : ∃ y, Contact b.sample τ w x y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (block.sub hx)
    obtain ⟨y,mem,eq,arr⟩ := (r.all τ floor).owner i w angle
    exact ⟨y,⟨mem,arr⟩,eq⟩
  choose! f ok using found
  refine ⟨f,?_,ok⟩
  exact fun x hx y hy eq => distinct b.sample good (block.sub hx) (block.sub hy)
    (σ := σ) (block.side x hx) (block.side y hy) (eq ▸ ok x hx) (ok y hy)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBearing
