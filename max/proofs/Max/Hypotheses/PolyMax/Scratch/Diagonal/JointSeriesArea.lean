import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesZone
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesPrice
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesTransport

/-! # One angular estimate for all valid charts and transport plans

At a surviving critical position every legitimate cone has a large
signed moment among its first n positive powers. Consequently every
signed transport decomposition is expensive there, including plans
chosen after the direction, site cone and endpoint are known.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesArea

open Electrostatics RaySeriesFrame RaySeriesModel RaySeriesRecords JointProbe
open RayRationalFrame RaySurface RayAtlas RayIntegral Set MeasureTheory
open scoped ENNReal Classical
open JointSeriesZone

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {S : Set Space}

omit [NeZero n] in
theorem resolves {G : ℝ} (hx : x ∈ JointLimited.Above p q)
    (inside : bearing p q x ∈ RayBudget.square) (le : G ≤ 2^d * ‖field p q x‖) :
    4 * (1/2^(d+3)) * G ≤ field p q x 0 := by
  have a : ‖field p q x‖ ≤ 2 * field p q x 0 := by
    conv_lhs => rw [RayAngle.recover hx.2.ne',norm_smul,Real.norm_eq_abs,abs_of_pos hx.2]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (RayRows.narrow inside) hx.2.le
  have h := le.trans (mul_le_mul_of_nonneg_left a (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  apply le_of_eq
  rw [pow_add]
  field_simp
  ring

theorem over (sub : S ⊆ JointLimited.Above p q) (A : Atlas S)
    (lim : JointLimited.Limited S n (degree n (d+3) + degree n (d+3)))
    (paid : S ⊆ zone p q d) :
    RayApart.charge p q S ≤ (JointSeriesPrice.budget n d : ℝ≥0∞) := by
  choose M ok using RaySeriesRecords.build p q (d+3)
  have e := JointTransfer.over lim sub A M (fun a => (ok a).low)
    (by positivity : (0:ℝ) < 1/2^(d+3)) (by
      intro x hx sq
      obtain ⟨f,cone,bound⟩ := paid hx
      have nz : field p q x ≠ 0 := fun h => (sub hx).2.ne' (by rw [h]; rfl)
      obtain ⟨a,ha,rfl⟩ := JointSeriesZone.choose cone nz
      refine ⟨a,_,RaySeriesVerify.fits ha (ok a),resolves (sub hx) sq ?_⟩
      rw [((ok a).scale _ ha.cone.pos).2, RaySeries.max_eq ha]
      exact bound _)
  exact e.trans (Nat.cast_le.mpr (JointSeriesPrice.price (NeZero.pos _) d))

theorem mass (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sub : S ⊆ Domain p q) (A : Atlas S) (d : ℕ) :
    RaySpatial.mass p q A (zone p q d) ≤ (JointSeriesPrice.budget n d : ℝ≥0∞) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  rw [RaySpatial.apply A sub (measured ..)]
  have cs : S ∩ zone p q d ⊆ Domain p q := inter_subset_left.trans sub
  exact over (cs.trans (JointLimited.domain p q)) (trim A inter_subset_left
    (ms.inter (measured ..))) (JointLimited.critical hp hq 0 cs _) inter_subset_right

theorem all (off : ∀ i, x ≠ p i) (out : x ∉ zone p q d)
    {m : ℕ} (w : Fin n → ℝ) (T : RaySignedPlan.Plan n m) (eq : RaySignedPlan.add w T = q) :
    2^d * ‖field p q x‖ < Resolution.SplitScale.gap p x *
      (10 * Conditioned.slope p w x + 490 * RayMomentField.edges p T x 3) := by
  obtain ⟨f,cone⟩ := RayRationalFrame.select off
  obtain ⟨r,high⟩ := visible out cone
  obtain ⟨k,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun k => |moment p q f k x|) Finset.univ_nonempty
  let b := RayDial.slot (moment p q f k x)
  have e : pivot p q (f,k,b) x = |moment p q f k x| := RayDial.signed _
  have le := (top r (Finset.mem_univ _)).trans_eq e.symm
  have h : Ready p q (f,k,b) x :=
    ⟨cone,lt_of_le_of_lt (by positivity) (high.trans_le le),
      fun t => (top t (Finset.mem_univ _)).trans_eq e.symm⟩
  subst q
  exact (high.trans_le le).trans_le (RaySeriesTransport.sharper h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesArea
