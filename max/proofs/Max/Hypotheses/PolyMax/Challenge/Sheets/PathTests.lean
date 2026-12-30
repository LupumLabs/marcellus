import Max.Hypotheses.PolyMax.Challenge.Sheets.Pencil
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Dominant
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Ceiling
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Sharp
import Max.Hypotheses.PolyMax.ComplexDegree.Counting

/-! # Path tests on full integer fibers with distinct subset sums -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Pencil

open Filter Topology Set
open Electrostatics ComplexDegree

set_option autoImplicit false
noncomputable section

open Annulus ComplexDegree.Moments.PathTest

variable {n : ℕ} {p : Fin n → Space}

private theorem real_cast (h : ℕ) (o : Fin n) {k : ℕ} (pk : 0 < k) (i) :
    (strengths h o k i : ℝ) = (k : ℝ) * ray (offset h) o k i := by
  have eq := congrFun (Pencil.cast h o pk) i
  apply Complex.ofReal_injective
  simpa [input] using eq

theorem dominant (hp : Function.Injective p) (o : Fin n) (h : ℕ) :
    ∀ᶠ k in atTop, ∀ w : Fin n → ℝ, (∀ i, |w i| = strengths h o k i) →
      Dominant p w o (width k) := by
  filter_upwards [dominant_signs (offset h) hp o (fun _ => true),eventually_gt_atTop 0]
    with k dom pk
  intro w hw
  have act (i) : w i ≠ 0 := abs_pos.mp (by rw [hw]; exact_mod_cast positive h o pk i)
  refine ⟨dom.large,dom.size,dom.sep,dom.diam,act o,?_⟩
  intro i ne
  rw [hw,hw,real_cast h o pk,real_cast h o pk,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa [Sheet.charges,Sheet.polarity,abs_of_pos (ray_pos (offset h) pk _)] using dom.weak i ne

/-- The same integer array has only n−1 physical roots for every signing. -/
theorem count (hp : Function.Injective p) (o : Fin n) (h : ℕ) :
    ∀ᶠ k in atTop, ∀ w : Fin n → ℝ, (∀ i, |w i| = strengths h o k i) →
      {x | Equilibrium p w x}.encard = ((n-1:ℕ) : ℕ∞) ∧
      ∀ x, Equilibrium p w x → Nondegenerate p w x := by
  filter_upwards [dominant hp o h,eventually_gt_atTop 0] with k dom pk
  intro w hw
  have now := dom w hw
  have act (i) : w i ≠ 0 := abs_pos.mp (by rw [hw]; exact_mod_cast positive h o pk i)
  exact ⟨by simpa [act] using dominant_count now,fun x hx => dominant_regular now hx⟩

/-- For any fixed general sites, including integer sites, the whole pencil
eventually passes every prescribed bounded-relation test. The path and all its
coefficients are chosen after the integer input and the full fiber. -/
theorem integer_ceiling (gp : General p) (o : Fin n) (hn : 2 ≤ n)
    (h : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop,
      let q := strengths h o k
      (∀ i, 0 < q i) ∧ DistinctSums h (fun i => (q i : ℝ)) ∧
      Full p (fun i => (q i : ℂ)) ∧
      (realFiber p (fun i => (q i : ℝ))).ncard = 2^n * (n-1) ∧
      ∀ (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)), s ≠ Finset.univ →
      ∀ b, b ∅ = 1 → Positive p (fun i => (q i : ℂ)) e s b →
      ∀ z, Lift.system p (fun i => (q i : ℂ)) z = 0 → RealPosition z →
        (test e s b z).re ≤ 4 + ε := by
  filter_upwards [ceiling (offset h) gp o hn pe,distinct h o,count gp.injective o h,
    eventually_gt_atTop 0] with k ⟨full,bound⟩ sums size pk
  have act := positive h o pk
  have nz : (k:ℂ) ≠ 0 := by exact_mod_cast pk.ne'
  refine ⟨act,sums,?_,?_,?_⟩
  · rw [Pencil.cast h o pk]
    exact full.smul nz
  · let m (i) := (strengths h o k i).toNat
    have real (i) : (m i : ℝ) = strengths h o k i := by
      exact_mod_cast (Int.toNat_of_nonneg (act i).le)
    simp_rw [← real]
    exact real_uniform fun w hw => size w (by simpa only [real] using hw)
  · rw [Pencil.cast h o pk]
    intro e s cut b norm ok z root r
    exact bound e s cut b norm
      (fun w hw => ok w ((rescale_iff nz w).mpr hw)) z ((rescale_iff nz z).mp root) r

/-- The real-position ceiling is sharp on the very same integer pencil.
For each order two successive edges suffice. -/
theorem integer_sharp (gp : General p) (o : Fin n) (hn : 3 ≤ n)
    (h : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop,
      let q := strengths h o k
      ∀ e : Equiv.Perm (Fin n), ∃ s : Finset (Fin n), s ≠ Finset.univ ∧ s.card = 2 ∧
        ∃ b, b ∅ = 1 ∧ Positive p (fun i => (q i : ℂ)) e s b ∧
          ∃ z ∈ positiveFiber p (fun i => (q i : ℝ)), 4 - ε < (test e s b z).re := by
  filter_upwards [eventually_all.mpr fun e => sharp (offset h) gp o hn e pe,
    eventually_gt_atTop 0] with k all pk
  have nz : (k:ℂ) ≠ 0 := by exact_mod_cast pk.ne'
  dsimp only
  intro e
  obtain ⟨s,cut,size,b,unit,ok,z,⟨root,real,pos⟩,high⟩ := all e
  refine ⟨s,cut,size,b,unit,?_,z,⟨?_,real,pos⟩,high⟩
  · rw [Pencil.cast h o pk]
    exact fun w hw => ok w ((rescale_iff nz w).mp hw)
  · simp only [Complex.ofReal_intCast,Pencil.cast h o pk,rescale_iff nz]
    exact root

/-- Even with exponentially many real-position lifts, the nonreal angular
mass is strictly positive for every spanning path and every center. -/
theorem angular_positive (gp : General p) (o : Fin n) (four : 4 ≤ n) (h : ℕ) :
    ∀ᶠ k in atTop,
      let q := fun i => (strengths h o k i : ℝ)
      DistinctSums h q ∧ Full p (fun i => (q i : ℂ)) ∧
      (realFiber p q).ncard = 2^n * (n-1) ∧
      ∀ e : Equiv.Perm (Fin n), ∀ i y, 0 < ComplexDegree.Angular.nonrealMass p q e
        (Finset.univ.erase i) y := by
  filter_upwards [integer_ceiling gp o (by omega) h (ε := 1) zero_lt_one,
    dominant gp.injective o h] with k ⟨act,sums,full,card,_⟩ dom
  let q := fun i => (strengths h o k i : ℝ)
  have pos (i) : 0 < q i := Int.cast_pos.mpr (act i)
  have ok : Full p (fun i => (q i : ℂ)) := by simpa only [q,Complex.ofReal_intCast] using full
  exact ⟨sums,ok,card,ComplexDegree.Angular.dominant_positive gp four
    (dom q fun i => abs_of_pos (pos i)) (fun i => (pos i).ne') ok⟩

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Pencil
