import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldInjective
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrecision

/-! # Every simple event has a finite derivative cost

Minimize the sum of the four absolute directional derivatives over
the unit sphere. Positivity costs no quantitative estimate here.
The resulting bit depth depends on the event, and may depend on the
array even at fixed site count.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldComplete

open Finset FoldInjective FoldNull FoldGain FoldControl EventBarrier EventModel EventZeros Metric

set_option autoImplicit false
noncomputable section


variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x u : Space}

def measure (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x u : Space) :=
  (∑ a, |fderiv ℝ (value p q i x a) 0 u|) + |fderiv ℝ (volume p q i x) 0 u|

theorem positive (live : q i ≠ 0) (z : Vanishing p q i x)
    (good : Regular p q i x) (unit : ‖u‖ = 1) : 0 < measure p q i x u := by
  let f := fun a => |fderiv ℝ (value p q i x a) 0 u|
  have nn : 0 ≤ ∑ a, f a := sum_nonneg fun _ _ => abs_nonneg _
  by_contra! bad
  change (∑ a, f a) + |fderiv ℝ (volume p q i x) 0 u| ≤ 0 at bad
  have low := abs_nonneg (fderiv ℝ (volume p q i x) 0 u)
  have null : Null p q i x u := by
    refine ⟨?_,abs_nonpos_iff.mp (by linarith)⟩
    intro a
    have le : f a ≤ ∑ a, f a := single_le_sum (fun _ _ => abs_nonneg _) (mem_univ a)
    exact abs_nonpos_iff.mp (show f a ≤ 0 by linarith)
  rw [injective live z good null,norm_zero] at unit
  exact zero_ne_one unit

theorem finite (live : q i ≠ 0) (z : Vanishing p q i x)
    (good : Regular p q i x) : ∃ K, Gain p q i x K := by
  by_contra! bad
  obtain ⟨v,hv,_⟩ := weak (bad 0)
  have cont : Continuous (measure p q i x) := by unfold measure; fun_prop
  have vmem : v ∈ sphere (0:Space) 1 := by rwa [mem_sphere,dist_zero_right]
  obtain ⟨u,hu,least⟩ := (isCompact_sphere (0:Space) 1).exists_isMinOn ⟨v,vmem⟩
    cont.continuousOn
  rw [mem_sphere,dist_zero_right] at hu
  have pos := positive live z good hu
  obtain ⟨K,hi⟩ := pow_unbounded_of_one_lt
    ((3*first p q i x + third p q i x) / measure p q i x u) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ pos] at hi
  obtain ⟨w,hw,rows,det⟩ := weak (bad K)
  have sum := sum_le_sum (s := univ) (fun a _ => (rows a).le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have e : measure p q i x w < tol K * (3*first p q i x + third p q i x) := by
    unfold measure
    norm_num at sum
    linarith only [sum,det]
  have le : measure p q i x u ≤ measure p q i x w :=
    least (show w ∈ sphere (0:Space) 1 by rwa [mem_sphere,dist_zero_right])
  exact (le.trans_lt e).not_ge ((inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^K)).mpr hi.le)

theorem at_event (data : Prepared.Data p q) (z : Vanishing p q i x) :
    ∃ K, Gain p q i x K :=
  finite (data.active i) z (fun v h => (data.simple i _).fold x v h)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldComplete
