import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusVelocity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Data.Set.Card

/-! # Polynomial cuts on an analytic sheet

A polynomial nonzero somewhere on a connected sheet has only isolated
zeros there. Near such a zero, all nearby common points lie on the
same sheet. This turns each cut into a genuine isolated real zero of
three polynomials even in the presence of other sheets on which the
polynomial vanishes identically.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusZeros

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet HeightApolloniusVelocity
open MvPolynomial Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {P Q R : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ} {d : ℕ}

def Isolated (P Q R : Poly) (x : Point) :=
  eval x P = 0 ∧ eval x Q = 0 ∧ eval x R = 0 ∧
    ∀ᶠ y in 𝓝 x, eval y P = 0 → eval y Q = 0 → eval y R = 0 → y = x

theorem cuts (C : Chart P Q k I f) (seen : ∃ s ∈ I, observe f R s ≠ 0)
    (ht : t ∈ I) (zero : observe f R t = 0) : Isolated P Q R (f t) := by
  have an : AnalyticOnNhd ℝ (observe f R) I := fun _ h => analytic C h R
  have gone : ∀ᶠ s in 𝓝[≠] t, observe f R s ≠ 0 := by
    by_contra frequent
    obtain ⟨u,hu,nu⟩ := seen
    exact nu (an.eqOn_zero_of_preconnected_of_frequently_eq_zero C.con ht
      (show ∃ᶠ s in 𝓝[≠] t, observe f R s = 0 from frequent) hu)
  rw [eventually_nhdsWithin_iff] at gone
  obtain ⟨a,b⟩ := C.equations t ht
  refine ⟨a,b,zero,?_⟩
  have cv : Tendsto (proj k) (𝓝 (f t)) (𝓝 t) := by
    simpa only [proj,C.right _ ht] using (projected k).continuousAt (x := f t) |>.tendsto
  filter_upwards [C.recover _ ht,cv.eventually gone] with y near nz p q r
  have e := near p q
  have a : y k = t := by
    by_contra ne
    exact nz ne (by rw [observe,show proj k y = y k from rfl,e,r])
  exact e.symm.trans (congrArg f a)

theorem bound {J : Type*} [Fintype J] (hd : 0 < d) (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (hr : R.totalDegree ≤ d) (w : J → Point)
    (inj : Function.Injective w) (good : ∀ j, Isolated P Q R (w j)) :
    Fintype.card J ≤ (2*d)^3 := by
  refine cost ![P,Q,R] hd ?_ w inj ?_ ?_
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    exact hr
  · intro j i
    fin_cases i
    · exact (good j).1
    · exact (good j).2.1
    exact (good j).2.2.1
  intro j
  filter_upwards [(good j).2.2.2] with y hy h
  exact hy (h 0) (h 1) (h 2)

theorem finite_cuts (C : Chart P Q k I f) (seen : ∃ s ∈ I, observe f R s ≠ 0)
    (hd : 0 < d) (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (hr : R.totalDegree ≤ d) :
    ∃ T : Finset ℝ, T.card ≤ (2*d)^3 ∧ ∀ s ∈ I, s ∈ T ↔ observe f R s = 0 := by
  let U := {s ∈ I | observe f R s = 0}
  have lim : U.encard ≤ (↑((2*d)^3 : ℕ) : ℕ∞) := by
    by_contra! high
    have step : (((2*d)^3+1 : ℕ) : ℕ∞) ≤ U.encard := by
      rw [Nat.cast_add,Nat.cast_one]
      exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr high
    obtain ⟨T,sub,size⟩ := exists_subset_encard_eq step
    have fin := finite_of_encard_eq_coe size
    letI := fin.fintype
    have inj : Function.Injective fun t : T => f t := by
      intro a b e
      exact Subtype.ext ((C.right _ (sub a.property).1).symm.trans
        ((congrFun e k).trans (C.right _ (sub b.property).1)))
    have le := bound hd hp hq hr _ inj fun t =>
      cuts C seen (sub t.property).1 (sub t.property).2
    rw [encard_eq_coe_toFinset_card,toFinset_card,Nat.cast_inj] at size
    omega
  obtain ⟨fin,le⟩ := encard_le_coe_iff_finite_ncard_le.mp lim
  exact ⟨fin.toFinset,by rwa [← ncard_eq_toFinset_card U fin],fun s h => by simp [U,h]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusZeros
