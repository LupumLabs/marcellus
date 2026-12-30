import Max.Hypotheses.PolyMax.Challenge.Fixed.Endpoint
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

/-! # From generic folds to a path of fixed-strength counts -/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Path MeasureTheory Folds

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- The only transversality input needed for a prescribed charge vector. -/
def Separated (q : Fin n → ℝ) : Prop :=
  ∀ f : ℝ → Fin n → Space, ContDiff ℝ 1 f →
    ∀ᵐ a : Fin n → Space ∂volume, ∀ t, Function.Injective (a+f t) → Frame (a+f t) →
      Simple (fun s => (a+f s,q)) t

theorem separated_of_five (hn : 5 ≤ n) (hq : ∀ i, q i ≠ 0) : Separated q := by
  intro f sm
  filter_upwards [FixedFolds.ae_simple_span hn q hq f sm] with a h
  intro t _ frame
  apply h
  refine frame.span.resolve_right fun aff => ?_
  have dim := aff.card_le_finrank_succ
  have le := (vectorSpan ℝ (range (a+f t))).finrank_le
  norm_num [Space] at dim le
  omega

private theorem window {f : ℝ → Fin n → Space} {t : ℝ}
    (sm : ContDiff ℝ 1 f) (ok : Admissible (f t) q)
    (simple : Simple (fun s => (f s,q)) t) : Window (fun s => (f s,q)) t := by
  obtain ⟨i,h⟩ := simple.local_count_of_capture (sm.prodMk contDiff_const)
    (ok.captured sm.continuous.continuousAt)
  refine ⟨i,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨reg,j,count,size⟩ := hs
  exact ⟨j,⟨reg,count⟩,size⟩

theorem descend (h : Realizes p q k) (simple : Separated q) :
    ∃ c : ℝ, ∃ f : ℝ → Fin n → Space, Straight (fun t => (f t,q)) q ∧
      Sampling (fun t => (f t,q)) c k (baseline q) (baseline q + 1) ∧
      ∀ t ∈ Icc 0 c, Admissible (f t) q := by
  obtain ⟨c,pos,f,sm,line,near⟩ := corridor h
  have dense := Measure.dense_of_ae (μ := volume) (simple f sm)
  obtain ⟨a,generic,first,last,through⟩ :=
    ((mem_closure_iff_frequently.mp (dense 0)).and_eventually near).exists
  let g (t : ℝ) := a+f t
  have smooth : ContDiff ℝ 1 g := contDiff_const.add sm
  have ok (t) (ht : t ∈ Icc 0 c) := (through t ht).1
  refine ⟨c,g,?_,⟨pos,first.toAtCount,last.toAtCount,?_,?_,?_⟩,ok⟩
  · simpa only [Prod.mk_add_mk,zero_add,g] using line.shift (a,0)
  · exact fun t ht => window smooth (ok t ht) (generic t (ok t ht).inj (through t ht).2)
  · intro t ht i atTime
    have r : Realizes (g t) q i := ⟨ok t ht,atTime⟩
    exact ((smooth.continuous.tendsto t).eventually r.near).mono fun _ h => h.toAtCount
  · intro t ht i atTime
    have r : Realizes (g t) q i := ⟨ok t ht,atTime⟩
    have := r.parity
    omega

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
