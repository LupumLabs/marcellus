import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusObservation

/-! # Counting physical isolated equilibria on a whole algebraic sheet

The field can vanish identically along some graphs. Such a graph
contains no isolated physical equilibrium, even if the graph ends
at a pole or a singular point. Nondegeneracy is never needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusEquilibrium

open HeightApolloniusJet HeightApolloniusSheet HeightApolloniusVelocity
open HeightApolloniusObservation HeightApolloniusCount MvPolynomial Set Filter Topology
open Electrostatics

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def coeff (p : Fin n → Space) (q : Fin n → ℝ) (u : Fin 3) (i : Fin n) :=
  C (q i) * delta (p i) u

theorem low (p : Fin n → Space) (q : Fin n → ℝ) (u : Fin 3) (i : Fin n) :
    (coeff p q u i).totalDegree ≤ 1 :=
  (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact delta_degree _ _)

theorem component (p : Fin n → Space) (q : Fin n → ℝ) (u : Fin 3)
    (f : ℝ → Point) (t : ℝ) :
    value f (coeff p q u) (radii p) (fun _ => -(3:ℝ)/2) t =
      field p q (point (f t)) u := by
  simp only [value,field,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [radius,Curve.inverse_power (e := -(3:ℝ)/2) (k := 3) dist_nonneg (by norm_num)]
  simp only [observe,coeff,delta,map_mul,eval_C,map_sub,eval_X,weight,
    PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,div_eq_mul_inv]
  change q i * (f t u - p i u) * _ = _ * (f t u - p i u)
  ring

theorem possible (G : Chart P Q k I f) (live : ∀ t ∈ I, eval (f t) (guard p) ≠ 0)
    (ht : t ∈ I) (iso : point (f t) ∈ isolatedLocus p q) :
    ¬∀ s ∈ I, field p q (point (f s)) = 0 := by
  intro all
  have near := (HeightApolloniusObservation.smooth G ht).continuousAt.eventually iso.2
  obtain ⟨s,ne,hs,uniq⟩ := ((avoid G ht).and
    (((G.op.eventually_mem ht).and near).filter_mono nhdsWithin_le_nhds)).exists
  exact ne (uniq ⟨(valid _ _).mp (live s hs),all s hs⟩)

theorem within_sheet (G : Chart P Q k I f) (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (live : ∀ t ∈ I, eval (f t) (guard p) ≠ 0)
    (T : Finset ℝ) (hit : ∀ t ∈ T, t ∈ I ∧ point (f t) ∈ isolatedLocus p q) :
    T.card ≤ price (d+2) n := by
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨t,h⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  refine (alternative (Y := fun t => field p q (point (f t)) = 0) G
    (d := d+2) (by omega) (by omega) (by omega) (by omega) live
    (A := coeff p q) (fun u i => (low p q u i).trans (by omega))
    (fun _ => -(3:ℝ)/2) ?_ T (fun s hs => ⟨(hit s hs).1,(hit s hs).2.1.2⟩)).resolve_left
      (possible G live (hit t h).1 (hit t h).2)
  intro s _
  simp only [component]
  exact ⟨fun e u => by rw [e]; rfl,fun h => by ext u; exact h u⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusEquilibrium
