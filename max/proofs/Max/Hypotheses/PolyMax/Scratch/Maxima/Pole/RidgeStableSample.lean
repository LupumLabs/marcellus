import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableLocal
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPlane
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Sampling rational configurations with fixed marks

Within any neighborhood of data normalized to the marks (1,0) and (-1,0),
choose rational positions and strengths with the same signs and the same
labels in the open upper half-plane. Every other label outside this side
and distinct from the two marks moves strictly below the axis.

No nonempty subset of the new strengths sums to zero. Take rational strengths
strictly below the originals to break all zero sums at once. Nonzero sums
stay nonzero by finiteness and continuity. The same one-sided approximation
in the vertical coordinate is what moves positive axial labels to the far side.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableSample

open Filter Topology Finset RidgeStableLocal RidgeBoxPlane

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- The normalized rational input contains no coordinates of equilibria. -/
structure Sample (n : ℕ) where
  x : Fin n → ℚ
  y : Fin n → ℚ
  w : Fin n → ℚ

/-- The horizontal realization of the sites. -/
def Sample.p (r : Sample n) (j : Fin n) := pt (r.x j) (r.y j)

/-- Actual strengths in the real field equations. -/
def Sample.q (r : Sample n) (j : Fin n) : ℝ := r.w j

/-- A rational configuration with both signs fixed and all positive sites
off the axis. The subset condition includes the total charge. -/
structure Ready (r : Sample n) (i l : Fin n) : Prop where
  first : r.x i = 1 ∧ r.y i = 0
  second : r.x l = -1 ∧ r.y l = 0
  inj : Function.Injective r.p
  left : r.w i < 0
  right : r.w l < 0
  pos : ∀ j, j ≠ i → j ≠ l → 0 < r.w j
  off : ∀ j, j ≠ i → j ≠ l → r.y j ≠ 0
  nz : ∀ s : Finset (Fin n), s.Nonempty → ∑ j ∈ s, r.w j ≠ 0

variable {a c q : Fin n → ℝ} {i l : Fin n}

private theorem strength {w : Fin n → ℕ → ℚ} (lt : ∀ j k, (w j k : ℝ) < q j)
    (lim : ∀ j, Tendsto (fun k => (w j k : ℝ)) atTop (𝓝 (q j))) :
    ∀ᶠ k in atTop, ∀ s : Finset (Fin n), s.Nonempty → ∑ j ∈ s, w j k ≠ 0 := by
  refine eventually_all.mpr fun s => ?_
  by_cases zero : ∑ j ∈ s, q j = 0
  · refine Eventually.of_forall fun k ne => ?_
    have hs : ∑ j ∈ s, (w j k : ℝ) < 0 := by
      rw [← zero]
      exact sum_lt_sum_of_nonempty ne fun j _ => lt j k
    exact_mod_cast hs.ne
  have tend : Tendsto (fun k => ∑ j ∈ s, (w j k : ℝ)) atTop (𝓝 (∑ j ∈ s, q j)) :=
    tendsto_finsetSum _ fun j _ => lim j
  filter_upwards [tend.eventually_ne zero] with k hk _
  exact_mod_cast hk

private theorem vertical {y : Fin n → ℕ → ℚ} (first : c i = 0) (second : c l = 0)
    (fy : ∀ k, y i k = 0) (sy : ∀ k, y l k = 0)
    (below : ∀ j, j ≠ i → j ≠ l → ∀ k, (y j k : ℝ) < c j)
    (lim : ∀ j, Tendsto (fun k => (y j k : ℝ)) atTop (𝓝 (c j))) :
    ∀ᶠ k in atTop, ∀ j, (0 < y j k ↔ 0 < c j) ∧ (j ≠ i → j ≠ l → y j k ≠ 0) := by
  refine eventually_all.mpr fun j => ?_
  by_cases ji : j = i
  · simp [ji, fy, first]
  by_cases jl : j = l
  · simp [jl, sy, second]
  rcases lt_or_ge 0 (c j) with pos | nonpos
  · filter_upwards [(lim j).eventually (lt_mem_nhds pos)] with k hk
    have a : 0 < y j k := by exact_mod_cast hk
    exact ⟨iff_of_true a pos, fun _ _ => a.ne'⟩
  refine Eventually.of_forall fun k => ?_
  have neg : y j k < 0 := by exact_mod_cast (below j ji jl k).trans_le nonpos
  exact ⟨iff_of_false (not_lt.mpr neg.le) (not_lt.mpr nonpos), fun _ _ => neg.ne⟩

/-- Any property holding throughout a neighborhood holds on a rational input
with the same upper labels, distinct sites and the given sign pattern. -/
theorem sample (inj : Function.Injective (sites a c))
    (first : sites a c i = pt 1 0) (second : sites a c l = pt (-1) 0)
    (left : q i < 0) (right : q l < 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j)
    {P : Data n → Prop} (good : ∀ᶠ d in 𝓝 (sites a c,q), P d) :
    ∃ r : Sample n, Ready r i l ∧ (∀ j, 0 < r.y j ↔ 0 < c j) ∧ P (r.p,r.q) := by
  obtain ⟨ai,ci⟩ := pt_eq.mp first
  obtain ⟨al,cl⟩ := pt_eq.mp second
  have il : i ≠ l := by
    intro h
    rw [h,al] at ai
    norm_num at ai
  choose f _ low tend using Real.exists_seq_rat_strictMono_tendsto
  let x (j : Fin n) (k : ℕ) : ℚ := if j = i then 1 else if j = l then -1 else f (a j) k
  let y (j : Fin n) (k : ℕ) : ℚ := if j = i ∨ j = l then 0 else f (c j) k
  let r (k : ℕ) : Sample n := ⟨fun j => x j k, fun j => y j k, fun j => f (q j) k⟩
  have tx (j : Fin n) : Tendsto (fun k => (x j k : ℝ)) atTop (𝓝 (a j)) := by
    by_cases ji : j = i
    · simp [x, ji, ai]
    by_cases jl : j = l
    · simp [x, jl, il.symm, al]
    simpa [x,ji,jl] using tend (a j)
  have ty (j : Fin n) : Tendsto (fun k => (y j k : ℝ)) atTop (𝓝 (c j)) := by
    by_cases ji : j = i
    · simp [y, ji, ci]
    by_cases jl : j = l
    · simp [y, jl, cl]
    simpa [y,ji,jl] using tend (c j)
  have tp : Tendsto (fun k => (r k).p) atTop (𝓝 (sites a c)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    exact (pt_cont.tendsto _).comp ((tx j).prodMk_nhds (ty j))
  have tq : Tendsto (fun k => (r k).q) atTop (𝓝 q) :=
    tendsto_pi_nhds.mpr fun j => tend (q j)
  have hd := vertical (y := y) ci cl (by simp [y]) (by simp [y])
    (fun j ji jl => by simpa [y,ji,jl] using low (c j)) ty
  have nz := strength (w := fun j => f (q j)) (fun j => low (q j)) (fun j => tend (q j))
  have live : ∀ᶠ k in atTop, ∀ j, j ≠ i → j ≠ l → 0 < f (q j) k := by
    refine eventually_all.mpr fun j => ?_
    by_cases ji : j = i
    · simp [ji]
    by_cases jl : j = l
    · simp [jl]
    filter_upwards [(tend (q j)).eventually (lt_mem_nhds (pos j ji jl))] with k hk _ _
    exact_mod_cast hk
  have distinct : ∀ᶠ d in 𝓝 (sites a c), Function.Injective d :=
    eventually_injective_family (g := fun j (z : Fin n → Space) => z j)
      (fun j => (continuous_apply j).continuousAt) inj
  obtain ⟨k, hP, hinj, vert, sums, hp⟩ := ((tp.prodMk_nhds tq).eventually good |>.and
    ((tp.eventually distinct).and (hd.and (nz.and live)))).exists
  refine ⟨r k, ⟨by simp [r,x,y], by simp [r,x,y,il.symm], hinj, ?_, ?_, hp,
    fun j => (vert j).2, sums⟩, fun j => (vert j).1, hP⟩
  · exact_mod_cast (low (q i) k).trans left
  · exact_mod_cast (low (q l) k).trans right

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableSample
