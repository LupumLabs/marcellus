import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusGap

/-! # Stability of the strict distance comparison

Fix the splitting, observation scale and inward motion before taking
a neighborhood in the full data space. All labels may be perturbed
in this neighborhood, without changing the nearest label on the
specified closed portion of the observation ball.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusOpen

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchPairsDirections BranchPairsRayFocus BranchPairsRayBasin BranchPairsRayFocusGap
open Filter Topology Metric Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {k : Fin 2} {x : Space} {r t h : ℝ}

theorem other {j : Fin 2} (ne : j ≠ k) :
    p u t (label (Fin.last m) j) = -(radius t (Fin.last m) • tip u k) := by
  fin_cases k <;> fin_cases j <;> simp_all [fst,snd,tip]

theorem nearer (good : Good u) (tp : 0 ≤ t) (rp : 0 < r) (hr : r < 1)
    (wide : 1/2 < radius t (Fin.last m)) (room : Room m t h)
    (near : x ∈ zone m h) (facing : -r/8 ≤ ⟪tip u k,x⟫) :
    Closest (shrink (data u (t,h)) (mark m k) r) (mark m k) x := by
  intro l ne
  change dist x ((Function.update (p u t) (mark m k) ((1-r) • p u t (mark m k))) (mark m k)) <
    dist x ((Function.update (p u t) (mark m k) ((1-r) • p u t (mark m k))) l)
  rw [Function.update_self,Function.update_of_ne ne,at_mark]
  obtain ⟨i,j,rfl⟩ := labels l
  by_cases eq : i = Fin.last m
  · subst i
    have diff : j ≠ k := fun e => ne (by rw [e]; rfl)
    rw [other diff]
    exact BranchPairsRayFocusGap.nearer wide rp hr (BranchPairsRayFocusGap.unit good k) facing
  have rs := positive tp i
  have big : dist 0 (p u t (label i j)) = radius t i := by
    fin_cases j <;> simp [fst,snd,norm_smul,good.unit,abs_of_pos rs]
  let y := (1-r) • radius t (Fin.last m) • tip u k
  have sub : dist 0 y ≤ radius t (Fin.last m) := by
    unfold y
    rw [dist_zero_left,norm_smul,norm_smul,BranchPairsRayFocusGap.unit good,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith),abs_of_pos (by linarith)]
    nlinarith
  have lo := dist_triangle 0 x (p u t (label i j))
  rw [big,dist_comm 0 x] at lo
  exact (dist_triangle x 0 y).trans_lt (by linarith only [mem_closedBall.mp near,lo,sub,room i eq])

theorem stable (good : Good u) (tp : 0 ≤ t) (rp : 0 < r) (hr : r < 1)
    (wide : 1/2 < radius t (Fin.last m)) (room : Room m t h) (k : Fin 2) :
    ∀ᶠ a in 𝓝 (shrink (data u (t,h)) (mark m k) r), ∀ x ∈ zone m h,
      -r/8 ≤ ⟪tip u k,x⟫ → Closest a (mark m k) x := by
  have cp : IsCompact (zone m h ∩ {x | -r/8 ≤ ⟪tip u k,x⟫}) :=
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const (by fun_prop))
  have all : ∀ᶠ a in 𝓝 (shrink (data u (t,h)) (mark m k) r),
      ∀ x ∈ zone m h ∩ {x | -r/8 ≤ ⟪tip u k,x⟫}, Closest a (mark m k) x := by
    refine cp.eventually_forall_of_forall_eventually ?_
    intro y hy
    refine eventually_all.mpr fun j => ?_
    by_cases eq : j = mark m k
    · exact Eventually.of_forall fun _ no => (no eq).elim
    have ct (i : Fin (N m)) : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) :=
      by fun_prop
    let a := shrink (data u (t,h)) (mark m k) r
    have lt : dist y (a.1 (mark m k)) < dist y (a.1 j) :=
      nearer good tp rp hr wide room hy.1 hy.2 j eq
    have keep := ((ct (mark m k)).continuousAt (x := (a,y))).eventually_lt
      (ct j).continuousAt lt
    exact keep.mono fun _ hit _ => hit
  exact all.mono fun _ h _ x y => h _ ⟨x,y⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusOpen
