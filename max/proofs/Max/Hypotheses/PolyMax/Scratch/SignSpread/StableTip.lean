import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableUnique
import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableArrival

/-! # A single moving time, position and kernel for every incoming start

The kernel orientation is fixed by its initial choice. The selected
strength increment gives the time because the reversed charge is live.
Clipping to the closed interval only makes the definition total. On
every nearby event the time recovered here equals the physical time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableTip

open Electrostatics Challenge Folds Set Filter Topology Prepared EndMap StableChart StableSystem

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

abbrev Tip := unitInterval × Space × Space

variable {n : ℕ} {A : P n} {i : Fin n} {t : unitInterval} {x z v : Space}
  {g : P n → State}

def decode (a : ℝ) (s : ℝ) : unitInterval := projIcc 0 1 zero_le_one (-s/(2*a))

theorem recover (live : A.2 i ≠ 0) (t : unitInterval) :
    decode (A.2 i) (time A.2 i t) = t := by
  unfold decode time
  rw [show -(-2*(t:ℝ)*A.2 i)/(2*A.2 i) = (t:ℝ) by field_simp,projIcc_val]

def tip (i : Fin n) (g : P n → State) (B : P n) : Tip :=
  (decode (B.2 i) (g B).1,(g B).2)

def Good (i : Fin n) (A : P n) (y : Tip) : Prop :=
  A.2 i ≠ 0 ∧ y.1 < 1 ∧
  Critical (line A.1 A.2 i (time A.2 i y.1)) y.2.1 y.2.2 ∧
  Fold (line A.1 A.2 i) (time A.2 i y.1) y.2.1 y.2.2

def Reached (i : Fin n) (A : P n) (x : Space) (y : Tip) : Prop :=
  Ends A.1 A.2 i x y.1 y.2.1 ∧ Good i A y

theorem center (live : A.2 i ≠ 0) (h : Branch i A (time A.2 i t) z v g) :
    tip i g A = (t,z,v) := by rw [tip,h.base,recover (A := A) live]

theorem cont (live : A.2 i ≠ 0) (c : ContinuousAt g A) : ContinuousAt (tip i g) A := by
  have q : Continuous (fun B : P n => 2 * B.2 i) := by fun_prop
  have d : ContinuousAt (fun B : P n => -(g B).1 / (2 * B.2 i)) A :=
    c.fst.neg.div q.continuousAt (mul_ne_zero two_ne_zero live)
  exact (continuous_projIcc.continuousAt.comp d).prodMk_nhds c.snd

theorem recognize (good : Good i A (t,z,v)) (h : Branch i A (time A.2 i t) z v g) :
    ∀ᶠ a : P n × Node in 𝓝 (A,t,z),
      FoldWindow.Event a.1.1 a.1.2 i a.2.1 a.2.2 →
      (tip i g a.1).1 = a.2.1 ∧ (tip i g a.1).2.1 = a.2.2 ∧ Good i a.1 (tip i g a.1) := by
  obtain ⟨live,lt,crit,fold⟩ := good
  have c : Continuous (fun a : P n × Node => (a.1,time a.1.2 i a.2.1,a.2.2)) := by
    unfold time
    fun_prop
  have u := StableUnique.unique (A := A) crit fold h
  have active : ∀ᶠ a : P n × Node in 𝓝 (A,t,z), a.1.2 i ≠ 0 :=
    ((continuous_apply i).comp continuous_fst.snd).continuousAt.eventually_ne live
  filter_upwards [(c.tendsto (A,t,z)).eventually u,active,continuousAt_fst.eventually h.fold,
    continuousAt_snd.fst.eventually (gt_mem_nhds lt)] with a un nz f before event
  obtain ⟨w,hw⟩ := FoldWindow.critical event
  obtain ⟨e,k⟩ := un w hw
  have se : (g a.1).1 = time a.1.2 i a.2.1 := congrArg Prod.fst e
  have ze : (g a.1).2.1 = a.2.2 := congrArg Prod.snd e
  have atTime : (tip i g a.1).1 = a.2.1 := by
    unfold tip
    dsimp only
    rw [se,recover (A := a.1) nz]
  refine ⟨atTime,ze,?_⟩
  unfold Good
  rw [atTime,show (tip i g a.1).2.1 = a.2.2 from ze]
  rw [se,ze] at f
  exact ⟨nz,before,k,f⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableTip
