import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedError
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSample

/-! # Stability of every original comparison on a compact patch

The external field and matrix perturbations are independent variables.
Their common tolerance works simultaneously for all labels and fixed
positive lengths, even when a radial residual or the Jacobian vanishes.
Only the field and the pole distances must stay nonzero on the patch.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedStable

open Electrostatics RaySignedAxis RaySignedFee RayExposeExtend Filter Topology
set_option autoImplicit false
noncomputable section

abbrev Change (n : ℕ) := Input n × Space × RaySignedAxis.Matrix

variable {ι : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {d B : ℝ} {K : Set Space} {L : Fin n → ι → ℝ}

theorem cont {α : Type} [TopologicalSpace α] {u F : α → Space}
    {A : α → RaySignedAxis.Matrix} {a : α} (cu : ContinuousAt u a)
    (cf : ContinuousAt F a) (ca : ContinuousAt A a)
    (hu : u a ≠ 0) (hf : F a ≠ 0) (hd : 0 < d) :
    ContinuousAt (fun z => bill d (u z) (F z) (A z)) a := by
  have cp : ContinuousAt (fun z => RayCrossover.tail ‖u z‖ d) a := by
    unfold RayCrossover.tail
    exact (cu.norm.div continuousAt_const hd.ne').inf
      (continuousAt_const.div cu.norm (norm_ne_zero_iff.mpr hu))
  have p := RaySignedAxis.positive hu hd
  have fp := norm_pos_iff.mpr hf
  have cr : ContinuousAt (fun z => residual (F z) (A z (u z))) a := by
    have cv := ca.clm_apply cu
    exact cv.sub (((cv.inner cf).div (cf.norm.pow 2) (by exact pow_ne_zero 2 fp.ne')).smul cf)
  exact continuousAt_const.sup
    (((ca.norm.mul cu.norm).div (continuousAt_const.mul cf.norm) (by dsimp; positivity)).sup
      (cr.norm.div ((continuousAt_const.mul cp).mul cf.norm) (by dsimp; positivity)))

def input (p : Fin n → Space) (q : Fin n → ℝ) : Change n := ((p,q),0,0)

def force (z : Change n) (x : Space) := field z.1.1 z.1.2 x + z.2.1

def fee (z : Change n) (i : Fin n) (d : ℝ) (x : Space) :=
  bill d (x-z.1.1 i) (force z x) (fderiv ℝ (field z.1.1 z.1.2) x + z.2.2)

theorem smooth (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ContinuousAt (fun z : Change n × Space => force z.1 z.2) (input p q,x) :=
  ((RayExposeExtend.smooth off q).continuousAt.comp (f := fun z : Change n × Space => (z.1.1,z.2))
    (x := (input p q,x))
    (continuousAt_fst.fst.prodMk continuousAt_snd)).add continuousAt_fst.snd.fst

theorem local_fee (off : ∀ i, x ≠ p i) (hf : field p q x ≠ 0) (i : Fin n) (hd : 0 < d) :
    ContinuousAt (fun z : Change n × Space => fee z.1 i d z.2) (input p q,x) := by
  have a : ContinuousAt (fun z : Change n × Space =>
      fderiv ℝ (field z.1.1.1 z.1.1.2) z.2) (input p q,x) :=
    (RayPairSample.jac off q).comp (f := fun z : Change n × Space => (z.1.1,z.2))
    (x := (input p q,x))
      (continuousAt_fst.fst.prodMk continuousAt_snd)
  apply cont (u := fun z => z.2-z.1.1.1 i) _ (smooth off q)
    (a.add continuousAt_fst.snd.snd) (sub_ne_zero.mpr (off i)) _ hd
  · fun_prop
  simpa [force,input] using hf

theorem uniform [Finite ι] (cp : IsCompact K) (off : ∀ x ∈ K, ∀ i, x ≠ p i)
    (nz : ∀ x ∈ K, field p q x ≠ 0) (pos : ∀ i a, 0 < L i a) (high : 1 < B) :
    ∀ᶠ z in 𝓝 (input p q), ∀ x ∈ K, force z x ≠ 0 ∧
      ∀ i a, fee z i (L i a) x ≤ B * burden p q i (L i a) x := by
  apply cp.eventually_forall_of_forall_eventually
  intro x hx
  apply Filter.Eventually.and ((smooth (off x hx) q).eventually_ne (by
    simpa [force,input] using nz x hx))
  refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
  have d := local_fee (off x hx) (nz x hx) i (pos i a)
  have g := d.comp (f := fun z : Change n × Space => (input p q,z.2))
    (x := (input p q,x)) (continuousAt_const.prodMk continuousAt_snd)
  have b : 1 ≤ fee (input p q) i (L i a) x := le_max_left ..
  have h := d.eventually_lt (continuousAt_const.mul g)
    (lt_mul_of_one_lt_left (zero_lt_one.trans_le b) high)
  filter_upwards [h] with z hz
  exact le_of_lt (by
    simpa only [Pi.mul_apply,Function.comp_apply,fee,force,input,add_zero,burden] using hz)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedStable
