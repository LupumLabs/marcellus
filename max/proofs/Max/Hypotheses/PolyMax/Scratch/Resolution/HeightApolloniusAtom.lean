import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFactor

/-! # Cleared columns with arbitrary representative distances

One representative may serve any number of sites with the same
normalized distance profile. A positive proportionality on the entire
sample suffices. The multiplier for one label is determined by the
representative site alone. No charge sign assumptions enter.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAtom

open Diagonal.Secant HeightApolloniusSpace HeightApolloniusCost HeightApolloniusRadii
open HeightApolloniusFactor Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {I J : Type*} {p : I → Space} {x : J → Space} {i : I} {c : ℝ} {u : Space}

def disp (x y u : Space) := (x-u)+(y-u)

theorem entry (u y : Space) (j : Fin 3) :
    Cost p x 1 (fun z => disp (x z) y u j) :=
  plus (translated j u) (fixed ((y-u) j))

theorem projection (u v y : Space) :
    Cost p x 1 (fun z => ⟪disp (x z) y u,v⟫) := by
  have h := total (p := p) (x := x) (d := 1)
    (F := fun i z => v i * disp (x z) y u i) univ
    (fun i _ => scale (v i) (entry u y i))
  exact change h fun z => by simp [PiLp.inner_apply]

theorem clear (pos : ∀ z, 0 < dist (x z) (p i)) (hc : 0 < c)
    (same : ∀ z, dist (x z) u = c*dist (x z) (p i)) (w : J) (v : Space) (j : Fin 3) :
    Cost p x 4 (fun z => factor (dist (x z) (p i)) (dist (x w) (p i)) *
      (atom (x z-u) (x w-u) v) j) := by
  have a := scale (v j) (average pos (pos w) hc)
  have b := times (times (radial pos (pos w) hc)
    (projection (p := p) (x := x) u v (x w))) (entry u (x w) j)
  refine change (minus a b) fun z => ?_
  rw [action,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,
    ← dist_eq_norm,← dist_eq_norm,same,same]
  unfold disp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAtom
