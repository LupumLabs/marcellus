import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeak

/-! # Stability of signed weakness at the collapsed arrangement

The height is a continuously varying input, including both endpoints
of every admissible interval. Compactness buys a common neighborhood
for the prescribed bit depth before any anchor or observation is
chosen. The signs and magnitudes of the individual nonzero charges
matter only for strict positivity of the comparison scale.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLocal

open BranchPairsMoments BranchPairsData BranchPairsRayWeak BranchCircleInverse
open BranchPairsRaySigned Filter Topology Set
open PolyMax.Resolution.SplitScale (gap)

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

def Unit (z : Joint (N m)) := ∀ i, dist z.2 (z.1.1 i) = 1

theorem gap_cont (m : ℕ) :
    Continuous (fun z : Joint (N m) => gap z.1.1 z.2) := by
  have h := Continuous.finset_inf'
    (f := fun i (z : Joint (N m)) => dist z.2 (z.1.1 i)) Finset.univ_nonempty
    (fun _ _ => by fun_prop)
  convert h using 1
  funext z
  rw [Finset.inf'_apply]
  rfl

theorem gap_eq {z : Joint (N m)} (unit : Unit z) : gap z.1.1 z.2 = 1 := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dist z.2 (z.1.1 i))
  rw [gap,eq,unit i]

theorem price_cont (j : Fin (N m)) : ContinuousAt (fun z => price z j) (limit m) := by
  have nz := ne_of_eq_of_ne (radius j) one_ne_zero
  exact (gap_cont m).continuousAt.mul (by fun_prop (disch := exact pow_ne_zero _ nz))

theorem price_pos (j : Fin (N m)) : 0 < price (limit m) j := by
  rw [price,gap_eq BranchPairsRayWeak.radius,BranchPairsRayWeak.radius,one_pow,one_mul,div_one]
  exact abs_pos.mpr (live j)

theorem heights {z : Joint (N m)} (unit : Unit z) :
    ∀ᶠ w in 𝓝 z, ∀ i H, Fit w i H → H ∈ Icc (2/5:ℝ) 2 := by
  refine eventually_all.mpr fun i => ?_
  have c : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) := by fun_prop
  have mid : dist z.2 (z.1.1 i) ∈ Ioo (4/5:ℝ) 2 := by rw [unit]; norm_num
  filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds mid.1 mid.2)] with w bound H fit
  exact ⟨by linarith only [bound.1,fit.2],fit.1.trans bound.2.le⟩

theorem uniform (mp : 0 < m) (d : ℕ) : ∀ᶠ z in 𝓝 (limit m), Weak d z := by
  have all : ∀ᶠ z in 𝓝 (limit m), ∀ (i : Fin (N m)) (k : Fin (N m)) l j,
      ∀ H ∈ Icc (2/5:ℝ) 2, 2^d * |row z i H k.val l| < price z j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k =>
      eventually_all.mpr fun l => eventually_all.mpr fun j => ?_
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro H h
    have ct := (price_cont j).comp (x := (limit m,H)) (f := Prod.fst) continuousAt_fst
    apply (continuousAt_const.mul (BranchPairsRayWeak.continuous (limit m) i
      (by linarith [h.1] : 0 < H) k.val l).abs).eventually_lt ct
    simpa only [Function.comp_apply,Pi.mul_apply,cancel mp,abs_zero,mul_zero] using price_pos j
  filter_upwards [heights (m := m) radius,all] with z fit ok i H hi k hk l j
  exact ok i ⟨k,hk⟩ l j H (fit i H hi)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLocal
