import Max.Hypotheses.PolyMax.Peaks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-! # A spatial segment entering a polynomial superlevel

Keep the time coordinate fixed. At a regular spatial boundary, all
nearby points of the closed superlevel can move a common positive
distance in one direction into the interior, without leaving the set.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRefuge

open Set Topology Filter MvPolynomial
set_option autoImplicit false
noncomputable section

variable {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} {i : σ}
  {x : σ → ℝ} {K U : Set (σ → ℝ)}

def Regular (p : MvPolynomial σ ℝ) (i : σ) (x : σ → ℝ) :=
  eval x p ≠ 0 ∨ ∃ j ≠ i, eval x (pderiv j p) ≠ 0

def localSet (U : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) := U ∩ {x | 0 ≤ eval x p}

def Rise (i : σ) (K : Set (σ → ℝ)) (x : σ → ℝ) :=
  ∀ W ∈ 𝓝 x, ∃ (v : σ → ℝ) (a : ℝ), v i = 0 ∧ 0 < a ∧
    x + a • v ∈ interior K ∩ W ∧
    ∀ᶠ y in 𝓝 x, y ∈ K → ∀ s ∈ Icc (0:ℝ) a, y + s • v ∈ K

def slope (p : MvPolynomial σ ℝ) (v x : σ → ℝ) :=
  ∑ j, v j * eval x (pderiv j p)

theorem line (p : MvPolynomial σ ℝ) (x v : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eval (x + s • v) p) (slope p v (x + t • v)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simpa [slope] using hasDerivAt_const t r
  | add a b ha hb =>
    simpa [slope,map_add,mul_add,Finset.sum_add_distrib] using! ha.fun_add hb
  | mul_X a j ha =>
    have hj : HasDerivAt (fun s : ℝ => (x + s • v) j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (x j)
    convert! ha.fun_mul hj using 1
    · simp
    · simp only [slope,pderiv_mul,map_add,map_mul,eval_X,mul_add,
        Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
      congr 1
      simp [pderiv_X,Pi.single_apply,apply_ite,mul_comm]

theorem direction {j : σ} (ne : j ≠ i) (grad : eval x (pderiv j p) ≠ 0) :
    ∃ v : σ → ℝ, v i = 0 ∧ 0 < slope p v x := by
  classical
  refine ⟨Pi.single j (eval x (pderiv j p)),by simp [ne.symm],?_⟩
  rw [slope,Finset.sum_eq_single j]
  · simpa using mul_self_pos.mpr grad
  · intro k _ nk
    simp [nk]
  simp

theorem enter (op : IsOpen U) (hx : x ∈ localSet U p) (reg : Regular p i x) :
    Rise i (localSet U p) x := by
  intro W hw
  have inside (y) (hy : y ∈ U) (pos : 0 < eval y p) : y ∈ interior (localSet U p) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [op.mem_nhds hy,p.continuous_eval.continuousAt.eventually
      (lt_mem_nhds pos)] with z hz e using ⟨hz,le_of_lt e⟩
  rcases reg with nonzero|⟨j,ne,grad⟩
  · refine ⟨0,1,rfl,zero_lt_one,?_,Eventually.of_forall fun y hy s _ => ?_⟩
    · simpa using And.intro (inside x hx.1 (lt_of_le_of_ne hx.2 (Ne.symm nonzero)))
        (mem_of_mem_nhds hw)
    simpa using hy
  obtain ⟨v,vi,high⟩ := direction ne grad
  let H (a : (σ → ℝ) × ℝ) := a.1 + a.2 • v
  have ch : Continuous H := continuous_fst.add (continuous_snd.smul continuous_const)
  have cv : Continuous (slope p v) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (pderiv j p).continuous_eval
  have close : ∀ᶠ a in 𝓝 (x,(0:ℝ)), H a ∈ U ∩ W ∧ 0 < slope p v (H a) := by
    have e : H (x,0) = x := by simp [H]
    exact ch.continuousAt.eventually (by
      rw [e]
      exact inter_mem (inter_mem (op.mem_nhds hx.1) hw)
        (cv.continuousAt.eventually (lt_mem_nhds high)))
  obtain ⟨V,hV,S,hS,all⟩ := mem_nhds_prod_iff.mp close
  obtain ⟨a,ap,seg⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hS)
  have keep (y) (hy : y ∈ V) : StrictMonoOn (fun s : ℝ => eval (y + s • v) p) (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun t _ => (line p y v t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(line p y v t).deriv]
    exact (all (show (y,t) ∈ V ×ˢ S from ⟨hy,seg (interior_subset ht)⟩)).2
  have atEnd := (all (show (x,a) ∈ V ×ˢ S from
    ⟨mem_of_mem_nhds hV,seg (right_mem_Icc.mpr ap.le)⟩)).1
  refine ⟨v,a,vi,ap,⟨inside _ atEnd.1 ?_,atEnd.2⟩,?_⟩
  · have e := keep x (mem_of_mem_nhds hV) (left_mem_Icc.mpr ap.le) (right_mem_Icc.mpr ap.le) ap
    exact lt_of_le_of_lt (by simpa using (show 0 ≤ eval x p from hx.2)) e
  filter_upwards [hV] with y hy
  intro mem s hs
  refine ⟨(all (show (y,s) ∈ V ×ˢ S from ⟨hy,seg hs⟩)).1.1,?_⟩
  exact le_trans (by simpa using (show 0 ≤ eval y p from mem.2))
    ((keep y hy).monotoneOn (left_mem_Icc.mpr ap.le) hs hs.1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRefuge
