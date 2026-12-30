import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCarry

/-! # A fold with two incident roots cannot continue past the turn

Rolle's theorem places the two chart parameters on different sides
of the central parameter. The intermediate value theorem excludes
any nearby root beyond the singular time. The sign of the charge
used to parametrize the transfer can be arbitrary.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTurn

open Electrostatics Challenge Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteGeneric JointWeakDeleteArrival JointWeakDeleteDirection

set_option autoImplicit false
noncomputable section

section Scalar

variable {a b c u v z : ℝ} {f : ℝ → ℝ}
  (nice : ∀ r ∈ Ioo a b, ContinuousAt f r ∧ (deriv f r = 0 → r = c))

include nice in
theorem between (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (lt : u < v) (same : f u = f v) :
    u < c ∧ c < v := by
  have sub := ordConnected_Ioo.out hu hv
  obtain ⟨w,hw,zero⟩ := exists_deriv_eq_zero lt
    (fun y hy => (nice y (sub hy)).1.continuousWithinAt) same
  rwa [← (nice w (sub (Ioo_subset_Icc_self hw))).2 zero]

include nice in
theorem side (hc : c ∈ Ioo a b) (hu : u ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (hit : f c ∈ uIcc (f u) (f z)) : c ∈ uIcc u z := by
  have sub := ordConnected_Ioo.uIcc_subset hu hz
  obtain ⟨w,hw,same⟩ := intermediate_value_uIcc
    (show ContinuousOn f (uIcc u z) from fun y h => (nice y (sub h)).1.continuousWithinAt) hit
  rcases lt_trichotomy w c with lt|eq|gt
  · exact (lt_irrefl c (between nice (sub hw) hc lt same).2).elim
  · exact eq ▸ hw
  exact (lt_irrefl c (between nice hc (sub hw) gt same.symm).1).elim

include nice in
theorem turn (hc : c ∈ Ioo a b) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
    (hz : z ∈ Ioo a b) (same : f u = f v) (hit : f c ∈ uIcc (f u) (f z))
    (beyond : f z ≠ f c) : u = v := by
  have left := mem_uIcc.mp (side nice hc hu hz hit)
  have right := mem_uIcc.mp (side nice hc hv hz (same ▸ hit))
  have ne : z ≠ c := fun e => beyond (congrArg f e)
  rcases lt_trichotomy u v with lt|eq|gt
  · obtain ⟨_,_⟩ := between nice hu hv lt same
    grind
  · exact eq
  obtain ⟨_,_⟩ := between nice hv hu gt same.symm
  grind

end Scalar

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {y : Space}
  {t : unitInterval}

theorem window (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y) :
    ∃ U ∈ 𝓝 y, ∃ V ∈ 𝓝 t,
      ∀ s ∈ V, ∀ l ∈ V, s < t → t < l →
      ∀ x ∈ U, ∀ z ∈ U, ∀ b ∈ U,
        Equilibrium p (w q (merge q i j) s) x →
        Equilibrium p (w q (merge q i j) s) z →
        Equilibrium p (w q (merge q i j) l) b → x = z := by
  obtain ⟨v,hv⟩ := critical e
  have sm : ContDiff ℝ 1 (path p q i j) :=
    contDiff_const.add (JointWeakDeleteDirection.smooth i j)
  obtain ⟨A,γ,left,nice⟩ := (r.smooth i j d t ⟨t.2.1,e.1.2⟩).chart sm hv
  let T (s : unitInterval) := (s:ℝ)*q i
  let c := A (T t,y)
  let f (u : ℝ) := (γ u).1
  obtain ⟨a,b,hc,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp nice
  have center : f c = T t := congrArg Prod.fst (left.self_of_nhds hv.root.2)
  have ct : Continuous (fun z : unitInterval × Space => (T z.1,z.2)) := by unfold T; fun_prop
  have test := (ct.continuousAt (x := (t,y))).eventually
    ((A.continuous.continuousAt.eventually (Ioo_mem_nhds hc.1 hc.2)).and left)
  obtain ⟨V,hv',U,hu,box⟩ := mem_nhds_prod_iff.mp test
  have here {s : unitInterval} (hs : s ∈ V) {x : Space} (hx : x ∈ U)
      (hit : Equilibrium p (w q (merge q i j) s) x) :
      A (T s,x) ∈ Ioo a b ∧ γ (A (T s,x)) = (T s,x) := by
    have obs := box (a := (s,x)) ⟨hs,hx⟩
    refine ⟨obs.1,obs.2 ?_⟩
    change field (path p q i j (s*q i)).1 (path p q i j (s*q i)).2 x = 0
    rw [JointWeakDeleteDirection.segment]
    exact hit.2
  refine ⟨U,hu,V,hv',?_⟩
  intro s hs l hl st tl x hx z hz u huu sx sz lu
  obtain ⟨ax,gx⟩ := here hs hx sx
  obtain ⟨az,gz⟩ := here hs hz sz
  obtain ⟨au,gu⟩ := here hl huu lu
  have fx : f (A (T s,x)) = T s := congrArg Prod.fst gx
  have fz : f (A (T s,z)) = T s := congrArg Prod.fst gz
  have fu : f (A (T l,u)) = T l := congrArg Prod.fst gu
  have mid : T t ∈ uIcc (T s) (T l) := by
    rw [mem_uIcc]
    rcases le_total 0 (q i) with pos|neg
    · exact .inl ⟨mul_le_mul_of_nonneg_right st.le pos,mul_le_mul_of_nonneg_right tl.le pos⟩
    exact .inr ⟨mul_le_mul_of_nonpos_right tl.le neg,mul_le_mul_of_nonpos_right st.le neg⟩
  have ne : T l ≠ T t :=
    fun eq => tl.ne (Subtype.ext (mul_right_cancel₀ (r.prepared.active i) eq.symm))
  have same := turn (f := f) (c := c) (fun _ h => sub h) hc ax az au (fx.trans fz.symm)
    (by rw [center,fx,fu]; exact mid) (by rw [fu,center]; exact ne)
  exact congrArg Prod.snd (gx.symm.trans ((congrArg γ same).trans gz))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTurn
