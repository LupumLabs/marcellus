import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartDiff

/-! # Two extra derivative zeros inside a positive dip

Suppose a continuous differentiable response stays positive on a
closed subinterval and some interior value lies strictly below both
endpoint values. Insert two artificial samples at a common intermediate
level. Rolle interlacing remains valid with these samples added to
any finite selection of genuine zeros.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDip

open Set

set_option autoImplicit false
noncomputable section

variable {I : Set ℝ} {f g : ℝ → ℝ} {a b c x y : ℝ}

def Dip (f : ℝ → ℝ) (I : Set ℝ) :=
  ∃ a b c : ℝ, Icc a c ⊆ I ∧ b ∈ Ioo a c ∧ (∀ z ∈ Icc a c, 0 < f z) ∧
    f b < f a ∧ f b < f c

theorem hill (interval : I.OrdConnected) (df : ∀ t ∈ I, HasDerivAt f (g t) t)
    (hx : x ∈ I) (hy : y ∈ I) (top : a ∈ Ioo x y)
    (high : f x < f a) (low : f y < f a) :
    ∃ z ∈ Ioo x y, z ∈ I ∧ g z = 0 := by
  have sub := interval.out hx hy
  have ct : ContinuousOn f (Icc x y) :=
    fun t ht => (df t (sub ht)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,peak⟩ := isCompact_Icc.exists_isMaxOn ⟨a,Ioo_subset_Icc_self top⟩ ct
  have large := peak (Ioo_subset_Icc_self top)
  have l : x < z := hz.1.lt_of_ne (fun eq => (high.trans_le large).ne (congrArg f eq))
  have r : z < y := hz.2.lt_of_ne (fun eq => (low.trans_le large).ne (congrArg f eq.symm))
  exact ⟨z,⟨l,r⟩,sub hz,(peak.isLocalMax (Icc_mem_nhds l r)).hasDerivAt_eq_zero (df z (sub hz))⟩

theorem samples (interval : I.OrdConnected) (df : ∀ t ∈ I, HasDerivAt f (g t) t)
    (dip : Dip f I) :
    ∃ l r : ℝ, l < r ∧ 0 < f l ∧ 0 < f r ∧
      ∀ x ∈ {t ∈ I | f t = 0} ∪ {l,r}, ∀ y ∈ {t ∈ I | f t = 0} ∪ {l,r},
        x < y → ∃ z ∈ Ioo x y, z ∈ I ∧ g z = 0 := by
  obtain ⟨a,b,c,sub,mid,pos,lt,gt⟩ := dip
  obtain ⟨d,bd,hit⟩ := exists_between (lt_min lt gt)
  obtain ⟨da,dc⟩ := lt_min_iff.mp hit
  have ct : ContinuousOn f (Icc a c) :=
    fun z hz => (df z (sub hz)).continuousAt.continuousWithinAt
  obtain ⟨l,hl,fl⟩ := intermediate_value_Ioo' mid.1.le
    (ct.mono (Icc_subset_Icc le_rfl mid.2.le)) ⟨bd,da⟩
  obtain ⟨r,hr,fr⟩ := intermediate_value_Ioo mid.2.le
    (ct.mono (Icc_subset_Icc mid.1.le le_rfl)) ⟨bd,dc⟩
  have pl : l ∈ Icc a c := ⟨hl.1.le,(hl.2.trans mid.2).le⟩
  have pr : r ∈ Icc a c := ⟨(mid.1.trans hr.1).le,hr.2.le⟩
  have step {j : ℝ} (hj : j ∈ Icc a c) (fj : f j = d) {w : ℝ}
      (hw : w ∈ I) (zero : f w = 0) (order : w < j) :
      ∃ z ∈ Ioo w j, z ∈ I ∧ g z = 0 := by
    have before : w < a := lt_of_not_ge fun h =>
      (pos w ⟨h,(order.trans_le hj.2).le⟩).ne' zero
    have strict : a < j := hj.1.lt_of_ne fun eq =>
      da.ne (fj.symm.trans (congrArg f eq.symm))
    exact hill interval df hw (sub hj) ⟨before,strict⟩
      (zero.trans_lt (pos a (left_mem_Icc.mpr (mid.1.trans mid.2).le))) (fj.trans_lt da)
  have back {j : ℝ} (hj : j ∈ Icc a c) (fj : f j = d) {w : ℝ}
      (hw : w ∈ I) (zero : f w = 0) (order : j < w) :
      ∃ z ∈ Ioo j w, z ∈ I ∧ g z = 0 := by
    have after : c < w := lt_of_not_ge fun h =>
      (pos w ⟨(hj.1.trans_lt order).le,h⟩).ne' zero
    have strict : j < c := hj.2.lt_of_ne fun eq => dc.ne (fj.symm.trans (congrArg f eq))
    exact hill interval df (sub hj) hw ⟨strict,after⟩ (fj.trans_lt dc)
      (zero.trans_lt (pos c (right_mem_Icc.mpr (mid.1.trans mid.2).le)))
  have insert {w : ℝ} (hw : w ∈ {t ∈ I | f t = 0} ∪ {l,r}) :
      w ∈ I ∧ (f w = 0 ∨ f w = d) := by
    rcases hw with ⟨h,e⟩|h
    · exact ⟨h,Or.inl e⟩
    rcases h with h|h
    · subst w
      exact ⟨sub pl,Or.inr fl⟩
    rw [mem_singleton_iff] at h
    subst w
    exact ⟨sub pr,Or.inr fr⟩
  refine ⟨l,r,hl.2.trans hr.1,pos _ pl,pos _ pr,?_⟩
  intro x hx y hy xy
  obtain ⟨ix,zeroX⟩ := insert hx
  obtain ⟨iy,zeroY⟩ := insert hy
  by_cases eq : f x = f y
  · have stay := interval.out ix iy
    obtain ⟨z,hz,zero⟩ := exists_hasDerivAt_eq_zero xy
      (fun z hz => (df z (stay hz)).continuousAt.continuousWithinAt) eq
      (fun z hz => df z (stay (Ioo_subset_Icc_self hz)))
    exact ⟨z,hz,stay (Ioo_subset_Icc_self hz),zero⟩
  rcases hx with ⟨h,e⟩|h
  · have fj := zeroY.resolve_left (fun bad => eq (e.trans bad.symm))
    apply step _ fj h e xy
    rcases hy with ⟨_,f⟩|hj
    · exact (eq (e.trans f.symm)).elim
    exact (pair_subset pl pr) hj
  have fj := zeroX.resolve_left fun bad =>
    (show 0 < f x from pos _ ((pair_subset pl pr) h)).ne' bad
  exact back ((pair_subset pl pr) h) fj iy
    (zeroY.resolve_right (fun bad => eq (fj.trans bad.symm))) xy

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDip
