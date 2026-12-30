import Max.Hypotheses.PolyMax.Challenge.Record.Split
import Max.Hypotheses.PolyMax.Challenge.Density
import Max.Hypotheses.PolyMax.Conditioned.Network

/-! # Retain a finite selection under integer approximation

A common open neighborhood in the small-field set protects the
component. The roots and the angular inequalities persist separately.
The two integer dilations preserve all three conditions.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ : ℝ}

variable {J : Type} {τ : ℝ} {y : J → Space}

structure Selection [NeZero n] (δ τ : ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (i j : Fin n) (y : J → Space) : Prop where
  injective : Function.Injective y
  roots : ∀ k, Nondegenerate p q (y k)
  pairs : ∀ k, Pair δ p q (y k) i j
  together : ∃ U : Set Space, IsPreconnected U ∧ range y ⊆ U ∧ U ⊆ smallField p q τ

theorem Selection.smul [NeZero n] (s : Selection δ τ p q i j y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Selection δ τ (a • p) (b • q) i j (a • y) := by
  obtain ⟨U,con,sub,low⟩ := s.together
  refine ⟨(smul_right_injective Space ha.ne').comp s.injective,
    fun k => regular_dilate (s.roots k) ha hb.ne',fun k => (s.pairs k).smul ha hb,
    (fun x => a • x) '' U, con.image _ (continuous_const.smul continuous_id).continuousOn,
    range_subset_iff.mpr (fun k => mem_image_of_mem _ (sub (mem_range_self k))),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Conditioned.smallField_smul ha hb (low hx)

/-- A stable open connection allows the same finite family to continue. -/
theorem persist_selection [Fintype J] [NeZero n] (inj : Function.Injective y)
    (roots : ∀ k, Nondegenerate p q (y k)) (pairs : ∀ k, Pair δ p q (y k) i j)
    {U : Set Space} (op : IsOpen U) (con : IsPreconnected U) (sub : range y ⊆ U)
    (stable : ∀ᶠ z in 𝓝 (p,q), U ⊆ smallField z.1 z.2 τ) :
    ∀ᶠ z in 𝓝 (p,q), ∃ v : J → Space, Selection δ τ z.1 z.2 i j v := by
  choose g base cont reg using fun k => regular_branch (roots k)
  have distinct := eventually_injective_family cont (by simpa only [base] using inj)
  have near (k) : Tendsto (g k) (𝓝 (p,q)) (𝓝 (y k)) := (base k) ▸ (cont k)
  have mem := eventually_all.mpr fun k => (near k).eventually
    (op.mem_nhds (sub (mem_range_self k)))
  have test := eventually_all.mpr fun k => (pairs k).stable (roots k).1.1
    (continuous_fst.tendsto (p,q)) (continuous_snd.tendsto (p,q)) (near k)
  filter_upwards [distinct, eventually_all.mpr reg, mem, test, stable] with z a r m t s
  exact ⟨_,a,r,t,U,con,range_subset_iff.mpr m,s⟩

/-- Scaled integer data with no prescribed small integer relation. -/
def Integral (h : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) : Prop :=
  RegularPosition p q ∧ DistinctSums h q ∧ (∑ i, q i) ≠ 0 ∧
    ∃ (r : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
      p = latticeSite ∘ a ∧ q = fun i => (r i : ℝ)

theorem frequently_integral (h : ℕ) (hn : 0 < n) (p : Fin n → Space) (q : Fin n → ℝ) :
    ∃ᶠ z in 𝓝 (p,q), ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Integral h (a • z.1) (b • z.2) := by
  apply (frequently_position h hn p q).mono
  rintro z ⟨pos,sums,nz,A,B,ha,hb,R,a,hp,hq⟩
  have aa : 0 < (A : ℝ) := Nat.cast_pos.mpr ha
  have bb : 0 < (B : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨_,_,aa,bb,pos.smul aa bb,sums.smul bb.ne',?_,R,a,hp.symm,hq.symm⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact mul_ne_zero bb.ne' nz

/-- One extra site suffices. Neither minimal spacing nor integer
height is controlled. -/
theorem retain [Fintype J] (i : Fin n) (inj : Function.Injective y)
    (roots : ∀ k, Nondegenerate p q (y k)) (h : ℕ) (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) (v : J → Space),
      Integral h a r ∧ Selection δ τ a r 0 i.succ v := by
  let d := duplicate p i
  let w := split q i
  have fixed (t) : field d (w t) = field d (w 0) := (same p q i t).trans (same p q i 0).symm
  have off (k) : ∀ j, y k ≠ d j := duplicate_off (roots k).1.1 i
  have net := Conditioned.network off fixed ⟨0,split_zero q i⟩ low
  have angles := eventually_all.mpr fun k => large_pair (roots k).1.1 ang i q
  obtain ⟨t,⟨U,op,con,sub,stable⟩,pairs⟩ := (net.and angles).exists
  have near := persist_selection inj (fun k => regular (roots k) i t) pairs op con sub stable
  obtain ⟨z,⟨a,b,ha,hb,int⟩,v,sel⟩ :=
    ((frequently_integral h (Nat.succ_pos _) d (w t)).and_eventually near).exists
  exact ⟨_,_,_,int,sel.smul ha hb⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
