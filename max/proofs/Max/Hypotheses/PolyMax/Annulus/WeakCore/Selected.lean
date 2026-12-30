import Max.Hypotheses.PolyMax.Annulus.WeakCore.Budget
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Clearance
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Transport

/-! # Bounding a class by the retained complex degree -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift ComplexDegree
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {a b c : Fin n → ℂ}
  {T K S : Finset (Fin n)} {o : Fin n} {t : Fin n → ℝ} {M ε : ℝ}

private theorem endpoint (p : Fin n → Space) (core : Core T o c) (keep : T ⊆ S)
    (pos : 0 < ε) :
    ∃ b, Inside c ε b ∧ (∀ j, j ∉ S → b j = 0) ∧
      b ∘ labels S ∈ (universal (p ∘ labels S)).good := by
  obtain ⟨v,full,near⟩ := near_good (p ∘ labels S) (c ∘ labels S) (half_pos pos)
  let b := Function.extend (labels S) v (fun _ => 0)
  have eq : b ∘ labels S = v := funext fun j => (labels S).injective.extend_apply v (fun _ => 0) j
  have off (j) (hj : j ∉ S) : b j = 0 :=
    Function.extend_apply' v _ _ fun ⟨k,hk⟩ => hj (hk ▸ labels_mem S k)
  refine ⟨b,?_,off,by rwa [eq]⟩
  intro j
  by_cases hj : j ∈ S
  · obtain ⟨i,rfl⟩ := labels_hit hj
    rw [show b (labels S i) = v i from congrFun eq i]
    exact (near i).trans_lt (half_lt_self pos)
  rw [off j hj,core.support j (mt (@keep j) hj),sub_self,norm_zero]
  exact pos

theorem radius_half (big : 8 ≤ M) (m : ℕ) : radius m M ≤ 1/2 := by
  have unit : 1 ≤ M := by linarith
  have le : 2 ≤ M^16 * (M^128)^order m :=
    le_trans (by linarith : 2 ≤ M) ((le_self_pow₀ unit (by decide : (16:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ unit))))
  exact one_div_le_one_div_of_le two_pos le

theorem ratio_cap (scale : Scale p o M) (core : Core T o c)
    (near : Inside c (radius T.card M) a) (w : Point n)
    (root : Simple (system p a) w) (i) : ‖ratio o i w‖ ≤ M^100 := by
  have close (j) := (near j).le.trans (radius_half scale.large T.card)
  exact scale.bound root.root
    (by have lo := norm_le_norm_sub_add (c o) (a o)
        rw [core.peak,norm_sub_rev] at lo
        linarith [close o])
    (fun j => by linarith [norm_le_norm_sub_add (a j) (c j),close j,core.cap j]) i

private theorem stable (S : Finset (Fin n)) (pt : ∀ i, 0 < t i)
    (cut : ∀ i, Avoids p c ε o i (t i)) (near : ∀ j, ‖a j - c j‖ ≤ ε)
    (w : Point n) (root : Simple (system p a) w) :
    ∀ᶠ y in 𝓝 w, Selected S o t y ↔ Selected S o t w := by
  have each (i) : ∀ᶠ y in 𝓝 w, t i < (ratio o i y).re ↔ t i < (ratio o i w).re := by
    have cont := Complex.continuous_re.continuousAt.comp (analytic_ratio root.root o i).continuousAt
    have miss : (ratio o i w).re ≠ t i := fun e => cut i near root
      (by rw [e,abs_of_pos (pt i)])
    rcases miss.lt_or_gt with low|high
    · filter_upwards [cont.eventually (gt_mem_nhds low)] with y hy
      exact iff_of_false (not_lt.mpr (le_of_lt (show (ratio o i y).re < t i from hy)))
        (not_lt.mpr low.le)
    · filter_upwards [cont.eventually (lt_mem_nhds high)] with y hy
      exact iff_of_true hy high
  filter_upwards [eventually_all.mpr each] with y hy
  exact ⟨fun h i hi => (hy i).mp (h i hi),fun h i hi => (hy i).mpr (h i hi)⟩

/-- The full system may be singular. Only the selected roots need be
simple. The degree depends on the retained sites alone. -/
theorem selected_bound {J : Type} [Fintype J] (scale : Scale p o M)
    (core : Core T o c) (near : Inside c (radius T.card M) a)
    (span : Spans p K) (sub : K ⊆ S) (keep : T ⊆ S)
    (selected : Carries J (system p a) (Selected S o (fun _ => 1 / M^4))) :
    Fintype.card J ≤ degree S.card := by
  choose t pt small cut using clearance scale core
  obtain ⟨b,close,off,full⟩ := endpoint p core keep (radius_pos _ scale.pos)
  have sel : Carries J (system p a) (Selected S o t) := by
    obtain ⟨x,inj,h⟩ := selected
    exact ⟨x,inj,fun j => ⟨(h j).1,fun i hi => (small i).trans_lt ((h j).2 i hi)⟩⟩
  obtain ⟨u,limit,hit⟩ := toward (universal p) near close sel
    (fun _ h => stable S pt cut h)
  let l := Ultrafilter.of (𝓝[≠] (0:ℂ))
  have le : (l : Filter ℂ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have ev := hit.filter_mono le
  exact deletion_bound (u := l) (h := universal (p ∘ labels S))
    span sub (keep core.anchor) full off (limit.mono_left le) pt
    (ev.mono fun _ h => ratio_cap scale core h.1) (ev.mono fun _ h => h.2)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
