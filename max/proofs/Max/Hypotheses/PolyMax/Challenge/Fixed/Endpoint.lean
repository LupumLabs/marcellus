import Max.Hypotheses.PolyMax.Challenge.Fixed.Stability

/-! # A stable minimum at fixed strengths

Separate the signs on an axis. The new dipole points along that axis
with strictly positive coefficient. Choosing it outside the span of the
old dipole prevents cancellation at every positive time.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q b : Fin n → ℝ} {e : Space}

private theorem dipole (hn : 0 < n) (sign : ∀ i, 0 < q i * b i)
    (miss : e ∉ ℝ ∙ (∑ i, q i • p i)) {t : ℝ} (ht : 0 < t) :
    ∑ i, q i • move p b e t i ≠ 0 := by
  let d := ∑ i, q i • p i
  let c := ∑ i, q i * b i
  have cp : 0 < c := Finset.sum_pos (fun i _ => sign i) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have eq : ∑ i, q i • move p b e t i = (1-t) • d + (t*c) • e := by
    unfold d c
    rw [Finset.smul_sum,Finset.mul_sum,Finset.sum_smul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold move; module
  rw [eq]
  intro zero
  have h : (t*c) • e = -((1-t) • d) := eq_neg_of_add_eq_zero_right zero
  apply miss
  rw [← inv_smul_smul₀ (mul_pos ht cp).ne' e,h]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self _)))

private theorem endpoint (h : Realizes p q k) :
    ∃ c > (0:ℝ), ∃ f : ℝ → Fin n → Space, ContDiff ℝ 1 f ∧
      Straight (fun t => (f t,q)) q ∧ Realizes (f 0) q k ∧ Realizes (f c) q (baseline q) ∧
      ∀ t ∈ Icc 0 c, Admissible (f t) q ∧ Frame (f t) := by
  have hn := h.toAdmissible.size
  obtain ⟨a,frame,start⟩ := ((frequently_frame p).and_eventually h.near).exists
  obtain ⟨b,inj,sign⟩ := signed_heights q h.active
  obtain ⟨e,unit,miss,through⟩ := frame.segment_avoiding hn start.inj b (∑ i, q i • a i)
  let f := move a b e
  have sm : ContDiff ℝ 1 f := by unfold f move; fun_prop
  have zero : f 0 = a := by funext i; simp [f,move]
  have axis (i) : f 1 i = b i • e := by simp [f,move]
  obtain ⟨hi,reg,low⟩ := signed_line hn h.active unit axis inj sign
  have fin : (equilibria q (f 1)).Finite := encard_ne_top_iff.mp
    (ne_top_of_le_ne_top (ENat.coe_ne_top _) low)
  let l := (equilibria q (f 1)).ncard
  have last : Realizes (f 1) q l :=
    ⟨⟨hi,h.active,.inr (dipole hn sign miss zero_lt_one)⟩,reg,fin.cast_ncard_eq.symm⟩
  have small : l ≤ n-1 := ENat.coe_le_coe.mp (last.count.ge.trans low)
  have eq : l = baseline q := by
    have lower := last.lower
    have even := last.parity
    unfold baseline at *
    split_ifs at * <;> omega
  have near : ∀ᶠ c in 𝓝[<] (1:ℝ), Realizes (f c) q l :=
    ((sm.continuous.tendsto 1).eventually last.near).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,finish,hc⟩ := (near.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨c,hc.1,f,sm,move_straight a b e q,zero.symm ▸ start,eq ▸ finish,fun t ht => ?_⟩
  obtain ⟨dist,fr⟩ := through t ⟨ht.1,ht.2.trans_lt hc.2⟩
  rcases ht.1.eq_or_lt with rfl | pos
  · exact ⟨zero.symm ▸ start.toAdmissible,fr⟩
  exact ⟨⟨dist,h.active,.inr (dipole hn sign miss pos)⟩,fr⟩

theorem corridor (h : Realizes p q k) :
    ∃ c > (0:ℝ), ∃ f : ℝ → Fin n → Space, ContDiff ℝ 1 f ∧
      Straight (fun t => (f t,q)) q ∧ ∀ᶠ a in 𝓝 (0 : Fin n → Space),
      Realizes (a+f 0) q k ∧ Realizes (a+f c) q (baseline q) ∧
        ∀ t ∈ Icc 0 c, Admissible (a+f t) q ∧ Frame (a+f t) := by
  obtain ⟨c,pos,f,sm,line,start,finish,through⟩ := endpoint h
  let V := {p : Fin n → Space | Admissible p q ∧ Frame p}
  have mem (t) (ht : t ∈ Icc 0 c) : f t ∈ interior V :=
    mem_interior_iff_mem_nhds.mpr ((through t ht).1.near.and (through t ht).2.openAt)
  have add (x : Fin n → Space) : Tendsto (fun a => a+x) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun a => a+x) by fun_prop).tendsto (0 : Fin n → Space)
  refine ⟨c,pos,f,sm,line,?_⟩
  filter_upwards [(add _).eventually start.near,(add _).eventually finish.near,
    tube sm.continuous mem] with a ha hb hc
  exact ⟨ha,hb,hc⟩

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
