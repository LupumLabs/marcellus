import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPlacement

/-! # Positive insertion with a prescribed open test on old roots

One site is added at the end. All earlier sites and strengths are
unchanged. The new regular observation is exact, while the tuple
of old regular observations can move in any prescribed neighborhood.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryInsert

open Electrostatics Challenge.Insertion HeightApolloniusBinaryPlacement Topology Filter

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {z : Fin m → Space} {P : (Fin m → Space) → Prop}

theorem limit (nz : field p q x ≠ 0) :
    Tendsto (fun c : ℝ => ((Fin.cons (added p q x c) p : Fin (n+1) → Space),
      (Fin.cons c q : Fin (n+1) → ℝ))) (𝓝[≠] 0) (𝓝 (Fin.cons x p,Fin.cons 0 q)) := by
  exact ((added_limit nz).finCons tendsto_const_nhds).prodMk_nhds
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).finCons tendsto_const_nhds)

theorem install (hp : Function.Injective p) (pos : ∀ i, 0 < q i)
    (off : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (live : ∀ j, Nondegenerate p q (z j)) (near : ∀ᶠ w in 𝓝 z, P w) :
    ∃ (a : Fin (n+1) → Space) (b : Fin (n+1) → ℝ) (w : Fin m → Space),
      (∀ i, a i.castSucc = p i ∧ b i.castSucc = q i) ∧
      Function.Injective a ∧ (∀ i, 0 < b i) ∧ P w ∧ Nondegenerate a b x ∧
      ∀ j, Nondegenerate a b (w j) := by
  have still := (limit nz).eventually (keep (fun j => zero nz (live j)) near)
  have clear : ∀ᶠ c in 𝓝[≠] (0:ℝ), added p q x c ∉ Set.range p := by
    have clear : x ∉ Set.range p := by rintro ⟨i,rfl⟩; exact off i rfl
    exact (added_limit nz).eventually ((Set.finite_range p).isClosed.isOpen_compl.mem_nhds clear)
  have right : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c,cp,fresh,new,w,ok,old⟩ :=
    (right.and ((clear.and ((birth off nz).and still)).filter_mono (nhdsGT_le_nhdsNE _))).exists
  let a : Fin (n+1) → Space := Fin.cons (added p q x c) p
  let b : Fin (n+1) → ℝ := Fin.cons c q
  have inj : Function.Injective a := Fin.cons_injective_iff.mpr ⟨fresh,hp⟩
  have active : ∀ i, 0 < b i := by
    simpa only [b,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro cp pos
  let e := finRotate (n+1)
  refine ⟨a ∘ e,b ∘ e,w,?_,inj.comp e.injective,fun i => active _,ok,permute e new,
    fun j => permute e (old j)⟩
  intro i
  have eq : e i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [Function.comp_apply,eq,a,b,Fin.cons_succ,and_self]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryInsert
