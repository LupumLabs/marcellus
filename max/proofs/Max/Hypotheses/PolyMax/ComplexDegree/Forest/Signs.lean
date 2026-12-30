import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Real

/-! # Recovering vertex signs from rooted forest parities -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Sheet

variable {n : ℕ} {b : Fin n → Fin n} {s : Finset (Fin n)}

/-- Each non-root reports one edge parity. A sign at each root
completes the data to a bijective encoding. -/
def encode (b : Fin n → Fin n) (s : Finset (Fin n)) (v : Signs n) : Signs n :=
  fun i => if i ∈ s then decide (v i = v (b i)) else v i

theorem Acyclic.ne (forest : Acyclic id b s) {i : Fin n} (hi : i ∈ s) : i ≠ b i := by
  intro eq
  have lt := forest {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
  simp [vertices,← eq] at lt

theorem encode_injective (forest : Acyclic id b s) : Function.Injective (encode b s) := by
  intro u v eq
  let t := univ.filter (fun i => u i ≠ v i)
  have sub : t ⊆ s := by
    intro i hi
    by_contra out
    exact (mem_filter.mp hi).2 (by simpa [encode,out] using congrFun eq i)
  have close : t.image b ⊆ t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem_univ _,fun same => (mem_filter.mp hi).2 ?_⟩
    have step : (u i = v (b i)) ↔ (v i = v (b i)) := by
      simpa [encode,sub hi,same] using congrFun eq i
    revert step
    cases u i <;> cases v i <;> cases v (b i) <;> simp
  funext i
  by_contra ne
  have lt := forest t sub ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  simp [vertices,union_eq_left.mpr close] at lt

def codec (forest : Acyclic id b s) : Equiv.Perm (Signs n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (encode_injective forest))

def completions (b : Fin n → Fin n) (s : Finset (Fin n)) (u : Signs n) :=
  univ.filter fun v => ∀ i ∈ s, ask id b v i = polarity (u i)

theorem encode_iff (u v : Signs n) :
    v ∈ completions b s u ↔ ∀ i ∈ s, encode b s v i = u i := by
  simp only [completions,mem_filter,mem_univ,true_and]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  cases a : v i <;> cases c : v (b i) <;> cases d : u i <;>
    norm_num [ask,polarity,encode,hi,a,c,d]

theorem card_completions (forest : Acyclic id b s) (u : Signs n) :
    (completions b s u).card = 2^(n-s.card) := by
  let f (w : ↥(sᶜ) → Bool) : Signs n := fun i =>
    if hi : i ∈ s then u i else w ⟨i,mem_compl.mpr hi⟩
  let e := codec forest
  have eq (v) : e v = encode b s v := rfl
  have inj : Function.Injective f := by
    intro w z hw
    funext i
    simpa [f,mem_compl.mp i.property] using congrFun hw i
  have image : completions b s u = univ.image (e.symm ∘ f) := by
    ext v
    rw [encode_iff,mem_image]
    constructor
    · intro good
      refine ⟨fun i => e v i,mem_univ _,e.symm_apply_eq.mpr ?_⟩
      funext i
      by_cases hi : i ∈ s
      · simp [f,hi,eq,good i hi]
      simp [f,hi]
    rintro ⟨w,_,rfl⟩ i hi
    rw [← eq,Function.comp_apply,Equiv.apply_symm_apply]
    simp [f,hi]
  rw [image,card_image_of_injective _ (e.symm.injective.comp inj)]
  simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
