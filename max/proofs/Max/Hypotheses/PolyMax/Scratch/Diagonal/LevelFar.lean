import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBranch

/-! # Replacing a nonzero target by a single remote positive charge

The additional site is c/t and its strength is ‖c‖³/t², for positive t.
The continuation used by the implicit function theorem has no singularity
at t = 0 near a selected off-site point. At that parameter it is F − c.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelFar

open Electrostatics Level Filter Topology
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] {p : I → Space} {q : I → ℝ} {c x : Space} {t : ℝ}

def sites (p : I → Space) (c : Space) (t : ℝ) : Option I → Space
  | none => t⁻¹ • c
  | some i => p i

def charges (q : I → ℝ) (c : Space) (t : ℝ) : Option I → ℝ
  | none => ‖c‖^3 / t^2
  | some i => q i

def G (p : I → Space) (q : I → ℝ) (c : Space) (t : ℝ) (x : Space) : Space :=
  field p q x + (‖c‖^3 / dist (t • x) c ^ 3) • (t • x - c)

theorem start (p : I → Space) (q : I → ℝ) (hc : c ≠ 0) :
    G p q c 0 = fun x => field p q x - c := by
  ext x : 1
  simp [G,div_self (pow_ne_zero 3 (norm_ne_zero_iff.mpr hc)),sub_eq_add_neg]

theorem realize (p : I → Space) (q : I → ℝ) (c : Space) (ht : 0 < t) :
    G p q c t = field (sites p c t) (charges q c t) := by
  funext x
  have move : t • x - c = t • (x - t⁻¹ • c) := by
    rw [smul_sub,smul_inv_smul₀ ht.ne']
  have len : dist (t • x) c = t * dist x (t⁻¹ • c) := by
    rw [dist_eq_norm,move,norm_smul,Real.norm_of_nonneg ht.le,dist_eq_norm]
  rw [G,field,field,Fintype.sum_option,add_comm]
  simp only [weight,sites,charges,move,len,smul_smul]
  congr 2
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev]
  field_simp

theorem smooth (hc : c ≠ 0) (h : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (Function.uncurry (G p q c)) (0,x) := by
  have a : ContDiffAt ℝ 1 (fun z : ℝ × Space => z.1 • z.2) (0,x) :=
    contDiffAt_fst.smul contDiffAt_snd
  have off : (0:ℝ) • x ≠ c := by simpa using hc.symm
  refine ContDiffAt.add (f := fun z : ℝ × Space => field p q z.2) ?_
    ((contDiffAt_const.div ((a.dist ℝ contDiffAt_const off).pow 3)
      (pow_ne_zero _ (dist_ne_zero.mpr off))).smul (a.sub contDiffAt_const))
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_const.div ((contDiffAt_snd.dist ℝ contDiffAt_const (h i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (h i)))).smul (contDiffAt_snd.sub contDiffAt_const)

theorem escape {g : ℝ → Space} (hc : c ≠ 0) (hg : ContinuousAt g 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≠ t⁻¹ • c := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), t • g t ≠ c :=
    (continuousAt_id.smul hg).eventually_ne (by simp [hc.symm])
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he ht
  exact fun e => he (by rw [e,smul_inv_smul₀ (show 0 < t from ht).ne'])

theorem branch (hc : c ≠ 0) (r : Regular p q c x) :
    ∃ g : ℝ → Space, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Nondegenerate (sites p c t) (charges q c t) (g t) ∧
        0 < (fderiv ℝ (field p q) x).det *
          (fderiv ℝ (field (sites p c t) (charges q c t)) (g t)).det := by
  have base := start p q hc
  obtain ⟨g,hg,cont,reg⟩ := signed_branch (F := G p q c) (smooth hc r.off)
    (by simp only [base,r.value,sub_self]) (by rw [base,fderiv_sub_const]; exact r.bij)
  have off : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, g t ≠ p i :=
    eventually_all.mpr fun i => cont.eventually_ne (by rw [hg]; exact r.off i)
  refine ⟨g,hg,cont,?_⟩
  filter_upwards [(reg.and off).filter_mono nhdsWithin_le_nhds,escape hc cont,
    self_mem_nhdsWithin] with t ht away pos
  rw [base,fderiv_sub_const,realize p q c (show 0 < t from pos)] at ht
  refine ⟨⟨⟨?_,ht.1.1⟩,ht.1.2.1⟩,ht.1.2.2⟩
  rintro (_|j)
  · exact away
  exact ht.2 j

theorem parameters (hc : c ≠ 0) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (sites p c t) ∧
      (∀ i, charges q c t i ≠ 0) ∧ 0 < charges q c t none := by
  have off : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, p i ≠ t⁻¹ • c :=
    eventually_all.mpr fun _ => escape hc continuousAt_const
  filter_upwards [off,self_mem_nhdsWithin] with t h ht
  have pos : 0 < charges q c t none :=
    div_pos (pow_pos (norm_pos_iff.mpr hc) 3) (pow_pos (show 0 < t from ht) 2)
  refine ⟨?_,?_,pos⟩
  · rintro (_|i) (_|j) eq
    · rfl
    · exact (h j eq.symm).elim
    · exact (h i eq).elim
    exact congrArg some (hp eq)
  rintro (_|i)
  · exact pos.ne'
  exact hq i

theorem transfer {J : Type*} [Finite J] {z : J → Space} (hc : c ≠ 0)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) :
    ∃ g : ℝ → J → Space, g 0 = z ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (sites p c t) ∧
        (∀ i, charges q c t i ≠ 0) ∧ 0 < charges q c t none ∧ Function.Injective (g t) ∧
        ∀ j, Nondegenerate (sites p c t) (charges q c t) (g t j) ∧
          0 < (fderiv ℝ (field p q) (z j)).det *
            (fderiv ℝ (field (sites p c t) (charges q c t)) (g t j)).det := by
  choose g base cont good using fun j => branch hc (s.reg j)
  have inj := eventually_injective_family cont (by simpa only [base] using s.inj)
  refine ⟨fun t j => g j t,funext base,continuousAt_pi.mpr cont,?_⟩
  filter_upwards [parameters hc hp hq,inj.filter_mono nhdsWithin_le_nhds,
    eventually_all.mpr good] with t par hi hg
  exact ⟨par.1,par.2.1,par.2.2,hi,hg⟩

theorem upper {k : ℕ → ℕ} (h : RegularBound k) (hc : c ≠ 0) :
    Bound c (fun n => k (n+1)) := by
  intro I J _ _ _ p q z hp hq s
  obtain ⟨g,_,_,near⟩ := transfer hc hp hq s
  obtain ⟨t,ht,hq',_,hi,hz⟩ := near.exists
  simpa only [Fintype.card_option] using
    h _ _ (g t) ht hq' hi (fun j => (hz j).1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelFar
