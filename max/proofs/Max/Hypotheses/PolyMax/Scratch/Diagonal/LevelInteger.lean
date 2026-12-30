import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBalance
import Max.Hypotheses.PolyMax.Challenge.Density

/-! # Integer arrays at the unchanged target

A rational perturbation of a maximizing array, followed by simultaneous
length scaling by t and strength scaling by t², still attains its maximum
at the very same prescribed nonzero target. The perturbation can require
the library's general position, zero-fiber regularity, nonneutrality and
any fixed bound on integer relations. No claim on integer height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelInteger

open Electrostatics Level LevelPeak LevelRecord Challenge Filter Topology
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {z : Fin m → Space} {t : ℝ}

theorem scale (ht : 0 < t) (s : Sample p q c z) :
    Sample (t • p) (t^2 • q) c (t • z) ∧
      ∀ j, LevelBalance.volume (t • p) (t^2 • q) (t • z) j =
        (t⁻¹)^3 * LevelBalance.volume p q z j := by
  have off (j i) : (t • z) j ≠ (t • p) i :=
    (smul_right_injective Space ht.ne').ne ((s.reg j).off i)
  have der (j) : fderiv ℝ (field (t • p) (t^2 • q)) ((t • z) j) =
      t⁻¹ • fderiv ℝ (field p q) (z j) := by
    rw [fderiv_field (off j),fderiv_field (s.reg j).off,Pi.smul_apply,
      jacobian_dilate p q _ ht,show t^2 / t^3 = t⁻¹ by field_simp]
  refine ⟨⟨(smul_right_injective Space ht.ne').comp s.inj,fun j => ⟨off j,?_,?_⟩⟩,?_⟩
  · rw [Pi.smul_apply,field_dilate p q _ ht,(s.reg j).value,div_self (pow_ne_zero _ ht.ne'),
      one_smul]
  · rw [der j,← det_ne_iff_bijective,Index.det_scale]
    exact mul_ne_zero (by positivity) ((det_ne_iff_bijective _).mpr (s.reg j).bij)
  intro j
  rw [LevelBalance.volume,der j,Index.det_scale]
  rfl

theorem denominators {A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    {a : Fin n → Fin 3 → ℤ} {b : Fin n → ℤ}
    (site : latticeSite ∘ a = (A : ℝ) • p) (charge : (fun i => (b i : ℝ)) = (B : ℝ) • q) :
    ∃ (t : ℝ) (_ : 0 < t) (r : Fin n → Fin 3 → ℤ) (w : Fin n → ℤ),
      latticeSite ∘ r = t • p ∧ (fun i => (w i : ℝ)) = t^2 • q := by
  refine ⟨(A : ℝ)*B,by positivity,fun i j => B * a i j,fun i => (A : ℤ)^2*B*b i,?_,?_⟩
  · rw [mul_comm,mul_smul,← site]
    funext i
    ext j
    simp [latticeSite]
  rw [mul_pow,pow_two (B:ℝ),← mul_assoc,mul_smul,← charge]
  funext i
  simp

structure Model (c : Space) (h : ℕ) (a : Fin n → Fin 3 → ℤ)
    (b : Fin n → ℤ) (z : Fin m → Space) : Prop where
  position : RegularPosition (latticeSite ∘ a) (fun i => (b i : ℝ))
  sums : DistinctSums h (fun i => (b i : ℝ))
  net : (∑ i, (b i : ℝ)) ≠ 0
  exact : Exact (latticeSite ∘ a) (fun i => (b i : ℝ)) c z

theorem preserve (h : ℕ) (hn : 0 < n) (hc : c ≠ 0) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) (eq : m = maximum c n) :
    ∃ (a : Fin n → Fin 3 → ℤ) (b : Fin n → ℤ) (y : Fin m → Space),
      Model c h a b y ∧ (∀ i, 0 < q i * b i) ∧ ∀ j,
        0 < LevelBalance.volume p q z j *
          LevelBalance.volume (latticeSite ∘ a) (fun i => (b i : ℝ)) y j := by
  obtain ⟨g,_,_,near⟩ := LevelBranch.persist hp hq s
  have ct : Tendsto (fun d : (Fin n → Space) × (Fin n → ℝ) => (d.1,d.2,c))
      (𝓝 (p,q)) (𝓝 (p,q,c)) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_const)
  obtain ⟨d,⟨gp,sums,mass,A,B,ha,hb,w,r,site,charge⟩,_,sign,hit,det⟩ :=
    ((frequently_position h hn p q).and_eventually (ct.eventually near)).exists
  obtain ⟨t,ht,a,b,site',charge'⟩ := denominators ha hb site charge
  let y := g (d.1,d.2,c)
  have pos := gp.smul ht (pow_pos ht 2)
  obtain ⟨scaled,vol⟩ := scale ht (show Sample d.1 d.2 c y from hit)
  refine ⟨a,b,t • y,?_,?_,?_⟩
  · constructor
    · rw [site',charge']
      exact pos
    · rw [charge']
      exact sums.smul (pow_pos ht 2).ne'
    · rw [charge']
      exact Realization.dilate_mass (pow_pos ht 2).ne' mass
    · rw [site',charge']
      exact complete hn hc pos.injective pos.active scaled eq
  · intro i
    have e := congrFun charge' i
    change (b i : ℝ) = t^2 * d.2 i at e
    rw [e,mul_left_comm]
    exact mul_pos (sq_pos_of_pos ht) (sign i)
  intro j
  rw [site',charge',vol j,mul_left_comm]
  exact mul_pos (by positivity) (det j)

theorem attain (h : ℕ) (hn : 0 < n) (hc : c ≠ 0) :
    ∃ (a : Fin n → Fin 3 → ℤ) (b : Fin n → ℤ) (z : Fin (maximum c n) → Space),
      Model c h a b z := by
  obtain ⟨p,q,z,hp,hq,s⟩ := LevelRecord.attain hn hc
  obtain ⟨a,b,y,model,_⟩ := preserve h hn hc hp hq s rfl
  exact ⟨a,b,y,model⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelInteger
