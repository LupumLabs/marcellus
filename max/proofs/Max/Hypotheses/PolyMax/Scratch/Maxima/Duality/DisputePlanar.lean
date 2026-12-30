import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputeInteger
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCast

/-! # Both round maxima in the unscaled rational chart

This route uses the forward interpretation of integer equations alone.
It does not invoke separation, a rank condition, or perturbation.
The observations are exactly (0,0) and (1,0).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputePlanar

open Jet Exclusion ConverseSigned DependCast DependScale DisputeData DisputeInteger

set_option autoImplicit false
noncomputable section

/-- All geometry and both moment identities for the same labeled configuration. -/
structure Pair {n : ℕ} (p : Fin n → V) (q : Fin n → ℝ) (k l : Fin n) (x y : V) : Prop where
  inj : Function.Injective p
  ne : k ≠ l
  neg₁ : q k < 0
  neg₂ : q l < 0
  pos : ∀ i, i ≠ k → i ≠ l → 0 < q i
  opp : Opposite (p k) (p l) x y
  away₁ : ∀ i, p i ≠ x
  away₂ : ∀ i, p i ≠ y
  first : load p x q = roundJet
  second : load p y q = roundJet

theorem checked {n : ℕ} (d : DependCheck.Data n) (ok : DependCheck.check d = true) :
    Pair (real ∘ d.p) (fun i => (d.q i : ℝ)) d.k d.l (real d.x) (real d.y) := by
  obtain ⟨_,inj,ne,hk,hl,pos,orient,hx,hy,cx,cy⟩ := (DependCheck.check_iff d).mp ok
  have mon : Function.Injective (real ∘ d.p) := real_inj.comp (fun i j => inj i j)
  refine ⟨mon,ne,by exact_mod_cast hk,by exact_mod_cast hl,?_,?_,
    fun i => (length_iff.mp (hx i)).1,fun i => (length_iff.mp (hy i)).1,
    (equations_iff hx).mp cx,(equations_iff hy).mp cy⟩
  · intro i a b
    exact_mod_cast pos i a b
  apply (DependRays.opposite_iff (mon.ne ne)).mpr
  simp only [Function.comp_apply,← DependCast.sub,area]
  exact_mod_cast orient

theorem Pair.scale {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ} {k l : Fin n} {x y : V}
    (h : Pair p q k l x y) {d : ℝ} (hd : 0 < d) :
    Pair (fun i => d • p i) (fun i => d ^ 3 * q i) k l (d • x) (d • y) := by
  have m := smul_right_injective V hd.ne'
  exact ⟨m.comp h.inj,h.ne,mul_neg_of_pos_of_neg (pow_pos hd _) h.neg₁,
    mul_neg_of_pos_of_neg (pow_pos hd _) h.neg₂,
    fun i a b => mul_pos (pow_pos hd _) (h.pos i a b),side_scale hd h.opp,
    fun i => m.ne (h.away₁ i),fun i => m.ne (h.away₂ i),
    round_scale hd h.first,round_scale hd h.second⟩

/-- Physical coordinates with unit observation separation. -/
def p (i : Fin 10) : V := ((site i).1, (site i).2)

/-- Physical charges with unit observation separation. -/
def q (i : Fin 10) : ℝ := strength i

def e : V := (1,0)

theorem L_pos : (0 : ℝ) < L := by exact_mod_cast scale_ok.1

theorem site_eq (i : Fin 10) : (L : ℝ)⁻¹ • real (table.p i) = p i := by
  have nz : (0 : ℝ) < (data i).den := by exact_mod_cast (scale_ok.2.2 i).1
  have eq : (factor i : ℝ) * (data i).den = (L : ℝ) := by
    exact_mod_cast (scale_ok.2.2 i).2
  have := L_pos
  ext <;> simp only [real,table,p,site,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Rat.cast_div,Rat.cast_intCast,Int.cast_mul] <;> field_simp <;> rw [← eq] <;> ring

theorem strength_eq (i : Fin 10) : (L : ℝ)⁻¹ ^ 3 * (table.q i : ℝ) = q i := by
  have nz : (0 : ℝ) < strengthBase := by exact_mod_cast scale_ok.2.1
  have eq : (lengthBase : ℝ) * strengthBase = (L : ℝ) := by rw [L,Int.cast_mul]
  have := L_pos
  simp only [table,q,strength,Rat.cast_div,Rat.cast_intCast,Int.cast_mul,Int.cast_pow]
  field_simp
  rw [← eq]
  ring

/-- Exact labeled rational counterexample, with no unknown positions or charges. -/
theorem example_pair : Pair p q 0 1 0 e := by
  have h := (checked table accepted).scale (inv_pos.mpr L_pos)
  change Pair (fun i => (L : ℝ)⁻¹ • real (table.p i))
    (fun i => (L : ℝ)⁻¹ ^ 3 * (table.q i : ℝ)) 0 1
    ((L : ℝ)⁻¹ • real table.x) ((L : ℝ)⁻¹ • real table.y) at h
  have a : (L : ℝ)⁻¹ • real table.x = 0 := by simp [table,real]
  have b : (L : ℝ)⁻¹ • real table.y = e := by simp [table,real,e,L_pos.ne']
  rwa [funext site_eq,funext strength_eq,a,b] at h

/-- Direct failure of the dual conjecture on the very same four points. -/
theorem no_certificate : ¬∃ L, Cone.Certificate 0 e (p 0) (p 1) L := by
  rintro ⟨_,c⟩
  have h := example_pair
  have d := dominant_of_max max_round
  exact no_dominant c (distinct h.opp).1 (h.away₁ _) (h.away₂ _) (h.away₁ _)
    (h.away₂ _) h.away₁ h.away₂
    (fun i a b => (h.pos _ (fun k => a (congrArg p k)) (fun l => b (congrArg p l))).le)
    (h.first.symm ▸ d) (h.second.symm ▸ d)

theorem not_separates : ¬Separates :=
  fun h => no_certificate (h _ _ _ _ (example_pair.inj.ne example_pair.ne) example_pair.opp)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputePlanar
