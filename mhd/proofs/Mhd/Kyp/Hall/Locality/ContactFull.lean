import Mhd.Kyp.Hall.Locality.ContactFullKernel

/-!
# All symmetric single-mode witnesses at a harmonic double root

The four-entry interval is the section `α = β = 0` of a three-parameter
set. A single positive semidefinite pair decides membership. The three
parameters can be read from the final two rows and columns of the
unscaled storage. The test concerns performance, with no storage bounds.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Matrix

namespace Contact

def storage (s l t k y e α β : ℝ) := family s l t k y e 0 0 0 0 α β

theorem storage_symmetric (s l t k y e α β : ℝ) :
    (storage s l t k y e α β).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {s l t g k y e α β : ℝ}

private theorem represent (hs : 0 < s) (hl : 0 < l) {U : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : U.IsSymm) (he : e = U 2 3/unit s l)
    (ha : α = (U 3 3-6/5)/unit s l) (hb : β = (U 2 2-6/5)/unit s l)
    (hu : U 0 1/unit s l = edge01 s t k y e) (hp : U 0 2/unit s l = edge02 s t y e)
    (hw : U 1 3/unit s l = edge13 s t y e) :
    ∃ a b m n, U = family s l t k y e a b m n α β := by
  let m := U 0 3/unit s l+y*α
  let n := U 1 2/unit s l+t*β
  refine ⟨(U 0 0-6/5)/unit s l+2*y*m-y^2*α,
    (U 1 1-6/5)/unit s l+2*t*n-t^2*β,m,n,?_⟩
  have hd := unit_pos hs hl
  unfold family offset
  rw [← hu,← hp,← hw]
  unfold m n
  rw [he,ha,hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val,hsym.apply 0 1,hsym.apply 0 2,hsym.apply 0 3,
      hsym.apply 1 2,hsym.apply 1 3,hsym.apply 2 3,mul_div_cancel₀ _ hd.ne'] <;>
    field_simp <;> ring

private theorem family_test (hs : 0 < s) (hl : 0 < l) (hk : k = 2/(7*scale s l))
    (hden : 0 < den s t k) (hf : poly s t k = 0) (hd : grad s t k = 0)
    (hy : y = mix s t k) (e a b m n α β : ℝ) :
    (∀ x, 0 ≤ modePerformance s l (family s l t k y e a b m n α β) x) ↔
      a = 0 ∧ b = 0 ∧ m = 0 ∧ n = 0 ∧ compressed s t k y e α β := by
  have hpos : 0 < 16*(l*s)^2/15 := by positivity
  rw [← kernel hs]
  constructor
  · intro h X Y R Z
    have hh := h ![X,Y,t*Y+Z,y*X+R]
    rwa [form hs hl hk hden hf hd hy,mul_nonneg_iff_of_pos_left hpos] at hh
  intro h x
  have hx : ![x 0,x 1,t*x 1+(x 2-t*x 1),y*x 0+(x 3-y*x 0)] = x := by
    funext i
    fin_cases i <;> simp [Matrix.cons_val]
  rw [← hx,form hs hl hk hden hf hd hy]
  exact mul_nonneg hpos.le (h _ _ _ _)

theorem storage_iff (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l)
    (hq : 0 < 1-s*t) (hp : quartic s t g = 0) (hd : slope s t g = 0)
    (hk : k = 2/(7*g)) (hy : y = mix s t k) (e α β : ℝ) :
    (∀ x, 0 ≤ modePerformance s l (storage s l t k y e α β) x) ↔
      compressed s t k y e α β := by
  have hg' : 0 < g := hg.symm ▸ scale_pos hs hl
  have hden : 0 < den s t k := by
    rw [hk,den]
    have : 0 < 2-s*t := by linarith
    positivity
  have h : poly s t k = 0 ∧ grad s t k = 0 := hk.symm ▸ root hg' hp hd
  rw [storage,family_test hs hl (hg ▸ hk) hden h.1 h.2 hy]
  simp

theorem identify (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l)
    (hq : 0 < 1-s*t) (hp : quartic s t g = 0) (hd : slope s t g = 0)
    (hk : k = 2/(7*g)) (hy : y = mix s t k)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hsym : U.IsSymm)
    (h : ∀ x, 0 ≤ modePerformance s l U x) :
    U = storage s l t k y (U 2 3/unit s l) ((U 3 3-6/5)/unit s l) ((U 2 2-6/5)/unit s l) := by
  have hg' : 0 < g := hg.symm ▸ scale_pos hs hl
  have hden : 0 < den s t k := by
    rw [hk,den]
    have : 0 < 2-s*t := by linarith
    positivity
  have hr : poly s t k = 0 ∧ grad s t k = 0 := hk.symm ▸ root hg' hp hd
  have hf := FirstMode.feasible_iff.mpr (Recovery.project hsym h)
  have hv : valid s k (U 0 1/unit s l) (U 0 2/unit s l) (U 1 3/unit s l) (U 2 3/unit s l) := by
    rw [hk,← unscale hs hl hg]
    simpa only [mul_div_cancel₀ _ (unit_pos hs hl).ne'] using hf
  subst k
  obtain ⟨hu,hp',hw⟩ := line hs hg' hq hp hy hv
  obtain ⟨a,b,m,n,he⟩ := represent hs hl hsym rfl rfl rfl hu hp' hw
  have hh := h
  rw [he,family_test hs hl (hg ▸ rfl) hden hr.1 hr.2 hy] at hh
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := hh
  exact he

end Contact

open Contact

theorem contact_full {s l t g : ℝ} (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l)
    (hq : 0 < 1-s*t) (hp : quartic s t g = 0) (hd : slope s t g = 0)
    (U : Matrix (Fin 4) (Fin 4) ℝ) :
    let k := 2/(7*g)
    let y := mix s t k
    (U.IsSymm ∧ ∀ x, 0 ≤ modePerformance s l U x) ↔
      ∃ e α β, U = storage s l t k y e α β ∧ compressed s t k y e α β := by
  intro k y
  constructor
  · rintro ⟨hsym,h⟩
    have he := identify hs hl hg hq hp hd rfl rfl hsym h
    refine ⟨_,_,_,he,(storage_iff hs hl hg hq hp hd rfl rfl _ _ _).mp ?_⟩
    rwa [← he]
  rintro ⟨e,α,β,rfl,h⟩
  exact ⟨storage_symmetric _ _ _ _ _ _ _ _,(storage_iff hs hl hg hq hp hd rfl rfl _ _ _).mpr h⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
