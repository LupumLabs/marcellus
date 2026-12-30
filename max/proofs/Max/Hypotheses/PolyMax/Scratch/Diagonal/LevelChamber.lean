import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelStable

/-! # Keeping every signing on one open chamber of parameters

For fixed nonzero target, signs and labeling, a similarity transports the
complete regular arrays of all 2^n signings at once. A maximizing sample at
one signing can be realized while every other signing is globally regular
at the same target. All these counts then persist on a common neighborhood.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelChamber

open Electrostatics LevelBranch LevelGeneric LevelMean LevelMove LevelPeak LevelRecord
open Level (Sample)
open Sheet (Signs charges polarity polarity_ne)
open Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c d : Space}
  {z : Fin m → Space} {a b : ℝ}

def original (n : ℕ) : Signs n := fun _ => true

theorem base (q : Fin n → ℝ) : charges q (original n) = q := by
  funext i
  simp [charges,original,polarity]

theorem covariant (e : Space ≃ₗᵢ[ℝ] Space) (ha : 0 < a) (hb : b ≠ 0)
    (s : Exact p q c z) :
    Exact (shift e a ∘ p) (b • q) (shift e (b/a^2) c) (shift e a ∘ z) := by
  have inj := (shift_bij e ha.ne').1
  refine ⟨⟨inj.comp s.inj,fun j => move e ha hb (s.reg j)⟩,?_⟩
  intro y off val
  obtain ⟨x,rfl⟩ := (shift_bij e ha.ne').2 y
  have away (i) : x ≠ p i := fun eq => off i (congrArg (shift e a) eq)
  rw [transform e ha] at val
  have hit := (shift_bij e (div_ne_zero hb (pow_ne_zero _ ha.ne'))).1 val
  obtain ⟨j,rfl⟩ := s.all x away hit
  exact ⟨j,rfl⟩

theorem simultaneous (hp : Function.Injective p) (hc : c ≠ 0) (good : All p q c)
    (e : Space ≃ₗᵢ[ℝ] Space) (ha : 0 < a) (hb : b ≠ 0) :
    All (shift e a ∘ p) (b • q) (shift e (b/a^2) c) ∧
    ∀ s, count (shift e a ∘ p) (b • q) (shift e (b/a^2) c) s = count p q c s := by
  suffices ∀ s, Good (shift e a ∘ p) (charges (b • q) s) (shift e (b/a^2) c) ∧
      count (shift e a ∘ p) (b • q) (shift e (b/a^2) c) s = count p q c s from
    ⟨fun s => (this s).1,fun s => (this s).2⟩
  intro s
  obtain ⟨z,h⟩ := arrays hp hc good s
  have scale : charges (b • q) s = b • charges q s := by
    funext i
    simp [charges,mul_left_comm]
  unfold count
  rw [scale]
  exact LevelStable.total (covariant e ha hb h)

theorem stable (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (hc : c ≠ 0)
    (good : All p q c) :
    ∀ᶠ t in 𝓝 (p,q,c), All t.1 t.2.1 t.2.2 ∧
      ∀ s, count t.1 t.2.1 t.2.2 s = count p q c s := by
  have near (s : Signs n) : ∀ᶠ t in 𝓝 (p,q,c),
      Good t.1 (charges t.2.1 s) t.2.2 ∧ count t.1 t.2.1 t.2.2 s = count p q c s := by
    let f (t : Param (Fin n)) := (t.1,charges t.2.1 s,t.2.2)
    have ct : ContinuousAt f (p,q,c) := by unfold f charges; fun_prop
    obtain ⟨z,h⟩ := arrays hp hc good s
    have live (i) : charges q s i ≠ 0 := mul_ne_zero (polarity_ne _) (hq i)
    obtain ⟨g,_,_,keep⟩ := LevelStable.persist hc hp live h
    filter_upwards [ct.eventually keep] with t ht
    exact LevelStable.total ht.2.2.2.1
  filter_upwards [eventually_all.mpr near] with t h
  exact ⟨fun s => (h s).1,fun s => (h s).2⟩

structure Peak (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) : Prop where
  inj : Function.Injective p
  active : ∀ i, q i ≠ 0
  live : c ≠ 0
  good : All p q c
  record : count p q c (original n) = maximum c n

theorem nearby (hn : 0 < n) (hc : c ≠ 0) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) (eq : m = maximum c n) :
    ∃ᶠ d in 𝓝 c, Peak p q d := by
  obtain ⟨g,_,_,near⟩ := chamber hn hc hp hq s eq
  have ct : Tendsto (fun d => (p,q,d)) (𝓝 c) (𝓝 (p,q,c)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  apply ((cube_dense p q c).and_eventually (ct.eventually near)).mono
  rintro d ⟨all,_,_,live,hit,_⟩
  refine ⟨hp,hq,live,all,?_⟩
  rw [count,base]
  exact (LevelStable.total hit).2.trans (eq.trans (any_target hc live n))

theorem rotate (h : Peak p q c) (hd : d ≠ 0) :
    ∃ (r : Fin n → Space) (w : Fin n → ℝ), Peak r w d ∧
      (∀ i, 0 < q i * w i) ∧ ∀ s, count r w d s = count p q c s := by
  let b := ‖d‖ / ‖c‖
  have hb := div_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr h.live)
  have hn : ‖b • c‖ = ‖d‖ := by
    rw [norm_smul,Real.norm_of_nonneg hb.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h.live)]
  let e := Submodule.reflection (ℝ ∙ (b • c - d))ᗮ
  have same : shift e (b/1^2) c = d := by
    simpa [e,shift,map_smul] using Submodule.reflection_sub hn
  have move := simultaneous h.inj h.live h.good e zero_lt_one hb.ne'
  rw [same] at move
  refine ⟨shift e 1 ∘ p,b • q,⟨(shift_bij e one_ne_zero).1.comp h.inj,
    fun i => mul_ne_zero hb.ne' (h.active i),hd,move.1,?_⟩,?_,move.2⟩
  · exact (move.2 _).trans (h.record.trans (any_target h.live hd n))
  intro i
  change 0 < q i * (b * q i)
  rw [mul_left_comm]
  exact mul_pos hb (mul_self_pos.mpr (h.active i))

theorem realize (hn : 0 < n) (hc : c ≠ 0) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ), Peak p q c := by
  obtain ⟨a,b,z,ha,hb,s⟩ := LevelRecord.attain hn hc
  obtain ⟨d,h⟩ := (nearby hn hc ha hb s rfl).exists
  obtain ⟨r,w,h',_⟩ := rotate h hc
  exact ⟨r,w,h'⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelChamber
