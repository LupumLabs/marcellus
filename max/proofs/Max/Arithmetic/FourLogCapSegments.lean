import Max.Arithmetic.FourLogFareyProgression
import Max.Arithmetic.FareyIntervals
import Max.Arithmetic.FourLogCapEnvelope

/-!. Reindex the feasible intervals of one signed line as finite runs. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogReplay FourLogWordCuts FourLogCapIntervals

set_option autoImplicit false

variable {l : Line}

/-- Shift the first feasible index to zero. The denominator step and the
absolute determinant are unchanged. -/
private def Progression.segment (g : Progression l) (z : ℤ × ℤ) {N : ℕ}
    (ok : (l.eval z.1).Bounded N) : Run where
  p := g.p
  a := g.a
  r := g.r + z.1 * g.p
  e := g.e + z.1 * g.a
  sibling := g.sibling
  last := (z.2 - z.1).toNat
  step := g.step
  base := by
    have h := ((g.bounded N z.1).mp ok).1
    have := g.step
    split at h <;> omega
  prev := by
    intro hs
    simpa [hs] using ((g.bounded N z.1).mp ok).1
  unit := by
    convert g.unit using 2
    ring

private lemma Progression.range (g : Progression l) (N : ℕ) (k : ℤ)
    (hk : (l.eval k).Bounded N) :
    -g.e / g.a ≤ k ∧ k ≤ (N - g.e) / g.a := by
  obtain ⟨lo, _, hi⟩ := (g.bounded N k).mp hk
  have := g.step
  refine ⟨le_of_lt ((Int.ediv_lt_iff_lt_mul g.step).mpr ?_),
    (Int.le_ediv_iff_mul_le g.step).mpr (by omega)⟩
  split at lo <;> omega

/-- The same runs work at every cap and budget. Only the prefix of each
run that satisfies the new cap is available. -/
theorem Progression.segments (g : Progression l) (hl : l.Unimodular)
    (c m : Vector4) (h : Fin 4 → ℕ) (N : ℕ) (r : Lift) :
    ∃ xs : List Run, xs.length ≤ 136 ∧ ∀ E J : ℕ,
      (∃ t, l.Admissible c m h (min E N) r t ∧ t.product h ≤ J) ↔
      ∃ f ∈ xs, ∃ A ≤ J, Available f c m h E A := by
  let w := l.motion c m r
  let P := fun k => (l.eval k).Bounded N ∧ Ready h ((l.eval k).terms c m r)
  have move (k) (hk : P k) (out : k ∉ l.capCuts N ++ w.edges h)
      (j) (near : j = k - 1 ∨ j = k + 1) : P j := by
    rw [List.mem_append, not_or] at out
    refine ⟨Line.bounded_inside hk.1 out.1 near, ?_⟩
    rw [← l.eval_motion]
    exact Motion.ready_inside (Line.fixed hl c m r) (by rw [l.eval_motion]; exact hk.2) out.2 near
  obtain ⟨zs, len, nonempty, cover⟩ := intervals (P := P)
    ⟨_, _, fun k hk => g.range N k hk.1⟩
    (fun k hk out => ⟨move k hk out _ (.inl rfl), move k hk out _ (.inr rfl)⟩)
  let f := fun z : {z // z ∈ zs} => g.segment z.val
    ((cover z.val.1).mpr ⟨_, z.property, le_rfl, nonempty _ z.property⟩).1
  refine ⟨zs.attach.map f, ?_, ?_⟩
  · rw [List.length_map, List.length_attach]
    rw [List.length_append] at len
    exact len.trans (Nat.add_le_add (l.capCuts_length N) (w.edges_length h))
  intro E J
  have atIndex (z : {z // z ∈ zs}) (i : ℕ) (hi : i ≤ (f z).last) :
      let k := z.val.1 + i
      Ready h ((l.eval k).terms c m r) ∧
        ((l.eval k).Bounded (min E N) ↔ (f z).a ≤ E ∧ (f z).den i ≤ E) ∧
        ((l.eval k).terms c m r).product h = (f z).price c m h i := by
    change i ≤ (z.val.2 - z.val.1).toNat at hi
    have := nonempty _ z.property
    have ok := (cover (z.val.1 + i)).mpr ⟨_, z.property, by omega, by omega⟩
    refine ⟨ok.2, ?_, ?_⟩
    · have hN := (g.bounded N _).mp ok.1
      rw [g.bounded]
      simp only [f, segment, Run.den, add_mul, ← add_assoc] at hN ⊢
      omega
    · rw [g.price]
      simp only [f, segment, Run.price, Run.num, Run.den, add_mul, ← add_assoc]
  constructor
  · rintro ⟨_, ⟨k, hb, hr, rfl⟩, hj⟩
    have hN : (l.eval k).Bounded N := by unfold Node.Bounded at hb ⊢; omega
    obtain ⟨z, hz, hlo, hhi⟩ := (cover k).mp ⟨hN, hr⟩
    let u : {z // z ∈ zs} := ⟨z, hz⟩
    let i := (k - z.1).toNat
    have hi : i ≤ (f u).last := by
      change (k - z.1).toNat ≤ (z.2 - z.1).toNat
      omega
    obtain ⟨_, gate, price⟩ := atIndex u i hi
    rw [show u.val.1 + (i : ℤ) = k by dsimp [u, i]; omega] at gate price
    exact ⟨f u, List.mem_map_of_mem (List.mem_attach zs u), _, hj, (gate.mp hb).1, i, hi,
      (gate.mp hb).2, price.symm⟩
  · rintro ⟨v, hv, _, hj, hs, i, hi, hd, rfl⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hr, gate, price⟩ := atIndex z i hi
    exact ⟨_, ⟨_, gate.mpr ⟨hs, hd⟩, hr, rfl⟩, price.trans_le hj⟩

end Max.Arithmetic.Farey
