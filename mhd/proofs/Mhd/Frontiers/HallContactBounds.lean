import Mhd.Frontiers.HallContrastThreshold

/-!
# Rational bounds for the weak affine contact

At a rational contrast just below the threshold, five quadratic-form tests
cut out a small simplex in the four design variables. The two nearby tests
of the fast right block bound the direction left open by four single tests.
A strict witness and interpolation put every critical design in this simplex.
-/

namespace Mhd.HallContrast
noncomputable section

private def probe : ℝ :=
  0.5256315104183974283103676867426884516269371525094460181065045767213667077206147238

private theorem probe_lt : probe < critical := by
  apply (strict_iff_lt_critical (by norm_num [probe])).mp
  refine ⟨⟨
    0.257609673516238740333287881459936799344297365318508027466762587076774946593613202196688,
    -0.336812054441078205427379975787740787367609605882164805275023240840988658717912985582167,
    0.508114499744103711909817471279449378112500220646811215244059620606250730165390089824440,
    0.342770855577682376995707514475604161002579252353178670892945321193727313131301492424938⟩, ?_⟩
  norm_num [Strict, Block.Strict, left, right, Block.penalize, ratio, probe]

private theorem probe_tests {p : Design} {c : ℝ} (h : Weak p c 0) :
    0 ≤ (left p 1 0).eval 1 (-0.338877714689209595693969694162285758509340417) ∧
    0 ≤ (right p 1 0).eval 1 (-0.357424513471331332545113476266305638157560088) ∧
    0 ≤ (left p (ratio c) 0).eval 1 6.373275748183501911583283641434685537597443281 ∧
    0 ≤ (right p (ratio c) 0).eval 1 5.955923352442322669327698972053561579594837216 ∧
    0 ≤ (right p (ratio c) 0).eval 1 5.955923352442322669327698972053561579614837216 :=
  ⟨h.1 _ _, h.2.1 _ _, h.2.2.1 _ _, h.2.2.2 _ _, h.2.2.2 _ _⟩

/-- The same tests are incompatible at the upper endpoint. -/
theorem critical_bounds :
    0.525631510418397428310367686742688451626 < critical ∧
    critical < 0.525631510418397428310367686742688451627 := by
  refine ⟨lt_trans (by norm_num [probe]) probe_lt, lt_of_not_ge ?_⟩
  intro hc
  obtain ⟨p, h⟩ := (weak_iff_le_critical (by norm_num)).mpr hc
  obtain ⟨a, b, d, e, f⟩ := probe_tests h
  norm_num [left, right, Block.eval, Block.penalize, ratio] at a b d e f
  linarith only [a, b, d, e, f]

/-- Each design coordinate at the critical contrast is confined to a
rational interval of width 10⁻³⁹. -/
theorem contact_bounds {p : Design} (hp : Weak p critical 0) :
    0.257609673516238740333287881459936799344 ≤ p.X ∧
    p.X ≤ 0.257609673516238740333287881459936799345 ∧
    -0.336812054441078205427379975787740787368 ≤ p.Y ∧
    p.Y ≤ -0.336812054441078205427379975787740787367 ∧
    0.508114499744103711909817471279449378112 ≤ p.Z ∧
    p.Z ≤ 0.508114499744103711909817471279449378113 ∧
    0.342770855577682376995707514475604161002 ≤ p.L ∧
    p.L ≤ 0.342770855577682376995707514475604161003 := by
  obtain ⟨a, b, d, e, f⟩ := probe_tests (hp.interpolate (by norm_num [probe]) probe_lt.le)
  norm_num [left, right, Block.eval, Block.penalize, ratio, probe] at a b d e f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith only [a, b, d, e, f]

end
end Mhd.HallContrast
