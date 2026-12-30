import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Cancellation
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Ceiling
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Graph
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Margin
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Permanent
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Sharp

/-! # Complex moments and sign cancellation

`Form.independent` fixes the trace of a balanced quotient across maximal
simple fibers. `permanent` and `cycle_total` compute specific traces.
`cycle_bound` isolates the negative contribution. `unbounded` shows
why controlling that term directly fails even at fixed sites.
`graph_sum` extends the path trace to linear forms in the spatial graph.
`path_margin` turns linear inequalities on one fiber into a count.
`PathTest.ceiling` limits adaptive amplification on the dominant family.
`PathTest.sharp` attains its limiting value under real-position positivity.
-/
