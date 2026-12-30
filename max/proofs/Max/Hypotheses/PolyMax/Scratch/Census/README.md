# Census: crests of two negative charges among m positive ones

Fifteenth session, 19 December 2026. A crest is an equilibrium of V = Σ q_k / |x − p_k| in R³
with W = Σ q_k / r_k³ ≤ 0 and exactly two negative Hessian eigenvalues. The inquiry asks how many
crests two negative charges among m positive ones can carry. The records found carry 2m − 1
crests for m = 2 to 7, and no search found more. Everything here is Lean `Float` output, so it
is evidence and proves nothing.

## Files

- `Census.lean`: a blind recount of the equilibria and crests of one configuration, written from
  scratch with no code from the agents below. Its docstring gives the arguments
  `FILE [CFG-LINE-INDEX] [STARTS] [SEED]`, the start strategy and the compile recipe. With 20,000
  to 30,000 starts it recounted 5, 7, 7, 9 and 9 crests with W < 0 strictly on
  `Climb/records/m3g5.txt`, `Climb/records/m4g7b.txt`,
  `Gadget/records/gadD_m4.txt.tilt1e-5.s1.txt`, `Climb/records/m5g9b.txt` and
  `Gadget/records/gadD_m5.txt.tilt1e-5.s1.txt`. Its smoke run
  `census Max/Hypotheses/PolyMax/Scratch/Census/Gadget/records/gadD_m2.txt 0 3000 1`, from
  `proofs/`, prints a `SUMMARY` with 9 equilibria and 2 crests with W < 0 strictly.

One subdirectory per search agent and its adversarial verifier. Each has its own `README.md`
that maps every claim of the two reports to a program, its records and its command.

| Directory | Agent, verifier | What it holds |
| --- | --- | --- |
| `Climb/` | `max.qJM8pI2z`, `max.260RWj9J` | climbs to 2m − 1 crests for m ≤ 5, flat and tilted |
| `Gadget/` | `max.Img9lYq6`, `max.2K3fI9am` | the bump gadget, which adds two crests; m ≤ 7 |
| `Lift/` | `max.CY2zHJmO`, `max.z9TSe7i9` | chains of lifts from the m = 2 record: m + 1 crests |
| `Random/` | `max.aXFdQyOI`, `max.1at52sOr` | a random census of nearly flat configurations |

The agent and verifier names are the external scratch directories
`/Volumes/helio-clytie/scratch/max/tmp/max.*` where the work ran; the reports cite paths there.

## Corrections from the verifiers

- `Gadget/`: the claim that the tilted records keep their crests under any small tilt is wrong.
  With the verifier's own tilts of 10⁻⁵ of the diameter, some seeds lose crests for m = 5 to 7.
  The tilted record files themselves are valid. See `Gadget/README.md`.
- `Lift/`: the window in the small charge where the m = 2 record keeps three crests is about
  1.5% wide in general position, and the report's 3% holds only for the flat record. See
  `Lift/README.md`.
