import Cubical.Syntax
import Cubical.Face
import Cubical.Builder
import Cubical.Eval
import Cubical.Readback
import Cubical.Check
import Cubical.Layer4
import Cubical.Layer5
import Cubical.Shulman
/-!
# Kernel2 — entry point of the CCHM cubical NbE kernel (Lean 4.35, no dependencies)

Layout (build with `lake build`, run the §2.4 tests with `lake exe tests`):
* `Cubical/Syntax.lean`   Layer 1: `DimTm`/`FaceTm`/`Tm` (de Bruijn indices), `Dim` (levels),
                          `Conj`/`FNF` faces, unified `Clos`, `Val`, `Neu`.
* `Cubical/Face.lean`     De Morgan interval (equality via M4), face DNF, `forallDim` (DNF and CNF).
* `Cubical/Builder.lean`  HOAS term builders and the Kan-operation templates.
* `Cubical/Eval.lean`     Layer 2a: `eval`, `act` (actDim), transp/hcomp/Glue rules.
* `Cubical/Readback.lean` Layer 2b: `conv` (type-directed η), `quote`, `Ctx`, printer.
* `Cubical/Check.lean`    Layer 3: bidirectional `check`/`infer`.
* `Cubical/Layer4.lean`   Layer 4: Path … propExt, idEquiv, isoToIsEquiv, notEquiv.
* `Cubical/Layer5.lean`   Layer 5b: dictionary-witnessed sections (WSec, BothWays, cheddar–Panama), Thm 3.2.2.
* `Cubical/Shulman.lean`  Layer 5a: Shulman's Thm 3.7 (via Hedberg `isSet Bool`) and Example 4.1; Nat/sum/HIT parts out of scope.
* `Tests.lean`            §2.4 verification matrix + negative tests (`lake exe tests`).
* `Axioms.lean`           `#print axioms` for the kernel entry points.
* `Kernel2_v0_types.lean` the original §2.2 data types (kept for reference, not built).
-/
