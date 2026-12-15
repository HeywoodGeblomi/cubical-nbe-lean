# cubical-nbe-lean

A CCHM cubical type theory kernel with normalization by evaluation (NbE) and a bidirectional checker,
written in Lean 4.35.0 with **zero dependencies** (no Mathlib, no Batteries). Layer 4 builds the
"Superset–Subset" development on hProp (`hProp ℓ : U (ℓ+1)`, `Subset`, `Emb`, `subtypePath`, `propExt`)
on top of the kernel.

```
lake build                      # builds the Cubical library and the test executable
lake exe tests                  # the §2.4 verification matrix (≈6 s); log in test_output.txt
lake env lean Axioms.lean       # #print axioms for the kernel entry points; log in axioms_output.txt
```

Status: **97/97 checks pass** (78 before the regularity section) (`test_output.txt`): the six §2.4 tests, the Layer 4 definitions, the negative
tests, and structural tests for the transp/hcomp/Glue rules (including Glue transport where the face at
`i = 1` is not ⊤).

## Layout

| File | Contents |
|---|---|
| `Cubical/Syntax.lean` | de Bruijn terms and dimensions, levels in `Val`, faces in DNF, one unified `Clos` |
| `Cubical/Face.lean` | De Morgan interval equality (4-element algebra), face DNF, `forallDim` (DNF and CNF versions) |
| `Cubical/Builder.lean` | HOAS builders and the Kan-operation templates |
| `Cubical/Eval.lean` | `eval`, dimension action `act`, transp / hcomp / Glue rules |
| `Cubical/Readback.lean` | `conv` (type-directed η, splits over the context face), `quote`, printer |
| `Cubical/Check.lean` | bidirectional `check` / `infer` |
| `Cubical/Layer4.lean` | Path … `ua`, `idEquiv`, `isoToIsEquiv`, `notEquiv`, `hProp`, `subtypePath`, `propExt` |
| `Kernel2.lean` | entry point (imports everything, documents the layout) |
| `Tests.lean` | the §2.4 matrix plus negative and structural tests |
| `Axioms.lean` | `#print axioms` for `check`, `infer`, `conv`, `quote`, `eval`, `act`, … |
| `AC.lean` | standalone §2.1 code: surjection splitting ⟺ choice (not part of the Lake build; `lake env lean AC.lean`) |
| `Kernel2_v0_types.lean` | the original §2.2 data types after fixing their compile errors (reference only, not built) |

The unmodified §2.2 types do not compile (`DimSubst` precedes `Dim`, and one-line `structure … where a; b; c`
fields do not parse), so they are not included; `Kernel2_v0_types.lean` is the minimal fix of them.

## Trust boundary

**This is an executable prototype, not a verified kernel.**

* **46 functions are `partial`** (13 in `Readback.lean`, 30 in `Eval.lean`, 3 in `Check.lean`;
  counted with `rg '^\s*(private )?partial (def|instance|abbrev)' Cubical`). `partial` makes `eval`, `act`,
  `conv`, `quote`, `check` and `infer` opaque to Lean's kernel: Lean accepts them as inhabited constants but
  cannot unfold them.
* Consequently **`#print axioms` certifies neither termination nor metatheoretic soundness.** It only shows that
  no *extra axioms* are used. `axioms_output.txt`: the entry points depend on no axioms, except `Dim.eqv`, which
  uses `[propext]`.
* There is no `sorry`, `admit` or `native_decide` anywhere (`rg 'sorry|admit|native_decide'` finds nothing).
* Termination (normalization), subject reduction and canonicity are **not proved**. Trust in the kernel rests
  on the test suite and on the rules following CCHM (arXiv:1611.02108) and the Glue/univalence formulation
  of arXiv:1802.01170. Converting to fuel or well-founded recursion is deliberately not done: it would only
  matter if formal metatheory were a goal.

### Deliberate design choice: no empty-system `hcomp` rule

There is **no rule `hcomp A [] u ↦ u`**, on purpose. It does not hold uniformly in CCHM: the `hfill` used for Σ-types
introduces an `(i = 0)` wall even when the outer system is empty, and reducing empty `hcomp` universally
breaks coherence with Σ and with Glue. This is why Test 6's normal form (`transp (i. fst (propExt f g @ i)) ⊥ p`)
keeps two empty hcomp nodes: `hcomp Q.1 [] (hcomp Q.1 [] (transp (_. Q.1) ⊥ (f p)))`.

### Regularity: what the kernel does (tests in `Tests.lean`, section "Regularity tests")

* **φ = ⊤: definitional** (`evalTransp` returns `a0` when the face is ⊤). Checked on a syntactically constant
  neutral line `transp (_. A) ⊤ a ≡ a`, on a line constant only *after evaluation*
  `i ↦ (λ_. A) (p @ i)` (the β-redex vanishes in NbE, so the constancy check passes), on a Π line, and on a Glue line.
* **φ = ⊥: no regularity, by design (CCHM).** On a constant neutral line `transp (_. A) ⊥ a` stays a stuck
  `Neu.transp` and is *not* conv to `a`; the same stuck neutral is reached from the non-syntactically-constant line.
  On a constant Π line the structural rule fires (`λx. transp A ⊥ (f (transp A ⊥ x))`), again not conv to `f`.
  These are recorded as expected-behaviour tests (marked `[no regularity, by design (CCHM)]`), not failures.
  (Lines whose *evaluated* form is `U` or `Bool` do reduce to `a0`; that is a computation rule, not regularity.)
* **Glue line whose face becomes ⊥ for all i under substitution** (`i ↦ Glue A [(j=0) ↦ (T,e)]`, `j ↦ 1`):
  transport-then-substitute gives `hcomp A [] (hcomp A [] (transp (_. A) ⊥ (e.1 t)))`; substitute-then-transport
  gives `transp (_. A) ⊥ (e.1 t)`. They are **not** conv, and differ exactly by two empty `hcomp`s
  (consequence of the missing empty-hcomp rule above); both facts are tested as `[known limitation]`.

### Known limits

* `hcompU` is a **type former only** (`hcomp (U ℓ) [φ ↦ k. E] A`, Cubical-Agda style). There is no `hcompU`
  introduction or elimination, and **transport along an `hcompU` line stays stuck** (a `Neu.transp`); this is
  tested as a known limitation. Sufficient for `subtypePath` and `propExt`, not for full Kan completeness of
  the universe.
* Glue is checked less than the other Kan operations: transport is tested on the cases in `Tests.lean`
  (`ua`, line constant in `i`, and a line whose face depends on `i` and on a free `j`), not exhaustively.
* `boolElim` does not push through stuck `Bool` hcomps. No regularity.
* Termination of `eval`/`conv`/`check` is not proved (see above).
* Substitution edge case: if a Glue line's face becomes ⊥ for all `i` under a dimension substitution (e.g. the line `i ↦ Glue A [(j=0) ↦ (T, e)]` under `j ↦ 1`), transporting first yields `hcomp A [] (transp (i. A) ψ a0)` once `glue []` reduces, whereas substituting first yields `transp (i. A) ψ a0`. The two differ by an unreduced empty `hcomp A [] (…)`; this is expected, because the empty-hcomp rule is deliberately omitted (see above).

### Accepted deviations from the spec

1. **`ann` terms** (type annotations): inlined definitions create β-redexes that a bidirectional checker cannot
   infer; `ann` plus let-style rules fix this.
2. **Typed neutrals**: `Neu.var` carries its type so path endpoints of neutrals can be recovered.
3. **`Neu.hcomp` holds a `Val` type** (not a `Neu`), needed for `Bool` and `hcompU`.
4. **`(i : I) → A` is encoded as `Path U`**: valid for Layer 4, where the endpoints are known; it only restricts
   unanchored interval families.
5. **Fixed universe levels** (0, or 1 where needed), with no cumulativity (Π/Σ land in `U (max ℓA ℓB)`).
6. **`Bool`** is a primitive type (needed for the `notEquiv` / `ua not` tests), and systems are split per DNF conjunct.
7. An extra Glue check that overlapping faces agree.

## Changelog note

`evalGlueTy`, `evalGlue` and `evalUnglue` now reduce an empty system (`Glue A [] ≡ A`, `glue [] a ≡ a`,
`unglue [] u ≡ u`). Before, `act` of a Glue type or element along `j ↦ 1` (face becomes ⊥) left an unreduced
`Glue A []`, so dimension substitution did not commute with evaluation (found by the Glue-transport test).
