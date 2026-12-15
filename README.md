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

Status: **170/170 checks pass** (`test_output.txt`): the six §2.4 tests, the Layer 4 definitions, the negative
tests, structural tests for the transp/hcomp/Glue rules (including Glue transport where the face at
`i = 1` is not ⊤), 48 Layer 5a tests for Shulman's idempotents paper and 44 Layer 5b tests for the
dictionary-witnessed sections (both below).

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
| `Cubical/Shulman.lean` | Layer 5a: Hedberg (`isSet Bool`, `isSet (Bool × Bool)`), Shulman's Thm 3.7 as a closed generic term, Example 4.1 |
| `Cubical/Layer5.lean` | Layer 5b: dictionary-witnessed sections (`WSec`, `BothWays`, cheddar–Panama), HoTT Book Thm 3.2.2; imports `Cubical.Shulman` for the shared builders `app3`, `senseB`, `uaNotB` |
| `Kernel2.lean` | entry point (imports everything, documents the layout) |
| `Tests.lean` | the §2.4 matrix plus negative and structural tests |
| `Axioms.lean` | `#print axioms` for `check`, `infer`, `conv`, `quote`, `eval`, `act`, … |
| `AC.lean` | standalone §2.1 code: surjection splitting ⟺ choice (not part of the Lake build; `lake env lean AC.lean`) |
| `Kernel2_v0_types.lean` | the original §2.2 data types after fixing their compile errors (reference only, not built) |

The unmodified §2.2 types do not compile (`DimSubst` precedes `Dim`, and one-line `structure … where a; b; c`
fields do not parse), so they are not included; `Kernel2_v0_types.lean` is the minimal fix of them.

## Layer 5a: Shulman, "Idempotents in intensional type theory" (arXiv:1507.03634)

Tests in `Tests.lean` (sections "Layer 5: Shulman", "Thm 3.7", "Example 4.1") and definitions in `Cubical/Shulman.lean`:

* **Thm 3.7** as one closed term `thm37_tm : (X : U0) → isSet X → (f : X → X) → (f (f x) = f x) → Splitting f`,
  where a splitting is `Σ (A : U0) (s : A → X) (r : X → A) (H : r (s a) = a), s (r x) = f x`, with
  `A = Σ x. f x = x`. Instance: `snap (w, b) = (w, tt)` on `Bool × Bool`, using `isSet (Bool × Bool)`,
  proved in the kernel by Hedberg's argument (collapsible, constant endofunctions on paths; the absurd cases
  by transport along a `Bool → U1` family). Checked: the idempotence witness, `H` and `K` for free arguments,
  and on closed points `r (s a) ≡ a` for both canonical fixed points and `s (r x) ≡ snap x` for all four points.
* **Example 4.1**: `f _ = Bool` on `U0` with `I _ = ua not`. The witness typechecks, `ap_f (I x)` normalizes to
  `refl` while `I (f x) = ua not`, transport along them gives `tt` versus `ff`, the coherence `J` is accepted for
  the witness `refl` and rejected for `ua not`, and `f` still splits through the contractible `Σ b. Path Bool tt b`.
* Negative tests: a wrong `K`, a wrong `r`, a wrong `H`, a non-idempotent `f`, a wrong `isSet` argument, a wrong
  Hedberg collapse, a wrong `J`, and a wrong splitting of `f`.
* **Out of scope** (the kernel has no ℕ, no sums and no HITs): Lemma 5.2 / Thm 5.3 (sequential limit, needs ℕ),
  Lemma 4.3 (`C ≃ C + C`), Thm 4.6 (`BAut(C)`, needs ℕ, sums and truncation), Cor 4.7 (a metatheorem). Not tested.
  A kernel rejection of `J` is not a proof that `J` is uninhabited; that is Shulman's argument (and the Agda port's
  `I-incoh-not-quasi`), and the tests only exhibit the transport that makes it work.
* Thm 3.7 does not apply to Example 4.1: `U0` is not a set.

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

## Layer 5b: dictionary-witnessed sections

`Cubical/Layer5.lean` adds definitions only (no new primitive). It imports `Cubical.Shulman` for the builders both
files need (`app3`, `senseB`, `uaNotB`); its `⊤` encoding is named `topB` (it was `unitB`) because
`Cubical/Shulman.lean` already uses `unitB` for the contractible singleton `Σ b. Path Bool tt b`. Tests are the
section "Layer 5: dictionary-witnessed sections (cheddar–Panama)" in `Tests.lean`.

* Encodings: `⊤ := Path Bool tt tt`, `⊥ := Path Bool tt ff` (ex falso by transport along
  `i. if e@i then ⊤ else C`), `Sense := Bool × Bool` (spelling, sense tag),
  `Spelling := Bool`, `f = fst`, `Fib f w := Σ (s : Sense), Path Spelling (f s) w`.
* Dictionary `B : Spelling → Sense → Sense → U0` (links as data): cheddar cheese⇄village,
  panama hat→country only.
* `WSec f B w := Σ (z : Fib f w) (z0 : Fib f w), B w (fst z0) (fst z)`;
  `Linked σ := Π z, B w (fst z) (fst (σ z))`;
  `BothWays := Σ (e : Equiv Fib Fib) (τ : Fib → Fib), Linked (fst e) × Linked τ × (τ∘σ ~ id)`;
  `BackedRetr` (link-or-stay idempotent).
* Cheddar: `Fib cheddar ≃ Bool` (hcomp-free); switch = `notEquiv` transported along
  `ua (Fib ≃ Bool)`; `BothWays` certificate; `cheddarPath = ua switch`; transport sends
  cheese ↦ village by NbE; theorem `cheddarPath ≢ refl`.
* Panama: backed retraction onto country; theorems `¬ Linked σ` for every σ,
  `¬ BothWays`, `¬ isEquiv e`, hat not choosable; negative controls rejected.
* HoTT Book Thm 3.2.2 `¬ ((A : U0) → ¬¬A → A)` checks.

Cost notes: the cubical `isoToIsEquiv` over `Fib` (a Σ with a path component) checks
but takes ≈ 270–290 s, so the main development avoids it; `cheddarBW` checks in ≈ 40 s;
the general `noInvariant` term (over all `c : Fib cheddar`) is defined but not run
(several minutes); the suite checks the canonical-point form `qPt` instead. A negative
control comparing `refl` against `cheddarPath` was dropped because building its error
message quotes a very large Glue normal form.

`Check.guard` now takes its message as a `Thunk String`, so error strings (which quote
endpoints) are built only on failure. This changes no accept/reject decision.

## Changelog note

`evalGlueTy`, `evalGlue` and `evalUnglue` now reduce an empty system (`Glue A [] ≡ A`, `glue [] a ≡ a`,
`unglue [] u ≡ u`). Before, `act` of a Glue type or element along `j ↦ 1` (face becomes ⊥) left an unreduced
`Glue A []`, so dimension substitution did not commute with evaluation (found by the Glue-transport test).
