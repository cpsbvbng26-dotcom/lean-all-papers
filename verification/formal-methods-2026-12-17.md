# Authoritative proof tools: verification record (2026-12-17)

On 2026-12-17 the logical and specification cores formalized in this
project were re-checked with free authoritative proof tools. Each field
repository holds a record of the items that concern it
(`docs/formal-verification-2026-12-17.md`, or under `verification/` where
the repository has no `docs/`).

What was verified is limited to implications from definitions and
premises, countermodels, and numerical or specification consistency.
No tool verified the truth of the papers' normative, empirical,
historical, or legal claims, peer-review passage, or the correctness of
any concrete software implementation.

## Philosophy core

Items: no entailment of a reproductive obligation from function and
necessity without a bridge premise (countermodel), the implication with
an explicit bridge premise, consistency of fragmentarian autonomy
without narrative integration, sovereignty defined as non-domination
(both directions), and transitivity of the special-case relation under
a transitivity premise.

- Isabelle/HOL 2025-2: build succeeded, 6 theorems.
- HOL Light 3.2.0: run succeeded, 6 theorems.
- Agda 2.8.0.2 (`--safe`, no postulates): type-check succeeded,
  6 theorems.

## Core of twelve

The philosophy core plus: incompatible fairness criteria cannot all be
satisfied (the incompatibility itself is a premise), the logical core
of fixed-point uniqueness under a contraction premise, the errata
warning iff an absent citation (with contrapositive form), identifier
match iff identifier equality, pin determinism, and the Sophaxis
listing gate.

- PVS 8.1.6: proveit 12/12 succeeded.
- ACL2: all theorems proved, no failures.
- Mizar (verifier 8.1.12, MML 5.106.1517; source-built verifier, as the
  official Linux binary did not start under seccomp): no errors.
- Metamath with set.mm: verify proof with no errors for the core only;
  the whole of set.mm was not re-verified. The abstraction to
  propositional variables is the largest here.

## Software specification core

Items: errata warning iff an absent citation, identifier sameness as an
equivalence, pin-resolution determinism, the Sophaxis rule (a compliant
published record has DOI, ORCID, and moderation, and the manuscript is
not retained), and the self-correction ledger rule (a standing entry
has a refutation procedure).

- F* 2026.12.06: 14 lemmas, all verification conditions discharged.
  The citation list is an arbitrary finite list.
- SPARK / GNATprove FSF 16.2.0: 16 checks, all proved at level 2.
  The citation array is fixed at 8 entries and pins are range-limited.
- Frama-C/WP 26.1: 47 of 49 goals proved, 2 goals Unknown. Both
  unproved goals concern the errata item (`audit_warn`): warning
  implies an absent citation exists, and preservation of the
  corresponding loop invariant. That item is therefore not fully
  proved by Frama-C/WP; the other items are. Eva validated 18 of 46
  properties.
- CBMC 6.11.0: bounded model checking, 36 properties, verification
  successful. The citation array is bounded to 8 entries, loops are
  unwound 10 times with unwinding assertions, and pins are
  range-limited. This is not a general guarantee outside the bounds.
- KLEE 3.2: symbolic execution, 14 assertions with no errors, 30,720
  completed paths. Symbolic execution is not a deductive proof. The
  citation array is bounded to 8 entries and pins are range-limited.

## Existing results used as premises

- Lean 4 (this project): 636 theorems, 6,224 lines including the root
  import file; `lake build` succeeds with no `sorry`, `admit`, or
  project-local `axiom`.
- Z3: 19 of 19 SMT checks as expected. cvc5: 3 of 3 cross-checks.
- TLA+ / TLC: invariants held, no error. Dafny: 5 verified, 0 errors.
  Coq: 7 theorems, coqc succeeded.

## Not verified

- The 2 Frama-C/WP goals above remain Unknown and unproved.
- The truth of normative, empirical, historical, and legal claims, and
  the correctness of concrete implementations, were not verified by
  any tool.

This record was prepared by the language model Muse (Meta) at the
author's instruction. No language model is an author. The prose follows
this repository's licence.
