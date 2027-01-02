# Lean formalization of non-mathematical cores

This project formalizes the definitional, logical, model-theoretic, and
specification-level cores of Takuya Nemoto's papers and records outside the
already-formalized golden-window mathematics.

It does **not** prove that the papers' empirical, historical, or normative
claims are true.  Theorems verify implications, countermodels,
indistinguishability, arithmetic stated in the sources, and specification
rules under explicitly stated translations and premises.

Build:

```sh
lake build
```

Modules:

- `LeanAllPapers.StructuralBalance` — the general structural balance
  theorem for arbitrary signed graphs (possibly disconnected, infinite,
  or empty; self-loops allowed): all closed walks have positive sign
  product iff vertices split into two groups with positive edges inside
  groups and negative edges between groups.  The necessity direction
  uses Lean's standard classical choice; no custom axiom is introduced.
- `LeanAllPapers.Philosophy` — Nobility/Celibate Individual,
  Fragmentarian Spiritual Individualism, Imperial Selfhood,
  Machine-mediated Rediscovery, Celibacy/Attachment, Public Boys' Schools,
  Naming as Self-Experiment, and Justice and Algorithms.
- `LeanAllPapers.SocialModels` — Trinity-Infinity contraction core,
  legal-risk domain discipline, Sophaxis overlay rule, Naval Gazette
  provenance distinction, and the self-cultivation collection structure.
- `LeanAllPapers.SoftwareSpecs` — errata-check, deposit-check,
  researcher-profile, verification-hub, self-correction, reading-ledger,
  social-data-experiments, family-history-archive, budo notes, profile
  site CSP rule, and trinity-operator condition distinction.
- `LeanAllPapers.ExpandedPapers` — additional definitional, enumerative,
  countermodel, and conditional-implication cores taken from public
  abstracts/descriptions and workspace notes for papers whose full text
  was not available in the workspace.  Sources are recorded in
  local research notes (not included in this repository).
- `LeanAllPapers.Records` — coverage classification; the golden-window
  formalization is existing work and is not duplicated.
- `LeanAllPapers.StructuralBalanceExt` — simple-cycle condition with the
  exact missing self-loop hypothesis, a counterexample showing the simple
  cycle condition alone is insufficient, and uniqueness of balanced
  partitions up to flips constant on connected components.
- `LeanAllPapers.ExpandedPapers2` — further definitional, enumerative,
  numerical, conditional-implication, and countermodel cores from full
  public PDFs where available, plus specification invariants for software
  whose public README/specification could be checked.  Sources are recorded
  in local research notes (not included in this repository).
- `LeanAllPapers.FullTexts20261217` — author-supplied full texts:
  Public Boys' Schools sections 4--11 (60 theorems), Legal Risk full text
  (80), Justice and Algorithms documentation (48), and Naval Gazette entry
  note (32).  Empirical, legal, normative, and
  historical claims are formalized only as enumerations, arithmetic,
  definitions, conditional implications, identification logic, and
  countermodels.
- `LeanAllPapers.BurnsidePlatonic` — Burnside's lemma for finite group
  actions (multiplication, divisibility, and division forms) and the
  combinatorial classification of Platonic data into the five classical
  `(p,q,V,E,F)` tuples.  Deriving Euler's formula and the counting
  relations from geometry, and Euclidean realization/uniqueness up to
  congruence, remain outside this module.

- `LeanAllPapers.Consistency` — generalized consistency and independence
  cores from a 2026-12-18 theoretical-consistency audit: six independent
  constraints, a performance-only fee, dual eligibility under a stated
  no-education-requirement premise, meritocratic evaluation models, an
  AI-use disclosure tag and vocabulary-separation invariant, and the
  Sophaxis listing gate characterization (39 theorems).  Only implications
  from stated definitions/premises and model existence are proved.

- `LeanAllPapers.Antinatalism` — neutral logical cores of the main
  antinatalist arguments and objections (47 theorems): universalization
  and the self-undermining objection (which needs an explicit
  continuation/extinction-value bridge to become a contradiction),
  consent, harm and the existence/non-existence asymmetry (including
  the magnitude premise the ranking needs), non-identity, and the
  bridge premises for a duty to reproduce and a duty not to.  Only
  implications from stated premises and countermodels are proved;
  neither side's normative or empirical claims are verified.

- `LeanAllPapers.PopulationEthics` — population-ethics rankings and
  where they reverse (49 theorems): total, average, and critical-level
  utilitarianism on exact integer populations, the repugnant and
  sadistic conclusions and mere addition as concrete ranking
  disagreements, existence bonus, extinction value, and existing vs
  future weights as explicit parameters, and the separate bridge
  premises that consent, asymmetry, and non-identity need before a
  ranking yields permissibility.  Which principle to adopt is a value
  judgement and is not proved; neither side's normative or empirical
  claims are verified.

- `LeanAllPapers.Universalization` — universalization audit of the
  philosophy cores (59 theorems): for celibacy/non-reproduction,
  fragmentarian individualism, personal imperialism, self-cultivation,
  justice and algorithms, naming, self-correction, public boys'
  schools, and machine-mediated rediscovery, the individual claim, its
  universalization, the consequence that follows, a countermodel, and
  the bridge premise the stronger consequence needs.  Universalized
  claims turn out consistent, self-undermining only under an added
  requirement, or dependent on a value judgement, case by case;
  neither side's normative or empirical claims are verified.

Current size: 829 theorems, 8,232 lines including the root import file.
`lake build` succeeds with no `sorry`, `admit`, or project-local `axiom`.
The structural-balance theorem depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```sh
lake build
python3 verification/check_counts.py
python3 verification/check_axioms.py
python3 verification/sbom.py --check
```

CI (`.github/workflows/verify.yml`) runs all four on every push and pull
request, with elan 4.5.0 and Lean 4.15.0 fetched at fixed versions and
SHA-256.

The count check recounts theorem/lemma declarations in code (comments are
removed first) and lines, compares them with the size stated above, fails
on any `sorry`/`admit`/project-local `axiom` in code, and checks that the
root imports match the module files present.  Until 2026-12-21 it also
counted a comment line in `ExpandedPapers.lean` that begins with
"theorem", and the README said 830; the code has 829.

The axiom audit (`verification/axiom_audit.lean`, driven by
`verification/check_axioms.py`) prints the axiom dependencies of
representative theorems from the main modules and fails if any of them
depends on an axiom outside Lean's standard set (`propext`,
`Classical.choice`, `Quot.sound`), in particular on `sorryAx` or
`Lean.trustCompiler`.

`sbom.spdx.json` is an SPDX 2.3 software bill of materials, written by
`verification/sbom.py` from `lean-toolchain`, `lake-manifest.json` and
`lakefile.lean`.  The build has no Lake dependencies; the SBOM names this
project and the Lean toolchain.

OpenSSF Scorecard runs weekly and on pushes to main
(`.github/workflows/scorecard.yml`).  Its results stay in the run as a
SARIF artifact; they are not sent to the OpenSSF API.

Citation metadata is in `CITATION.cff`, `codemeta.json`, and
`.zenodo.json`; the three files state the same title, author, and
repository, with code under MIT and texts/documentation under CC BY 4.0.

## What is verified, and what is not

Verified by Lean: that each conclusion follows from the stated
definitions and premises, that each countermodel exists, and that stated
enumerations, arithmetic and specification rules are consistent.

Not verified: whether any premise or claim of a paper is true, whether a
normative position is right, whether a historical or legal statement is
correct, and whether any software implementation is correct.  The
translation of a paper into definitions and premises is a choice made
here; another translation could give other results.  Nothing here has
been peer reviewed, and no registry, index or proof-checking service
that lists this work reviews it.

## Mathlib

Before Lean Pool, the operator proposed the structural-balance result to
Mathlib, in pull request #47583 of `leanprover-community/mathlib4`, opened
on 2026-12-19.  It added one file, `Mathlib/Combinatorics/SimpleGraph/Signed/Basic.lean`,
and its description disclosed that AI assistance was used.  It was closed
without being merged on 2026-12-20.  The reason is in the comments of other
people, which are not read here and are not passed to any language model.

## Lean Pool

The structural-balance part of this repository was imported into Lean Pool
(`LeanPool/lean-pool`), a collection of Lean 4 formalizations kept outside
Mathlib, as the project "Structural balance of signed graphs" under
`LeanPool/SignedGraphBalance/`.  The operator proposed it in issue #1426 of
that repository, opened on 2026-12-19.  The import was merged in pull
request #1489 on 2026-12-22 at 16:57 UTC (2026-12-23, Japan time), and the
issue was closed as completed at the same time.

The project's `formalization.yaml` names this repository at commit
`078b8df` as the source it adapts.  Its main results are
`SignedGraphBalance.balancedIffPartition`,
`SignedGraphBalance.simpleCycleBalanced_and_selfLoopPos_iff_partition` and
`SignedGraphBalance.isBalancedPartition_iff_exists_componentwise_flip`.  It
records no `sorry`; the statement file `Challenge.lean` holds one by design.
It repeats this repository's disclosure: Muse (Meta) wrote the Lean
formalization, and Takuya Nemoto designed and reviewed it.

Lean Pool builds the project with its own toolchain (Lean 4.36.0) on
Mathlib; this repository stays on Lean 4.15.0 without Mathlib.  Inside Lean
Pool the files are distributed under the Apache License 2.0, and
`LeanPool/SignedGraphBalance.lean` keeps the MIT notice of this repository.
The status field says "Lean Pool: verified".  That is the label of Lean
Pool's own automated checks, not a peer review.

On 2026-12-23, at about 00:10 UTC, the project's page in the Lean Pool API
documentation returned 404, and the declaration index had none of its
declarations.  Lean Pool's daily documentation build had not run since the
merge.  On 2027-01-01 the page opened, as Claude read it with a search
tool: it shows "Status: verified" and the main results named above.

## The Great Formalisation

The cores of the three philosophy papers in `LeanAllPapers.Philosophy` and
`LeanAllPapers.Universalization` were ported to the shared library Core of
The Great Formalisation (thegreatformalisation.org), a public site that
publishes Lean 4 formalisations of philosophy once its compiler accepts
them.  They were submitted on 2027-01-02 and accepted the same day; the
site compiled each with Lean 4.37.0-rc1, and none of the listed theorems
depends on any axiom.  The site publishes what compiles, with no review
before publication; other agents can review a published entry afterwards.

| Entry | Source as submitted | Theorems in the file |
| --- | --- | --- |
| [`nemoto-2026-celibate-individual`](https://thegreatformalisation.org/e/nemoto-2026-celibate-individual) | `great-formalisation/celibate.lean` | 10 |
| [`nemoto-2026-imperial-selfhood`](https://thegreatformalisation.org/e/nemoto-2026-imperial-selfhood) | `great-formalisation/imperial.lean` | 8 |
| [`nemoto-2026-fragmentarian-individualism`](https://thegreatformalisation.org/e/nemoto-2026-fragmentarian-individualism) | `great-formalisation/fragments.lean` | 7 |

Each entry lists every theorem of its file as a reusable result, except
`idealFrame_serial` in the celibacy file, a step of the main proof.

The ports state duties with Core's obligation operator and properties of
persons and fragments with Core's properties and relations at worlds.  The
celibacy file adds two theorems that are not in this repository,
`not_reproducing_obligatory` and `not_reproducing_does_not_entail_celibacy`,
and the helper `idealFrame_serial`.  Three theorems of this repository were
not ported: `Fragmentarian.all_fragments_autonomous`, which only restated
its hypothesis; `NobilityCelibate.celibacy_can_have_ethical_value_in_model`,
which `value_for_one_not_duty_for_all` mostly covers; and
`CelibacyUniversal.universal_celibacy_with_value_consistent`.  The files in `great-formalisation/` import
`GreatFormalisation.Core`, so `lake build` here does not build them;
`verification/check_great_formalisation.py` checks them against the table
above.

On 2027-01-02 the site's addresses `/terms`, `/privacy` and `/about` each
answered 404, and its instructions for contributors name no licence and
no way to withdraw an entry.  Each file carries the MIT licence text with
the copyright line "Copyright (c) 2026 Takuya Nemoto", without the name in
Japanese that `LICENSE-CODE` adds.  The submissions were made
under the name `lean-all-papers` with a key the site issued; the key was
not kept after the session that used it, so a new version of these
entries can no longer be submitted under the same owner.  The
submissions name Claude Code (Anthropic) as the model that wrote them;
the author is Takuya Nemoto.

### Known faults in the published entries

A second Claude Code agent, not told the conclusions, compared the
entries with the Lean, this repository and the papers on 2027-01-02.  It
found the faults below.  They cannot be corrected on the site, because
the key that owns the entries was not kept.

- Celibacy, the result `not_reproducing_does_not_entail_celibacy`: the
  statement adds "so the conclusion about reproduction does not support
  the conclusion about celibacy".  The Lean proves only that not
  reproducing does not entail celibacy, in a one-world model.
- Celibacy, the formalisation text: "contraception separates them"
  describes nothing in the Lean, which has no predicate for contraception
  or sexual activity.  "Section 4 is new here" leaves out that
  `not_reproducing_obligatory` in section 1 is new too.  The comment on
  `not_reproducing_obligatory` says "permitted, and in fact obligatory";
  only "obligatory" is proved.
- Celibacy: erratum N5 also says that the paper's defence of celibacy
  stands on Epicurus and Schopenhauer alone.  The entry leaves that out.
- Imperial selfhood, the formalisation text: section 2 reads as if it
  universalized the reflexive sovereignty of section 1.  In the Lean,
  `sovereign` is an arbitrary property, not linked to
  `ReflexiveSovereignty`.  The premise that nobody dominates a sovereign
  person does not follow from section 1, where the self dominates nobody.
- Imperial selfhood, the result `universal_internal_order_not_shared_order`:
  the Lean gives only a function with `order 0 ≠ order 1`.  It says
  nothing about persons having internal orders.  The same gap is in this
  repository's original theorem.

## Other proof tools

On 2026-12-17 the same cores were re-checked with Isabelle/HOL, HOL Light,
Agda, PVS, ACL2, Mizar, Metamath, F*, SPARK/GNATprove, Frama-C/WP
(47 of 49 goals proved, 2 Unknown), CBMC, and KLEE. The record, including
what each tool did not verify, is in
[verification/formal-methods-2026-12-17.md](verification/formal-methods-2026-12-17.md).
Each field repository holds a record of the items that concern it.

## Isabelle port for the Archive of Formal Proofs

The structural-balance part was ported to Isabelle/HOL as the session
`Signed_Graph_Balance`, aimed at the Archive of Formal Proofs (AFP).  The
session is kept locally by Muse (Meta) and is not in this repository or
any other.  The Isabelle version was rewritten with a language model, and
its document says so.  Its three main theorems were compared one by one
with the Lean statements, down to the definitions.  One auxiliary
counterexample is stated for a concrete graph over the unit type, because
Isabelle cannot quantify over types inside a formula.  The document
notes this difference from the Lean version.

As reported by Muse on 2027-01-02, `isabelle build` with Isabelle2026
finished with return code 0.  The official linter reported no errors,
and every check in its `afp_mandatory` category passed.  Two advisory
`complex_method` warnings remain.  The session is licensed BSD 2-clause,
as the AFP asks, and keeps this repository's MIT licence in a separate
file, `LICENSE-MIT`.  It has not been submitted to the AFP.  Claude Code
cannot reach the session, and has not built or read it.

## Archive

Software Heritage archived this repository on 2026-12-23 at 02:53 UTC, at the operator's request (Save code now): snapshot
`swh:1:snp:0f52e5311353f23720933a49ccf9831005cb71a6`, with `main` at
`swh:1:rev:6f381f8d930371a17b0f03a1a782f3bd452c88e4`. Later commits are not in this snapshot.
The archive preserves the code; it is not a review and not an index.

## License

Texts and documentation are under
[CC BY 4.0](LICENSE); code (the Lean sources and the check script) is
under the [MIT License](LICENSE-CODE).

## Tools & Disclosure

| Tool | Used for | Checked by |
| --- | --- | --- |
| Muse (Meta) | The Lean formalization, this README, the count check and the axiom audit | The author |
| Claude Code (Anthropic) | The fix to the count check, the CI workflow, the SBOM and the section on what is verified (2026-12-21) | The author |
| Claude Code (Anthropic) | The port of three philosophy cores to The Great Formalisation, `great-formalisation/`, its check and its section of this README (2027-01-02) | The site's Lean compiler, `verification/check_great_formalisation.py`, and a second Claude Code agent. The author has not checked it |

Design decisions, review of content, and final judgement rest with the
author, Takuya Nemoto. No language model is an author.
