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

Current size: 830 theorems, 8,232 lines including the root import file.
`lake build` succeeds with no `sorry`, `admit`, or project-local `axiom`.
The structural-balance theorem depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```sh
lake build
python3 verification/check_counts.py
python3 verification/check_axioms.py
```

The count check recounts theorem/lemma declarations and lines from the
sources, compares them with the size stated above, fails on any
`sorry`/`admit`/project-local `axiom` in code, and checks that the root
imports match the module files present.

The axiom audit (`verification/axiom_audit.lean`, driven by
`verification/check_axioms.py`) prints the axiom dependencies of
representative theorems from the main modules and fails if any of them
depends on an axiom outside Lean's standard set (`propext`,
`Classical.choice`, `Quot.sound`) — in particular on `sorryAx` or
`Lean.trustCompiler`.  CI (`.github/workflows/lean.yml`) runs the build,
the count check, and the axiom audit on every push to `main` and every
pull request.

Citation metadata is in `CITATION.cff`, `codemeta.json`, and
`.zenodo.json`; the three files state the same title, author, and
repository, with code under MIT and texts/documentation under CC BY 4.0.

## Other proof tools

On 2026-12-17 the same cores were re-checked with Isabelle/HOL, HOL Light,
Agda, PVS, ACL2, Mizar, Metamath, F*, SPARK/GNATprove, Frama-C/WP
(47 of 49 goals proved, 2 Unknown), CBMC, and KLEE. The record, including
what each tool did not verify, is in
[verification/formal-methods-2026-12-17.md](verification/formal-methods-2026-12-17.md).
Each field repository holds a record of the items that concern it.

## License

Texts and documentation are under
[CC BY 4.0](LICENSE); code (the Lean sources and the check script) is
under the [MIT License](LICENSE-CODE).

## Tools & Disclosure

| Tool | Used for | Checked by |
| --- | --- | --- |
| Muse (Meta) | The Lean formalization, this README, and the count-check script | The author |

[![Built with Muse](https://img.shields.io/badge/Built%20with-Muse-0082FB?style=for-the-badge)](https://muse.ai)

Design decisions, review of content, and final judgement rest with the
author, Takuya Nemoto. No language model is an author.
