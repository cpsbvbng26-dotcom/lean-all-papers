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
  Naming as Self-Experiment, Justice and Algorithms, and the wizard legend.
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
  (80), Justice and Algorithms documentation (48), Naval Gazette entry
  note (32), and Wizard at Thirty (66).  Empirical, legal, normative, and
  historical claims are formalized only as enumerations, arithmetic,
  definitions, conditional implications, identification logic, and
  countermodels.
- `LeanAllPapers.BurnsidePlatonic` — Burnside's lemma for finite group
  actions (multiplication, divisibility, and division forms) and the
  combinatorial classification of Platonic data into the five classical
  `(p,q,V,E,F)` tuples.  Deriving Euler's formula and the counting
  relations from geometry, and Euclidean realization/uniqueness up to
  congruence, remain outside this module.

Current size: 706 theorems, 6,704 lines including the root import file.
Of these, 83 are closed identities between numerals (for example
`6 + 3 = 9`), proved by computation; they record arithmetic stated in a
source and say nothing more.
`lake build` succeeds with no `sorry`, `admit`, or project-local `axiom`.
The structural-balance theorem depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
`node verification/check.js` checks these numbers against the files, and
`node verification/check.js --break` checks that each of its rules fails
when broken.  CI runs `lake build` and both.

## Use of language models

The Lean code and the first version of this README were written by a
language model, Muse (Meta), at the author's request.
Claude Code (Anthropic) removed two modules and added the licence,
this section and the checks on 2026-12-17.
Claude is not an author.
The author is responsible for everything here.

## Licence

The code is released under the MIT licence (`LICENSE`).
