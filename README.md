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

- `LeanAllPapers.StealthWizard` — sign algebra, Law 1/Law 6 core,
  non-necessity and indistinguishability countermodels, accumulation
  monotonicity, magic/wizard-act implication, interface classification,
  Platonic-solid arithmetic, Burnside arithmetic, immunity abstraction.
- `LeanAllPapers.StealthFull` — the full multi-sorted first-order-style
  reading of Definition 6 and Laws 1–10 from Book II of the principles,
  the consistency model M₀, independence models M₁–M₁₀ (each falsifying
  exactly its own law while satisfying D6 and the other nine), and the
  observational-indistinguishability models M₀′ and M₀⁻.  The concrete
  family uses a dormant second person/element in M₀; variants activate
  them where the independence table adds a person or element.
- `LeanAllPapers.StructuralBalance` — the general structural balance
  theorem for arbitrary signed graphs (possibly disconnected, infinite,
  or empty; self-loops allowed): all closed walks have positive sign
  product iff vertices split into two groups with positive edges inside
  groups and negative edges between groups.  The necessity direction
  uses Lean's standard classical choice; no custom axiom is introduced.
- `LeanAllPapers.Philosophy` — Nobility/Celibate Individual,
  Fragmentarian Spiritual Individualism, Imperial Selfhood,
  Machine-mediated Rediscovery, Celibacy/Attachment, Public Boys' Schools,
  Naming as Self-Experiment, Justice and Algorithms, the wizard legend,
  and Tenki Kenri-ryu provenance/creative-school distinction.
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

Current size: 785 theorems, 8,094 lines including the root import file.
(The earlier 213-theorem count was off by one; declaration counting gives
214 before that expansion and 285 added theorems.  A further 286 theorems
were added from author-supplied full texts on 2026-12-17.)
`lake build` succeeds with no `sorry`, `admit`, or project-local `axiom`.
The structural-balance theorem depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

No `sorry`, `admit`, or project-local `axiom` is used.
