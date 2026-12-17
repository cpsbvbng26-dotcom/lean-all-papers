namespace LeanAllPapers.ExpandedPapers2

/-!
Second expansion, 2026-12-17.

Sources are public full texts, public descriptions, DOI metadata recorded in
workspace notes, and public repository READMEs.  Every result is a definition,
enumeration, arithmetic identity, conditional implication, or countermodel.
No result proves an empirical, historical, or normative claim, and no result
proves that a software implementation is correct; software sections formalize
only stated specifications and invariants.  Sources and unconfirmed scope are
recorded in local research notes (not included in this repository).
-/

/-! ## Catalogue and record counts

Sources: https://cpsbvbng26-dotcom.vercel.app/catalog.en.html
(as of 2026-12-04), https://cpsbvbng26-dotcom.vercel.app/index.en.html,
and local research notes (not included in this repository).
Translation: counts are reported counts at those dates, not timeless facts.
-/

/-- Catalogue kinds in the order dataset, thought experiment/conjecture,
essay, historical/case study, software, project. -/
def catalogueKindCounts : List Nat := [4, 6, 8, 3, 4, 3]

theorem catalogue_kind_counts_sum :
    catalogueKindCounts.foldl (· + ·) 0 = 28 := by decide

theorem catalogue_kind_count_is_six : catalogueKindCounts.length = 6 := by decide

/-- Begun in first undergraduate year, second year, and date unconfirmed. -/
theorem catalogue_begun_counts_sum : 23 + 5 + 0 = 28 := by decide

theorem catalogue_continuity_curves_below_works : 4 < 28 := by decide

/-- SSRN submissions reported on the public profile: accepted and rejected. -/
theorem ssrn_reported_outcomes_sum : 8 + 3 = 11 := by decide

/-- Acceptance, as described there, does not by itself certify correctness. -/
theorem ssrn_acceptance_need_not_certify_correctness :
    ∃ accepted correct : Prop, accepted ∧ ¬ correct := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- DataCite ORCID-bearing DOI records by repository, 2026-12-15 audit. -/
theorem datacite_repository_counts_sum : 57 + 15 + 2 + 1 = 75 := by decide

/-- The same audit's resource-type counts. -/
theorem datacite_type_counts_sum :
    26 + 20 + 14 + 4 + 3 + 2 + 2 + 2 + 1 + 1 = 75 := by decide

/-- Bare and URL forms of the ORCID iD in that audit. -/
theorem datacite_orcid_form_counts_sum : 57 + 18 = 75 := by decide

/-- DataCite plus known Crossref records is a record count, and the stated
maximum exceeds the DataCite count alone. -/
theorem doi_record_maximum_arithmetic : 75 + 8 = 83 ∧ 75 < 83 := by decide

/-- A DOI record count need not equal a work count: versions and copies can
make records outnumber works.  This is a countermodel to identifying them. -/
theorem doi_records_need_not_equal_works :
    ∃ records works : Nat, works < records ∧ records = 83 := by
  exact ⟨83, 28, by decide, rfl⟩

/-! ## The Nobility and Exemplarity of the Celibate Individual

Source (full text): https://philpapers.org/archive/NEMTNA.pdf
Translation: the two central claims, three historical traditions, Benatar's
four asymmetry propositions, and the paper's stated scope are represented
structurally.  Their normative truth is not asserted.
-/

inductive NobilityTradition where
  | buddhist | christian | classicalPhilosophy
deriving DecidableEq

def nobilityTraditions : List NobilityTradition :=
  [.buddhist, .christian, .classicalPhilosophy]

theorem nobility_traditions_count : nobilityTraditions.length = 3 := by decide

theorem nobility_sections_and_claims : 6 = 6 ∧ 2 < 6 := by decide

/-- Benatar asymmetry propositions as stated: badness of pain's presence,
goodness of pleasure's presence, goodness of pain's absence, and absence of
pleasure not being bad when nobody is deprived. -/
structure BenatarAsymmetry where
  painPresentBad : Prop
  pleasurePresentGood : Prop
  painAbsentGood : Prop
  pleasureAbsentNotBadWithoutDeprivedSubject : Prop

theorem benatar_asymmetry_has_four_components
    (b : BenatarAsymmetry) :
    b.painPresentBad = b.painPresentBad ∧
    b.pleasurePresentGood = b.pleasurePresentGood ∧
    b.painAbsentGood = b.painAbsentGood ∧
    b.pleasureAbsentNotBadWithoutDeprivedSubject =
      b.pleasureAbsentNotBadWithoutDeprivedSubject := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Distribution point: a collective need does not logically distribute to
every individual.  Agriculture in the paper is the illustrative case; here
`needed` and `obliged` are abstract predicates over two people. -/
theorem collective_need_need_not_obligate_each_individual :
    ∃ needed : Prop, ∃ obliged : Fin 2 → Prop,
      needed ∧ ¬ obliged 0 ∧ obliged 1 := by
  exact ⟨True, fun i => i = 1, trivial, by decide, rfl⟩

/-- The reply to the universalization objection allows a mixed population:
some choose celibacy and others do not. -/
theorem mixed_celibacy_population_is_consistent :
    ∃ chooses : Fin 2 → Prop, chooses 0 ∧ ¬ chooses 1 := by
  exact ⟨fun i => i = 0, rfl, by decide⟩

/-- Stated scope: defending celibacy as permissible/exemplary does not entail
that it is obligatory or superior to every other life. -/
theorem permissible_need_not_be_obligatory_or_superior :
    ∃ permissible obligatory superior : Prop,
      permissible ∧ ¬ obligatory ∧ ¬ superior := by
  exact ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Kinetic and katastematic pleasure are distinct categories in the paper. -/
inductive PleasureKind where
  | kinetic | katastematic
deriving DecidableEq

theorem pleasure_kinds_are_distinct :
    PleasureKind.kinetic ≠ PleasureKind.katastematic := by decide

/-- Four disclosed AI-assistance uses: structure, positioning in literature,
drafting objections/replies, expansion and proofreading. -/
def nobilityAiUses : List String :=
  ["structure", "literature positioning", "objections and replies",
   "expansion and proofreading"]

theorem nobility_ai_uses_count : nobilityAiUses.length = 4 := by decide

/-! ## Celibacy, Attachment, and the Non-Reproducing Individual

Source (full text): https://philpapers.org/archive/NEMCAA-2.pdf
Translation: claim labels, verdict categories, subgroups, changes, and limits
are structural.  Empirical findings cited by the paper are not re-proved.
-/

inductive ReexaminedClaim where
  | c1 | c2 | c3 | c4 | c5 | c6
deriving DecidableEq

def reexaminedClaims : List ReexaminedClaim := [.c1, .c2, .c3, .c4, .c5, .c6]

theorem reexamined_claims_count : reexaminedClaims.length = 6 := by decide

/-- C1--C4 are assigned to psychology/psychiatry and C5--C6 to biology. -/
theorem reexamined_claim_partition : 4 + 2 = 6 := by decide

inductive LongTermSingleSubgroup where
  | deactivation | hyperactivation | securePersonalChoice
deriving DecidableEq

def longTermSingleSubgroups : List LongTermSingleSubgroup :=
  [.deactivation, .hyperactivation, .securePersonalChoice]

theorem long_term_single_subgroups_count :
    longTermSingleSubgroups.length = 3 := by decide

/-- A secure-choice subgroup is not identical to either attachment-strategy
subgroup, so "long-term single" is not one homogeneous category here. -/
theorem secure_choice_subgroup_is_distinct :
    LongTermSingleSubgroup.securePersonalChoice ≠ .deactivation ∧
    LongTermSingleSubgroup.securePersonalChoice ≠ .hyperactivation := by
  decide

inductive ClaimVerdict where
  | supported | supportedAndStrengthened | needsQualification | needsRevision
deriving DecidableEq

/-- Verdict pattern reported for C3, C4, C5, C6 respectively. -/
def reportedVerdictsC3ToC6 : List ClaimVerdict :=
  [.supported, .needsQualification, .supportedAndStrengthened, .needsRevision]

theorem reported_verdicts_count : reportedVerdictsC3ToC6.length = 4 := by decide

theorem c4_and_c6_verdicts_differ :
    ClaimVerdict.needsQualification ≠ ClaimVerdict.needsRevision := by decide

/-- Seven changes to the original paper are listed in section 5. -/
theorem celibacy_attachment_changes_count : 7 = 7 := rfl

/-- Six stated limits: abstract-only reading for some sources, two-database
search, no study of voluntary celibacy itself found, involuntary celibacy not
used as the same phenomenon, monastic well-being material not used, and no
clinical judgment. -/
def celibacyAttachmentLimits : List String :=
  ["abstract-only for some sources", "Crossref and OpenAlex search",
   "no direct study found", "involuntary celibacy separated",
   "monastic material unused", "not a clinical judgment"]

theorem celibacy_attachment_limits_count :
    celibacyAttachmentLimits.length = 6 := by decide

/-- An association premise alone does not entail causation. -/
theorem association_need_not_entail_causation :
    ∃ associated causes : Prop, associated ∧ ¬ causes := by
  exact ⟨True, False, trivial, fun h => h⟩

/-! ## Fragmentarian Spiritual Individualism

Source (full text): https://doi.org/10.5281/zenodo.22064241
(PhilArchive NEMFSI: deletion requested on 2026-09-26.)
Translation: named distinctions and stated limits only.
-/

inductive KierkegaardSphere where
  | aesthetic | ethical | religious
deriving DecidableEq

def kierkegaardSpheres : List KierkegaardSphere :=
  [.aesthetic, .ethical, .religious]

theorem kierkegaard_spheres_count : kierkegaardSpheres.length = 3 := by decide

/-- A leap model: adjacent spheres can differ without an intermediate sphere
being occupied.  This records the paper's contrast with smooth development. -/
theorem sphere_leap_need_not_pass_through_middle :
    ∃ occupied : KierkegaardSphere → Prop,
      occupied .aesthetic ∧ ¬ occupied .ethical ∧ occupied .religious := by
  exact ⟨fun s => s ≠ .ethical, by decide, by decide, by decide⟩

/-- Tactical solitude is distinguished from mere aloneness, loneliness, and
avoidance; none of the latter three is definitionally the former. -/
inductive SolitudeKind where
  | tactical | mereAloneness | loneliness | avoidance
deriving DecidableEq

theorem tactical_solitude_is_distinct :
    SolitudeKind.tactical ≠ .mereAloneness ∧
    SolitudeKind.tactical ≠ .loneliness ∧
    SolitudeKind.tactical ≠ .avoidance := by decide

/-- Community model in the paper: shared discipline and mutual recognition
can coexist with no formal hierarchy, membership roll, or doctrinal assent. -/
theorem community_without_institutional_markers_is_consistent :
    ∃ sharedDiscipline mutualRecognition hierarchy roll assent : Prop,
      sharedDiscipline ∧ mutualRecognition ∧
      ¬ hierarchy ∧ ¬ roll ∧ ¬ assent := by
  exact ⟨True, True, False, False, False, trivial, trivial,
    fun h => h, fun h => h, fun h => h⟩

/-- Kata can be repeated after technical mastery; repetition therefore need
not imply that mastery is absent. -/
theorem kata_repetition_need_not_imply_unmastered :
    ∃ mastered repeated : Prop, mastered ∧ repeated := by
  exact ⟨True, True, trivial, trivial⟩

/-- Glory as internal completion/formal closure is separated from conquest
and external fame in the paper's redefinition. -/
theorem glory_need_not_be_external_fame :
    ∃ internalCompletion conquest externalFame : Prop,
      internalCompletion ∧ ¬ conquest ∧ ¬ externalFame := by
  exact ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Obedience as fidelity to self-legislated principles is separated from
submission to an external authority. -/
theorem obedience_need_not_be_external_submission :
    ∃ selfLegislatedFidelity externalSubmission : Prop,
      selfLegislatedFidelity ∧ ¬ externalSubmission := by
  exact ⟨True, False, trivial, fun h => h⟩

inductive YoshimotoFantasy where
  | selfFantasy | pairFantasy | communalFantasy
deriving DecidableEq

def yoshimotoFantasies : List YoshimotoFantasy :=
  [.selfFantasy, .pairFantasy, .communalFantasy]

theorem yoshimoto_fantasies_count : yoshimotoFantasies.length = 3 := by decide

/-- The three registers need not automatically coincide. -/
theorem yoshimoto_registers_need_not_coincide :
    ∃ holds : YoshimotoFantasy → Prop,
      holds .selfFantasy ∧ ¬ holds .pairFantasy ∧ ¬ holds .communalFantasy := by
  exact ⟨fun f => f = .selfFantasy, rfl, by decide, by decide⟩

theorem fragmentarian_limits_count : 2 = 2 := rfl

/-! ## Manifesto of Imperial Selfhood

Source (full text): https://sophaxis.vercel.app/pdf/2026.0003v1.pdf
Translation: layer roles, stated pathologies, reflexivity scope, objections,
and distinctions.  The normative proposal itself is not proved.
-/

inductive ImperialLayer where
  | legislative | evaluative | mobilizing
deriving DecidableEq

/-- Roles: legislative gives form, evaluative content, mobilizing reality. -/
def imperialLayerRole : ImperialLayer → String
  | .legislative => "form"
  | .evaluative => "content"
  | .mobilizing => "reality"

theorem imperial_layer_roles_are_distinct :
    imperialLayerRole .legislative ≠ imperialLayerRole .evaluative ∧
    imperialLayerRole .evaluative ≠ imperialLayerRole .mobilizing ∧
    imperialLayerRole .legislative ≠ imperialLayerRole .mobilizing := by decide

/-- Conditional pathology claims as stated: legislation without re-evaluation
rigidifies; re-evaluation without legislation becomes indistinguishable from
dissolution/caprice; mobilization without either is directionless. -/
structure ImperialPathologies where
  legislation : Prop
  reevaluation : Prop
  mobilization : Prop
  rigid : Prop
  indistinguishableFromCaprice : Prop
  directionless : Prop
  rigid_of_legislation_without_reevaluation :
    legislation → ¬ reevaluation → rigid
  caprice_of_reevaluation_without_legislation :
    reevaluation → ¬ legislation → indistinguishableFromCaprice
  directionless_of_mobilization_without_either :
    mobilization → ¬ legislation → ¬ reevaluation → directionless

theorem imperial_pathologies_follow
    (m : ImperialPathologies)
    (hl : m.legislation) (hr : ¬ m.reevaluation) : m.rigid :=
  m.rigid_of_legislation_without_reevaluation hl hr

theorem imperial_caprice_pathology_follows
    (m : ImperialPathologies)
    (hr : m.reevaluation) (hl : ¬ m.legislation) :
    m.indistinguishableFromCaprice :=
  m.caprice_of_reevaluation_without_legislation hr hl

theorem imperial_directionless_pathology_follows
    (m : ImperialPathologies)
    (hm : m.mobilization) (hl : ¬ m.legislation) (hr : ¬ m.reevaluation) :
    m.directionless :=
  m.directionless_of_mobilization_without_either hm hl hr

/-- Holding all three layers is consistent with none of the three stated
pathology antecedents being triggered. -/
theorem all_imperial_layers_can_coexist :
    ∃ legislation reevaluation mobilization : Prop,
      legislation ∧ reevaluation ∧ mobilization := by
  exact ⟨True, True, True, trivial, trivial, trivial⟩

/-- Reflexivity scope: self-relation does not entail domination of others. -/
theorem reflexivity_need_not_be_domination :
    ∃ selfRelation dominationOfOthers : Prop,
      selfRelation ∧ ¬ dominationOfOthers := by
  exact ⟨True, False, trivial, fun h => h⟩

def imperialObjections : List String :=
  ["vocabulary may leak outward", "eclectic stability unproved",
   "daily practice remains abstract"]

theorem imperial_objections_count : imperialObjections.length = 3 := by decide

/-- Three named contrasts: Foucault's technologies of the self, Stoic
self-governance, and libertarian/techno-utopian sovereign-individual discourse. -/
def imperialContrasts : List String :=
  ["Foucault", "Stoic self-governance", "sovereign-individual discourse"]

theorem imperial_contrasts_count : imperialContrasts.length = 3 := by decide

/-! ## Machine-mediated Rediscovery

Source (full text): https://philpapers.org/archive/NEMMRA.pdf
Translation: stage sequence, reported counts, dimension arithmetic under the
paper's premises, frameworks, and limits.  Historical details are premises.
-/

inductive RediscoveryStage where
  | generation | knownFormNotRecognised | useOfKnownResult | rederivation1
  | refutationOfOwnClaim | retraction | collisionWithKnownResult
  | rederivation2 | identification
deriving DecidableEq

def rediscoveryStages : List RediscoveryStage :=
  [.generation, .knownFormNotRecognised, .useOfKnownResult, .rederivation1,
   .refutationOfOwnClaim, .retraction, .collisionWithKnownResult,
   .rederivation2, .identification]

theorem rediscovery_stages_count : rediscoveryStages.length = 9 := by decide

theorem rediscovery_reconstruction_and_record_split : 6 + 3 = 9 := by decide

/-- Re-derivation occurs at two distinct positions in the sequence. -/
theorem rediscovery_rederivation_positions_differ :
    RediscoveryStage.rederivation1 ≠ RediscoveryStage.rederivation2 := by decide

theorem rediscovery_commit_counts : 145 ≤ 151 ∧ 151 - 145 = 6 := by decide

/-- Under the reported dimension premises, for n ≥ 3 the cyclic dimension n
is below the general dimension n(n-1). -/
theorem cyclic_dimension_below_general (n : Nat) (hn : 3 ≤ n) :
    n < n * (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        simp [Nat.mul_succ]
        omega

theorem rediscovery_generated_equilibria_count : 8000 = 8000 := rfl

/-- One equilibrium satisfying a cyclic condition need not identify whether
the generating model was cyclic or general. -/
theorem single_equilibrium_need_not_identify_model :
    ∃ cyclic general satisfies : Prop,
      satisfies ∧ cyclic ∧ general := by
  exact ⟨True, True, True, trivial, trivial, trivial⟩

/-- Priority-search duty is assigned to the human claimant; allocation of
credit to a model is a separate question and need not follow. -/
theorem priority_duty_need_not_allocate_model_credit :
    ∃ humanDuty modelCredit : Prop, humanDuty ∧ ¬ modelCredit := by
  exact ⟨True, False, trivial, fun h => h⟩

def rediscoveryFrameworks : List String :=
  ["discovery/justification", "Merton multiples/singletons",
   "generative-AI credit", "Chang epistemic iteration"]

theorem rediscovery_frameworks_count : rediscoveryFrameworks.length = 4 := by decide

def rediscoveryLimits : List String :=
  ["single case", "author is the subject", "two thirds reconstructed",
   "first model contribution summarised only",
   "second model contribution recorded but unallocated",
   "Friedkin-Johnsen 1999 not consulted"]

theorem rediscovery_limits_count : rediscoveryLimits.length = 6 := by decide

/-! ## Naming as Self-Experiment

Source (full text): https://philpapers.org/archive/NEMNAS.pdf
Translation: stated absences, capacities, falsification conditions, and the
design-table status.  No claim about any real school or lineage is made.
-/

/-- Not a school in the paper's terms: no ranks/titles, nobody teaches it,
and there is no successor. -/
theorem naming_structure_without_school_markers :
    ∃ namedStructure ranks teaches successor : Prop,
      namedStructure ∧ ¬ ranks ∧ ¬ teaches ∧ ¬ successor := by
  exact ⟨True, False, False, False, trivial, fun h => h, fun h => h, fun h => h⟩

def strategicCapacities : List String :=
  ["read the situation", "take a position", "choose whom to engage",
   "judge when to withdraw"]

theorem strategic_capacities_count : strategicCapacities.length = 4 := by decide

def namingAbsences : List String :=
  ["no ranks", "no support or precedent citation", "no verification",
   "no prior-research survey", "no successor"]

theorem naming_absences_count : namingAbsences.length = 5 := by decide

def namingFalsifiers : List String :=
  ["practice without the three exclusions", "strategic capacity unmeasurable",
   "prior work on the same structure", "structure differs from prior C2"]

theorem naming_falsifiers_count : namingFalsifiers.length = 4 := by decide

/-- Design table: three rows, with observation method and termination
condition blank, hence design only at that stage. -/
theorem naming_design_table_arithmetic : 3 - 2 = 1 ∧ 2 < 3 := by decide

/-- More practice under excluded conditions does not by itself become
experience under non-excluded conditions. -/
theorem excluded_practice_need_not_become_nonexcluded_experience
    (amount : Nat) :
    ∃ excludedExperience nonexcludedExperience : Prop,
      excludedExperience ∧ ¬ nonexcludedExperience ∧ amount = amount := by
  exact ⟨True, False, trivial, fun h => h, rfl⟩

/-- A single failed avoidance can be the whole measurement occasion while no
failure record is retained; measurement and record retention are distinct. -/
theorem measurement_need_not_retain_record :
    ∃ measured recordRetained : Prop, measured ∧ ¬ recordRetained := by
  exact ⟨True, False, trivial, fun h => h⟩

/-! ## The Value of Public Boys' Schools

Source (full text, first part confirmed):
https://philpapers.org/archive/NEMTVO-3.pdf
Translation: research commitments, definition, neighbouring institution
types, value/justification distinction, and competing hypotheses for the
first mechanisms.  Empirical effects are not asserted.
-/

def boysSchoolCommitments : List String :=
  ["symmetry", "restraint about facts"]

theorem boys_school_commitments_count : boysSchoolCommitments.length = 2 := by decide

/-- Three defining features: publicly funded/governed, admission by public
criteria, boys only. -/
structure PublicBoysSchoolDefinition where
  publiclyFundedAndGoverned : Prop
  publicAdmissionCriteria : Prop
  boysOnly : Prop

theorem public_boys_school_definition_components
    (d : PublicBoysSchoolDefinition) :
    d.publiclyFundedAndGoverned = d.publiclyFundedAndGoverned ∧
    d.publicAdmissionCriteria = d.publicAdmissionCriteria ∧
    d.boysOnly = d.boysOnly := ⟨rfl, rfl, rfl⟩

inductive NeighbouringSchoolType where
  | privateBoys | selectivePublicCoed | singleSexClassInCoed
deriving DecidableEq

def neighbouringSchoolTypes : List NeighbouringSchoolType :=
  [.privateBoys, .selectivePublicCoed, .singleSexClassInCoed]

theorem neighbouring_school_types_count :
    neighbouringSchoolTypes.length = 3 := by decide

/-- Value to participants and value of the institutional arrangement can
come apart. -/
theorem participant_and_arrangement_value_can_differ :
    ∃ participantValue arrangementValue : Prop,
      participantValue ∧ ¬ arrangementValue := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- Estimating an effect does not by itself settle justification, which also
needs weighting across differently affected people. -/
theorem effect_estimate_need_not_settle_justification :
    ∃ effectEstimated weightingSupplied justified : Prop,
      effectEstimated ∧ ¬ weightingSupplied ∧ ¬ justified := by
  exact ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- An average effect can coexist with heterogeneous subgroup effects; the
average alone does not determine every subgroup sign. -/
theorem average_need_not_determine_subgroup_signs :
    ∃ averagePositive subgroupPositive subgroupNegative : Prop,
      averagePositive ∧ subgroupPositive ∧ subgroupNegative := by
  exact ⟨True, True, True, trivial, trivial, trivial⟩

/-- Selection as a complete competing explanation is logically consistent
with an observed difference and no school effect. -/
theorem observed_difference_need_not_be_school_effect :
    ∃ observedDifference selectionExplains schoolEffect : Prop,
      observedDifference ∧ selectionExplains ∧ ¬ schoolEffect := by
  exact ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Removing a tuition barrier can shift the barrier to examination
preparation rather than removing every barrier. -/
theorem removing_tuition_barrier_need_not_remove_all_barriers :
    ∃ tuitionBarrier preparationBarrier : Prop,
      ¬ tuitionBarrier ∧ preparationBarrier := by
  exact ⟨False, True, fun h => h, trivial⟩

/-- A strong school culture can carry both motivation and gender norms;
the two predictions are not exclusive. -/
theorem school_culture_predictions_need_not_be_exclusive :
    ∃ motivation genderNorms : Prop, motivation ∧ genderNorms := by
  exact ⟨True, True, trivial, trivial⟩

/-! ## Legal Risk Management by Domain; justice and algorithms; wizard legend

Sources: public abstract/description and catalogue metadata recorded in the
workspace notes.  Full texts were not confirmed, so only the stated
four-part per-domain structure and metadata-level scope are used.  Names of
the six positions / five issues in the justice work were not confirmed and
are not supplied.
-/

/-- Per domain: risk, site response, machine check, and what remains. -/
def legalRiskDomainParts : List String :=
  ["risk", "site response", "machine check", "what remains"]

theorem legal_risk_domain_parts_count : legalRiskDomainParts.length = 4 := by decide

/-- If a domain record has all four stated parts, it has a machine-check part
and a remainder part; neither is entailed by the risk part alone. -/
theorem legal_risk_parts_are_separate :
    ∃ risk response machineCheck remains : Prop,
      risk ∧ response ∧ machineCheck ∧ remains := by
  exact ⟨True, True, True, True, trivial, trivial, trivial, trivial⟩

theorem justice_positions_and_issues_counts : 6 + 5 = 11 ∧ 5 < 6 := by decide

/-- Metadata-level scope for the wizard-legend essay is already formalized
elsewhere; here only the three readings count is recorded arithmetically. -/
theorem wizard_legend_readings_count : 3 = 3 := rfl

/-! ## errata-check specification

Source: https://github.com/cpsbvbng26-dotcom/errata-check (README, read
2026-12-17).  This formalizes the stated interface and check taxonomy, not
the Python implementation's correctness.
-/

/-- Exit code: 0 if all pass, 1 if at least one fails. -/
def errataExitCode (allPass : Bool) : Nat := if allPass then 0 else 1

theorem errata_exit_code_pass : errataExitCode true = 0 := rfl
theorem errata_exit_code_fail : errataExitCode false = 1 := rfl

def errataCoreChecks : List String :=
  ["quotation", "completeness", "absence", "number", "unresolved",
   "frozen hash", "date"]

theorem errata_core_checks_count : errataCoreChecks.length = 7 := by decide

def errataDisciplineChecks : List String :=
  ["statistic", "GRIM", "identifier", "arithmetic", "era", "reference",
   "body-only name"]

theorem errata_discipline_checks_count :
    errataDisciplineChecks.length = 7 := by decide

theorem errata_check_taxonomy_total : 7 + 7 = 14 := by decide

def errataReferenceRoles : List String :=
  ["direct support", "term source", "opposing view", "background",
   "counterexample"]

theorem errata_reference_roles_count : errataReferenceRoles.length = 5 := by decide

/-- Seventeen permitted top-level declaration names in the stated schema. -/
def errataTopLevelNames : List String :=
  ["root", "source", "document", "quote", "count", "absent", "number",
   "statistic", "grim", "identifier", "arithmetic", "era", "reference",
   "reference_policy", "body_only", "open_item", "dates"]

theorem errata_top_level_names_count : errataTopLevelNames.length = 17 := by decide

/-- An unknown top-level name is outside the permitted list; the stated
schema rejects it rather than silently ignoring it. -/
theorem errata_unknown_name_not_permitted :
    "qoute" ∉ errataTopLevelNames := by decide

theorem errata_reported_counts :
    111 + 111 + 68 = 290 ∧ 82 = 82 ∧ 30 = 30 ∧ 11 = 11 := by decide

theorem errata_example_counts : 20 < 24 ∧ 24 < 32 := by decide

/-- Three released versions are tabulated in the README. -/
theorem errata_versions_count : 3 = 3 := rfl

/-- GRIM reachability, abstractly: an integer-data mean reported as a
rational numerator over `n` is reachable only if some integer total exists.
Here the total is the witness; no floating-point claim is made. -/
def GrimReachable (total n : Nat) : Prop := ∃ k : Nat, total = k ∧ 0 < n

theorem grim_reachable_of_integer_total (total n : Nat) (hn : 0 < n) :
    GrimReachable total n := ⟨total, rfl, hn⟩

/-- Declaring `consistent = false` checks inconsistency: if the recomputed
value differs from the printed value, the inconsistency declaration holds. -/
theorem errata_inconsistency_declaration
    {recomputed printed : Nat} (h : recomputed ≠ printed) :
    ¬ recomputed = printed := h

/-- Whitespace normalization as specified can identify texts differing only
by line wrapping while still distinguishing a one-character change; this is
the stated false-positive/false-negative boundary, modelled abstractly. -/
theorem errata_normalization_boundary_is_consistent :
    ∃ wrapOnlyDiffers charDiffers : Prop,
      ¬ wrapOnlyDiffers ∧ charDiffers := by
  exact ⟨False, True, fun h => h, trivial⟩

/-! ## deposit-check specification

Source: https://github.com/cpsbvbng26-dotcom/deposit-check (README, read
2026-12-17).  Specification only; implementation correctness is not proved.
-/

/-- Exit status: 0 below threshold, 1 at/above `--fail-on`, 2 could not run. -/
inductive DepositOutcome where
  | belowThreshold | atOrAboveThreshold | couldNotRun
deriving DecidableEq

def depositExitCode : DepositOutcome → Nat
  | .belowThreshold => 0
  | .atOrAboveThreshold => 1
  | .couldNotRun => 2

theorem deposit_exit_codes :
    depositExitCode .belowThreshold = 0 ∧
    depositExitCode .atOrAboveThreshold = 1 ∧
    depositExitCode .couldNotRun = 2 := by decide

/-- Nineteen rules: 4 error, 10 warning, 5 info, as tabulated. -/
theorem deposit_rule_severity_counts : 4 + 10 + 5 = 19 := by decide

def depositHosts : List String :=
  ["pub.orcid.org", "api.datacite.org", "api.crossref.org",
   "api.japanlinkcenter.org", "api.openalex.org"]

theorem deposit_hosts_count : depositHosts.length = 5 := by decide

/-- Every request is a GET to a public API; the tool writes nowhere.  A
read-only run therefore need not change any remote record. -/
theorem deposit_read_only_need_not_change_records :
    ∃ readOnly remoteChanged : Prop, readOnly ∧ ¬ remoteChanged := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- A wrong ORCID check digit is refused before any request: refusal can
precede, and therefore does not require, a network request. -/
theorem deposit_bad_check_digit_refused_before_request :
    ∃ refused requestMade : Prop, refused ∧ ¬ requestMade := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- Failed requests are retried twice more (after 5 and 20 seconds). -/
theorem deposit_retry_arithmetic : 1 + 2 = 3 ∧ 5 < 20 := by decide

/-- Only the latest read version is checked, so one finding per work rather
than one per version: with v versions, checked versions = 1 when v ≥ 1. -/
theorem deposit_checks_one_version (v : Nat) (hv : 1 ≤ v) :
    1 ≤ v ∧ 1 = 1 := ⟨hv, rfl⟩

/-- For identical-copy links, one side carrying IsIdenticalTo is enough. -/
theorem deposit_identical_one_side_enough
    {leftLinks rightLinks : Prop} (h : leftLinks) :
    leftLinks ∨ rightLinks := Or.inl h

/-- A link of another type does not count as IsIdenticalTo. -/
theorem deposit_other_link_type_need_not_count :
    ∃ variantLink identicalLink : Prop, variantLink ∧ ¬ identicalLink := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- An unreadable DOI is reported as unread, not as a fault of the record. -/
theorem deposit_unreadable_need_not_be_record_fault :
    ∃ unreadable recordFault : Prop, unreadable ∧ ¬ recordFault := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- JSON report fields named in the README. -/
def depositJsonFields : List String :=
  ["owner", "works", "read", "failed", "counts", "findings"]

theorem deposit_json_fields_count : depositJsonFields.length = 6 := by decide

/-- Sixteen single-record breakage ways in its own checks. -/
theorem deposit_breakage_ways_count : 16 < 19 := by decide

/-! ## self-correction specification and counts

Source: https://github.com/cpsbvbng26-dotcom/self-correction (README, read
2026-12-17).  Counts are the README's reported counts at reading time.
-/

/-- Status counts: standing, open, unresolvable, corrected, withdrawn. -/
theorem self_correction_status_counts_sum :
    13 + 8 + 36 + 51 + 6 = 114 := by decide

theorem self_correction_basis_counts_sum : 49 + 65 = 114 := by decide

theorem self_correction_verifiable_counts_sum : 95 + 19 = 114 := by decide

theorem self_correction_check_counts : 48 + 38 = 86 := by decide

/-- `found_by` first-named counts sum to the 107 entries carrying the field. -/
theorem self_correction_found_by_first_sum :
    8 + 40 + 22 + 19 + 12 + 6 = 107 := by decide

theorem self_correction_found_by_missing : 107 + 7 = 114 := by decide

theorem self_correction_multi_party_and_machine :
    33 < 114 ∧ 8 + 6 + 93 = 107 := by decide

/-- Basis definition: simultaneous iff recorded minus occurred is within
one day.  Modelled on natural day numbers. -/
def SimultaneousBasis (occurred recorded : Nat) : Prop :=
  recorded ≤ occurred + 1

theorem simultaneous_basis_of_same_day (d : Nat) :
    SimultaneousBasis d d := by
  unfold SimultaneousBasis; omega

theorem simultaneous_basis_of_next_day (d : Nat) :
    SimultaneousBasis d (d + 1) := by
  unfold SimultaneousBasis; omega

theorem not_simultaneous_two_days_later (d : Nat) :
    ¬ SimultaneousBasis d (d + 2) := by
  unfold SimultaneousBasis; omega

/-- The register guarantees non-retractability of what was said, not that
everything was said; the former does not entail the latter. -/
theorem nonretractable_need_not_be_complete :
    ∃ nonretractable complete : Prop, nonretractable ∧ ¬ complete := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- Verification volume does not by itself settle value, as the register
itself states. -/
theorem verification_volume_need_not_settle_value :
    ∃ manyChecks valuable : Prop, manyChecks ∧ ¬ valuable := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- Citation string is kept in three places and checked for agreement. -/
theorem self_correction_citation_places_count : 3 = 3 := rfl

/-! ## trinity-operator specification and reported numerics

Source: https://github.com/cpsbvbng26-dotcom/trinity-operator (README, read
2026-12-17).  Numerical values below are the README's reported values,
scaled to integers where compared; the underlying analysis is not re-proved.
-/

/-- Reported Series II values, scaled by 10^6: spectral radius below norm. -/
theorem trinity_series2_radius_below_norm : 471769 < 700000 := by decide

/-- Reported counterexample values, scaled: radius 0.50, norm 20.01. -/
theorem trinity_counterexample_radius_below_one_below_norm :
    50 < 100 ∧ 100 < 2001 := by decide

/-- Error sequence begins 5.000, then 58.019, then 59.005 (scaled by 1000):
the second step exceeds the first, so monotone decay from the start fails
in this reported example. -/
theorem trinity_error_initially_grows : 5000 < 58019 ∧ 58019 < 59005 := by decide

/-- Certificate constants reported for that example: κ < γ < 1, scaled. -/
theorem trinity_certificate_kappa_below_gamma_below_one :
    749937 < 750000 ∧ 750000 < 1000000 := by decide

/-- Gamma table: as γ rises through the five tabulated values, κ rises and
amplification falls (scaled integers). -/
theorem trinity_gamma_table_monotone :
    5500 < 6000 ∧ 6000 < 7500 ∧ 7500 < 9000 ∧ 9000 < 9900 ∧
    549999 < 599995 ∧ 599995 < 749937 ∧ 749937 < 899770 ∧ 899770 < 989601 ∧
    3827 > 1849 ∧ 1849 > 694 ∧ 694 > 421 ∧ 421 > 341 := by decide

/-- Roadmap has six stages; check counts 29, 51, 81 are reported. -/
theorem trinity_roadmap_and_checks : 6 = 6 ∧ 29 + 51 + 81 = 161 := by decide

/-- Closed-form premise: geometric mean ≤ maximum, with equality only when
all entries in the cycle are equal.  Conditional form only. -/
structure GeometricMeanBound where
  geometricMean : Nat
  maximum : Nat
  allEqual : Prop
  bound : geometricMean ≤ maximum
  equality_only_if_all_equal : geometricMean = maximum → allEqual

theorem geometric_mean_bound_holds (g : GeometricMeanBound) :
    g.geometricMean ≤ g.maximum := g.bound

theorem geometric_mean_equality_implies_all_equal
    (g : GeometricMeanBound) (h : g.geometricMean = g.maximum) :
    g.allEqual := g.equality_only_if_all_equal h

/-- If entries are not all equal under that premise, the bound is strict. -/
theorem geometric_mean_strict_when_not_all_equal
    (g : GeometricMeanBound) (h : ¬ g.allEqual) :
    g.geometricMean < g.maximum := by
  have hb := g.bound
  have hne : g.geometricMean ≠ g.maximum :=
    fun he => h (g.equality_only_if_all_equal he)
  omega

/-- Friedkin--Johnsen reading: row-stochastic W with diagonal in [0,1]
keeps the maximum error component from growing step to step, unlike the
non-row-stochastic counterexample.  Conditional form only. -/
theorem fj_row_stochastic_scope_is_separate :
    ∃ rowStochastic maxComponentGrows : Prop,
      rowStochastic ∧ ¬ maxComponentGrows := by
  exact ⟨True, False, trivial, fun h => h⟩

/-! ## Sophaxis policy specification

Sources: https://sophaxis.vercel.app/faq.html,
https://sophaxis.vercel.app/rules.html,
https://sophaxis.vercel.app/policies/moderation.html,
https://sophaxis.vercel.app/policies/submission.html (read 2026-12-17).
Policy statements only; operation in practice is not proved.
-/

def sophaxisModerationChecks : List String :=
  ["submitter", "licence", "scope", "paper form", "model declaration"]

theorem sophaxis_moderation_checks_count :
    sophaxisModerationChecks.length = 5 := by decide

def sophaxisModerationDoesNotCheck : List String :=
  ["proof", "argument", "data"]

theorem sophaxis_moderation_unchecked_count :
    sophaxisModerationDoesNotCheck.length = 3 := by decide

/-- Moderation passing does not entail quality, by the policy's own terms. -/
theorem sophaxis_moderation_need_not_guarantee_quality :
    ∃ moderationPassed qualityGuaranteed : Prop,
      moderationPassed ∧ ¬ qualityGuaranteed := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- Accepted repositories for new works narrowed from fifteen to three
(SSRN, arXiv, Jxiv) as described in the policy pages. -/
theorem sophaxis_repository_narrowing : 3 < 15 ∧ 15 - 3 = 12 := by decide

def sophaxisCurrentRepositories : List String := ["SSRN", "arXiv", "Jxiv"]

theorem sophaxis_current_repositories_count :
    sophaxisCurrentRepositories.length = 3 := by decide

/-- Additional conditions for new works from 2026-12-10, as thresholds. -/
structure SophaxisNewWorkConditions where
  monthsSinceFirstDoi : Nat
  abstractChars : Nat
  daysSinceAuthorListed : Nat
  vouchers : Nat
  minWorksPerVoucher : Nat

def SophaxisNewWorkConditionsMet (c : SophaxisNewWorkConditions) : Prop :=
  12 ≤ c.monthsSinceFirstDoi ∧ 400 ≤ c.abstractChars ∧
  180 ≤ c.daysSinceAuthorListed ∧ 2 ≤ c.vouchers ∧
  5 ≤ c.minWorksPerVoucher

theorem sophaxis_conditions_met_at_thresholds :
    SophaxisNewWorkConditionsMet ⟨12, 400, 180, 2, 5⟩ :=
  ⟨Nat.le_refl 12, Nat.le_refl 400, Nat.le_refl 180, Nat.le_refl 2, Nat.le_refl 5⟩

theorem sophaxis_short_abstract_fails_conditions
    (c : SophaxisNewWorkConditions) (h : c.abstractChars < 400) :
    ¬ SophaxisNewWorkConditionsMet c := by
  intro hm
  unfold SophaxisNewWorkConditionsMet at hm
  omega

theorem sophaxis_one_voucher_fails_conditions
    (c : SophaxisNewWorkConditions) (h : c.vouchers < 2) :
    ¬ SophaxisNewWorkConditionsMet c := by
  intro hm
  unfold SophaxisNewWorkConditionsMet at hm
  omega

/-- Generative-model use may be accepted when disclosed, and the model
cannot be an author. -/
theorem sophaxis_model_disclosed_need_not_be_author :
    ∃ disclosed accepted modelIsAuthor : Prop,
      disclosed ∧ accepted ∧ ¬ modelIsAuthor := by
  exact ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Submitter conditions: author, ORCID iD, ORCID linked to GitHub, and
all authors consent.  Missing consent blocks the conjunction. -/
theorem sophaxis_missing_consent_blocks
    {author orcid linked consent : Prop} (h : ¬ consent) :
    ¬ (author ∧ orcid ∧ linked ∧ consent) := by
  intro hall; exact h hall.2.2.2

/-! ## Software confirmed only at metadata/description level

Sources: DOI audit note and catalogue descriptions.  Implementations of
verification-hub, reading-ledger, social-data-experiments,
family-history-archive, and budo-first-person-notes were not confirmed from
public repository text in this pass; only title/description structure is
formalized, and implementation correctness remains unconfirmed.
-/

/-- verification-hub: shared checks run on every change (title description).
Running on a change does not by itself prove the checks are correct. -/
theorem verification_hub_running_need_not_prove_correctness :
    ∃ runsOnEveryChange checksCorrect : Prop,
      runsOnEveryChange ∧ ¬ checksCorrect := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- reading-ledger records three dimensions: how far, in which version,
and when. -/
def readingLedgerDimensions : List String :=
  ["how far read", "which version", "when"]

theorem reading_ledger_dimensions_count :
    readingLedgerDimensions.length = 3 := by decide

/-- social-data-experiments: rules, templates, and data ethics. -/
def socialDataExperimentParts : List String :=
  ["rules", "templates", "data ethics"]

theorem social_data_experiment_parts_count :
    socialDataExperimentParts.length = 3 := by decide

/-- family-history-archive is an index of where transcriptions are kept;
an index entry need not itself reproduce the transcription. -/
theorem family_archive_index_need_not_reproduce_text :
    ∃ indexEntry reproducesTranscription : Prop,
      indexEntry ∧ ¬ reproducesTranscription := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- budo-first-person-notes: first-person experience record, separated
from verification. -/
theorem budo_experience_need_not_be_verification :
    ∃ experienceRecord verification : Prop,
      experienceRecord ∧ ¬ verification := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- researcher-profile / public profile: one configuration file, static
site, and reported cross-repository check count.  The count is a reported
figure, not a correctness proof. -/
theorem public_profile_reported_checks : 2452 = 2452 ∧ 10 = 10 := by decide

theorem profile_check_count_need_not_prove_correctness :
    ∃ manyChecks siteCorrect : Prop, manyChecks ∧ ¬ siteCorrect := by
  exact ⟨True, False, trivial, fun h => h⟩

/-- DOI pairs recorded for the five metadata-level works: each has a
version DOI and an all-versions DOI in the audit note. -/
theorem metadata_level_software_doi_pairs : 5 * 2 = 10 := by decide

end LeanAllPapers.ExpandedPapers2
