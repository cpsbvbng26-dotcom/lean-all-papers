namespace LeanAllPapers.Antinatalism

/-!
Antinatalism: logical cores of the main arguments and objections
(2026-12-18).

This module is neutral between the positions.  It formalizes only:

* which conclusions follow once a stated bridge premise is added;
* countermodels showing which conclusions do not follow without it;
* the exact extra premise that the "universalized antinatalism is
  self-undermining" objection needs in order to become a contradiction.

It does not prove that antinatalism is true or false, that creating a
person is permissible or impermissible, that existence is a harm or a
benefit, or any empirical claim about suffering, consent, identity, or
demography.  Value judgements and empirical claims appear only as
explicit premises or as fields of countermodels.
-/

/- ============================================================
   1. Universalization and the self-undermining objection

   Universal compliance means: nobody reproduces.  Together with the
   premise that every child has a reproducing parent, it implies that
   there is no next generation.  That consequence is not by itself a
   contradiction.  It becomes one only after adding a continuation
   requirement: the position must have future adherents, humanity must
   continue, extinction must be prevented, or something of that kind.
   ============================================================ -/

namespace Universalization

/-- Universal compliance plus "every child has a reproducing parent"
implies that no child exists. -/
theorem universal_compliance_no_child
    {Agent : Type} {reproduces : Agent → Prop}
    {childOf : Agent → Agent → Prop}
    (huniv : ∀ a, ¬ reproduces a)
    (hparent : ∀ c p, childOf c p → reproduces p) :
    ∀ c, ¬ ∃ p, childOf c p := by
  intro c h
  obtain ⟨p, hp⟩ := h
  exact huniv p (hparent c p hp)

/-- Universal compliance is consistent with present endorsement:
a two-agent model in which both endorse the position, neither
reproduces, and there is no child.  Extinction of the next generation
is a consequence here, not a contradiction. -/
theorem universal_compliance_consistent :
    ∃ (reproduces endorses : Bool → Prop)
      (childOf : Bool → Bool → Prop),
      (∀ a, endorses a) ∧ (∀ a, ¬ reproduces a) ∧
        (∀ c, ¬ ∃ p, childOf c p) := by
  refine ⟨fun _ => False, fun _ => True, fun _ _ => False,
    fun _ => trivial, fun _ h => h, ?_⟩
  intro c h
  obtain ⟨p, hp⟩ := h
  exact hp

/-- The objection succeeds once a continuation requirement is added:
if the position requires a future adherent who is somebody's child,
universal compliance contradicts that requirement. -/
theorem objection_with_continuation_requirement
    {Agent : Type} {reproduces : Agent → Prop}
    {childOf : Agent → Agent → Prop}
    (huniv : ∀ a, ¬ reproduces a)
    (hparent : ∀ c p, childOf c p → reproduces p)
    (hcontinue : ∃ c p, childOf c p) : False := by
  obtain ⟨c, p, hp⟩ := hcontinue
  exact huniv p (hparent c p hp)

/-- The continuation requirement is not entailed by endorsement plus
universal compliance: the consistent model above has endorsement and
universal compliance with no future adherent at all.  So the objection
needs the requirement as an independent premise. -/
theorem continuation_requirement_not_entailed :
    ∃ (reproduces endorses : Bool → Prop)
      (childOf : Bool → Bool → Prop),
      (∀ a, endorses a) ∧ (∀ a, ¬ reproduces a) ∧
        ¬ (∃ c p, childOf c p) := by
  refine ⟨fun _ => False, fun _ => True, fun _ _ => False,
    fun _ => trivial, fun _ h => h, ?_⟩
  rintro ⟨c, p, hp⟩
  exact hp

/-- One person's non-reproduction is not universal compliance and does
not imply that no child exists: another agent may reproduce. -/
theorem individual_nonreproduction_not_extinction :
    ∃ (reproduces : Bool → Prop) (childOf : Bool → Bool → Prop),
      ¬ reproduces false ∧ reproduces true ∧ ∃ c p, childOf c p := by
  refine ⟨fun a => a = true, fun c p => c = false ∧ p = true,
    by decide, rfl, false, true, rfl, rfl⟩

/-- If anybody reproduces, compliance is not universal.  The gap
between individual and universal compliance is exactly the other
agents' behaviour. -/
theorem some_reproduction_not_universal
    {Agent : Type} {reproduces : Agent → Prop}
    (h : ∃ a, reproduces a) : ¬ ∀ a, ¬ reproduces a := by
  obtain ⟨a, ha⟩ := h
  intro huniv
  exact huniv a ha

/-- Endorsement by existing agents does not require descendants:
endorsement is a present-tense predicate in this model, and it holds
while the child relation is empty. -/
theorem endorsement_without_descendants :
    ∃ (endorses : Bool → Prop) (childOf : Bool → Bool → Prop),
      (∀ a, endorses a) ∧ (∀ c, ¬ ∃ p, childOf c p) := by
  refine ⟨fun _ => True, fun _ _ => False, fun _ => trivial, ?_⟩
  intro c h
  obtain ⟨p, hp⟩ := h
  exact hp

/-- A stronger continuation requirement — adherents in every
generation, where each later generation consists of children of the
previous one — also contradicts universal compliance.  The
contradiction comes from the requirement, not from compliance alone. -/
theorem every_generation_requirement_contradicts
    {Agent : Type} {reproduces : Agent → Prop}
    {childOf : Agent → Agent → Prop} {adherentAt : Nat → Agent → Prop}
    (huniv : ∀ a, ¬ reproduces a)
    (hparent : ∀ c p, childOf c p → reproduces p)
    (hgen : ∃ a, adherentAt 1 a ∧ ∃ p, childOf a p) : False := by
  obtain ⟨a, -, p, hp⟩ := hgen
  exact huniv p (hparent a p hp)

/-- The extinction form of the objection, with its bridges made
explicit: universal compliance leads to extinction; extinction is
bad; what is bad in this way ought to be prevented; and that ought
excludes universal compliance.  Only with all of these does the
objection rule out universal compliance. -/
theorem extinction_objection_with_bridges
    {universalCompliance extinction extinctionBad oughtPrevent : Prop}
    (h1 : universalCompliance → extinction)
    (h2 : extinction → extinctionBad)
    (h3 : extinctionBad → oughtPrevent)
    (h4 : oughtPrevent → ¬ universalCompliance) :
    ¬ universalCompliance :=
  fun hu => h4 (h3 (h2 (h1 hu))) hu

/-- Without the value bridge, universal compliance and extinction are
consistent with extinction not being bad and no duty to prevent it.
Whether extinction is bad is a value premise, not a theorem. -/
theorem extinction_without_value_bridge_consistent :
    ∃ universalCompliance extinction extinctionBad oughtPrevent : Prop,
      universalCompliance ∧ extinction ∧
        ¬ extinctionBad ∧ ¬ oughtPrevent := by
  exact ⟨True, True, False, False, trivial, trivial,
    fun h => h, fun h => h⟩

/-- Universal compliance also does not by itself entail that the
position is false.  Truth of the position is a separate predicate;
a model has universal compliance, no next generation, and the
position true.  Refuting it needs a premise connecting truth to
continuation. -/
theorem compliance_does_not_refute_position :
    ∃ (reproduces : Bool → Prop) (positionTrue : Prop),
      (∀ a, ¬ reproduces a) ∧ positionTrue := by
  exact ⟨fun _ => False, True, fun _ h => h, trivial⟩

/-- Conversely, universal compliance does not entail that the position
is true either: the same compliance is consistent with the position
being false.  Compliance settles behaviour, not truth. -/
theorem compliance_does_not_prove_position :
    ∃ (reproduces : Bool → Prop) (positionTrue : Prop),
      (∀ a, ¬ reproduces a) ∧ ¬ positionTrue := by
  exact ⟨fun _ => False, False, fun _ h => h, fun h => h⟩

end Universalization

/- ============================================================
   2. Consent

   A person who does not yet exist cannot give prior consent, under
   the premise that consent requires an existing subject.  Whether
   that makes creation impermissible depends on a further bridge:
   that prior consent is necessary for permissibility.  Retrospective
   consent and proxy consent are different predicates from prior
   consent; neither is identical to it by definition.
   ============================================================ -/

namespace Consent

/-- If consent requires an existing subject and the subject does not
exist before creation, there is no prior consent. -/
theorem no_prior_consent
    {existsBefore priorConsent : Prop}
    (hreq : priorConsent → existsBefore)
    (hnot : ¬ existsBefore) : ¬ priorConsent :=
  fun h => hnot (hreq h)

/-- Absence of prior consent alone does not entail impermissibility:
a model with no prior consent and creation permissible.  The missing
piece is the bridge premise. -/
theorem no_consent_alone_not_impermissible :
    ∃ priorConsent permissible : Prop,
      ¬ priorConsent ∧ permissible := by
  exact ⟨False, True, fun h => h, trivial⟩

/-- With the bridge premise — permissibility requires prior consent —
absence of prior consent does imply impermissibility. -/
theorem impermissible_with_consent_bridge
    {priorConsent permissible : Prop}
    (hbridge : permissible → priorConsent)
    (hnot : ¬ priorConsent) : ¬ permissible :=
  fun h => hnot (hbridge h)

/-- Retrospective consent is not prior consent: a model in which the
created person later consents (or endorses having been created) while
prior consent is absent. -/
theorem retrospective_is_not_prior :
    ∃ priorConsent retrospectiveConsent : Prop,
      retrospectiveConsent ∧ ¬ priorConsent := by
  exact ⟨False, True, trivial, fun h => h⟩

/-- Retrospective consent yields permissibility only under a bridge
saying that retrospective consent suffices. -/
theorem permissible_with_retrospective_bridge
    {retrospectiveConsent permissible : Prop}
    (hbridge : retrospectiveConsent → permissible)
    (h : retrospectiveConsent) : permissible :=
  hbridge h

/-- Proxy consent is not the subject's prior consent: a model with
proxy consent present and prior consent absent. -/
theorem proxy_is_not_prior :
    ∃ priorConsent proxyConsent : Prop,
      proxyConsent ∧ ¬ priorConsent := by
  exact ⟨False, True, trivial, fun h => h⟩

/-- Absence of consent alone does not entail harm either: harm is a
separate predicate, and a model has no prior consent and no harm. -/
theorem no_consent_alone_not_harm :
    ∃ priorConsent harm : Prop, ¬ priorConsent ∧ ¬ harm := by
  exact ⟨False, False, fun h => h, fun h => h⟩

/-- Harm plus non-consent yields wrongness only under the bridge that
non-consensual imposition of harm is wrong. -/
theorem wrong_with_imposition_bridge
    {harm priorConsent wrong : Prop}
    (hbridge : harm → ¬ priorConsent → wrong)
    (hh : harm) (hc : ¬ priorConsent) : wrong :=
  hbridge hh hc

/-- Harm plus non-consent without that bridge is consistent with the
act not being wrong in the model.  The bridge is doing the work. -/
theorem harm_and_nonconsent_without_bridge :
    ∃ harm priorConsent wrong : Prop,
      harm ∧ ¬ priorConsent ∧ ¬ wrong := by
  exact ⟨True, False, False, trivial, fun h => h, fun h => h⟩

end Consent

/- ============================================================
   3. Harm, pleasure, and the asymmetry

   Values are integers.  The asymmetry premises say: absence of pain
   in non-existence is good, absence of pleasure in non-existence is
   not bad.  Even granting those, non-existence comes out better only
   with a magnitude premise comparing pleasure against pain plus the
   value of avoided pain.  A symmetric valuation can rank existence
   higher.  Which valuation is right is a value premise.
   ============================================================ -/

namespace Asymmetry

/-- With the magnitude premise — pleasure is less than pain plus the
value assigned to avoided pain — non-existence ranks above existence
under the stated accounting. -/
theorem nonexistence_better_with_magnitude
    {pleasure pain avoidedPainValue : Int}
    (hmag : pleasure < pain + avoidedPainValue) :
    pleasure - pain < avoidedPainValue := by omega

/-- The asymmetry labels alone do not fix the ranking: with pleasure
10, pain 1, and avoided-pain value 1, existence (9) ranks above
non-existence (1) under the same accounting.  A magnitude premise is
indispensable. -/
theorem asymmetry_without_magnitude_countermodel :
    ¬ ((10 : Int) - 1 < 1) := by decide

/-- Pain being present does not by itself make a life net-negative:
if pleasure exceeds pain, the net is positive. -/
theorem pain_alone_not_net_negative
    {pleasure pain : Int} (_hpain : 0 < pain)
    (hmore : pain < pleasure) : 0 < pleasure - pain := by omega

/-- Guaranteed suffering plus a net-negative premise does give a
negative net value; the net-negative part is the extra premise. -/
theorem net_negative_with_premise
    {pleasure pain : Int} (_hpain : 0 < pain)
    (hnet : pleasure < pain) : pleasure - pain < 0 := by omega

/-- A symmetric valuation — absence of pleasure counts against
non-existence just as absence of pain counts for it — can rank
existence above non-existence.  Rejecting symmetry is a premise of
the asymmetry argument, not a consequence of the arithmetic. -/
theorem symmetric_valuation_countermodel :
    ∃ pleasure pain : Int,
      0 < pain ∧ pain < pleasure ∧
        (pleasure - pain) > (pain - pleasure) := by
  exact ⟨10, 1, by decide, by decide, by decide⟩

/-- Suffering above a threshold yields impermissibility only under a
threshold bridge premise. -/
theorem impermissible_with_threshold_bridge
    {suffering threshold : Int} {permissible : Prop}
    (hbridge : threshold < suffering → ¬ permissible)
    (h : threshold < suffering) : ¬ permissible :=
  hbridge h

/-- Suffering above the same threshold without the bridge is
consistent with permissibility in the model, for example under a
net-benefit or rights-based bridge instead. -/
theorem suffering_without_bridge_consistent :
    ∃ (suffering threshold : Int) (permissible : Prop),
      threshold < suffering ∧ permissible := by
  exact ⟨10, 1, True, by decide, trivial⟩

/-- A positive risk of serious suffering does not by itself entail
impermissibility: risk magnitude and a risk bridge are separate.
Model: risk is positive and creation is permissible. -/
theorem positive_risk_alone_not_impermissible :
    ∃ (risk : Int) (permissible : Prop), 0 < risk ∧ permissible := by
  exact ⟨1, True, by decide, trivial⟩

/-- With a zero-tolerance risk bridge — any positive risk of this
kind makes creation impermissible — positive risk does yield
impermissibility.  Zero tolerance is the load-bearing premise. -/
theorem impermissible_with_zero_tolerance_bridge
    {risk : Int} {permissible : Prop}
    (hbridge : 0 < risk → ¬ permissible)
    (h : 0 < risk) : ¬ permissible :=
  hbridge h

end Asymmetry

/- ============================================================
   4. Non-identity

   Same-person comparative harm requires the same subject in both
   outcomes, worse off in the actual one.  If a different act would
   have produced a different person, that specific comparison has no
   subject.  Impersonal badness and threshold harm are different
   predicates and can still be asserted, but each needs its own
   bridge to a conclusion about permissibility.
   ============================================================ -/

namespace NonIdentity

/-- Same-person comparative harm: the alternative person is the actual
person, and would have had higher welfare. -/
def SamePersonHarm {Person : Type} (actual alternative : Person)
    (welfareActual welfareAlternative : Int) : Prop :=
  alternative = actual ∧ welfareActual < welfareAlternative

/-- If the alternative act produces a different person, there is no
same-person comparative harm, whatever the welfare numbers are. -/
theorem different_person_no_same_person_harm
    {Person : Type} {actual alternative : Person}
    {welfareActual welfareAlternative : Int}
    (hdiff : alternative ≠ actual) :
    ¬ SamePersonHarm actual alternative
      welfareActual welfareAlternative :=
  fun h => hdiff h.1

/-- If identity is preserved across the alternatives and welfare would
have been higher, same-person comparative harm does hold by the
definition. -/
theorem same_person_worse_is_harm
    {Person : Type} {actual : Person}
    {welfareActual welfareAlternative : Int}
    (h : welfareActual < welfareAlternative) :
    SamePersonHarm actual actual welfareActual welfareAlternative :=
  ⟨rfl, h⟩

/-- No same-person harm is consistent with impersonal badness: the
actual outcome can be impersonally worse while no identical subject
is worse off.  The two predicates must not be conflated. -/
theorem impersonal_bad_without_same_person_harm :
    ∃ (actual alternative : Bool) (impersonalBad : Prop),
      alternative ≠ actual ∧ impersonalBad ∧
        ¬ SamePersonHarm actual alternative 0 10 := by
  refine ⟨false, true, True, by decide, trivial, ?_⟩
  exact different_person_no_same_person_harm (by decide)

/-- Impersonal badness yields impermissibility only under an
impersonal bridge premise. -/
theorem impermissible_with_impersonal_bridge
    {impersonalBad permissible : Prop}
    (hbridge : impersonalBad → ¬ permissible)
    (h : impersonalBad) : ¬ permissible :=
  hbridge h

/-- Threshold harm does not need identity comparison: welfare below a
stated threshold is below it regardless of who would otherwise have
existed.  Whether the threshold is the right one is a value premise. -/
theorem threshold_harm_identity_independent
    {welfareActual threshold : Int}
    (h : welfareActual < threshold) :
    welfareActual < threshold := h

/-- Comparative harm against non-existence needs a subject in the
non-existence outcome.  Under the premise that there is no such
subject, the same-person comparison cannot be formed; this blocks
that comparison only, not impersonal or threshold claims. -/
theorem no_subject_no_comparison
    {subjectInNonexistence comparativeHarm : Prop}
    (hreq : comparativeHarm → subjectInNonexistence)
    (hnot : ¬ subjectInNonexistence) : ¬ comparativeHarm :=
  fun h => hnot (hreq h)

/-- Identity-dependence premise made explicit: if the alternative act
would have produced a different person, same-person harm fails; the
identity premise is empirical/metaphysical and is not proved here. -/
theorem identity_dependence_blocks_same_person_harm
    {Person : Type} {actual alternative : Person}
    {welfareActual welfareAlternative : Int}
    (hidentity : alternative ≠ actual) :
    ¬ SamePersonHarm actual alternative
      welfareActual welfareAlternative :=
  different_person_no_same_person_harm hidentity

end NonIdentity

/- ============================================================
   5. Duties and their bridges

   A duty to reproduce and a duty not to reproduce each need bridge
   premises.  Social need, ability, fair share, and reasonable cost
   are separate conditions on one side; harm risk, non-consent, and a
   moral bridge are separate conditions on the other.  If both duties
   are asserted, a consistency or priority premise decides whether
   that is a contradiction or a dilemma.
   ============================================================ -/

namespace Duties

structure ReproduceCase where
  socialNeed : Prop
  ability : Prop
  fairShare : Prop
  reasonableCost : Prop
  duty : Prop

/-- With a bridge requiring all four conditions, the four together
yield the duty. -/
theorem duty_with_full_bridge
    {c : ReproduceCase}
    (hbridge : c.socialNeed → c.ability → c.fairShare →
      c.reasonableCost → c.duty)
    (h1 : c.socialNeed) (h2 : c.ability)
    (h3 : c.fairShare) (h4 : c.reasonableCost) : c.duty :=
  hbridge h1 h2 h3 h4

/-- Social need alone does not entail the duty: a model with social
need and no duty. -/
theorem social_need_alone_not_duty :
    ∃ c : ReproduceCase, c.socialNeed ∧ ¬ c.duty := by
  exact ⟨⟨True, False, False, False, False⟩, trivial, fun h => h⟩

/-- Social need, ability, and fair share without reasonable cost do
not entail the duty either; cost is an independent condition in this
model. -/
theorem unreasonable_cost_countermodel :
    ∃ c : ReproduceCase,
      c.socialNeed ∧ c.ability ∧ c.fairShare ∧
        ¬ c.reasonableCost ∧ ¬ c.duty := by
  exact ⟨⟨True, True, True, False, False⟩, trivial, trivial, trivial,
    fun h => h, fun h => h⟩

/-- Ability alone does not entail the duty. -/
theorem ability_alone_not_duty :
    ∃ c : ReproduceCase, c.ability ∧ ¬ c.duty := by
  exact ⟨⟨False, True, False, False, False⟩, trivial, fun h => h⟩

structure NotReproduceCase where
  harmRisk : Prop
  nonConsent : Prop
  moralBridge : Prop
  dutyNot : Prop

/-- Harm risk, non-consent, and the moral bridge together yield the
duty not to reproduce, under a bridge stated in that form. -/
theorem duty_not_with_bridge
    {c : NotReproduceCase}
    (hbridge : c.harmRisk → c.nonConsent → c.moralBridge → c.dutyNot)
    (h1 : c.harmRisk) (h2 : c.nonConsent) (h3 : c.moralBridge) :
    c.dutyNot :=
  hbridge h1 h2 h3

/-- Harm risk alone does not entail the duty not to reproduce. -/
theorem harm_risk_alone_not_duty_not :
    ∃ c : NotReproduceCase, c.harmRisk ∧ ¬ c.dutyNot := by
  exact ⟨⟨True, False, False, False⟩, trivial, fun h => h⟩

/-- Harm risk plus non-consent without the moral bridge still does not
entail the duty not to reproduce in the model. -/
theorem harm_and_nonconsent_without_moral_bridge :
    ∃ c : NotReproduceCase,
      c.harmRisk ∧ c.nonConsent ∧ ¬ c.moralBridge ∧ ¬ c.dutyNot := by
  exact ⟨⟨True, True, False, False⟩, trivial, trivial,
    fun h => h, fun h => h⟩

/-- Both duties together contradict a consistency premise that they
cannot both hold.  The contradiction is with that premise. -/
theorem both_duties_contradict_consistency
    {duty dutyNot : Prop}
    (hcons : ¬ (duty ∧ dutyNot))
    (h : duty ∧ dutyNot) : False :=
  hcons h

/-- Without the consistency premise, both duties holding at once is a
consistent model: a moral dilemma is formally representable, and
ruling it out is an extra premise. -/
theorem both_duties_dilemma_consistent :
    ∃ duty dutyNot : Prop, duty ∧ dutyNot := by
  exact ⟨True, True, trivial, trivial⟩

/-- A priority premise resolves the pair in one direction; which
priority holds is a value premise, not derived here. -/
theorem priority_resolves
    {duty dutyNot oughtNot : Prop}
    (hpriority : duty → dutyNot → oughtNot)
    (h1 : duty) (h2 : dutyNot) : oughtNot :=
  hpriority h1 h2

end Duties

end LeanAllPapers.Antinatalism
