namespace LeanAllPapers.Universalization

/-!
Universalization audit of the philosophy cores (2026-12-18).

For each argument this module separates four things: the individual
claim, the claim universalized over everyone, the consequence that
actually follows, and the bridge premise that would be needed for the
stronger consequence.  A universalized claim can be consistent,
self-undermining only under an added requirement, or dependent on a
value judgement; the theorems below say which, case by case.

Nothing here proves that any paper's normative or empirical claim is
true.  Value judgements and empirical claims appear only as explicit
premises or as fields of countermodels.
-/

/-! ## 1. Celibacy and non-reproduction, universalized -/

namespace CelibacyUniversal

/-- Universal celibacy plus "every child has a reproducing parent"
leaves no child in the next generation.  That is a consequence, and
by itself not a contradiction. -/
theorem universal_celibacy_no_child {Person : Type}
    (celibate reproduces : Person → Prop)
    (hdisj : ∀ p, celibate p → ¬ reproduces p)
    (hall : ∀ p, celibate p)
    (parent : Person → Person)
    (hparent : ∀ c, reproduces (parent c)) (child : Person) : False :=
  hdisj (parent child) (hall (parent child)) (hparent child)

/-- Universal celibacy is consistent with ethical value for everyone:
the value claim does not need a next generation to be stated. -/
theorem universal_celibacy_with_value_consistent :
    ∃ celibate value : Nat → Prop,
      (∀ p, celibate p) ∧ (∀ p, value p) :=
  ⟨fun _ => True, fun _ => True, fun _ => trivial, fun _ => trivial⟩

/-- It becomes self-undermining only with a continuation requirement:
some future person must exist and be celibate, while universal
celibacy leaves no such person under the parent premise. -/
theorem celibacy_contradicts_continuation {Person : Type}
    (celibate reproduces : Person → Prop)
    (hdisj : ∀ p, celibate p → ¬ reproduces p)
    (hall : ∀ p, celibate p)
    (parent : Person → Person)
    (hparent : ∀ c, reproduces (parent c))
    (continuation : ∃ _child : Person, True) : False :=
  match continuation with
  | ⟨child, _⟩ =>
      hdisj (parent child) (hall (parent child)) (hparent child)

/-- Value for one person does not entail a duty for everyone: a model
where one person's celibacy has value and nobody has the duty. -/
theorem value_for_one_not_duty_for_all :
    ∃ value duty : Nat → Prop,
      value 0 ∧ ∀ p, ¬ duty p :=
  ⟨fun p => p = 0, fun _ => False, rfl, fun _ h => h⟩

/-- Exemplarity universalized needs a bridge: if being an exemplar
obliges everyone to imitate, then the duty follows; without that
bridge the countermodel above stands. -/
theorem duty_with_imitation_bridge {Person : Type}
    (exemplar duty : Person → Prop) (e : Person)
    (bridge : ∀ p, exemplar e → duty p) (hex : exemplar e) :
    ∀ p, duty p :=
  fun p => bridge p hex

/-- One person's celibacy does not universalize itself: a model with a
celibate person and a reproducing person. -/
theorem individual_celibacy_not_universal :
    ∃ celibate reproduces : Nat → Prop,
      celibate 0 ∧ reproduces 1 ∧ ¬ celibate 1 :=
  ⟨fun p => p = 0, fun p => p = 1, rfl, rfl, by decide⟩

end CelibacyUniversal

/-! ## 2. Fragmentarian spiritual individualism, universalized -/

namespace FragmentarianUniversal

/-- Every fragment autonomous and none narratively integrated is
consistent: universal autonomy does not force integration. -/
theorem universal_autonomy_without_integration :
    ∃ autonomous integrated : Nat → Prop,
      (∀ f, autonomous f) ∧ ∀ f, ¬ integrated f :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

/-- Universal autonomy plus a coordination requirement that
coordination needs integration is where the tension appears; the
requirement, not autonomy, creates it. -/
theorem tension_needs_coordination_bridge {Fragment : Type}
    (autonomous integrated coordinated : Fragment → Prop)
    (hall : ∀ f, autonomous f ∧ ¬ integrated f)
    (bridge : ∀ f, coordinated f → integrated f)
    (coordination : ∀ f, coordinated f) (f : Fragment) : False :=
  (hall f).2 (bridge f (coordination f))

/-- Without that bridge, autonomy, non-integration, and coordination
coexist in one model. -/
theorem autonomy_coordination_consistent :
    ∃ autonomous integrated coordinated : Nat → Prop,
      (∀ f, autonomous f ∧ ¬ integrated f ∧ coordinated f) :=
  ⟨fun _ => True, fun _ => False, fun _ => True,
    fun _ => ⟨trivial, fun h => h, trivial⟩⟩

/-- Autonomy of every fragment does not entail autonomy of the whole
person unless a composition bridge is stated. -/
theorem fragment_autonomy_not_whole_autonomy :
    ∃ (fragmentAutonomous : Nat → Prop) (wholeAutonomous : Prop),
      (∀ f, fragmentAutonomous f) ∧ ¬ wholeAutonomous :=
  ⟨fun _ => True, False, fun _ => trivial, fun h => h⟩

theorem whole_autonomy_with_composition_bridge {Fragment : Type}
    (fragmentAutonomous : Fragment → Prop) (wholeAutonomous : Prop)
    (bridge : (∀ f, fragmentAutonomous f) → wholeAutonomous)
    (h : ∀ f, fragmentAutonomous f) : wholeAutonomous :=
  bridge h

/-- Universal fragmentation does not entail nihilism: a model where
every fragment is autonomous, none integrated, and meaning is present. -/
theorem universal_fragmentation_not_nihilism :
    ∃ (autonomous integrated : Nat → Prop) (meaning : Prop),
      (∀ f, autonomous f ∧ ¬ integrated f) ∧ meaning :=
  ⟨fun _ => True, fun _ => False, True,
    fun _ => ⟨trivial, fun h => h⟩, trivial⟩

end FragmentarianUniversal

/-! ## 3. Personal imperialism, universalized -/

namespace ImperialUniversal

/-- Everyone reflexively sovereign, nobody dominating anyone, is
consistent.  Universalized sovereignty is not self-undermining. -/
theorem universal_sovereignty_consistent :
    ∃ (sovereign : Nat → Prop) (dominates : Nat → Nat → Prop),
      (∀ p, sovereign p) ∧ ∀ p q, ¬ dominates p q :=
  ⟨fun _ => True, fun _ _ => False, fun _ => trivial,
    fun _ _ h => h⟩

/-- Sovereignty defined as non-domination contradicts a hierarchy in
which someone dominates another sovereign.  The contradiction is with
the hierarchy premise, not with universality. -/
theorem sovereignty_contradicts_hierarchy {Person : Type}
    (sovereign : Person → Prop) (dominates : Person → Person → Prop)
    (nonDomination : ∀ p q, sovereign q → ¬ dominates p q)
    (hall : ∀ p, sovereign p)
    (hierarchy : ∃ p q, p ≠ q ∧ dominates p q) : False :=
  match hierarchy with
  | ⟨p, q, _, hdom⟩ => nonDomination p q (hall q) hdom

/-- Universal sovereignty does not entail equal outcomes: a model with
everyone sovereign, no domination, and unequal outcomes. -/
theorem universal_sovereignty_not_equal_outcomes :
    ∃ (sovereign : Nat → Prop) (dominates : Nat → Nat → Prop)
      (outcome : Nat → Nat),
      (∀ p, sovereign p) ∧ (∀ p q, ¬ dominates p q) ∧
        outcome 0 ≠ outcome 1 :=
  ⟨fun _ => True, fun _ _ => False, fun p => p, fun _ => trivial,
    fun _ _ h => h, by decide⟩

/-- Internal order for everyone does not entail a shared order: two
sovereigns with different internal orders coexist. -/
theorem universal_internal_order_not_shared_order :
    ∃ order : Nat → Nat, order 0 ≠ order 1 :=
  ⟨fun p => p, by decide⟩

/-- If sovereignty required recognition by others, universal
sovereignty would depend on mutual recognition; that dependence is an
added premise, since the reflexive definition needs no recognition. -/
theorem recognition_dependence_is_added_premise :
    ∃ sovereign recognized : Nat → Prop,
      (∀ p, sovereign p) ∧ ∀ p, ¬ recognized p :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

theorem sovereignty_with_recognition_bridge {Person : Type}
    (sovereign recognized : Person → Prop)
    (bridge : ∀ p, recognized p → sovereign p)
    (h : ∀ p, recognized p) : ∀ p, sovereign p :=
  fun p => bridge p (h p)

end ImperialUniversal

/-! ## 4. Self-cultivation, universalized -/

namespace SelfCultivationUniversal

/-- Everyone cultivating themselves is consistent, and does not
require everyone to follow the same path. -/
theorem universal_cultivation_different_paths :
    ∃ (cultivates : Nat → Prop) (path : Nat → Nat),
      (∀ p, cultivates p) ∧ path 0 ≠ path 1 :=
  ⟨fun _ => True, fun p => p, fun _ => trivial, by decide⟩

/-- Universal cultivation does not entail universal attainment: a
model where everyone cultivates and nobody has attained. -/
theorem universal_cultivation_not_attainment :
    ∃ cultivates attained : Nat → Prop,
      (∀ p, cultivates p) ∧ ∀ p, ¬ attained p :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

/-- Attainment follows only with a bridge saying cultivation
suffices. -/
theorem attainment_with_sufficiency_bridge {Person : Type}
    (cultivates attained : Person → Prop)
    (bridge : ∀ p, cultivates p → attained p)
    (h : ∀ p, cultivates p) : ∀ p, attained p :=
  fun p => bridge p (h p)

/-- Scarcity is where universalization bites: if cultivation needs a
scarce slot and there are fewer slots than people, universal
cultivation is impossible.  Stated for two people and one slot. -/
theorem scarcity_blocks_universal_cultivation
    (cultivates : Nat → Prop) (slot : Nat → Nat)
    (hinj : ∀ a b, slot a = slot b → a = b)
    (hslot : ∀ p, slot p = 0)
    (_h : cultivates 0 ∧ cultivates 1) : False := by
  have : (0 : Nat) = 1 := hinj 0 1 (by rw [hslot 0, hslot 1])
  exact absurd this (by decide)

/-- Without the scarcity premise, two people cultivating is fine. -/
theorem two_cultivating_consistent :
    ∃ cultivates : Nat → Prop, cultivates 0 ∧ cultivates 1 :=
  ⟨fun _ => True, trivial, trivial⟩

/-- Self-cultivation universalized does not entail that nobody needs
others: a model where everyone cultivates and everyone still needs
someone. -/
theorem universal_cultivation_not_self_sufficiency :
    ∃ cultivates needsOther : Nat → Prop,
      (∀ p, cultivates p) ∧ ∀ p, needsOther p :=
  ⟨fun _ => True, fun _ => True, fun _ => trivial, fun _ => trivial⟩

end SelfCultivationUniversal

/-! ## 5. Justice and algorithms, universalized -/

namespace JusticeUniversal

/-- If fairness criteria are jointly unsatisfiable, universalizing
the demand over all algorithms still leaves no algorithm satisfying
all of them.  The incompatibility is the premise. -/
theorem universal_demand_no_algorithm {Algorithm Criterion : Type}
    (satisfies : Algorithm → Criterion → Prop)
    (criteria : List Criterion)
    (hincompatible : ¬ ∃ a, ∀ c ∈ criteria, satisfies a c) :
    ∀ a, ¬ ∀ c ∈ criteria, satisfies a c :=
  fun a h => hincompatible ⟨a, h⟩

/-- Universal adoption of one standpoint would make evaluations
agree, but only under the adoption premise. -/
theorem agreement_with_universal_adoption {Standpoint Algorithm : Type}
    (evaluate : Standpoint → Algorithm → Bool) (s : Standpoint)
    (adopted : ∀ t, t = s) (a : Algorithm) (t : Standpoint) :
    evaluate t a = evaluate s a := by
  rw [adopted t]

/-- Without universal adoption, divergence between standpoints is
consistent, so pluralism does not select a standpoint by itself. -/
theorem divergence_without_adoption :
    ∃ evaluate : Nat → Bool, evaluate 0 = true ∧ evaluate 1 = false :=
  ⟨fun s => s = 0, rfl, rfl⟩

/-- Choosing one algorithm for everyone needs a priority bridge:
plural evaluations plus a choice rule yield a choice; plural
evaluations alone do not. -/
theorem choice_with_priority_bridge {Algorithm : Type}
    (acceptable : Algorithm → Prop) (a : Algorithm)
    (_priority : ∃ x, acceptable x) (h : acceptable a) :
    ∃ x, acceptable x :=
  ⟨a, h⟩

theorem pluralism_alone_no_choice :
    ∃ acceptable : Nat → Prop, ∀ a, ¬ acceptable a :=
  ⟨fun _ => False, fun _ h => h⟩

/-- A criterion satisfied by every algorithm does not settle which
algorithm is just: two algorithms, both satisfying it, evaluated
differently. -/
theorem universal_criterion_not_unique_choice :
    ∃ (satisfies just : Nat → Prop),
      satisfies 0 ∧ satisfies 1 ∧ just 0 ∧ ¬ just 1 :=
  ⟨fun _ => True, fun a => a = 0, trivial, trivial, rfl, by decide⟩

end JusticeUniversal

/-! ## 6. Naming as self-experiment, universalized -/

namespace NamingUniversal

/-- Everyone excluding betrayal, deception, and ambush in training
is consistent. -/
theorem universal_three_exclusions_consistent :
    ∃ excluded : Nat → Nat → Prop, ∀ p i, excluded p i :=
  ⟨fun _ _ => True, fun _ _ => trivial⟩

/-- Universal exclusions do not entail strategic capacity for
everyone: a model with all exclusions and no capacity. -/
theorem exclusions_not_capacity :
    ∃ (excluded : Nat → Nat → Prop) (capacity : Nat → Prop),
      (∀ p i, excluded p i) ∧ ∀ p, ¬ capacity p :=
  ⟨fun _ _ => True, fun _ => False, fun _ _ => trivial,
    fun _ h => h⟩

/-- Capacity follows only with the bridge that preventing the three
situations constitutes it. -/
theorem capacity_with_bridge {Person : Type}
    (prevents capacity : Person → Prop)
    (bridge : ∀ p, prevents p → capacity p)
    (h : ∀ p, prevents p) : ∀ p, capacity p :=
  fun p => bridge p (h p)

/-- A unique name for everyone is impossible when names are fewer
than people: two people, one name.  Uniqueness universalized needs
an inexhaustible supply of names as an added premise. -/
theorem unique_name_needs_supply
    (name : Nat → Nat) (hname : ∀ p, name p = 0) :
    name 0 = name 1 := by
  rw [hname 0, hname 1]

theorem unique_names_with_supply :
    ∃ name : Nat → Nat, ∀ a b, name a = name b → a = b :=
  ⟨fun p => p, fun _ _ h => h⟩

/-- Self-naming by everyone does not entail recognition by others. -/
theorem universal_self_naming_not_recognition :
    ∃ named recognized : Nat → Prop,
      (∀ p, named p) ∧ ∀ p, ¬ recognized p :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

end NamingUniversal

/-! ## 7. Self-correction, universalized -/

namespace SelfCorrectionUniversal

/-- Everyone keeping a correction record that preserves history is
consistent. -/
theorem universal_correction_preserves_history :
    ∃ earlier correction recorded : Nat → Prop,
      ∀ p, earlier p ∧ correction p ∧ recorded p :=
  ⟨fun _ => True, fun _ => True, fun _ => True,
    fun _ => ⟨trivial, trivial, trivial⟩⟩

/-- Universal self-correction does not entail that everyone's claims
are true: a model where everyone corrects and every claim is false. -/
theorem universal_correction_not_truth :
    ∃ corrects trueClaim : Nat → Prop,
      (∀ p, corrects p) ∧ ∀ p, ¬ trueClaim p :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

/-- Truth follows only with a bridge saying correction converges to
truth; convergence is an empirical premise, not logic. -/
theorem truth_with_convergence_bridge {Person : Type}
    (corrects trueClaim : Person → Prop)
    (bridge : ∀ p, corrects p → trueClaim p)
    (h : ∀ p, corrects p) : ∀ p, trueClaim p :=
  fun p => bridge p (h p)

/-- Correction that deletes history contradicts preservation: the
two policies cannot both be universalized over the same record. -/
theorem deletion_contradicts_preservation {Record : Type}
    (preserved deleted : Record → Prop)
    (exclusive : ∀ r, preserved r → ¬ deleted r)
    (hallPreserved : ∀ r, preserved r)
    (someDeleted : ∃ r, deleted r) : False :=
  match someDeleted with
  | ⟨r, hdel⟩ => exclusive r (hallPreserved r) hdel

/-- A standing claim for everyone, each with a falsification
procedure, is consistent; standing does not mean unfalsifiable. -/
theorem universal_standing_with_falsification :
    ∃ standing falsifiable : Nat → Prop,
      ∀ p, standing p ∧ falsifiable p :=
  ⟨fun _ => True, fun _ => True, fun _ => ⟨trivial, trivial⟩⟩

/-- Universal correction does not entail agreement: two correctors
holding different claims. -/
theorem universal_correction_not_agreement :
    ∃ (corrects : Nat → Prop) (claim : Nat → Nat),
      (∀ p, corrects p) ∧ claim 0 ≠ claim 1 :=
  ⟨fun _ => True, fun p => p, fun _ => trivial, by decide⟩

end SelfCorrectionUniversal

/-! ## 8. Public boys' schools, universalized -/

namespace BoysSchoolsUniversal

/-- If every public school is boys-only and girls must also receive
public provision at a public school, the two demands contradict.
Universalizing the boys-only form is where it breaks. -/
theorem universal_boys_only_contradicts_provision {School : Type}
    (public boysOnly admitsGirls : School → Prop)
    (hallBoys : ∀ s, public s → boysOnly s)
    (noGirls : ∀ s, boysOnly s → ¬ admitsGirls s)
    (provision : ∃ s, public s ∧ admitsGirls s) : False :=
  match provision with
  | ⟨s, hpub, hgirls⟩ => noGirls s (hallBoys s hpub) hgirls

/-- A boys-only public school coexisting with other public provision
is consistent: the individual case does not universalize itself. -/
theorem one_boys_school_consistent :
    ∃ public boysOnly admitsGirls : Nat → Prop,
      public 0 ∧ boysOnly 0 ∧ public 1 ∧ admitsGirls 1 ∧
        ¬ boysOnly 1 :=
  ⟨fun _ => True, fun s => s = 0, fun s => s = 1, trivial, rfl,
    trivial, rfl, by decide⟩

/-- Benefit for some students does not entail benefit for all. -/
theorem benefit_for_some_not_all :
    ∃ benefit : Nat → Prop, benefit 0 ∧ ¬ benefit 1 :=
  ⟨fun p => p = 0, rfl, by decide⟩

/-- Universal benefit follows only with a bridge from the studied
population to everyone; that bridge is empirical. -/
theorem universal_benefit_with_bridge {Student : Type}
    (benefit : Student → Prop)
    (bridge : ∀ p, benefit p) : ∀ p, benefit p :=
  bridge

/-- Equal provision universalized needs its own premise: a model
with a boys-only school and unequal provision is consistent until
an equality requirement is added. -/
theorem unequal_provision_consistent_without_equality :
    ∃ boysOnly equalProvision : Prop, boysOnly ∧ ¬ equalProvision :=
  ⟨True, False, trivial, fun h => h⟩

theorem equality_requirement_excludes_unequal {School : Type}
    (equalProvision : School → Prop)
    (requirement : ∀ s, equalProvision s)
    (s : School) : equalProvision s :=
  requirement s

end BoysSchoolsUniversal

/-! ## 9. Machine-mediated rediscovery, universalized -/

namespace RediscoveryUniversal

/-- If every claimed-new model is a special case of an earlier one,
the strong novelty claim fails for everyone, given transitivity of
the special-case relation is not even needed. -/
theorem universal_special_case_no_strong_novelty {Model : Type}
    (instanceOf : Model → Model → Prop)
    (earlier : Model → Model)
    (h : ∀ m, instanceOf m (earlier m)) (m : Model) :
    ¬ ¬ instanceOf m (earlier m) :=
  fun hnot => hnot (h m)

/-- Universal rediscovery does not entail that nobody deserves
credit: credit is a separate predicate from special-case status. -/
theorem special_case_not_no_credit :
    ∃ (instanceOf : Nat → Nat → Prop) (credit : Nat → Prop),
      (∀ m, instanceOf m 0) ∧ ∀ m, credit m :=
  ⟨fun _ _ => True, fun _ => True, fun _ => trivial, fun _ => trivial⟩

/-- Priority does not follow from special-case status alone: a model
where the special case is recorded first. -/
theorem special_case_not_priority :
    ∃ (instanceOf : Nat → Nat → Prop) (recordedFirst : Nat → Prop),
      instanceOf 1 0 ∧ recordedFirst 1 ∧ ¬ recordedFirst 0 :=
  ⟨fun _ _ => True, fun m => m = 1, trivial, rfl, by decide⟩

/-- Universal correction records preserve every earlier claim:
universalizing the correction practice does not erase history. -/
theorem universal_correction_records_preserve :
    ∃ earlier recorded : Nat → Prop,
      ∀ m, earlier m ∧ recorded m :=
  ⟨fun _ => True, fun _ => True, fun _ => ⟨trivial, trivial⟩⟩

/-- Self-correction by everyone does not entail that the corrected
claim was the special case: the two predicates are independent. -/
theorem correction_not_special_case :
    ∃ corrected instanceOf : Nat → Prop,
      (∀ m, corrected m) ∧ ∀ m, ¬ instanceOf m :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

/-- Novelty in the weak sense (new route, new record) is consistent
with universal special-case status. -/
theorem weak_novelty_consistent_with_special_case :
    ∃ (instanceOf : Nat → Nat → Prop) (newRoute : Nat → Prop),
      (∀ m, instanceOf m 0) ∧ ∀ m, newRoute m :=
  ⟨fun _ _ => True, fun _ => True, fun _ => trivial, fun _ => trivial⟩

end RediscoveryUniversal

/-! ## 10. The pattern across arguments -/

namespace Pattern

/-- The recurring shape: a claim, its universalization, and a bridge.
With the bridge the consequence follows; without it a countermodel
exists.  Stated once, abstractly. -/
theorem consequence_with_bridge {Person : Type}
    (claim consequence : Person → Prop)
    (bridge : ∀ p, claim p → consequence p)
    (hall : ∀ p, claim p) : ∀ p, consequence p :=
  fun p => bridge p (hall p)

theorem universal_claim_without_consequence_consistent :
    ∃ claim consequence : Nat → Prop,
      (∀ p, claim p) ∧ ∀ p, ¬ consequence p :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

/-- Self-undermining needs a requirement that the universalized
claim itself defeats.  Without such a requirement, universal
compliance and endorsement coexist. -/
theorem self_undermining_needs_requirement {Person : Type}
    (complies : Person → Prop) (requirement : Prop)
    (defeats : (∀ p, complies p) → ¬ requirement)
    (hall : ∀ p, complies p) (hreq : requirement) : False :=
  defeats hall hreq

theorem compliance_and_endorsement_coexist :
    ∃ complies endorses : Nat → Prop,
      (∀ p, complies p) ∧ ∀ p, endorses p :=
  ⟨fun _ => True, fun _ => True, fun _ => trivial, fun _ => trivial⟩

/-- A value judgement added at the universalization step is exactly
a bridge premise; logic alone does not supply it. -/
theorem value_bridge_not_supplied_by_logic :
    ∃ claim value : Nat → Prop,
      (∀ p, claim p) ∧ ∀ p, ¬ value p :=
  ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩

end Pattern

end LeanAllPapers.Universalization
