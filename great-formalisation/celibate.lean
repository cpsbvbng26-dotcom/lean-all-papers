/-
Reconstruction of the argument of Takuya Nemoto, "The Nobility and Exemplarity of the
Celibate Individual" (v2, 2026), Zenodo, doi:10.5281/zenodo.22058254.
Ported to GreatFormalisation.Core from the module LeanAllPapers.Philosophy.NobilityCelibate
and LeanAllPapers.Universalization.CelibacyUniversal of
https://github.com/cpsbvbng26-dotcom/lean-all-papers, written with Claude Code (Anthropic).

MIT License. Copyright (c) 2026 Takuya Nemoto.
Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions: The above copyright notice and this
permission notice shall be included in all copies or substantial portions of the Software.
THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT
OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
import GreatFormalisation.Core

namespace GreatFormalisation.Ethics.NemotoCelibate

open GreatFormalisation.Core
open GreatFormalisation.Core.Proposition

/-! ## 1. From a fact about the population to a duty of the individual -/

/-- With a bridge premise from the fact that reproduction sustains the population to the
obligation to reproduce, the obligation follows. The bridge is the whole work. -/
theorem duty_with_bridge {W : Type} (O : Obligation W) (sustains reproduces : Proposition W)
    (bridge : Entails sustains (O reproduces)) (w : W) (h : sustains w) : O reproduces w :=
  bridge w h

/-- Two worlds: `true` is the actual world, where reproduction sustains the population;
the only deontically ideal world is `false`, where the individual does not reproduce. -/
def idealFrame : Frame Bool := fun _ v => v = false

/-- The obligation operator: necessity over the ideal worlds. -/
def O₀ : Obligation Bool := Operator.ofFrame idealFrame

def sustains₀ : Proposition Bool := top

def reproduces₀ : Proposition Bool := fun w => w = true

theorem idealFrame_serial : Frame.Serial idealFrame := fun _ => ⟨false, rfl⟩

/-- Main theorem. Even for a standard deontic operator (normal, and nothing both obligatory
and forbidden), the fact that reproduction sustains the population does not entail the
obligation to reproduce: here the fact holds and the obligation fails. -/
theorem function_does_not_entail_duty :
    ∃ (W : Type) (O : Obligation W) (sustains reproduces : Proposition W),
      StandardDeontic O ∧ ¬ Entails sustains (O reproduces) :=
  ⟨Bool, O₀, sustains₀, reproduces₀, standardDeontic_ofFrame idealFrame_serial,
    fun h => absurd (show false = true from h true trivial false rfl) (by decide)⟩

/-- In the same model, not reproducing is permitted, and in fact obligatory. -/
theorem not_reproducing_obligatory : O₀ (neg reproduces₀) true :=
  fun v hv => by
    show ¬ v = true
    rw [show v = false from hv]
    decide

/-! ## 2. Celibacy, value and duty -/

/-- Celibacy can have ethical value for someone while nobody has a duty of celibacy:
value for one does not entail a duty for all. -/
theorem value_for_one_not_duty_for_all :
    ∃ value duty : Property Unit Nat, value 0 () ∧ ∀ p, ¬ duty p () :=
  ⟨fun p _ => p = 0, fun _ _ => False, rfl, fun _ h => h⟩

/-- Exemplarity needs a bridge: if someone's being an exemplar makes it obligatory for
everyone to imitate, then everyone is obliged; without that bridge the model above stands. -/
theorem duty_with_imitation_bridge {W E : Type} (O : Obligation W) (exemplar : Proposition W)
    (imitates : Property W E) (bridge : ∀ p, Entails exemplar (O (imitates p))) (w : W)
    (hex : exemplar w) : ∀ p, O (imitates p) w :=
  fun p => bridge p w hex

/-! ## 3. Celibacy universalized -/

/-- Universal celibacy, together with the premise that every person has a reproducing parent,
leaves nobody at all: there is no person at that world. A consequence, not by itself a
contradiction. -/
theorem universal_celibacy_no_person {W E : Type} (celibate reproduces : Property W E)
    (parent : E → E) (w : W) (hdisj : ∀ p, celibate p w → ¬ reproduces p w)
    (hall : ∀ p, celibate p w) (hparent : ∀ c, reproduces (parent c) w) : E → False :=
  fun c => hdisj (parent c) (hall (parent c)) (hparent c)

/-- It becomes self-undermining only with a continuation requirement: some person exists. -/
theorem celibacy_contradicts_continuation {W E : Type} (celibate reproduces : Property W E)
    (parent : E → E) (w : W) (hdisj : ∀ p, celibate p w → ¬ reproduces p w)
    (hall : ∀ p, celibate p w) (hparent : ∀ c, reproduces (parent c) w)
    (continuation : Nonempty E) : False :=
  continuation.elim (universal_celibacy_no_person celibate reproduces parent w hdisj hall hparent)

/-- One person's celibacy does not universalize itself. -/
theorem individual_celibacy_not_universal :
    ∃ celibate : Property Unit Nat, celibate 0 () ∧ ¬ celibate 1 () :=
  ⟨fun p _ => p = 0, rfl, by decide⟩

/-! ## 4. The two conclusions come apart -/

/-- Not reproducing does not entail celibacy: at a world with contraception the individual
is sexually active and does not reproduce. So the first conclusion (no duty to reproduce)
does not support the second (celibacy as a form of self-sufficient happiness). -/
theorem not_reproducing_does_not_entail_celibacy :
    ∃ reproduces celibate : Proposition Unit, reproduces () = False ∧ celibate () = False ∧
      ¬ Entails (neg reproduces) celibate :=
  ⟨fun _ => False, fun _ => False, rfl, rfl, fun h => h () (fun x => x)⟩

end GreatFormalisation.Ethics.NemotoCelibate
