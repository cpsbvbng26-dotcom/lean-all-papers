namespace LeanAllPapers.Consistency

/-!
Consistency and independence cores (2026-12-18).

Generalized, public parts of a theoretical-consistency audit.  The theorems
verify only implications from stated definitions/premises and the existence
of models (consistency and independence).  They do not prove value
judgements, empirical claims, the truth of any statute, or the correctness
of any running implementation.
-/

/- ============================================================
   1. Six independent constraints: consistency and independence
   Six abstract boolean flags, each required to be false.
   ============================================================ -/

structure SixFlagState where
  flag1 : Bool
  flag2 : Bool
  flag3 : Bool
  flag4 : Bool
  flag5 : Bool
  flag6 : Bool
deriving DecidableEq

namespace SixConstraints

/-- 6条件を個別述語として定義する。 -/
def C1 (s : SixFlagState) : Prop := s.flag1 = false
def C2 (s : SixFlagState) : Prop := s.flag2 = false
def C3 (s : SixFlagState) : Prop := s.flag3 = false
def C4 (s : SixFlagState) : Prop := s.flag4 = false
def C5 (s : SixFlagState) : Prop := s.flag5 = false
def C6 (s : SixFlagState) : Prop := s.flag6 = false

def AllSix (s : SixFlagState) : Prop :=
  C1 s ∧ C2 s ∧ C3 s ∧ C4 s ∧ C5 s ∧ C6 s

/-- 無矛盾性: 6条件を同時に満たす模型が存在する。 -/
theorem consistent : ∃ s : SixFlagState, AllSix s :=
  ⟨⟨false, false, false, false, false, false⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 独立性1: C1だけを落としても他5条件は保たれる（C1は他から導かれない）。 -/
theorem independent1 :
    ∃ s : SixFlagState, ¬ C1 s ∧ C2 s ∧ C3 s ∧ C4 s ∧ C5 s ∧ C6 s :=
  ⟨⟨true, false, false, false, false, false⟩, by simp [C1], rfl, rfl, rfl, rfl, rfl⟩

theorem independent2 :
    ∃ s : SixFlagState, C1 s ∧ ¬ C2 s ∧ C3 s ∧ C4 s ∧ C5 s ∧ C6 s :=
  ⟨⟨false, true, false, false, false, false⟩, rfl, by simp [C2], rfl, rfl, rfl, rfl⟩

theorem independent3 :
    ∃ s : SixFlagState, C1 s ∧ C2 s ∧ ¬ C3 s ∧ C4 s ∧ C5 s ∧ C6 s :=
  ⟨⟨false, false, true, false, false, false⟩, rfl, rfl, by simp [C3], rfl, rfl, rfl⟩

theorem independent4 :
    ∃ s : SixFlagState, C1 s ∧ C2 s ∧ C3 s ∧ ¬ C4 s ∧ C5 s ∧ C6 s :=
  ⟨⟨false, false, false, true, false, false⟩, rfl, rfl, rfl, by simp [C4], rfl, rfl⟩

theorem independent5 :
    ∃ s : SixFlagState, C1 s ∧ C2 s ∧ C3 s ∧ C4 s ∧ ¬ C5 s ∧ C6 s :=
  ⟨⟨false, false, false, false, true, false⟩, rfl, rfl, rfl, rfl, by simp [C5], rfl⟩

theorem independent6 :
    ∃ s : SixFlagState, C1 s ∧ C2 s ∧ C3 s ∧ C4 s ∧ C5 s ∧ ¬ C6 s :=
  ⟨⟨false, false, false, false, false, true⟩, rfl, rfl, rfl, rfl, rfl, by simp [C6]⟩

/-- どの1条件も、残り5条件の連言からは導かれない（独立性のまとめ）。 -/
theorem no_condition_implied_by_others :
    (¬ ∀ s : SixFlagState, C2 s ∧ C3 s ∧ C4 s ∧ C5 s ∧ C6 s → C1 s) ∧
    (¬ ∀ s : SixFlagState, C1 s ∧ C3 s ∧ C4 s ∧ C5 s ∧ C6 s → C2 s) ∧
    (¬ ∀ s : SixFlagState, C1 s ∧ C2 s ∧ C4 s ∧ C5 s ∧ C6 s → C3 s) ∧
    (¬ ∀ s : SixFlagState, C1 s ∧ C2 s ∧ C3 s ∧ C5 s ∧ C6 s → C4 s) ∧
    (¬ ∀ s : SixFlagState, C1 s ∧ C2 s ∧ C3 s ∧ C4 s ∧ C6 s → C5 s) ∧
    (¬ ∀ s : SixFlagState, C1 s ∧ C2 s ∧ C3 s ∧ C4 s ∧ C5 s → C6 s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · obtain ⟨s, hn, h2, h3, h4, h5, h6⟩ := independent1
    exact hn (h s ⟨h2, h3, h4, h5, h6⟩)
  · obtain ⟨s, h1, hn, h3, h4, h5, h6⟩ := independent2
    exact hn (h s ⟨h1, h3, h4, h5, h6⟩)
  · obtain ⟨s, h1, h2, hn, h4, h5, h6⟩ := independent3
    exact hn (h s ⟨h1, h2, h4, h5, h6⟩)
  · obtain ⟨s, h1, h2, h3, hn, h5, h6⟩ := independent4
    exact hn (h s ⟨h1, h2, h3, h5, h6⟩)
  · obtain ⟨s, h1, h2, h3, h4, hn, h6⟩ := independent5
    exact hn (h s ⟨h1, h2, h3, h4, h6⟩)
  · obtain ⟨s, h1, h2, h3, h4, h5, hn⟩ := independent6
    exact hn (h s ⟨h1, h2, h3, h4, h5⟩)

end SixConstraints

/- ============================================================
   2. Performance-only fee core
   報酬 = 増分粗利が閾値以下なら0、それ以外は
          min(キャップ, 増分粗利 × 割合)（割合 = rateNum / rateDen）
   ============================================================ -/

namespace PerformanceFee

/-- 完全成果型報酬。gain=増分粗利、threshold=閾値、cap=上限。 -/
def reward (gain threshold rateNum rateDen cap : Nat) : Nat :=
  if gain ≤ threshold then 0
  else min cap ((gain * rateNum) / rateDen)

/-- 増分粗利が閾値以下なら報酬0。 -/
theorem reward_zero_below_threshold
    (gain threshold rateNum rateDen cap : Nat) (h : gain ≤ threshold) :
    reward gain threshold rateNum rateDen cap = 0 := by
  unfold reward
  rw [if_pos h]

/-- 報酬はキャップ以下。 -/
theorem reward_le_cap (gain threshold rateNum rateDen cap : Nat) :
    reward gain threshold rateNum rateDen cap ≤ cap := by
  unfold reward
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- 報酬は増分粗利の一定割合以下（rateDen 倍した形で除算を避ける）:
    reward × rateDen ≤ gain × rateNum。 -/
theorem reward_le_rate (gain threshold rateNum rateDen cap : Nat) :
    reward gain threshold rateNum rateDen cap * rateDen ≤ gain * rateNum := by
  unfold reward
  split
  · simp
  · calc min cap ((gain * rateNum) / rateDen) * rateDen
        ≤ ((gain * rateNum) / rateDen) * rateDen :=
          Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      _ ≤ gain * rateNum := Nat.div_mul_le_self _ _

/-- 単調性: 増分粗利が増えて報酬が下がることはない。 -/
theorem reward_mono_gain (threshold rateNum rateDen cap : Nat)
    {a b : Nat} (h : a ≤ b) :
    reward a threshold rateNum rateDen cap ≤
    reward b threshold rateNum rateDen cap := by
  unfold reward
  by_cases ha : a ≤ threshold
  · rw [if_pos ha]; exact Nat.zero_le _
  · by_cases hb : b ≤ threshold
    · omega
    · rw [if_neg ha, if_neg hb]
      have hd : a * rateNum / rateDen ≤ b * rateNum / rateDen := by
        cases rateDen with
        | zero => simp
        | succ d =>
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos d)]
          exact Nat.le_trans (Nat.div_mul_le_self _ _)
            (Nat.mul_le_mul_right rateNum h)
      omega

/-- キャップを上げても報酬は下がらない（キャップに関する単調性）。 -/
theorem reward_mono_cap (gain threshold rateNum rateDen : Nat)
    {c₁ c₂ : Nat} (h : c₁ ≤ c₂) :
    reward gain threshold rateNum rateDen c₁ ≤
    reward gain threshold rateNum rateDen c₂ := by
  unfold reward
  split
  · exact Nat.le_refl _
  · omega

/-- 閾値を上げても報酬は増えない。 -/
theorem reward_antitone_threshold (gain rateNum rateDen cap : Nat)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    reward gain t₂ rateNum rateDen cap ≤
    reward gain t₁ rateNum rateDen cap := by
  unfold reward
  by_cases h₂ : gain ≤ t₂
  · rw [if_pos h₂]; exact Nat.zero_le _
  · by_cases h₁ : gain ≤ t₁
    · omega
    · rw [if_neg h₂, if_neg h₁]
      exact Nat.le_refl _

/-- 非自明性: 閾値超・割合正・キャップ正なら報酬が正になる例がある。 -/
theorem reward_positive_example :
    reward 1000 100 1 2 10000 = 500 := by decide

/-- キャップが効く例: 割合計算がキャップを超えれば報酬はキャップに張り付く。 -/
theorem reward_cap_binds_example :
    reward 1000 100 1 2 300 = 300 := by decide

end PerformanceFee

/- ============================================================
   3. Dual eligibility under a no-education-requirement premise
   「学歴要件なし」という前提の下での条件付き含意のみ。
   法令が実際にそうであるか（法令の真偽）は証明しない。
   ============================================================ -/

namespace DualEligibility

inductive Exam where
  | examA
  | examB
deriving DecidableEq

structure Person where
  education : Nat     -- 学歴水準（抽象値）
  otherReq  : Bool    -- 学歴以外の要件を満たすか
deriving DecidableEq

/-- 前提（仮定として置く。真偽は証明しない）:
    両試験とも、受験資格は学歴以外の要件のみで決まる。 -/
def NoEducationRequirement
    (eligible : Exam → Person → Prop) : Prop :=
  ∀ (e : Exam) (p : Person), eligible e p ↔ p.otherReq = true

/-- 条件付き含意: 前提の下では、学歴以外の要件が同じ二人は
    学歴が違っても受験資格が一致する（資格は学歴に依存しない）。 -/
theorem eligibility_independent_of_education
    (eligible : Exam → Person → Prop)
    (hpremise : NoEducationRequirement eligible)
    (e : Exam) (p q : Person) (h : p.otherReq = q.otherReq) :
    eligible e p ↔ eligible e q := by
  rw [hpremise e p, hpremise e q, h]

/-- 条件付き含意: 前提の下では、学歴水準が最低（0）でも
    学歴以外の要件を満たせば両試験とも受験資格がある。 -/
theorem lowest_education_can_be_eligible
    (eligible : Exam → Person → Prop)
    (hpremise : NoEducationRequirement eligible)
    (e : Exam) :
    eligible e ⟨0, true⟩ := by
  rw [hpremise]

/-- 前提と両立する模型の存在（前提自体は無矛盾）。 -/
theorem premise_consistent :
    ∃ eligible : Exam → Person → Prop, NoEducationRequirement eligible :=
  ⟨fun _ p => p.otherReq = true, fun _ _ => Iff.rfl⟩

/-- 両資格の両立: 前提の下で、同一人物が両試験の資格を同時に持ちうる。 -/
theorem dual_eligibility_possible
    (eligible : Exam → Person → Prop)
    (hpremise : NoEducationRequirement eligible) :
    ∃ p : Person, eligible Exam.examA p ∧ eligible Exam.examB p :=
  ⟨⟨0, true⟩,
   lowest_education_can_be_eligible eligible hpremise Exam.examA,
   lowest_education_can_be_eligible eligible hpremise Exam.examB⟩

end DualEligibility

/- ============================================================
   4. Meritocratic evaluation core (determinism and monotonicity models)
   ============================================================ -/

namespace Meritocracy

/-- 単調性（Mathlib不使用のため自前定義）。 -/
def Mono (f : Nat → Nat) : Prop := ∀ a b : Nat, a ≤ b → f a ≤ f b

/-- 決定性: 評価が成果指標だけの関数なら、指標が同じなら評価も同じ。 -/
theorem determinism (eval : Nat → Nat) {a b : Nat} (h : a = b) :
    eval a = eval b := by rw [h]

/-- 決定性・単調性・非自明性（成果差が評価差に現れる）を
    同時に満たす評価関数の模型が存在する。 -/
theorem model_exists :
    ∃ eval : Nat → Nat,
      (∀ a b : Nat, a = b → eval a = eval b) ∧
      Mono eval ∧
      eval 0 < eval 1 :=
  ⟨id, fun _ _ h => h, fun _ _ h => h, by decide⟩

/-- 単調な評価では、成果が増えて評価が下がることはない（定義の展開）。 -/
theorem mono_no_decrease (eval : Nat → Nat) (hmono : Mono eval)
    {a b : Nat} (h : a ≤ b) : eval a ≤ eval b :=
  hmono a b h

/-- 反例模型: 単調でない評価関数は存在する
    （単調性は決定性だけからは導かれない）。 -/
theorem determinism_does_not_imply_mono :
    ∃ eval : Nat → Nat,
      (∀ a b : Nat, a = b → eval a = eval b) ∧ ¬ Mono eval :=
  ⟨fun n => if n = 0 then 1 else 0,
   fun _ _ h => by rw [h],
   by intro hmono; have := hmono 0 1 (by decide); simp at this⟩

end Meritocracy

/- ============================================================
   5. Disclosure tag and vocabulary-separation core
   Compatibility of an AI-use disclosure tag with publishability, and a
   vocabulary-separation invariant for texts.
   ============================================================ -/

namespace DisclosureVocabulary

structure Work where
  aiTag     : Bool  -- AI本文利用タグ付き
  contentOk : Bool  -- 内容面の公開条件を満たす
deriving DecidableEq

/-- 公開可否の規則模型: 公開可否は内容条件のみで決まり、
    AIタグの有無は公開可否の条件に入らない（前提として置く）。 -/
def Publishable (w : Work) : Prop := w.contentOk = true

/-- AIタグ付きであることと公開可能であることは矛盾しない。 -/
theorem ai_tag_and_publishable_consistent :
    ∃ w : Work, w.aiTag = true ∧ Publishable w :=
  ⟨⟨true, true⟩, rfl, rfl⟩

/-- AIタグ付きでも、内容条件を満たせば公開可能（タグは障壁でない）。 -/
theorem ai_tag_not_a_barrier (w : Work)
    (_htag : w.aiTag = true) (hok : w.contentOk = true) :
    Publishable w :=
  hok

/-- 公開可否はタグの有無で変わらない。 -/
theorem publishable_independent_of_tag (w : Work) :
    Publishable ⟨true, w.contentOk⟩ ↔ Publishable ⟨false, w.contentOk⟩ :=
  Iff.rfl

/-- 文面の語彙模型。 -/
inductive Token where
  | allowedWord
  | excludedWord
  | neutral
deriving DecidableEq

/-- 語彙分離の不変条件: 文面に除外語が含まれない。 -/
def Separated (text : List Token) : Prop :=
  ∀ t ∈ text, t ≠ Token.excludedWord

theorem separated_nil : Separated [] :=
  fun _ h => absurd h (List.not_mem_nil _)

/-- 許可語・中立の語を足しても不変条件は保たれる。 -/
theorem separated_cons_own {text : List Token} (h : Separated text) :
    Separated (Token.allowedWord :: text) := by
  intro t ht
  cases ht with
  | head => decide
  | tail _ ht => exact h t ht

theorem separated_cons_neutral {text : List Token} (h : Separated text) :
    Separated (Token.neutral :: text) := by
  intro t ht
  cases ht with
  | head => decide
  | tail _ ht => exact h t ht

/-- 除外語を入れると不変条件が壊れる。 -/
theorem not_separated_cons_other (text : List Token) :
    ¬ Separated (Token.excludedWord :: text) :=
  fun h => h Token.excludedWord (List.mem_cons_self _ _) rfl

/-- 分離された文面同士の連結も分離されている。 -/
theorem separated_append {a b : List Token}
    (ha : Separated a) (hb : Separated b) :
    Separated (a ++ b) := by
  intro t ht
  rw [List.mem_append] at ht
  cases ht with
  | inl ht => exact ha t ht
  | inr ht => exact hb t ht

/-- 不変条件が成り立てば、除外語は文面に現れない（言い換え形）。 -/
theorem separated_no_other_token {text : List Token}
    (h : Separated text) : Token.excludedWord ∉ text :=
  fun hmem => h Token.excludedWord hmem rfl

end DisclosureVocabulary

/- ============================================================
   6. Sophaxis運営規則（新規分のみ）
   既存: 掲載→DOI・ORCID・モデレーションの含意は形式化済み。
   新規: ゲートを満たさない掲載が規則違反になることの特徴付け。
   サイト側の実装が規則通りかは証明しない。
   ============================================================ -/

namespace SophaxisGate

structure Listing where
  hasDOI    : Bool
  hasORCID  : Bool
  moderated : Bool
deriving DecidableEq

/-- 掲載ゲート: DOI・ORCID・モデレーションの三点が揃うこと。 -/
def Gate (l : Listing) : Prop :=
  l.hasDOI = true ∧ l.hasORCID = true ∧ l.moderated = true

/-- 規則適合 = ゲートを満たすこと（運営規則の定義）。 -/
def Compliant (l : Listing) : Prop := Gate l

/-- 規則違反 = 適合でないこと。 -/
def Violation (l : Listing) : Prop := ¬ Compliant l

/-- 特徴付け: 違反であることと、少なくとも一点が欠けることは同値。 -/
theorem violation_iff_some_missing (l : Listing) :
    Violation l ↔
    l.hasDOI = false ∨ l.hasORCID = false ∨ l.moderated = false := by
  unfold Violation Compliant Gate
  cases hd : l.hasDOI <;> cases ho : l.hasORCID <;> cases hm : l.moderated <;>
    simp [hd, ho, hm]

/-- DOIがなければ、他が揃っていても規則違反。 -/
theorem no_doi_is_violation {l : Listing} (h : l.hasDOI = false) :
    Violation l := by
  rw [violation_iff_some_missing]
  exact Or.inl h

theorem no_orcid_is_violation {l : Listing} (h : l.hasORCID = false) :
    Violation l := by
  rw [violation_iff_some_missing]
  exact Or.inr (Or.inl h)

theorem unmoderated_is_violation {l : Listing} (h : l.moderated = false) :
    Violation l := by
  rw [violation_iff_some_missing]
  exact Or.inr (Or.inr h)

/-- ゲートを満たす掲載と、満たさない掲載の両方の模型が存在する。 -/
theorem compliant_model_exists : ∃ l : Listing, Compliant l :=
  ⟨⟨true, true, true⟩, rfl, rfl, rfl⟩

theorem violation_model_exists : ∃ l : Listing, Violation l :=
  ⟨⟨false, true, true⟩, no_doi_is_violation rfl⟩

end SophaxisGate

end LeanAllPapers.Consistency
