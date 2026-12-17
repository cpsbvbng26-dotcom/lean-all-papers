/-!
# 構造均衡定理（structural balance theorem）の一般証明

符号付きグラフについて、次の二つが同値であることを、Mathlib なし
（Lean core のみ）で証明する。

1. **均衡（balanced）**: すべての閉歩道の符号積が正である。
2. **二分割（balanced partition）**: 頂点を二組に分け、組内の辺はすべて正、
   組間の辺はすべて負にできる（どちらか一方の組が空でもよい）。

## 定義と前提（明示）

* 頂点型 `V : Type` は任意。有限性・連結性・空でないことは仮定しない
  （非連結グラフ、無限グラフ、空グラフでも定理は成り立つ）。
* 辺は関係 `adj : V → V → Prop`、符号は全域関数 `sign : V → V → Sign` で与える。
  `sign` の値は辺でない組については意味を持たず、定理にも影響しない。
* 対称性は次の二つだけを仮定する。
  - `adj_symm` : `adj u v → adj v u`
  - `sign_symm` : `adj u v → sign v u = sign u v`（辺の上でのみ符号の対称性を要求）
* **自己ループは許す**（`adj v v` を禁止しない）。負の自己ループは長さ 1 の
  閉歩道として均衡を壊し、二分割でも組内辺になるため正でなければならない。
  正の自己ループはどちらとも両立する（`balanced_self_loop_pos` 参照）。
* 歩道（walk）は頂点・辺の繰り返しを許し、長さ 0 の歩道も許す。
  `WalkParity G u v p` は「`u` から `v` への歩道が存在し、その符号積のパリティが
  `p` である」という命題である。パリティは `false` = 正（負辺が偶数個、
  符号積は `+1`）、`true` = 負（負辺が奇数個、符号積は `-1`）と符号化する。
  符号の積とパリティの xor が対応することは `Sign.parity_mul` で示す。
  したがって「すべての閉歩道の符号積が正」は
  `∀ v p, WalkParity G v v p → p = false` と表される。
  これは単純閉路だけを考える通常の言い方より強い仮定の形であり、
  本ファイルは閉歩道版を証明する（単純閉路のみの仮定からの導出は含まない）。
* 二分割はラベル関数 `f : V → Bool`（`false` の組と `true` の組）で表す。

## 選択原理の使用（明示）

均衡 ⇒ 二分割の方向では、連結成分ごとに代表頂点を一つ選び、代表から各頂点への
歩道のパリティを選ぶ必要がある。ここで Lean 標準の古典選択原理
（`Classical.choice`、具体的には `Quotient.exists_rep` と
`Classical.axiomOfChoice`）を使う。カスタム axiom は一切導入しない。
ファイル末尾の `#print axioms` で、依存するのが Lean 標準の axiom のみである
ことを確認できる。逆方向（二分割 ⇒ 均衡）は選択原理を使わない。
-/

namespace LeanAllPapers.StructuralBalance

variable {V : Type}

/-- 辺の符号。正 `pos`（+1）と負 `neg`（-1）。 -/
inductive Sign where
  | pos : Sign
  | neg : Sign
deriving DecidableEq, Repr

namespace Sign

/-- 符号のパリティ符号化：`pos ↦ false`、`neg ↦ true`。
符号積のパリティは xor に対応する（`parity_mul`）。 -/
def parity : Sign → Bool
  | .pos => false
  | .neg => true

/-- 符号の積。 -/
def mul : Sign → Sign → Sign
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

/-- 符号積のパリティはパリティ同士の xor である。
これにより、歩道の符号積が正であることは「負辺のパリティ xor が `false`」
と等価になる。 -/
theorem parity_mul (s t : Sign) : (s.mul t).parity = (s.parity ^^ t.parity) := by
  cases s <;> cases t <;> rfl

theorem eq_pos_iff_parity (s : Sign) : s = .pos ↔ s.parity = false := by
  cases s <;> decide

theorem eq_neg_iff_parity (s : Sign) : s = .neg ↔ s.parity = true := by
  cases s <;> decide

end Sign

/-- 符号付きグラフ。対称性は辺の対称性と、辺の上での符号の対称性のみを仮定する。
自己ループは禁止しない。 -/
structure SignedGraph (V : Type) where
  adj : V → V → Prop
  sign : V → V → Sign
  adj_symm : ∀ {u v : V}, adj u v → adj v u
  sign_symm : ∀ {u v : V}, adj u v → sign v u = sign u v

namespace SignedGraph

/-- `WalkParity G u v p`：`u` から `v` への歩道（頂点・辺の繰り返し可、
長さ 0 可）が存在し、その符号積のパリティが `p` である。
`p = false` が符号積正、`p = true` が符号積負に対応する。 -/
inductive WalkParity (G : SignedGraph V) : V → V → Bool → Prop where
  | nil (v : V) : WalkParity G v v false
  | cons {u v w : V} {p : Bool} (h : G.adj u v) (rest : WalkParity G v w p) :
      WalkParity G u w ((G.sign u v).parity ^^ p)

/-- 到達可能性：符号を問わず歩道が存在すること。連結成分を定める同値関係。 -/
def Reach (G : SignedGraph V) (u v : V) : Prop :=
  ∃ p : Bool, WalkParity G u v p

/-- 均衡：すべての閉歩道の符号積が正である（パリティが `false`）。 -/
def Balanced (G : SignedGraph V) : Prop :=
  ∀ (v : V) (p : Bool), WalkParity G v v p → p = false

/-- 二分割：頂点を `f` の値で二組に分け、組内辺は正・組間辺は負にできる。
一方の組が空（`f` が定数）でもよい。 -/
def HasBalancedPartition (G : SignedGraph V) : Prop :=
  ∃ f : V → Bool, ∀ {u v : V}, G.adj u v →
    (G.sign u v = .pos ∧ f u = f v) ∨ (G.sign u v = .neg ∧ f u ≠ f v)

end SignedGraph

/-! ## Bool の xor に関する補助補題（すべて場合分けで証明） -/

theorem boolXorAssoc (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem boolXorComm (a b : Bool) : (a ^^ b) = (b ^^ a) := by
  cases a <;> cases b <;> rfl

theorem boolXorSelf (a : Bool) : (a ^^ a) = false := by
  cases a <;> rfl

theorem boolXorFalse (a : Bool) : (a ^^ false) = a := by
  cases a <;> rfl

theorem boolFalseXor (a : Bool) : (false ^^ a) = a := by
  cases a <;> rfl

theorem boolXorCancelMiddle (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `((a ^^ b) ^^ c) = false` なら `b = a ^^ c`。閉歩道のパリティ条件から
辺の符号条件を取り出すのに使う。 -/
theorem eqXorOfXorXorEqFalse {a b c : Bool} (h : ((a ^^ b) ^^ c) = false) :
    b = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- 二分割の辺条件（組内は正・組間は負）と、パリティ方程式
`sign.parity = f u ^^ f v` の同値。 -/
theorem parityEqXorIff {s : Sign} {a b : Bool} :
    s.parity = (a ^^ b) ↔ (s = .pos ∧ a = b) ∨ (s = .neg ∧ a ≠ b) := by
  cases s <;> cases a <;> cases b <;> decide

/-! ## 歩道の基本操作 -/

open SignedGraph in
/-- 辺一本からなる歩道。自己ループも含む。 -/
theorem walkParitySingle (G : SignedGraph V) {u v : V} (h : G.adj u v) :
    WalkParity G u v (G.sign u v).parity := by
  have := WalkParity.cons h (WalkParity.nil v)
  rwa [boolXorFalse] at this

open SignedGraph in
/-- 歩道の連結。パリティは xor で加わる。 -/
theorem walkParityAppend (G : SignedGraph V) {u v : V} {p : Bool}
    (h1 : WalkParity G u v p) :
    ∀ {w : V} {q : Bool}, WalkParity G v w q → WalkParity G u w (p ^^ q) := by
  induction h1 with
  | nil v =>
      intro w q h2
      rwa [boolFalseXor]
  | cons h rest ih =>
      intro w q h2
      rw [boolXorAssoc]
      exact WalkParity.cons h (ih h2)

open SignedGraph in
/-- 歩道の逆転。辺と符号の対称性によりパリティは保たれる。 -/
theorem walkParityReverse (G : SignedGraph V) {u v : V} {p : Bool}
    (h : WalkParity G u v p) : WalkParity G v u p := by
  induction h with
  | nil v => exact WalkParity.nil v
  | @cons u v w p hadj rest ih =>
      have hsingle := walkParitySingle G (G.adj_symm hadj)
      have happ := walkParityAppend G ih hsingle
      rw [G.sign_symm hadj, boolXorComm] at happ
      exact happ

/-! ## 到達可能性は同値関係 -/

theorem reachRefl (G : SignedGraph V) (v : V) : G.Reach v v :=
  ⟨false, SignedGraph.WalkParity.nil v⟩

theorem reachSymm (G : SignedGraph V) {u v : V} (h : G.Reach u v) : G.Reach v u :=
  let ⟨p, hp⟩ := h
  ⟨p, walkParityReverse G hp⟩

theorem reachTrans (G : SignedGraph V) {u v w : V}
    (h1 : G.Reach u v) (h2 : G.Reach v w) : G.Reach u w :=
  let ⟨p, hp⟩ := h1
  let ⟨q, hq⟩ := h2
  ⟨p ^^ q, walkParityAppend G hp hq⟩

/-- 連結成分による商のための setoid。 -/
def reachSetoid (G : SignedGraph V) : Setoid V where
  r := G.Reach
  iseqv := ⟨reachRefl G, fun h => reachSymm G h, fun h1 h2 => reachTrans G h1 h2⟩

/-- 連結成分の代表頂点。**古典選択原理（`Classical.choice`）を使う**：
商 `Quotient (reachSetoid G)` の各元から代表元を一つ選ぶ。
同じ連結成分の頂点には同じ代表が割り当てられる
（`componentRootEqOfReach`）。 -/
noncomputable def quotientRep (G : SignedGraph V)
    (q : Quotient (reachSetoid G)) : V :=
  Classical.choose (Quotient.exists_rep q)

/-- 頂点 `v` の属する連結成分の代表頂点。 -/
noncomputable def componentRoot (G : SignedGraph V) (v : V) : V :=
  quotientRep G (Quotient.mk (reachSetoid G) v)

theorem componentRootMk (G : SignedGraph V) (v : V) :
    Quotient.mk (reachSetoid G) (componentRoot G v) = Quotient.mk (reachSetoid G) v :=
  Classical.choose_spec (Quotient.exists_rep (Quotient.mk (reachSetoid G) v))

/-- 代表頂点からその頂点へは歩道が存在する（同じ連結成分にある）。 -/
theorem reachComponentRoot (G : SignedGraph V) (v : V) :
    G.Reach (componentRoot G v) v :=
  Quotient.exact (componentRootMk G v)

/-- 到達可能な二頂点は同じ代表頂点を持つ。 -/
theorem componentRootEqOfReach (G : SignedGraph V) {u v : V} (h : G.Reach u v) :
    componentRoot G u = componentRoot G v := by
  have hmk : Quotient.mk (reachSetoid G) u = Quotient.mk (reachSetoid G) v :=
    Quotient.sound h
  exact congrArg (quotientRep G) hmk

/-! ## 二分割 ⇒ 均衡（選択原理なし） -/

open SignedGraph in
/-- ラベル `f` が辺のパリティ方程式を満たせば、任意の歩道のパリティは
端点のラベルの xor に等しい。 -/
theorem walkParityEqXorOfPartition (G : SignedGraph V) (f : V → Bool)
    (hf : ∀ {u v : V}, G.adj u v → (G.sign u v).parity = (f u ^^ f v))
    {u v : V} {p : Bool} (h : WalkParity G u v p) :
    p = (f u ^^ f v) := by
  induction h with
  | nil v => exact (boolXorSelf (f v)).symm
  | @cons u v w p hadj rest ih =>
      rw [hf hadj, ih, boolXorCancelMiddle]

theorem balancedOfPartition (G : SignedGraph V)
    (h : G.HasBalancedPartition) : G.Balanced := by
  obtain ⟨f, hf⟩ := h
  intro v p hwalk
  have hf' : ∀ {u v : V}, G.adj u v → (G.sign u v).parity = (f u ^^ f v) :=
    fun hadj => parityEqXorIff.mpr (hf hadj)
  have hEq := walkParityEqXorOfPartition G f hf' hwalk
  rw [hEq, boolXorSelf]

/-! ## 均衡 ⇒ 二分割（古典選択原理を使う） -/

/-- 均衡なグラフには二分割が存在する。連結成分ごとに代表頂点を選び
（`componentRoot`、`Classical.choice` 使用）、各頂点のラベルを
「代表からその頂点への歩道のパリティ」とする（歩道の選択にも
`Classical.axiomOfChoice` を使う）。辺 `u—v` については、
代表→`u`、辺 `u→v`、`v`→代表 とつないだ閉歩道のパリティが `false`
であることから、辺の符号条件が従う。連結性は仮定しない。 -/
theorem partitionOfBalanced (G : SignedGraph V)
    (hbal : G.Balanced) : G.HasBalancedPartition := by
  have hex : ∀ v : V, ∃ p : Bool,
      SignedGraph.WalkParity G (componentRoot G v) v p :=
    fun v => reachComponentRoot G v
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
  refine ⟨f, ?_⟩
  intro u v hadj
  rw [← parityEqXorIff]
  have hroot : componentRoot G u = componentRoot G v :=
    componentRootEqOfReach G ⟨_, walkParitySingle G hadj⟩
  have hrev : SignedGraph.WalkParity G v (componentRoot G u) (f v) := by
    have h := walkParityReverse G (hf v)
    rwa [← hroot] at h
  have hclosed : SignedGraph.WalkParity G (componentRoot G u) (componentRoot G u)
      ((f u ^^ (G.sign u v).parity) ^^ f v) :=
    walkParityAppend G
      (walkParityAppend G (hf u) (walkParitySingle G hadj)) hrev
  have hzero := hbal _ _ hclosed
  exact eqXorOfXorXorEqFalse hzero

/-! ## 主定理 -/

/-- **構造均衡定理**：符号付きグラフ（任意の頂点型、非連結・無限・空でも可、
自己ループ可、辺と符号の対称性のみ仮定）について、
「すべての閉歩道の符号積が正である」ことと
「頂点を二組に分け、組内辺は正・組間辺は負にできる」ことは同値である。 -/
theorem balancedIffPartition (G : SignedGraph V) :
    G.Balanced ↔ G.HasBalancedPartition :=
  ⟨partitionOfBalanced G, balancedOfPartition G⟩

/-- 連結グラフの場合も同じ同値が成り立つ（主定理の特殊化であり、
連結性は実際には不要である）。 -/
theorem balancedIffPartitionOfConnected (G : SignedGraph V)
    (_hconn : ∀ u v : V, G.Reach u v) :
    G.Balanced ↔ G.HasBalancedPartition :=
  balancedIffPartition G

/-- 自己ループの扱いの確認：均衡なグラフでは自己ループは必ず正である。
（負の自己ループは長さ 1 の閉歩道として均衡を壊す。） -/
theorem balancedSelfLoopPos (G : SignedGraph V) (hbal : G.Balanced)
    {v : V} (h : G.adj v v) : G.sign v v = .pos := by
  have hzero := hbal v _ (walkParitySingle G h)
  exact (Sign.eq_pos_iff_parity _).mpr hzero

end LeanAllPapers.StructuralBalance

-- 依存する axiom の確認：Lean 標準のもの（propext / Classical.choice /
-- Quot.sound）のみで、カスタム axiom や sorry 由来のものがないことを示す。
#print axioms LeanAllPapers.StructuralBalance.balancedIffPartition
