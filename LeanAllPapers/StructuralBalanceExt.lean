import LeanAllPapers.StructuralBalance

/-!
# 構造均衡定理の拡張：単純閉路条件と二分割の一意性

`StructuralBalance.lean` の閉歩道版（`balancedIffPartition`）を土台に、
次の二つを形式化する。Mathlib なし（Lean core のみ）。

## (a) 単純閉路だけの仮定から二分割を導く形

頂点リスト `L = [v₀, v₁, …, v_{n-1}]` に対して、辺
`v₀—v₁, …, v_{n-2}—v_{n-1}, v_{n-1}—v₀` をたどる閉路を考える
（`cyclicAdj` / `cyclicParity`）。**単純閉路**（`IsSimpleCycle`）とは

* `n ≥ 3`、
* 頂点がすべて相異なる（`L.Nodup`）、
* 上記の `n` 本の辺がすべて存在する

ことである。この定義では境界条件が次のように切り分けられる。

* 長さ 0（空リスト）：辺なし、パリティは `false`（自明）。
* 長さ 1（`[v]`）：辺は自己ループ `v—v` のみ。単純閉路には含まれない。
* 長さ 2（`[u, v]`）：辺は `u—v` と `v—u`、すなわち2頂点の往復。
  符号の対称性によりパリティは**常時** `false` である
  （`cyclicParity_pair`）。したがって長さ 2 の条件を別途仮定する必要はない。
  なお `u = v` の `[v, v]` も同じ理由で常時 `false` である。
* 長さ `n ≥ 3` で頂点が相異なれば単純閉路であり、自己ループも
  2頂点の往復も現れない（相異なる頂点同士の辺しかないため）。

**単純閉路条件だけでは不足する。** 負の自己ループを持つ1頂点グラフ
（`negSelfLoopGraph`）は単純閉路を一つも持たないため単純閉路条件を
空虚に満たすが、二分割は存在しない
（`simpleCycleBalanced_negSelfLoopGraph`、
`not_hasBalancedPartition_negSelfLoopGraph`）。
不足しているのはちょうど長さ 1 の場合、すなわち
「自己ループはすべて正」（`SelfLoopPos`）である。

この条件を加えれば十分である：任意の閉リスト歩道（頂点の重複を許す
`cyclicAdj` なリスト）は、重複頂点で二つの短い閉リスト歩道に分割でき
（`cyclicParity_split_duplicate` / `cyclicAdj_split_duplicate`）、
長さに関する帰納法で、単純閉路（長さ3以上・相異）、自己ループ
（長さ1）、往復（長さ2）のいずれかに帰着する。三角形条件は単純閉路
条件の長さ3の場合として既に含まれており、追加の仮定は要らない。
結論として

  `(SimpleCycleBalanced G ∧ SelfLoopPos G) ↔ G.HasBalancedPartition`

が成り立つ（`simpleCycleBalanced_and_selfLoopPos_iff_partition`）。
閉歩道版の均衡とも同値である（`..._iff_balanced`）。

## (b) 二分割の一意性

ラベル関数 `f` が二分割であることを `IsBalancedPartition G f` と書く。
二つの二分割 `f, g` については次が成り立つ。

* 辺 `u—v` では相対符号が一致する：`f u ^^ f v = g u ^^ g v`
  （どちらも辺の符号パリティに等しい。`xor_eq_xor_of_adj`）。
  特に `f u = f v ↔ g u = g v`（`eq_iff_eq_of_adj`）。
* 到達可能な二頂点でも相対符号が一致する（`xor_eq_xor_of_reach`）。
* 反転ビット `ε v := f v ^^ g v` は連結成分ごとに定数であり、
  `g v = f v ^^ ε v` と書ける（`exists_componentwise_flip`）。
  逆に、成分ごとに定数な `ε` で反転しても二分割のままである
  （`isBalancedPartition_flip`）。すなわち二分割の自由度は
  ちょうど「連結成分ごとの全体反転」である。
* 成分内の一点で `f` と `g` が一致すれば成分全体で一致し
  （`eq_of_reach_of_eq_at_root`）、連結グラフでは `g = f` か
  `g = !f` のどちらかである（`eq_or_eq_not_of_connected`）。
-/

namespace LeanAllPapers.StructuralBalance

variable {V : Type}

/-! ## リストによる閉歩道の表示

開いた歩道は頂点リストで表す。`chainParityFrom G prev L` は
`prev` から始めて `L` の頂点を順にたどる歩道の符号パリティ、
`chainAdjFrom G prev L` はその辺がすべて存在することである。
閉歩道はリスト `L = [v₀, …, v_{n-1}]` に対し、最後の頂点から
先頭へ戻る辺を加えたもの（`cyclicAdj` / `cyclicParity`）とする。 -/

/-- リストの末尾の頂点。空リストでは既定値 `d` を返す。
非空リストでは既定値によらない（`lastOr_eq_of_ne_nil`）。 -/
def lastOr : V → List V → V
  | d, [] => d
  | _, a :: rest => lastOr a rest

theorem lastOr_nil (d : V) : lastOr d ([] : List V) = d := rfl

theorem lastOr_cons (d a : V) (rest : List V) :
    lastOr d (a :: rest) = lastOr a rest := rfl

/-- 非空リストの末尾は既定値によらない。 -/
theorem lastOr_eq_of_ne_nil {L : List V} (h : L ≠ []) (d e : V) :
    lastOr d L = lastOr e L := by
  cases L with
  | nil => exact absurd rfl h
  | cons a rest => rfl

/-- 連結したリストの末尾。 -/
theorem lastOr_append (A B : List V) (d : V) :
    lastOr d (A ++ B) = lastOr (lastOr d A) B := by
  induction A generalizing d with
  | nil => rfl
  | cons a A ih => exact ih (d := a)

/-- `A ++ x :: C` の末尾は `x :: C` の末尾に等しい。 -/
theorem lastOr_append_cons (A : List V) (x : V) (C : List V) (d : V) :
    lastOr d (A ++ x :: C) = lastOr x C := by
  rw [lastOr_append]
  rfl

/-- `prev` から始めてリスト `L` を順にたどる歩道の符号パリティ
（`false` = 正、`true` = 負）。 -/
def chainParityFrom (G : SignedGraph V) : V → List V → Bool
  | _, [] => false
  | prev, a :: rest => (G.sign prev a).parity ^^ chainParityFrom G a rest

/-- `prev` から始めてリスト `L` を順にたどる歩道の辺がすべて存在すること。 -/
def chainAdjFrom (G : SignedGraph V) : V → List V → Prop
  | _, [] => True
  | prev, a :: rest => G.adj prev a ∧ chainAdjFrom G a rest

theorem chainParityFrom_nil (G : SignedGraph V) (prev : V) :
    chainParityFrom G prev [] = false := rfl

theorem chainParityFrom_cons (G : SignedGraph V) (prev a : V) (rest : List V) :
    chainParityFrom G prev (a :: rest)
      = ((G.sign prev a).parity ^^ chainParityFrom G a rest) := rfl

theorem chainAdjFrom_nil (G : SignedGraph V) (prev : V) :
    chainAdjFrom G prev [] = True := rfl

theorem chainAdjFrom_cons (G : SignedGraph V) (prev a : V) (rest : List V) :
    chainAdjFrom G prev (a :: rest)
      = (G.adj prev a ∧ chainAdjFrom G a rest) := rfl

/-- 連結したリストに対するパリティの分解。 -/
theorem chainParityFrom_append (G : SignedGraph V) (A B : List V) (prev : V) :
    chainParityFrom G prev (A ++ B)
      = (chainParityFrom G prev A ^^ chainParityFrom G (lastOr prev A) B) := by
  induction A generalizing prev with
  | nil =>
      show chainParityFrom G prev B
        = (false ^^ chainParityFrom G prev B)
      rw [boolFalseXor]
  | cons a A ih =>
      show ((G.sign prev a).parity ^^ chainParityFrom G a (A ++ B))
        = (((G.sign prev a).parity ^^ chainParityFrom G a A)
            ^^ chainParityFrom G (lastOr a A) B)
      rw [ih (prev := a)]
      exact (boolXorAssoc _ _ _).symm

/-- 連結したリストに対する辺存在の分解。 -/
theorem chainAdjFrom_append (G : SignedGraph V) (A B : List V) (prev : V) :
    chainAdjFrom G prev (A ++ B)
      ↔ chainAdjFrom G prev A ∧ chainAdjFrom G (lastOr prev A) B := by
  induction A generalizing prev with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a A ih =>
      constructor
      · intro h
        obtain ⟨hadj, hrest⟩ := h
        obtain ⟨h1, h2⟩ := (ih (prev := a)).mp hrest
        exact ⟨⟨hadj, h1⟩, h2⟩
      · intro h
        obtain ⟨⟨hadj, h1⟩, h2⟩ := h
        exact ⟨hadj, (ih (prev := a)).mpr ⟨h1, h2⟩⟩

/-- 開いた歩道（頂点リスト）の符号パリティ。空リストと単独頂点では `false`。 -/
def chainParity (G : SignedGraph V) : List V → Bool
  | [] => false
  | a :: rest => chainParityFrom G a rest

/-- 開いた歩道（頂点リスト）の辺がすべて存在すること。 -/
def chainAdj (G : SignedGraph V) : List V → Prop
  | [] => True
  | a :: rest => chainAdjFrom G a rest

/-- 閉リスト歩道の符号パリティ：リストをたどり、末尾から先頭へ戻る辺まで
含めたパリティ。空リストでは `false`、`[v]` では自己ループの符号パリティ、
`[u, v]` では往復 `u—v—u` のパリティである。 -/
def cyclicParity (G : SignedGraph V) : List V → Bool
  | [] => false
  | a :: rest => chainParityFrom G a rest ^^ (G.sign (lastOr a rest) a).parity

/-- 閉リスト歩道の辺がすべて存在すること（末尾から先頭へ戻る辺を含む）。 -/
def cyclicAdj (G : SignedGraph V) : List V → Prop
  | [] => True
  | a :: rest => chainAdjFrom G a rest ∧ G.adj (lastOr a rest) a

theorem cyclicParity_nil (G : SignedGraph V) :
    cyclicParity G ([] : List V) = false := rfl

theorem cyclicParity_cons (G : SignedGraph V) (a : V) (rest : List V) :
    cyclicParity G (a :: rest)
      = (chainParityFrom G a rest ^^ (G.sign (lastOr a rest) a).parity) := rfl

theorem cyclicAdj_nil (G : SignedGraph V) :
    cyclicAdj G ([] : List V) = True := rfl

theorem cyclicAdj_cons (G : SignedGraph V) (a : V) (rest : List V) :
    cyclicAdj G (a :: rest)
      = (chainAdjFrom G a rest ∧ G.adj (lastOr a rest) a) := rfl

/-! ## Bool の xor に関する追加の補助補題（すべて場合分けで証明） -/

theorem boolXorCancelFlip (a b e : Bool) :
    ((a ^^ e) ^^ (b ^^ e)) = (a ^^ b) := by
  cases a <;> cases b <;> cases e <;> rfl

theorem boolXorXorSelfLeft (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem boolEqOfXorEqFalse {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem boolNotOfXorEqTrue {a b : Bool} (h : (a ^^ b) = true) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem boolEqOrNot (a b : Bool) : b = a ∨ b = !a := by
  cases a <;> cases b <;> simp

theorem boolEqIffOfXorEq {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    (a = b) ↔ (c = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem boolFlipConstOfXorEq {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem boolXorSplitRearrange (p q r s t u : Bool) :
    (((p ^^ q) ^^ ((r ^^ s) ^^ t)) ^^ u)
      = ((r ^^ s) ^^ (((p ^^ q) ^^ t) ^^ u)) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases u <;> rfl

/-! ## 単純閉路と自己ループ条件 -/

/-- 単純閉路：長さ3以上、頂点がすべて相異なり、閉リスト歩道の辺が
すべて存在するリスト。頂点が相異なるため、現れる辺はすべて相異なる
頂点同士の辺であり、自己ループも2頂点の往復も含まれない。 -/
def IsSimpleCycle (G : SignedGraph V) (L : List V) : Prop :=
  L.Nodup ∧ 3 ≤ L.length ∧ cyclicAdj G L

/-- 単純閉路条件：すべての単純閉路の符号積が正である（パリティ `false`）。
長さ3の三角形も含む。 -/
def SimpleCycleBalanced (G : SignedGraph V) : Prop :=
  ∀ L : List V, IsSimpleCycle G L → cyclicParity G L = false

/-- 自己ループ条件：自己ループはすべて正である。
単純閉路条件に不足する長さ1の場合を補う条件。 -/
def SelfLoopPos (G : SignedGraph V) : Prop :=
  ∀ v : V, G.adj v v → G.sign v v = .pos

/-- 長さ1の閉リスト歩道 `[v]` のパリティは自己ループの符号パリティ。 -/
theorem cyclicParity_singleton (G : SignedGraph V) (v : V) :
    cyclicParity G [v] = (G.sign v v).parity := by
  show (false ^^ (G.sign v v).parity) = (G.sign v v).parity
  rw [boolFalseXor]

/-- 長さ1の閉リスト歩道 `[v]` の辺存在は自己ループの存在と同値。 -/
theorem cyclicAdj_singleton_iff (G : SignedGraph V) {v : V} :
    cyclicAdj G [v] ↔ G.adj v v :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- 自己ループ条件のもとでは長さ1の閉リスト歩道のパリティは `false`。 -/
theorem cyclicParity_singleton_eq_false (G : SignedGraph V)
    (hloop : SelfLoopPos G) {v : V} (hadj : cyclicAdj G [v]) :
    cyclicParity G [v] = false := by
  rw [cyclicParity_singleton, hloop v ((cyclicAdj_singleton_iff G).mp hadj)]
  rfl

/-- 長さ2の閉リスト歩道 `[u, v]`（2頂点の往復 `u—v—u`）のパリティは
符号の対称性により常に `false` である。`u = v` の場合も含む。
したがって単純閉路条件に長さ2の条件を加える必要はない。 -/
theorem cyclicParity_pair (G : SignedGraph V) {u v : V}
    (hadj : cyclicAdj G [u, v]) : cyclicParity G [u, v] = false := by
  obtain ⟨⟨huv, -⟩, -⟩ := hadj
  show (((G.sign u v).parity ^^ false) ^^ (G.sign v u).parity) = false
  rw [G.sign_symm huv, boolXorFalse, boolXorSelf]

/-- 閉歩道版の均衡からは自己ループ条件が従う（既存定理の言い換え）。 -/
theorem selfLoopPos_of_balanced (G : SignedGraph V) (hbal : G.Balanced) :
    SelfLoopPos G :=
  fun _v h => balancedSelfLoopPos G hbal h

/-! ## 重複頂点での分割

頂点が重複する閉リスト歩道は、重複する頂点 `x` の二つの出現位置で
二つの短い閉リスト歩道に分割でき、辺の集合はちょうど分割される。
これが「閉歩道は単純閉路・自己ループ・往復に帰着する」ことの核である。 -/

/-- `B ++ x :: C` への歩道パリティの分解。 -/
theorem chainParityFrom_append_cons (G : SignedGraph V) (prev : V)
    (B : List V) (x : V) (C : List V) :
    chainParityFrom G prev (B ++ x :: C)
      = ((chainParityFrom G prev B ^^ (G.sign (lastOr prev B) x).parity)
          ^^ chainParityFrom G x C) := by
  rw [chainParityFrom_append]
  show (chainParityFrom G prev B
      ^^ ((G.sign (lastOr prev B) x).parity ^^ chainParityFrom G x C)) = _
  exact (boolXorAssoc _ _ _).symm

/-- `B ++ x :: C` への歩道の辺存在の分解。 -/
theorem chainAdjFrom_append_cons (G : SignedGraph V) (prev : V)
    (B : List V) (x : V) (C : List V) :
    chainAdjFrom G prev (B ++ x :: C)
      ↔ chainAdjFrom G prev B ∧ G.adj (lastOr prev B) x
          ∧ chainAdjFrom G x C := by
  rw [chainAdjFrom_append]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, h3⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, h3⟩

/-- リストに含まれる頂点の出現位置でリストを分割する。 -/
theorem exists_append_cons_of_mem {x : V} {L : List V} (h : x ∈ L) :
    ∃ B C : List V, L = B ++ x :: C := by
  induction L with
  | nil => cases h
  | cons a L ih =>
      cases List.mem_cons.mp h with
      | inl heq =>
          subst heq
          exact ⟨[], L, rfl⟩
      | inr hmem =>
          obtain ⟨B, C, hL⟩ := ih hmem
          exact ⟨a :: B, C, by rw [hL]; rfl⟩

/-- 重複のあるリストは、ある頂点 `x` の二つの出現位置で
`A ++ x :: (B ++ x :: C)` と書ける。 -/
theorem exists_duplicate_decomp {L : List V} (h : ¬ L.Nodup) :
    ∃ (A : List V) (x : V) (B C : List V), L = A ++ x :: (B ++ x :: C) := by
  induction L with
  | nil => exact absurd List.nodup_nil h
  | cons a L ih =>
      by_cases hL : L.Nodup
      · by_cases ha : a ∈ L
        · obtain ⟨B, C, hsplit⟩ := exists_append_cons_of_mem ha
          exact ⟨[], a, B, C, by simp [hsplit]⟩
        · exact absurd (List.nodup_cons.mpr ⟨ha, hL⟩) h
      · obtain ⟨A, x, B, C, hdecomp⟩ := ih hL
        exact ⟨a :: A, x, B, C, by simp [hdecomp]⟩

/-- 重複頂点での分割に対するパリティの分解：
`A ++ x :: (B ++ x :: C)` の閉パリティは、`x :: B` と `A ++ x :: C` の
閉パリティの xor に等しい。辺の集合がちょうど二つに分かれるため、
符号の対称性は使わない。`A`、`B`、`C` が空の場合
（自己ループや往復が切り出される場合）も含む。 -/
theorem cyclicParity_split_duplicate (G : SignedGraph V)
    (A : List V) (x : V) (B C : List V) :
    cyclicParity G (A ++ x :: (B ++ x :: C))
      = (cyclicParity G (x :: B) ^^ cyclicParity G (A ++ x :: C)) := by
  cases A with
  | nil =>
      show (chainParityFrom G x (B ++ x :: C)
          ^^ (G.sign (lastOr x (B ++ x :: C)) x).parity)
        = ((chainParityFrom G x B ^^ (G.sign (lastOr x B) x).parity)
            ^^ (chainParityFrom G x C ^^ (G.sign (lastOr x C) x).parity))
      rw [chainParityFrom_append_cons, lastOr_append_cons]
      exact boolXorAssoc _ _ _
  | cons a A' =>
      show (chainParityFrom G a (A' ++ x :: (B ++ x :: C))
          ^^ (G.sign (lastOr a (A' ++ x :: (B ++ x :: C))) a).parity)
        = ((chainParityFrom G x B ^^ (G.sign (lastOr x B) x).parity)
            ^^ (chainParityFrom G a (A' ++ x :: C)
                ^^ (G.sign (lastOr a (A' ++ x :: C)) a).parity))
      rw [chainParityFrom_append_cons G a A' x (B ++ x :: C),
        chainParityFrom_append_cons G x B x C,
        chainParityFrom_append_cons G a A' x C,
        lastOr_append_cons A' x (B ++ x :: C) a,
        lastOr_append_cons B x C x,
        lastOr_append_cons A' x C a]
      exact boolXorSplitRearrange _ _ _ _ _ _

/-- 重複頂点での分割に対する辺存在の分解。 -/
theorem cyclicAdj_split_duplicate (G : SignedGraph V)
    (A : List V) (x : V) (B C : List V)
    (hadj : cyclicAdj G (A ++ x :: (B ++ x :: C))) :
    cyclicAdj G (x :: B) ∧ cyclicAdj G (A ++ x :: C) := by
  cases A with
  | nil =>
      obtain ⟨hchain, hclose⟩ := hadj
      rw [lastOr_append_cons] at hclose
      obtain ⟨hB, hadjBx, hC⟩ :=
        (chainAdjFrom_append_cons G x B x C).mp hchain
      exact ⟨⟨hB, hadjBx⟩, ⟨hC, hclose⟩⟩
  | cons a A' =>
      have hadj' : cyclicAdj G (a :: (A' ++ x :: (B ++ x :: C))) := hadj
      obtain ⟨hchain, hclose⟩ := hadj'
      rw [lastOr_append_cons A' x (B ++ x :: C) a,
        lastOr_append_cons B x C x] at hclose
      obtain ⟨hA', hadjA'x, hrest⟩ :=
        (chainAdjFrom_append_cons G a A' x (B ++ x :: C)).mp hchain
      obtain ⟨hB, hadjBx, hC⟩ :=
        (chainAdjFrom_append_cons G x B x C).mp hrest
      refine ⟨⟨hB, hadjBx⟩, ⟨?_, ?_⟩⟩
      · exact (chainAdjFrom_append_cons G a A' x C).mpr ⟨hA', hadjA'x, hC⟩
      · show G.adj (lastOr a (A' ++ x :: C)) a
        rw [lastOr_append_cons]
        exact hclose

/-! ## 単純閉路条件＋自己ループ条件 ⇒ すべての閉リスト歩道が正 -/

/-- **核となる帰着**：単純閉路条件と自己ループ条件のもとでは、
頂点の重複を許す任意の閉リスト歩道のパリティも `false` である。
証明はリストの長さに関する帰納法で、長さ0は自明、長さ1は自己ループ
条件、長さ2は往復として常時 `false`、長さ3以上で頂点が相異なれば
単純閉路条件、重複があれば重複頂点で二つの短い閉リスト歩道に分割する。 -/
theorem cyclicParity_eq_false_of_simpleCycleBalanced (G : SignedGraph V)
    (hcycle : SimpleCycleBalanced G) (hloop : SelfLoopPos G)
    (L : List V) (hadj : cyclicAdj G L) : cyclicParity G L = false := by
  have key : ∀ (n : Nat) (L : List V), L.length ≤ n →
      cyclicAdj G L → cyclicParity G L = false := by
    intro n
    induction n with
    | zero =>
        intro L hlen _hadj
        cases L with
        | nil => rfl
        | cons a rest => simp at hlen
    | succ n ih =>
        intro L hlen hadj
        cases L with
        | nil => rfl
        | cons a rest =>
            cases rest with
            | nil => exact cyclicParity_singleton_eq_false G hloop hadj
            | cons b rest =>
                cases rest with
                | nil => exact cyclicParity_pair G hadj
                | cons c rest =>
                    by_cases hnodup : (a :: b :: c :: rest).Nodup
                    · exact hcycle _ ⟨hnodup, by
                        show 3 ≤ rest.length + 3
                        omega, hadj⟩
                    · obtain ⟨A, x, B, C, hdecomp⟩ :=
                        exists_duplicate_decomp hnodup
                      rw [hdecomp] at hadj hlen
                      obtain ⟨hadj1, hadj2⟩ :=
                        cyclicAdj_split_duplicate G A x B C hadj
                      have hlen1 : (x :: B).length ≤ n := by
                        have hlt : (x :: B).length
                            < (A ++ x :: (B ++ x :: C)).length := by
                          simp [List.length_append]
                          omega
                        omega
                      have hlen2 : (A ++ x :: C).length ≤ n := by
                        have hlt : (A ++ x :: C).length
                            < (A ++ x :: (B ++ x :: C)).length := by
                          simp [List.length_append]
                          omega
                        omega
                      rw [hdecomp, cyclicParity_split_duplicate,
                        ih _ hlen1 hadj1, ih _ hlen2 hadj2]
                      rfl
  exact key L.length L (Nat.le_refl _) hadj

/-! ## リスト表示と既存の歩道表示の相互変換 -/

/-- 既存の歩道表示 `WalkParity` からリスト表示への変換：
`u` から `w` へのパリティ `p` の歩道は、`u` の次にたどる頂点リスト
`rest`（`chainAdjFrom` / `chainParityFrom` / `lastOr`）で表せる。 -/
theorem exists_chain_of_walkParity (G : SignedGraph V) {u w : V} {p : Bool}
    (h : SignedGraph.WalkParity G u w p) :
    ∃ rest : List V, chainAdjFrom G u rest ∧ lastOr u rest = w
      ∧ chainParityFrom G u rest = p := by
  induction h with
  | nil v => exact ⟨[], trivial, rfl, rfl⟩
  | @cons u v w p hadj _rest ih =>
      obtain ⟨rest, hchain, hlast, hpar⟩ := ih
      refine ⟨v :: rest, ⟨hadj, hchain⟩, hlast, ?_⟩
      show ((G.sign u v).parity ^^ chainParityFrom G v rest)
        = ((G.sign u v).parity ^^ p)
      rw [hpar]

/-- 非空リストは末尾の頂点を切り離して書ける。 -/
theorem exists_append_singleton_of_ne_nil :
    ∀ (L : List V), L ≠ [] →
      ∃ (M : List V) (x : V), L = M ++ [x] ∧ ∀ d : V, lastOr d L = x := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a L ih =>
      intro _h
      cases L with
      | nil => exact ⟨[], a, rfl, fun _d => rfl⟩
      | cons b rest =>
          obtain ⟨M, x, hL, hlast⟩ := ih (by simp)
          refine ⟨a :: M, x, by simp [hL], fun d => ?_⟩
          show lastOr a (b :: rest) = x
          exact hlast a

/-- リスト表示から既存の歩道表示への変換（開いた歩道）。 -/
theorem walkParity_of_chainAdjFrom (G : SignedGraph V) {prev : V}
    {L : List V} (hadj : chainAdjFrom G prev L) :
    SignedGraph.WalkParity G prev (lastOr prev L) (chainParityFrom G prev L) := by
  induction L generalizing prev with
  | nil => exact SignedGraph.WalkParity.nil prev
  | cons a rest ih =>
      obtain ⟨hadj1, hadjRest⟩ := hadj
      exact SignedGraph.WalkParity.cons hadj1 (ih (prev := a) hadjRest)

/-- リスト表示から既存の歩道表示への変換（閉リスト歩道）。 -/
theorem walkParity_of_cyclicAdj (G : SignedGraph V) {a : V} {rest : List V}
    (hadj : cyclicAdj G (a :: rest)) :
    SignedGraph.WalkParity G a a (cyclicParity G (a :: rest)) := by
  obtain ⟨hchain, hclose⟩ := hadj
  exact walkParityAppend G (walkParity_of_chainAdjFrom G hchain)
    (walkParitySingle G hclose)

/-! ## 単純閉路条件＋自己ループ条件と、均衡・二分割の同値 -/

/-- 単純閉路条件と自己ループ条件からは、閉歩道版の均衡が従う。
閉歩道をリスト表示し、末尾の重複した始点を落として閉リスト歩道に
直してから、核となる帰着を適用する。長さ0の閉歩道は自明な場合に当たる。 -/
theorem balanced_of_simpleCycleBalanced (G : SignedGraph V)
    (hcycle : SimpleCycleBalanced G) (hloop : SelfLoopPos G) :
    G.Balanced := by
  intro v p hwalk
  obtain ⟨rest, hchain, hlast, hpar⟩ := exists_chain_of_walkParity G hwalk
  cases rest with
  | nil => exact hpar.symm
  | cons b rest' =>
      obtain ⟨M, x, hrest, hlastx⟩ :=
        exists_append_singleton_of_ne_nil (b :: rest') (by simp)
      have hx : x = v := (hlastx v).symm.trans hlast
      rw [hx] at hrest
      rw [hrest] at hchain hpar
      have hcycAdj : cyclicAdj G (v :: M) := by
        obtain ⟨hM, hadjMv, -⟩ :=
          (chainAdjFrom_append_cons G v M v []).mp hchain
        exact ⟨hM, hadjMv⟩
      have hcycPar : cyclicParity G (v :: M) = p := by
        show (chainParityFrom G v M ^^ (G.sign (lastOr v M) v).parity) = p
        rw [← hpar, chainParityFrom_append_cons]
        show _ = ((chainParityFrom G v M ^^ (G.sign (lastOr v M) v).parity)
          ^^ false)
        rw [boolXorFalse]
      have hzero := cyclicParity_eq_false_of_simpleCycleBalanced G
        hcycle hloop (v :: M) hcycAdj
      rw [hcycPar] at hzero
      exact hzero

/-- 閉歩道版の均衡からは単純閉路条件が従う。 -/
theorem simpleCycleBalanced_of_balanced (G : SignedGraph V)
    (hbal : G.Balanced) : SimpleCycleBalanced G := by
  intro L hsimple
  obtain ⟨_, hlen, hadj⟩ := hsimple
  cases L with
  | nil => simp at hlen
  | cons a rest => exact hbal a _ (walkParity_of_cyclicAdj G hadj)

/-- 単純閉路条件と自己ループ条件からは二分割が存在する
（閉歩道版の均衡を経由して既存定理 `partitionOfBalanced` を使う）。 -/
theorem partition_of_simpleCycleBalanced (G : SignedGraph V)
    (hcycle : SimpleCycleBalanced G) (hloop : SelfLoopPos G) :
    G.HasBalancedPartition :=
  partitionOfBalanced G (balanced_of_simpleCycleBalanced G hcycle hloop)

/-- **単純閉路版の構造均衡定理（均衡との同値）**：
「すべての単純閉路の符号積が正であり、自己ループはすべて正である」
ことと「すべての閉歩道の符号積が正である」ことは同値である。 -/
theorem simpleCycleBalanced_and_selfLoopPos_iff_balanced (G : SignedGraph V) :
    (SimpleCycleBalanced G ∧ SelfLoopPos G) ↔ G.Balanced :=
  ⟨fun h => balanced_of_simpleCycleBalanced G h.1 h.2,
   fun h => ⟨simpleCycleBalanced_of_balanced G h,
     selfLoopPos_of_balanced G h⟩⟩

/-- **単純閉路版の構造均衡定理（二分割との同値）**：
「すべての単純閉路の符号積が正であり、自己ループはすべて正である」
ことと「二分割が存在する」ことは同値である。 -/
theorem simpleCycleBalanced_and_selfLoopPos_iff_partition (G : SignedGraph V) :
    (SimpleCycleBalanced G ∧ SelfLoopPos G) ↔ G.HasBalancedPartition :=
  ⟨fun h => partition_of_simpleCycleBalanced G h.1 h.2,
   fun h => (simpleCycleBalanced_and_selfLoopPos_iff_balanced G).mpr
     (balancedOfPartition G h)⟩

/-! ## 反例：単純閉路条件だけでは不足する

負の自己ループを持つ1頂点グラフは、頂点が相異なる長さ3以上のリストを
持たないため単純閉路条件を空虚に満たすが、二分割も均衡も成り立たない。
不足しているのは自己ループ条件ちょうどそのものである。 -/

/-- 反例模型：1頂点 `Unit`、自己ループがあり、その符号は負。 -/
def negSelfLoopGraph : SignedGraph Unit where
  adj _ _ := True
  sign _ _ := .neg
  adj_symm _ := trivial
  sign_symm _ := rfl

/-- 反例模型は単純閉路条件を空虚に満たす（単純閉路が存在しない）。 -/
theorem simpleCycleBalanced_negSelfLoopGraph :
    SimpleCycleBalanced negSelfLoopGraph := by
  intro L hsimple
  obtain ⟨hnodup, hlen, -⟩ := hsimple
  cases L with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest =>
          cases rest with
          | nil => simp at hlen
          | cons c rest =>
              obtain ⟨ha, -⟩ := List.nodup_cons.mp hnodup
              exact absurd (show a ∈ b :: c :: rest from by
                rw [show a = b from Subsingleton.elim a b]
                exact List.mem_cons_self b (c :: rest)) ha

/-- 反例模型は自己ループ条件を満たさない。 -/
theorem not_selfLoopPos_negSelfLoopGraph :
    ¬ SelfLoopPos negSelfLoopGraph := by
  intro h
  have hsign := h () trivial
  change Sign.neg = Sign.pos at hsign
  cases hsign

/-- 反例模型には二分割が存在しない。 -/
theorem not_hasBalancedPartition_negSelfLoopGraph :
    ¬ negSelfLoopGraph.HasBalancedPartition := by
  intro h
  obtain ⟨f, hf⟩ := h
  cases hf (u := ()) (v := ()) trivial with
  | inl hpos =>
      have hsign := hpos.1
      change Sign.neg = Sign.pos at hsign
      cases hsign
  | inr hneg => exact hneg.2 rfl

/-- 反例模型は閉歩道版の均衡も満たさない
（負の自己ループが長さ1の閉歩道になる）。 -/
theorem not_balanced_negSelfLoopGraph :
    ¬ negSelfLoopGraph.Balanced := by
  intro hbal
  have hzero := hbal () true (walkParitySingle negSelfLoopGraph trivial)
  cases hzero

/-- 反例のまとめ：単純閉路条件は成り立つが、自己ループ条件・二分割・
均衡はいずれも成り立たない。 -/
theorem negSelfLoopGraph_counterexample :
    SimpleCycleBalanced negSelfLoopGraph
      ∧ ¬ SelfLoopPos negSelfLoopGraph
      ∧ ¬ negSelfLoopGraph.HasBalancedPartition
      ∧ ¬ negSelfLoopGraph.Balanced :=
  ⟨simpleCycleBalanced_negSelfLoopGraph,
   not_selfLoopPos_negSelfLoopGraph,
   not_hasBalancedPartition_negSelfLoopGraph,
   not_balanced_negSelfLoopGraph⟩

/-- したがって、単純閉路条件だけから二分割は一般には導けない。
自己ループ条件の追加が必要であり、上記の同値定理によりそれで十分である。 -/
theorem simpleCycleBalanced_not_implies_partition :
    ¬ ∀ {W : Type} (G : SignedGraph W),
      SimpleCycleBalanced G → G.HasBalancedPartition := by
  intro h
  exact not_hasBalancedPartition_negSelfLoopGraph
    (h negSelfLoopGraph simpleCycleBalanced_negSelfLoopGraph)

/-! ## (b) 二分割の一意性 -/

/-- ラベル関数 `f` が二分割であること：組内辺は正、組間辺は負。
既存の `HasBalancedPartition` は「そのような `f` が存在する」ことである
（`hasBalancedPartition_iff`）。 -/
def IsBalancedPartition (G : SignedGraph V) (f : V → Bool) : Prop :=
  ∀ {u v : V}, G.adj u v →
    (G.sign u v = .pos ∧ f u = f v) ∨ (G.sign u v = .neg ∧ f u ≠ f v)

theorem hasBalancedPartition_iff (G : SignedGraph V) :
    G.HasBalancedPartition ↔ ∃ f : V → Bool, IsBalancedPartition G f :=
  Iff.rfl

/-- 二分割の辺条件のパリティ方程式形。 -/
theorem parity_eq_xor_of_isBalancedPartition (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {u v : V} (hadj : G.adj u v) :
    (G.sign u v).parity = (f u ^^ f v) :=
  parityEqXorIff.mpr (hf hadj)

/-- 二分割のもとでは、任意の歩道のパリティは端点ラベルの xor に等しい
（既存補題 `walkParityEqXorOfPartition` の言い換え）。 -/
theorem walkParity_eq_xor_of_isBalancedPartition (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {u v : V} {p : Bool} (hwalk : SignedGraph.WalkParity G u v p) :
    p = (f u ^^ f v) :=
  walkParityEqXorOfPartition G f
    (fun hadj => parity_eq_xor_of_isBalancedPartition G hf hadj) hwalk

/-- **辺における相対符号の一致**：二つの二分割 `f, g` について、
辺 `u—v` では `f u ^^ f v = g u ^^ g v`（どちらも辺の符号パリティ）。 -/
theorem xor_eq_xor_of_adj (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hadj : G.adj u v) :
    (f u ^^ f v) = (g u ^^ g v) :=
  (parity_eq_xor_of_isBalancedPartition G hf hadj).symm.trans
    (parity_eq_xor_of_isBalancedPartition G hg hadj)

/-- 辺の両端が同じ組にあるかどうかは、二分割の取り方によらない。 -/
theorem eq_iff_eq_of_adj (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hadj : G.adj u v) :
    (f u = f v) ↔ (g u = g v) :=
  boolEqIffOfXorEq (xor_eq_xor_of_adj G hf hg hadj)

/-- 辺の両端が異なる組にあるかどうかも、二分割の取り方によらない。 -/
theorem ne_iff_ne_of_adj (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hadj : G.adj u v) :
    (f u ≠ f v) ↔ (g u ≠ g v) :=
  ⟨fun h heq => h ((eq_iff_eq_of_adj G hf hg hadj).mpr heq),
   fun h heq => h ((eq_iff_eq_of_adj G hf hg hadj).mp heq)⟩

/-- 歩道で結ばれた二頂点でも相対符号が一致する。 -/
theorem xor_eq_xor_of_walkParity (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g)
    {u v : V} {p : Bool} (hwalk : SignedGraph.WalkParity G u v p) :
    (f u ^^ f v) = (g u ^^ g v) :=
  (walkParity_eq_xor_of_isBalancedPartition G hf hwalk).symm.trans
    (walkParity_eq_xor_of_isBalancedPartition G hg hwalk)

/-- **到達可能な二頂点における相対符号の一致**：
同じ連結成分内では、二つの二分割の相対符号は常に一致する。 -/
theorem xor_eq_xor_of_reach (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hreach : G.Reach u v) :
    (f u ^^ f v) = (g u ^^ g v) := by
  obtain ⟨_p, hwalk⟩ := hreach
  exact xor_eq_xor_of_walkParity G hf hg hwalk

/-- 反転ビット `f v ^^ g v` は連結成分ごとに定数である。 -/
theorem flip_eq_of_reach (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hreach : G.Reach u v) :
    (f u ^^ g u) = (f v ^^ g v) :=
  boolFlipConstOfXorEq (xor_eq_xor_of_reach G hf hg hreach)

/-- **成分ごとの反転による表示**：二つの二分割 `f, g` に対して、
連結成分ごとに定数な反転ビット `ε` が存在して `g v = f v ^^ ε v`
と書ける。 -/
theorem exists_componentwise_flip (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) :
    ∃ ε : V → Bool,
      (∀ u v : V, G.Reach u v → ε u = ε v)
        ∧ ∀ v : V, g v = (f v ^^ ε v) :=
  ⟨fun v => f v ^^ g v,
   fun _u _v hreach => flip_eq_of_reach G hf hg hreach,
   fun v => (boolXorXorSelfLeft (f v) (g v)).symm⟩

/-- 逆に、辺の両端で一致する反転ビット `ε`（特に成分ごとに定数なもの）
で二分割を反転しても、二分割のままである。 -/
theorem isBalancedPartition_flip (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {ε : V → Bool} (hε : ∀ {u v : V}, G.adj u v → ε u = ε v) :
    IsBalancedPartition G (fun v => f v ^^ ε v) := by
  intro u v hadj
  rw [← parityEqXorIff]
  show (G.sign u v).parity = ((f u ^^ ε u) ^^ (f v ^^ ε v))
  rw [hε hadj, boolXorCancelFlip]
  exact parity_eq_xor_of_isBalancedPartition G hf hadj

/-- 連結成分ごとに定数な反転ビットによる反転は二分割を保つ。 -/
theorem isBalancedPartition_flip_of_reach_const (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {ε : V → Bool} (hε : ∀ u v : V, G.Reach u v → ε u = ε v) :
    IsBalancedPartition G (fun v => f v ^^ ε v) :=
  isBalancedPartition_flip G hf
    (fun hadj => hε _ _ ⟨_, walkParitySingle G hadj⟩)

/-- **二分割の自由度の完全な記述**：`f` が二分割であるとき、
`g` が二分割であることと、`g` が `f` の成分ごとの反転であることは同値。 -/
theorem isBalancedPartition_iff_exists_componentwise_flip (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f) :
    IsBalancedPartition G g
      ↔ ∃ ε : V → Bool,
          (∀ u v : V, G.Reach u v → ε u = ε v)
            ∧ ∀ v : V, g v = (f v ^^ ε v) := by
  constructor
  · intro hg
    exact exists_componentwise_flip G hf hg
  · intro h
    obtain ⟨ε, hε, hgEq⟩ := h
    have hfun : g = fun v => f v ^^ ε v := funext hgEq
    have hflip : IsBalancedPartition G (fun v => f v ^^ ε v) :=
      isBalancedPartition_flip_of_reach_const G hf hε
    rw [hfun]
    intro _u _v hadj
    exact hflip hadj

/-- 成分内の一点 `r` で二つの二分割が一致すれば、成分全体で一致する。 -/
theorem eq_of_reach_of_eq_at_root (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r v : V}
    (hroot : f r = g r) (hreach : G.Reach r v) : f v = g v := by
  have hflip := flip_eq_of_reach G hf hg hreach
  rw [hroot, boolXorSelf] at hflip
  exact boolEqOfXorEqFalse hflip.symm

theorem boolXorNotSelf (a : Bool) : (a ^^ !a) = true := by
  cases a <;> rfl

/-- 成分内の一点 `r` で二つの二分割が反転していれば、成分全体で反転する。 -/
theorem eq_not_of_reach_of_eq_not_at_root (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r v : V}
    (hroot : g r = !f r) (hreach : G.Reach r v) : g v = !f v := by
  have hflip := flip_eq_of_reach G hf hg hreach
  rw [hroot, boolXorNotSelf] at hflip
  exact boolNotOfXorEqTrue hflip.symm

/-- **成分内での二分法**：到達可能な `r, v` について、二つの二分割は
`r` でも `v` でも一致するか、`r` でも `v` でも反転するかのどちらかである。
すなわち成分内では全体反転を除いて一意である。 -/
theorem eq_or_eq_not_of_reach (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r v : V} (hreach : G.Reach r v) :
    (g v = f v ∧ g r = f r) ∨ (g v = !f v ∧ g r = !f r) := by
  cases boolEqOrNot (f r) (g r) with
  | inl hroot =>
      exact Or.inl ⟨(eq_of_reach_of_eq_at_root G hf hg hroot.symm hreach).symm,
        hroot⟩
  | inr hroot =>
      exact Or.inr ⟨eq_not_of_reach_of_eq_not_at_root G hf hg hroot hreach,
        hroot⟩

/-- 連結グラフ（一点 `r` から全頂点へ到達可能）では、二つの二分割は
全体で一致するか、全体で反転するかのどちらかである。 -/
theorem eq_or_eq_not_of_connected (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) (r : V)
    (hconn : ∀ v : V, G.Reach r v) :
    (∀ v : V, g v = f v) ∨ (∀ v : V, g v = !f v) := by
  cases boolEqOrNot (f r) (g r) with
  | inl hroot =>
      exact Or.inl fun v =>
        (eq_of_reach_of_eq_at_root G hf hg hroot.symm (hconn v)).symm
  | inr hroot =>
      exact Or.inr fun v =>
        eq_not_of_reach_of_eq_not_at_root G hf hg hroot (hconn v)

/-- 連結グラフで一点のラベルを固定すれば、二分割は完全に一意である。 -/
theorem eq_all_of_connected_of_eq_at_root (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r : V}
    (hconn : ∀ v : V, G.Reach r v) (hroot : f r = g r) :
    ∀ v : V, f v = g v :=
  fun v => eq_of_reach_of_eq_at_root G hf hg hroot (hconn v)

end LeanAllPapers.StructuralBalance

-- 依存する axiom の確認：Lean 標準のもの（propext / Classical.choice /
-- Quot.sound）のみで、カスタム axiom や sorry 由来のものがないことを示す。
#print axioms LeanAllPapers.StructuralBalance.simpleCycleBalanced_and_selfLoopPos_iff_partition
#print axioms LeanAllPapers.StructuralBalance.negSelfLoopGraph_counterexample
#print axioms LeanAllPapers.StructuralBalance.isBalancedPartition_iff_exists_componentwise_flip
#print axioms LeanAllPapers.StructuralBalance.eq_or_eq_not_of_connected
