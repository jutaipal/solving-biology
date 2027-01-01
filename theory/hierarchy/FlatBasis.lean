import Hierarchy

/-!
One record describes an eight-row partial map. Each vertex has either
one outgoing neighbour or none. The only payloads are a shift, two
edges, or literal cells. No payload can contain a description.
-/
namespace Flat
abbrev V := Fin 8
abbrev Cell := Option V
abbrev Field := V → Cell
abbrev Edge := Fin 4 × V
abbrev Graph := Edge × Edge

def half (i : Fin 4) (e : Edge) : Cell := if i = e.1 then some e.2 else none
def graph (g : Graph) (i : V) : Cell :=
  if h : i.val < 4 then half ⟨i.val,h⟩ g.1 else half ⟨i.val-4,by omega⟩ g.2
def shift (k i : V) : Cell := some (i+k)

-- 2 bits for a local source and 3 bits for its destination in each half.
def edgeIndex : Hierarchy.Codec Edge 32 :=
  (Hierarchy.Codec.fin 4).pair (Hierarchy.Codec.fin 8) (by decide)
def graphIndex : Hierarchy.Codec Graph 1024 :=
  edgeIndex.pair edgeIndex (by decide)

inductive Record where
  | math (k : V)
  | edges (g : Graph)
  | raw (t : Field)

def read : Record → Field
  | .math k => shift k
  | .edges g => graph g
  | .raw t => t

def miss (x y : Cell) : Nat := if x = y then 0 else 1
def error (x y : Field) : Nat :=
  miss (x 0) (y 0) + miss (x 1) (y 1) + miss (x 2) (y 2) + miss (x 3) (y 3) +
  (miss (x 4) (y 4) + miss (x 5) (y 5) + miss (x 6) (y 6) + miss (x 7) (y 7))

theorem self_error (x : Field) : error x x = 0 := by simp [error,miss]
theorem symmetric (x y : Field) : error x y = error y x := by
  have m (a b : Cell) : miss a b = miss b a := by simp [miss,eq_comm]
  unfold error
  rw [m (x 0),m (x 1),m (x 2),m (x 3),m (x 4),m (x 5),m (x 6),m (x 7)]

private theorem three (a b c d : V) (e : Edge) :
    3 ≤ miss (some a) (half 0 e) + miss (some b) (half 1 e) +
        miss (some c) (half 2 e) + miss (some d) (half 3 e) := by
  rcases e with ⟨⟨i,h⟩,z⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp +decide [half,miss] <;> omega

/-- Exactly two rows of a sparse field are present. All eight rows of
    every shift are present. This bound is independent of prices. -/
theorem separated (k : V) (g : Graph) : 6 ≤ error (shift k) (graph g) := by
  exact Nat.add_le_add
    (three (0+k) (1+k) (2+k) (3+k) g.1) (three (4+k) (5+k) (6+k) (7+k) g.2)

theorem boundary : error (shift 0) (graph ((0,0),(0,4))) = 6 := by decide

theorem shift_unique (a b : V) (h : shift a = shift b) : a = b := by
  simpa [shift] using congrFun h 0

private theorem half_unique (a b : Edge) (h : ∀ i, half i a = half i b) : a = b := by
  have w := h a.1
  simp [half] at w
  exact Prod.ext w.1 w.2

theorem graph_unique (a b : Graph) (h : graph a = graph b) : a = b := by
  apply Prod.ext <;> apply half_unique <;> intro i
  · simpa [graph,i.isLt] using congrFun h ⟨i.val,by omega⟩
  · simpa [graph,show ¬ i.val + 4 < 4 by omega] using congrFun h ⟨i.val+4,by omega⟩

/-- A fixed finite target catalogue, independent of the codebook. -/
abbrev Item := Sum V (Fin 1024)
def target : Item → Field
  | .inl k => shift k
  | .inr i => graph (graphIndex.dec i)

theorem distinct (u v : Item) (h : target u = target v) : u = v := by
  cases u with
  | inl k =>
    cases v with
    | inl l => exact congrArg Sum.inl (shift_unique k l h)
    | inr j =>
      have := separated k (graphIndex.dec j)
      change shift k = graph (graphIndex.dec j) at h
      rw [h,self_error] at this
      contradiction
  | inr i =>
    cases v with
    | inl l =>
      have := separated l (graphIndex.dec i)
      change graph (graphIndex.dec i) = shift l at h
      rw [← h,self_error] at this
      contradiction
    | inr j =>
      have e := congrArg graphIndex.enc (graph_unique _ _ h)
      rw [graphIndex.right,graphIndex.right] at e
      exact congrArg Sum.inr e

end Flat
