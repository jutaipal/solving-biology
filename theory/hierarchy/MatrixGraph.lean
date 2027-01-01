import Portfolio

/-!
The first comparison is a fixed menu of equally capable evaluators. One
stores a dense two-by-two matrix. The other visits only present edges.
A third format stores direct coefficients in four fixed masked slots.
Here "representation" denotes an execution format.
-/
namespace MatrixGraph
open Portfolio

abbrev V := BitVec 4

abbrev Matrix := Bool → Bool → V
abbrev Edges := Bool → Bool → Option V
abbrev Vector := Bool → V

def toEdges (a : Matrix) : Edges :=
  fun i j => if a i j = 0 then none else some (a i j)

def fromEdges (g : Edges) : Matrix := fun i j => (g i j).getD 0

theorem matrix_roundtrip (a : Matrix) : fromEdges (toEdges a) = a := by
  funext i j
  simp only [fromEdges, toEdges]
  split <;> simp_all

def dense (a : Matrix) (x : Vector) : Vector :=
  fun i => a i false * x false + a i true * x true

def update (a : V) (x : V) : Option V → V
  | none => a
  | some w => a + w*x

def sparse (g : Edges) (x : Vector) : Vector :=
  fun i => update (update 0 (x false) (g i false)) (x true) (g i true)

abbrev Slots := Bool → Bool → Bool × V

/-- A presence bit and a literal coefficient per physical slot. -/
def toSlots (a : Matrix) : Slots := fun i j => (decide (a i j ≠ 0), a i j)
def enabled (p : Bool × V) := if p.1 then p.2 else 0
def fromSlots (s : Slots) : Matrix := fun i j => enabled (s i j)

def masked (s : Slots) (x : Vector) : Vector :=
  fun i => enabled (s i false) * x false + enabled (s i true) * x true

theorem slot_roundtrip (a : Matrix) : fromSlots (toSlots a) = a := by
  funext i j
  simp only [fromSlots, enabled, toSlots, decide_eq_true_eq]
  split <;> simp_all

theorem same_answer (g : Edges) (x : Vector) :
    sparse g x = dense (fromEdges g) x := by
  funext i
  cases h : g i false <;> cases k : g i true <;>
    simp [dense,fromEdges,sparse,update,h,k]

theorem translation_exact (a : Matrix) (x : Vector) :
    sparse (toEdges a) x = dense a x ∧ masked (toSlots a) x = dense a x := by
  constructor
  · rw [same_answer, matrix_roundtrip]
  · change dense (fromSlots (toSlots a)) x = _
    rw [slot_roundtrip]

def present (v : V) := if v = 0 then 0 else 1
def edges (a : Matrix) := present (a false false) + present (a false true) +
  present (a true false) + present (a true true)

/-- One matrix, sixteen four-bit vector queries, then return to dense
    storage. Each present edge costs one indirect access plus one
    multiply-add in the sparse evaluator. Converting in scans four
    entries and writes the edges. Converting back clears four entries and
    scatters the edges. The masked loader pays one more unit per edge. -/
def intoG (a : Matrix) := 4 + edges a
def outOfG (a : Matrix) := 4 + edges a
def mathCost (_ : Matrix) := 16*4
def graphCost (a : Matrix) := intoG a + 16*(2*edges a) + outOfG a
def slotCost (a : Matrix) := (4 + 2*edges a) + 16*edges a + (4 + edges a)

def thin : Matrix := fun i j => if i && !j then 3 else 0
def full : Matrix := fun i j => if i = j then 2 else 5
def batch := [thin, full]

/-- Startup fees are four and six. Each additional engine needs two units
    for integration. Work per batch is charged even on repeated batches. -/
def M := single mathCost 4 batch
def G := single graphCost 6 batch
def MG := pair mathCost graphCost 4 6 2 batch
def C (s : Fin 256) := single slotCost s.val batch
def MC (s : Fin 256) := pair mathCost slotCost 4 s.val 2 batch
def GC (s : Fin 256) := pair graphCost slotCost 6 s.val 2 batch
def cheapest (a : Matrix) := min (mathCost a) (min (graphCost a) (slotCost a))
def MGC (s : Fin 256) := single cheapest (4+6+s.val+2*2) batch
def old := min (min M G) MG
def newOptimum (s : Fin 256) := after old (C s) (MC s) (GC s) (MGC s)

theorem ledger :
    (mathCost thin, graphCost thin, slotCost thin) = (64,42,27) ∧
    (mathCost full, graphCost full, slotCost full) = (64,144,84) ∧
    (M,G,MG) = (132,192,118) := by decide

theorem example_gate :
    total (advantage mathCost graphCost) batch = 22 ∧
    total (advantage graphCost mathCost) batch = 80 ∧ MG < min M G := by decide

theorem budget_window (budget : Fin 512) :
    (MG ≤ budget.val ∧ budget.val < M ∧ budget.val < G) ↔ 118 ≤ budget.val ∧ budget.val < 132 := by
  let B := budget.val
  change (118 ≤ B ∧ B < 132 ∧ B < 192) ↔ _
  omega

theorem competitor_costs (s : Fin 256) :
    C s = 111+s.val ∧ MC s = 97+s.val ∧ GC s = 119+s.val ∧ MGC s = 105+s.val := by
  change s.val+111 = _ ∧ 4+s.val+2+91 = _ ∧ 6+s.val+2+111 = _ ∧ 4+6+s.val+2*2+91 = _
  omega

theorem fixed_pair_gate (s : Fin 256) : MG ≤ MGC s ↔ 13 ≤ s.val := by
  rw [(competitor_costs s).2.2.2]
  change 118 ≤ _ ↔ _
  omega

theorem global_gate (s : Fin 256) : newOptimum s = old ↔ 21 ≤ s.val := by
  unfold newOptimum
  rw [no_third_iff]
  obtain ⟨hc,hm,hg,ha⟩ := competitor_costs s
  rw [hc,hm,hg,ha]
  have h : old = 118 := by decide
  rw [h]
  omega

theorem cost_bounds (s : Fin 256) :
    C s < 512 ∧ MC s < 512 ∧ GC s < 512 ∧ MGC s < 512 := by
  obtain ⟨a,b,c,d⟩ := competitor_costs s
  omega

/-- Setup 15 fools a test that never retires an incumbent. -/
theorem replacement_witness :
    MGC 15 = 120 ∧ old = 118 ∧ newOptimum 15 = 112 ∧ MC 15 = 112 := by decide

end MatrixGraph
