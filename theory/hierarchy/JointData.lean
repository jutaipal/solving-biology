import JointOptimal
import AdaptiveChoice

/-!
The same finite field and flat codes as in the previous experiment theorem.
A catalogue of completed records is conditioned on the pilot data. Its
empirical frequencies are an assumption about the next case, open to test.
-/
namespace JointData
open JointSearch SplitWitness AdaptiveChoice

/-- A run has two lanes. A singleton uses the other lane for a zero reference.
    A pair measures the signed difference of two targets. -/
inductive Block where
  | a | b | c | ab | ac | bc
  deriving Repr, DecidableEq

abbrev Design := List Block
abbrev Reply := List Int
abbrev Action := Sum Plan Design

def designs : List Design :=
  [[.a],[.b],[.c],[.ab],[.ac],[.bc],
   [.a,.b],[.a,.c],[.b,.c],[.ab,.c],[.ac,.b],[.bc,.a],[.a,.b,.c]]

/-- Encode target assignments by lane group, with 0 meaning absent. -/
def group : Block → List Nat
  | .a => [1] | .b => [2] | .c => [3]
  | .ab => [1,2] | .ac => [1,3] | .bc => [2,3]

def pack (x y z : Fin 4) : List (List Nat) :=
  let rows := [(1,x),(2,y),(3,z)]
  ([1,2,3] : List (Fin 4)).map (fun i =>
    (rows.filter fun p => p.2 == i).map Prod.fst) |>.filter (fun a => !a.isEmpty)

def matchesGroups (x y z : Fin 4) (q : Design) : Bool :=
  let g := pack x y z
  let cells := q.map group
  g.length == cells.length && g.all (fun a => cells.contains a)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/-- Exhaust all assignments of the three targets to at most three runs,
    up to permutation of runs. Omission is allowed, and capacity is two. -/
theorem complete :
    (∀ x y z : Fin 4,
      (designs.filter (matchesGroups x y z)).length =
        if x = y ∧ y = z then 0 else 1) ∧
    (designs.all fun q => (List.finRange 4).any fun x =>
      (List.finRange 4).any fun y => (List.finRange 4).any fun z =>
        matchesGroups x y z q) = true := by decide +kernel

def contrast (xyz : V × V × V) (u : Int) : Block → Int :=
  let x : Int := xyz.1.val
  let y : Int := xyz.2.1.val
  let z : Int := xyz.2.2.val
  fun block => match block with
    | .a => (x+u)-u | .b => (y+u)-u | .c => (z+u)-u
    | .ab => (y+u)-(x+u) | .ac => (z+u)-(x+u) | .bc => (z+u)-(y+u)

def reading (w : World) := contrast (triple w)

theorem offset (w : World) (u : Int) (k : Block) :
    reading w u k = reading w 0 k := by
  cases k <;> simp [reading,contrast] <;> omega

def observe (q : Design) (w : World) : Reply := q.map (reading w 0)

/-- Cache the shortest flat bill, checked against all five plans below. -/
def complexity (w : World) := if w = 0 then 27 else if w = 4 then 25 else 29

theorem measured_bits (w : World) :
    complexity w = bits (finish w) (winner w) ∧
    ∀ p, complexity w ≤ bits (finish w) p := by
  have chk : ∀ i : World, complexity i = bits (finish i) (winner i) := by decide +kernel
  refine ⟨chk w,?_⟩
  rw [chk w]
  exact (verified w (winner w)).mp (by simp [task])

/-- Restrict completed records by flat description budget and observed cells.
    Filtering preserves multiplicity. Additional observations can be contrasts. -/
def sample (archive : List World) (K : Nat) (pilot : List (Design × Reply)) :=
  archive.filter fun w => decide (complexity w ≤ K) &&
    pilot.all fun p => decide (observe p.1 w = p.2)

theorem compatible (archive : List World) (K : Nat) (pilot : List (Design × Reply))
    (w : World) : w ∈ sample archive K pilot ↔ w ∈ archive ∧
      (∃ p, bits (finish w) p ≤ K) ∧
      ∀ a ∈ pilot, observe a.1 w = a.2 := by
  have e : complexity w ≤ K ↔ ∃ p, bits (finish w) p ≤ K := by
    constructor
    · exact fun h => ⟨winner w,(measured_bits w).1 ▸ h⟩
    · rintro ⟨p,h⟩
      exact Nat.le_trans ((measured_bits w).2 p) h
  simp [sample,List.all_eq_true,e,and_assoc]

/-- A correct choice earns one benefit unit per remaining time unit.
    Every unspent unit has value one in existing use. -/
def model (H t : Nat) : Model World Design Reply Plan where
  fallback := .joint
  options := [.raw,.paramX,.paramY,.separate]
  batches := designs
  cost q := 2*q.length
  readout _ := observe
  flow _ _ _ _ := 0
  act n b p w := (b : Int) + if p = winner w then (↑(H - (H/t - n)*t) : Int) else 0

theorem benefit (H t n b : Nat) (p : Plan) (w : World) :
    (model H t).act n b p w = (b : Int) +
      if DiagonalQuestions.wins (finish w) p then (↑(H - (H/t - n)*t) : Int) else 0 := by
  have hp : p = winner w ↔ DiagonalQuestions.wins (finish w) p = true := by
    rw [DiagonalQuestions.wins_iff,← verified]
    simp [task,eq_comm]
  simp only [model,hp]

abbrev Strategy := Policy Design Reply Plan

/-- Exact fraction of the initial budget spent acquiring information,
    total public value (divide by sample size), all tied initial choices. -/
def report (H t b : Nat) (S : List World) :=
  let D := model H t
  let n := H/t
  let u := D.solve n b S
  (D.share n b S u, D.value n b S u, D.roots n b S)

/-- No empirical recommendation from empty support or an invalid denominator. -/
def recommend (archive : List World) (K : Nat) (pilot : List (Design × Reply))
    (H t b : Nat) : Option Strategy :=
  let S := sample archive K pilot
  if S.isEmpty || t == 0 || b == 0 then none else some ((model H t).solve (H/t) b S)

theorem sound (archive : List World) (K : Nat) (pilot : List (Design × Reply))
    (H t b : Nat) (u : Strategy) (h : recommend archive K pilot H t b = some u) :
    let D := model H t
    let S := sample archive K pilot
    let n := H/t
    S ≠ [] ∧ t > 0 ∧ b > 0 ∧ D.optimal n b S u ∧
    (∀ w, (D.ledger w n u).1 * t ≤ H ∧ (D.ledger w n u).2 ≤ b) ∧
    (D.share n b S u).1 ≤ (D.share n b S u).2 := by
  simp only [recommend] at h
  split at h
  · contradiction
  · rename_i good
    simp at good
    obtain ⟨⟨ne,ht⟩,hb⟩ := good
    cases Option.some.inj h
    exact ⟨ne,by omega,by omega,Model.optimal_solve _ _ _ _,
      Model.within _ _ _ _ (by omega) _, Model.bounded_share _ _ _ _ _ (Model.feasible _ _ _ _)⟩

end JointData
