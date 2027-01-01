import JointData

/-!
Input interface with no preassigned classes, probabilities, winning plans,
or description lengths. Each archived table contributes one empirical row.
The experimental and benefit models are explicit, replaceable assumptions.
-/
namespace JointTables
open JointSearch JointData SplitWitness DiagonalQuestions

structure Evidence where
  low : Nat
  high : Nat
  observed : List (Cell × V)
  runs : List (Design × Reply)

structure Row where
  signals : V × V × V
  winners : List Plan
  deriving Repr, DecidableEq

def row (F : Field) : Row :=
  ⟨(F 0 1,F 0 2,F 0 3),plans.filter (wins F)⟩

theorem computed (F : Field) (p : Plan) :
    p ∈ (row F).winners ↔ ∀ q, bits F p ≤ bits F q := by
  simp only [row,List.mem_filter, wins_iff]
  exact ⟨And.right,fun h => ⟨all_plans p,h⟩⟩

def response (q : Design) (r : Row) : Reply := q.map (contrast r.signals 0)

def compatibleWith (e : Evidence) (F : Field) : Bool :=
  (e.observed.all fun d => decide (value F d.1 = d.2)) &&
  (e.runs.all fun d => decide (response d.1 (row F) = d.2)) &&
  (plans.all fun p => decide (e.low ≤ bits F p)) &&
  (plans.any fun p => decide (bits F p ≤ e.high))

def records (e : Evidence) (archive : List Field) : List Row :=
  (archive.filter (compatibleWith e)).map row

theorem retained (e : Evidence) (archive : List Field) (r : Row) :
    r ∈ records e archive ↔ ∃ F ∈ archive,
      (∀ d ∈ e.observed, value F d.1 = d.2) ∧
      (∀ d ∈ e.runs, response d.1 (row F) = d.2) ∧
      (∀ p, e.low ≤ bits F p) ∧ (∃ p, bits F p ≤ e.high) ∧ row F = r := by
  simp only [records,List.mem_map,List.mem_filter,compatibleWith,Bool.and_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq,all_plans,true_implies,true_and,and_assoc]

def problem (H t : Nat) : Model Row Design Reply Plan where
  fallback := .joint
  options := [.raw,.paramX,.paramY,.separate]
  batches := designs
  cost q := 2*q.length
  readout _ := response
  flow _ _ _ _ := 0
  act n b p r := (b : Int) + if p ∈ r.winners then (↑(H - (H/t - n)*t) : Int) else 0

/-- A supplied, complete table can be used to score an action, never to
    choose it before seeing the corresponding experimental reply. -/
theorem earns (H t n b : Nat) (F : Field) (p : Plan) :
    (problem H t).act n b p (row F) = (b : Int) +
      if wins F p then (↑(H - (H/t - n)*t) : Int) else 0 := by
  have eq : p ∈ (row F).winners ↔ wins F p = true := (computed F p).trans (wins_iff F p).symm
  simp only [problem,eq]

structure Result where
  policy : Strategy
  firstChoices : List Action
  spend : Nat × Nat
  totalBenefit : Int
  support : Nat

def choose (e : Evidence) (archive : List Field) (H t b : Nat) : Option Result :=
  let S := records e archive
  let n := H/t
  let D := problem H t
  let u := D.solve n b S
  if S.isEmpty || t == 0 || b == 0 then none else
    some ⟨u,D.roots n b S,D.share n b S u,D.value n b S u,S.length⟩

theorem verified (e : Evidence) (archive : List Field) (H t b : Nat) (r : Result)
    (h : choose e archive H t b = some r) :
    let S := records e archive
    let n := H/t
    let D := problem H t
    0 < r.support ∧ r.support = S.length ∧ 0 < t ∧ 0 < b ∧
    D.optimal n b S r.policy ∧
    (∀ w, (D.ledger w n r.policy).1*t ≤ H ∧ (D.ledger w n r.policy).2 ≤ b) ∧
    (∀ a, a ∈ r.firstChoices ↔ ∃ u, D.optimal n b S u ∧ u.first = a) ∧
    r.spend = D.share n b S r.policy ∧ r.spend.1 ≤ r.spend.2 ∧
    r.totalBenefit = D.value n b S r.policy := by
  simp only [choose] at h
  split at h
  · contradiction
  · rename_i good
    simp at good
    obtain ⟨⟨ne,ht⟩,hb⟩ := good
    cases Option.some.inj h
    have pos : 0 < (records e archive).length := by
      cases hS : records e archive with
      | nil => exact False.elim (ne hS)
      | cons => exact Nat.succ_pos _
    exact ⟨pos,rfl,by omega,by omega,Model.optimal_solve _ _ _ _,
      Model.within _ _ _ _ (by omega) _,Model.roots_iff _ _ _ _,rfl,
      Model.bounded_share _ _ _ _ _ (Model.feasible _ _ _ _),rfl⟩

end JointTables
