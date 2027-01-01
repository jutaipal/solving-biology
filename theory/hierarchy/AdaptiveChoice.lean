import DiagonalQuestions

/-! A small explicit set of possible completions of the same diagonal.
    The set is part of the example, not inferred from the diagonal. -/
namespace AdaptiveChoice
open Experiment SplitWitness DiagonalQuestions

abbrev World := Fin 6
def worlds : List World := List.finRange 6
def triple (i : World) : V × V × V :=
  match i.val with
  | 0 => (0,0,0)
  | 1 => (0,0,2)
  | 2 => (0,2,0)
  | 3 => (0,2,2)
  | 4 => (2,0,2)
  | _ => (2,2,0)

def finish (i : World) : Field := fun x y =>
  if x = 0 then
    match y.val with
    | 1 => (triple i).1
    | 2 => (triple i).2.1
    | 3 => (triple i).2.2
    | _ => 0
  else hard x y

theorem same_data (i : World) : possible (finish i) := by
  have h : ∀ w : World, ∀ j, finish w j j = left j j := by decide +kernel
  exact funext (h i)

/-- Cache the actual MDL winners to keep enumeration small. The kernel
    checks the cache against all five original costs below. -/
def winner (i : World) : Plan :=
  if i = 0 then .paramY else if i = 4 then .separate else .joint

def task : Task World Cell Plan 4 where
  decisions := plans
  questions := hidden
  observe i := value (finish i)
  accept i p := decide (winner i = p)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem verified (i : World) (p : Plan) :
    task.accept i p = true ↔ best (finish i) p := by
  rw [← wins_iff]
  have check : ∀ w : World, ∀ q ∈ plans, task.accept w q = wins (finish w) q := by
    simp only [plans,List.forall_mem_cons,List.not_mem_nil,not_false_eq_true,
      false_implies,implies_true,and_true]
    decide +kernel
  rw [check i p (all_plans p)]

def A : Cell := (0,1)
def B : Cell := (0,2)
def C : Cell := (0,3)

theorem minimum : task.depth worlds 12 = some 2 := by decide +kernel
theorem unique_first : task.moves worlds 2 = [.ask C] := by decide +kernel

theorem best_question (q : Cell) :
    task.begins worlds 2 (.ask q) ↔ q = C := by
  rw [← task.moves_iff,unique_first]
  simp

theorem other_first :
    task.begins worlds 3 (.ask A) ∧ task.begins worlds 3 (.ask B) := by
  rw [← task.moves_iff,← task.moves_iff]
  decide +kernel

theorem choices :
    task.moves (task.branch worlds C 0) 1 = [.ask B] ∧
    task.moves (task.branch worlds C 2) 1 = [.ask A] := by decide +kernel

theorem equally_balanced :
    (task.branch worlds B 0).length = 3 ∧ (task.branch worlds B 2).length = 3 ∧
    (task.branch worlds C 0).length = 3 ∧ (task.branch worlds C 2).length = 3 := by
  decide +kernel

/-- At two leaves more than one completion survives. -/
theorem leaves :
    task.moves (task.branch (task.branch worlds C 0) B 0) 0 = [.stop .paramY] ∧
    task.moves (task.branch (task.branch worlds C 0) B 2) 0 = [.stop .joint] ∧
    task.moves (task.branch (task.branch worlds C 2) A 0) 0 = [.stop .joint] ∧
    task.moves (task.branch (task.branch worlds C 2) A 2) 0 = [.stop .separate] ∧
    (task.branch (task.branch worlds C 0) B 2).length = 2 ∧
    (task.branch (task.branch worlds C 2) A 0).length = 2 := by decide +kernel

/-- The original two proposed fields alone need just one question. -/
def pair : Task Bool Cell Plan 4 where
  questions := hidden
  decisions := plans
  observe i := value (if i then left else right)
  accept i p := decide (p = if i then .paramY else .paramX)

theorem pair_verified (i : Bool) (p : Plan) :
    pair.accept i p = true ↔ best (if i then left else right) p := by
  cases i <;> simp [pair,unique_left,unique_right]

theorem one_question :
    pair.depth [true,false] 12 = some 1 ∧ .ask B ∈ pair.moves [true,false] 1 := by
  decide +kernel

end AdaptiveChoice
