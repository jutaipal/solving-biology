import QuestionBound
import SplitWitness

namespace DiagonalQuestions
open SplitWitness Experiment
abbrev Cell := V × V
abbrev Policy := Tree Cell Plan 4

def hidden : List Cell :=
  [(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
def plans : List Plan := [.raw,.paramX,.paramY,.joint,.separate]

theorem all_plans (p : Plan) : p ∈ plans := by cases p <;> decide
theorem hidden_iff (q : Cell) : q ∈ hidden ↔ q.1 ≠ q.2 := by
  have test : ∀ i j : V, (i,j) ∈ hidden ↔ i ≠ j := by decide +kernel
  exact test q.1 q.2

def value (F : Field) (q : Cell) := F q.1 q.2
def wins (F : Field) (p : Plan) := plans.all fun q => decide (bits F p ≤ bits F q)

theorem wins_iff (F : Field) (p : Plan) : wins F p = true ↔ best F p := by
  simp only [wins,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h q => h q (all_plans q),fun h q _ => h q⟩

def game : Task Field Cell Plan 4 := ⟨hidden,plans,value,wins⟩
def possible (F : Field) := diagonal F = diagonal left
def succeeds (t : Policy) := ∀ F, possible F → wins F (t.run (value F)) = true
def enough (n : Nat) := ∃ t, game.legal n t ∧ succeeds t

def hard : Field := fun x y => if x.val / 2 = y.val % 2 then 0 else 2
def foil (q : Cell) : Field := fun x y => if (x,y) = q then 1 else hard x y

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem hard_allowed : possible hard := by
  have h : ∀ i, hard i i = left i i := by decide +kernel
  exact funext h

theorem hard_cost : totals hard = (33,27,27,29,25) := by decide +kernel

/-- Twelve foils suffice for the lower bound on the full completion space. -/
theorem foil_cost (q : Cell) (mem : q ∈ hidden) :
    totals (foil q) = (33,39,39,47,43) := by
  have h : ∀ i j : V, i ≠ j → totals (foil (i,j)) = (33,39,39,47,43) := by decide +kernel
  exact h q.1 q.2 ((hidden_iff q).mp mem)

theorem disjoint (q : Cell) (mem : q ∈ hidden) (p : Plan) :
    wins hard p = true → wins (foil q) p ≠ true := by
  intro a b
  have h := (wins_iff _ _).mp a .separate
  have g := (wins_iff _ _).mp b .raw
  have x := hard_cost
  have y := foil_cost q mem
  simp only [totals,Prod.mk.injEq] at x y
  obtain ⟨a1,a2,a3,a4,a5⟩ := x
  obtain ⟨b1,b2,b3,b4,b5⟩ := y
  cases p <;> simp_all

theorem forced (t : Policy) (ok : succeeds t) :
    12 ≤ (t.trace (value hard)).length := by
  apply necessary game possible hard hard_allowed hidden (by decide) _ t ok
  intro q mem
  refine ⟨foil q,?_,?_,disjoint q mem⟩
  · apply Eq.trans _ hard_allowed
    funext i
    have ne : (i,i) ≠ q := by
      intro eq
      subst q
      exact (hidden_iff (i,i)).mp mem rfl
    simp [diagonal,foil,ne]
  · intro i ne
    simp [game,value,foil,ne]

def cheapest (F : Field) (p : Plan) : List Plan → Plan
  | [] => p
  | q::qs => cheapest F (if bits F q < bits F p then q else p) qs

theorem cheapest_ok (F : Field) (p : Plan) (ps : List Plan) :
    ∀ q ∈ p::ps, bits F (cheapest F p ps) ≤ bits F q := by
  induction ps generalizing p with
  | nil => simp [cheapest]
  | cons a ps ih =>
    let b := if bits F a < bits F p then a else p
    have h := ih b b (by simp)
    have h1 : bits F b ≤ bits F p := by unfold b; split <;> omega
    have h2 : bits F b ≤ bits F a := by unfold b; split <;> omega
    intro q mem
    rw [cheapest]
    simp only [List.mem_cons] at mem
    rcases mem with rfl|rfl|mem
    · exact Nat.le_trans h h1
    · exact Nat.le_trans h h2
    · exact ih b q (by simp [mem])

def report (f : Cell → V) := cheapest (fun i j => f (i,j)) .raw plans
def survey := sweep report hidden (value left)

theorem survey_ok : enough 12 := by
  refine ⟨survey,sweep_legal game report (fun _ => all_plans _) hidden (fun _ h => h) _,?_⟩
  intro F yes
  have agree (i : Cell) (no : i ∉ hidden) : value left i = value F i := by
    have eq : i.1 = i.2 := by simpa [hidden_iff] using no
    simp only [value,eq]
    exact congrFun (Eq.symm yes) i.2
  unfold survey
  rw [sweep_run report hidden (value left) (value F) agree, wins_iff]
  exact fun p => cheapest_ok F .raw plans p (List.mem_cons_of_mem _ (all_plans p))

theorem exact_twelve : enough 12 ∧ ∀ n < 12, ¬ enough n := by
  refine ⟨survey_ok,?_⟩
  rintro n lt ⟨t,bound,ok⟩
  exact Nat.not_le_of_lt lt (Nat.le_trans (forced t ok) (t.trace_bound game _ n bound))

end DiagonalQuestions
