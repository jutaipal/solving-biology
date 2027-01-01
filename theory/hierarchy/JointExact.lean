import JointData

/-! An exact length, rather than an upper bound, need not identify
    whether to fund any experimental work. -/
namespace JointExact
open JointSearch JointData SplitWitness

/-- Copy the first row of left. On the other rows, preserve the diagonal
    but make all three rows equal. -/
def shadow : Field := fun x y =>
  if x = 0 then left x y else if y = 0 then 3 else left y y

abbrev Case := Fin 3
def field (i : Case) : Field := if i = 0 then left else if i = 1 then right else shadow
def answer (i : Case) : Plan := if i = 0 then .paramY else .paramX
def visible : List Case := [0,1]
def hidden : List Case := [0,2]

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem complexity_exact (i : Case) :
    diagonal (field i) = diagonal left ∧
    bits (field i) (answer i) = 27 ∧ ∀ p, best (field i) p ↔ p = answer i := by
  have diag : ∀ j : Case, ∀ x, diagonal (field j) x = diagonal left x := by decide +kernel
  have len : ∀ j : Case, bits (field j) (answer j) = 27 := by decide +kernel
  have win : ∀ j : Case, ∀ p ∈ DiagonalQuestions.plans,
      DiagonalQuestions.wins (field j) p = decide (p = answer j) := by
    simp only [DiagonalQuestions.plans,List.forall_mem_cons,List.not_mem_nil,not_false_eq_true,
      false_implies,implies_true,and_true]
    decide +kernel
  refine ⟨funext (diag i),len i,fun p => ?_⟩
  rw [← DiagonalQuestions.wins_iff,win i p (DiagonalQuestions.all_plans p),decide_eq_true_eq]

def signal (i : Case) : Block → Int :=
  let a : Int := (field i 0 1).val
  let b : Int := (field i 0 2).val
  let c : Int := (field i 0 3).val
  fun k => match k with
    | .a => a | .b => b | .c => c
    | .ab => b-a | .ac => c-a | .bc => c-b

theorem invisible (q : Design) : q.map (signal 0) = q.map (signal 2) := by
  have e : signal 0 = signal 2 := by funext k; cases k <;> decide
  rw [e]

def D : Model Case Design Reply Plan where
  fallback := .joint
  options := [.raw,.paramX,.paramY,.separate]
  batches := designs
  cost q := 2*q.length
  readout _ q i := q.map (signal i)
  flow _ _ _ _ := 0
  act n b p i := (b : Int) + if p = answer i then (↑(24 - (6 - n)*4) : Int) else 0

def reportFor (s : List Case) :=
  let u := D.solve 6 5 s
  (D.share 6 5 s u, D.value 6 5 s u, D.roots 6 5 s)

theorem learn : reportFor visible =
    ((4,10),46,[.inr [.b],.inr [.c],.inr [.ab],.inr [.ac]]) := by decide +kernel
theorem deploy : reportFor hidden =
    ((0,10),34,[.inl .paramX,.inl .paramY]) := by decide +kernel

def summary (s : List Case) :=
  s.map fun i => ((List.finRange 4).map (diagonal (field i)),bits (field i) (answer i),answer i)

theorem same : summary visible = summary hidden := by decide +kernel

private theorem conflict {X : Type} {a b : X} (f : X → Action)
    {r s : (Nat × Nat) × Int × List Action} (eq : a = b)
    (x : r = ((4,10),46,[.inr [.b],.inr [.c],.inr [.ab],.inr [.ac]]))
    (y : s = ((0,10),34,[.inl .paramX,.inl .paramY])) :
    ¬ (f a ∈ r.2.2 ∧ f b ∈ s.2.2) := by
  rw [eq,x,y]
  cases f b <;> simp

theorem no_rule (choose : List (List V × Nat × Plan) → Action) :
    ¬ (choose (summary visible) ∈ (reportFor visible).2.2 ∧
       choose (summary hidden) ∈ (reportFor hidden).2.2) :=
  conflict choose same learn deploy

end JointExact
