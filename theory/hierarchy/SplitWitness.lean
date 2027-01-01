import SplitLimits

/-!
Two four-valued input axes and a four-valued output. There are five
flat partitions, with either axis eligible to supply parameter labels.
Raw uses one flag bit. A split uses that flag and two bits per axis.
-/
namespace SplitWitness
open ObservedSplit
abbrev V := Fin 4
abbrev Field := V → V → V

def half (i : V) : V := ⟨i.val%2,by omega⟩
def left : Field := fun x y => x + half y
def right : Field := fun x y => y + half x

inductive Plan where
  | raw | paramX | paramY | joint | separate
  deriving DecidableEq, Repr
open Plan

def byX (F : Field) : Answers (fun _ : Fin 1 => 4) 4 3 := fun x j => F (x 0) j
def byY (F : Field) : Answers (fun _ : Fin 1 => 4) 4 3 := fun y j => F j (y 0)
def jointView (F : Field) : Answers (fun _ : Fin 1 => 16) 1 3 :=
  fun p _ => F ⟨(p 0).val%4,by omega⟩ ⟨(p 0).val/4,by have h : (p 0).val < 16 := (p 0).isLt; omega⟩
def twoView (F : Field) : Answers (fun _ : Fin 2 => 4) 1 3 := fun p _ => F (p 0) (p 1)

def bits (F : Field) : Plan → Nat
  | .raw => 1 + 16*2
  | .paramX => bill 5 (byX F)
  | .paramY => bill 5 (byY F)
  | .joint => bill 5 (jointView F)
  | .separate => bill 5 (twoView F)

def totals (F : Field) := (bits F .raw, bits F paramX, bits F paramY, bits F joint, bits F separate)
def best (F : Field) (p : Plan) := ∀ q, bits F p ≤ bits F q
def diagonal (F : Field) (i : V) := F i i

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem left_costs : totals left = (33,47,27,49,37) := by decide +kernel
theorem right_costs : totals right = (33,27,47,49,37) := by decide +kernel

theorem unique_left (p : Plan) : best left p ↔ p = paramY := by
  have ledger := left_costs
  simp only [totals,Prod.mk.injEq] at ledger
  obtain ⟨a,b,c,d,e⟩ := ledger
  constructor
  · intro h
    have win := h paramY
    cases p <;> simp_all
  · rintro rfl q
    cases q <;> simp [a,b,c,d,e]

theorem unique_right (p : Plan) : best right p ↔ p = paramX := by
  have ledger := right_costs
  simp only [totals,Prod.mk.injEq] at ledger
  obtain ⟨a,b,c,d,e⟩ := ledger
  constructor
  · intro h
    have win := h paramX
    cases p <;> simp_all
  · rintro rfl q
    cases q <;> simp [a,b,c,d,e]

/-- Any learner restricted to the same four observations must return
    the same answer in these two worlds. The full optima are disjoint. -/
theorem no_guarantee (choose : (V → V) → Plan) :
    ¬ (best left (choose (diagonal left)) ∧ best right (choose (diagonal right))) := by
  have eq : diagonal left = diagonal right := rfl
  rw [unique_left,unique_right,eq]
  rintro ⟨a,b⟩
  exact Plan.noConfusion (a.symm.trans b)

theorem distinguishing_query : left 0 2 = 0 ∧ right 0 2 = 2 := by decide

end SplitWitness
