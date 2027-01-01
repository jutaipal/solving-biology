import PrecisionChoice
import Exploration

/-!
A fixed downstream decision rule connects the two examples. If a
prospect succeeds, deploy the option with the better observed response.
The true gap may have either sign, independently of measurement noise.
A wrong ranking now destroys the same benefit a right ranking creates.
-/
namespace ExplorationPrecision
open PrecisionChoice ContrastPrecision

/-- Reversing the true ranking leaves each error count unchanged.
    Gap magnitude 3 and even errors exclude observed ties here. -/
def opposite (es : List Errors) :=
  es.countP (fun e => decide (-3 + e.2 - e.1 ≥ 0))

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem both_signs :
    opposite (errors together) = 0 ∧ opposite (errors apart) = 16 ∧
    opposite (errors adjusted) = 4 := by decide +kernel

/-- Units are 1/(20*64) of one benefit unit. The four-period gain
    on success is 8. A current-use slot delivers one unit for certain.
    Additional calibration expense is in twentieths per explored line. -/
def slot (mistakes fee hits : Nat) (fund : Bool) : Int :=
  if fund then
    8 * (hits : Int) * (64 - 2*(mistakes : Int)) - 64 * (fee : Int)
  else 20 * 64

def utility (mistakes fee : Nat) (a b c d : Bool) :=
  slot mistakes fee 4 a + slot mistakes fee 3 b +
  slot mistakes fee 2 c + slot mistakes fee 1 d

def unique (mistakes fee : Nat) (p q r s : Bool) :=
  ∀ a b c d, utility mistakes fee a b c d ≤ utility mistakes fee p q r s ∧
    (utility mistakes fee a b c d = utility mistakes fee p q r s →
      a = p ∧ b = q ∧ c = r ∧ d = s)

/-- All sixteen allocations are compared in each design. Only the
    measurement design and, in the last comparison, its fee change. -/
theorem precision_changes_share :
    unique (wrong 3 (errors together)) 0 true true false false ∧
    unique (wrong 3 (errors apart)) 0 false false false false ∧
    unique (wrong 3 (errors adjusted)) 0 true true false false ∧
    unique (wrong 3 (errors adjusted)) 2 true false false false := by
  have a : wrong 3 (errors together) = 0 := congrArg (fun z => z.2.2.2.2) ledger.1
  have b : wrong 3 (errors apart) = 16 := congrArg (fun z => z.2.2.2.2) ledger.2.1
  have c : wrong 3 (errors adjusted) = 4 := congrArg (fun z => z.2.2.2.2) ledger.2.2.1
  rw [a,b,c]
  refine ⟨?_,?_,?_,?_⟩ <;> intro i j k l <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem baseline (a b c d : Bool) :
    utility 0 0 a b c d = 64 * (Exploration.direct a b c d : Int) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end ExplorationPrecision
