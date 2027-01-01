import ContrastPrecision

/-! Exact six-sign measurement model. No empirical rates are assumed.
    Every scenario is equally weighted. Precision, elapsed time and
    resource costs are distinct attributes of a design. -/
namespace PrecisionChoice
open ContrastPrecision

structure Scenario where
  u : Int
  v : Int
  x : Int
  y : Int
  r : Int
  s : Int

def signs (d : Int) := [-d,d]
def scenarios : List Scenario :=
  (signs 3).flatMap fun u => (signs 3).flatMap fun v =>
  (signs 1).flatMap fun x => (signs 1).flatMap fun y =>
  (signs 1).flatMap fun r => (signs 1).map fun s => ⟨u,v,x,y,r,s⟩

def together (z : Scenario) : Errors := (z.u+z.x,z.u+z.y)
def apart (z : Scenario) : Errors := (z.u+z.x,z.v+z.y)
def adjusted (z : Scenario) : Errors := (z.x-z.r,z.y-z.s)
def noDrift (z : Scenario) : Errors := (z.x,z.y)

def errors (f : Scenario → Errors) := scenarios.map f
def centred (es : List Errors) := sumOver Prod.fst es = 0 ∧ sumOver Prod.snd es = 0
def wrong (gap : Int) (es : List Errors) :=
  es.countP (fun e => decide (gap + e.2 - e.1 ≤ 0))

/-- Divide squared error totals and wrong decision counts by 64.
    Summed levels are used so no fractional arithmetic is required. -/
def report (f : Scenario → Errors) :=
  let es := errors f
  (marginal es,cross es,diffLoss es,sumLoss es,wrong 3 es)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem weight : scenarios.length = 64 := by decide +kernel
theorem unbiased : centred (errors together) ∧ centred (errors apart) ∧
    centred (errors adjusted) ∧ centred (errors noDrift) := by
  unfold centred
  decide +kernel

theorem ledger :
    report together = (1280,576,128,2432,0) ∧
    report apart = (1280,0,1280,1280,16) ∧
    report adjusted = (256,0,256,256,4) ∧
    report noDrift = (128,0,128,128,0) := by decide +kernel

/-- Total loss over N equally weighted worlds. All terms except the
    count of errors are per world. Only incremental costs matter. -/
def loss (N expense delay wrongCount harm : Nat) :=
  N*(expense+delay) + wrongCount*harm

/-- A joint design incurs extra setup but can save elapsed time and
    lower the downstream loss. No independence between designs needed. -/
theorem joint_gate (N setup sameDelay separateDelay jointErrors separateErrors harm : Nat) :
    loss N setup sameDelay jointErrors harm < loss N 0 separateDelay separateErrors harm ↔
    N*setup + N*sameDelay + jointErrors*harm < N*separateDelay + separateErrors*harm := by
  simp [loss,Nat.mul_add]

/-- For the measured error frequencies at equal finish times, the
    common batch can cost up to one quarter of a wrong decision. -/
theorem equal_time (delay setup harm : Nat) :
    loss 64 setup delay (wrong 3 (errors together)) harm <
      loss 64 0 delay (wrong 3 (errors apart)) harm ↔ 4*setup < harm := by
  have a : wrong 3 (errors together) = 0 := congrArg (fun z => z.2.2.2.2) ledger.1
  have b : wrong 3 (errors apart) = 16 := congrArg (fun z => z.2.2.2.2) ledger.2.1
  rw [a,b,joint_gate]
  omega

/-- A more expensive or noisier reference is not always justified.
    Correcting costs extra and prevents 12 wrong choices in 64. -/
theorem reference_gate (delay extra harm : Nat) :
    loss 64 extra delay (wrong 3 (errors adjusted)) harm <
      loss 64 0 delay (wrong 3 (errors apart)) harm ↔ 16*extra < 3*harm := by
  have a : wrong 3 (errors adjusted) = 4 := congrArg (fun z => z.2.2.2.2) ledger.2.2.1
  have b : wrong 3 (errors apart) = 16 := congrArg (fun z => z.2.2.2.2) ledger.2.1
  rw [a,b,joint_gate]
  omega

/-- The same added cost 2 and the same delay 2. Ignoring the decision
    consequences favours the unadjusted design. Valuing a wrong choice
    at 16 instead favours the shared run. -/
def exampleLoss (harm : Nat) :=
  (loss 64 2 2 (wrong 3 (errors together)) harm,
   loss 64 0 2 (wrong 3 (errors apart)) harm,
   loss 64 2 2 (wrong 3 (errors adjusted)) harm)

theorem economic_switch :
    exampleLoss 0 = (256,128,256) ∧ exampleLoss 16 = (256,384,320) := by
  decide +kernel

end PrecisionChoice
