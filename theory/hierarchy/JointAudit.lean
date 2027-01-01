import JointExample
import JointTables
import JointExact

namespace JointAudit
open JointSearch JointData AdaptiveChoice JointExample

def record (t b : Nat) (S : List World) :=
  let D := model 24 t
  let n := 24/t
  let p := D.solve n b S
  (t, b, S, report 24 t b S,
    S.map fun w => (D.ledger w n p, D.payoff w n b p))

def paths (t : Nat) :=
  let D := model 24 t
  let n := 24/t
  let p := D.solve n 5 data
  data.map fun w => match p with
    | .stop _ => (w,[],p.first)
    | .run q c => (w,observe q w,(c (observe q w)).first)

def scores (t : Nat) :=
  let D := model 24 t
  let n := 24/t
  (D.menu n 5 data).map fun u => (u.first,D.value n 5 data u,(D.share n 5 data u).1)

#eval ("common pilot, bits, winning decisions",summary data)
#eval ("alternative pilot, bits, winning decisions",summary alt)
#eval ("records and responses",worlds.map fun i => (i,triple i,complexity i,winner i))
#eval ("duration, budget, data, ((spend, funds), total benefit, optimal roots), per-case ((rounds, spend), benefit)",
  [1,2,3,4,5,6].map fun t => record t 5 data)
#eval ("after first round at t=1", paths 1)
#eval ("each first choice with best continuations, total benefit and spend at t=3",scores 3)
#eval ("alternative response law", record 4 5 alt)
#eval ("complexity cap 27", record 4 5 (sample archive 27 []))
#eval ("extra pilot B-A=2",record 4 5 (sample archive 29 [([.ab],[2])]))
#eval ("vary budget at t=4", [1,2,3,4,5,6].map fun b => record 4 b data)
def pilot (lo hi : Nat) : JointTables.Evidence :=
  ⟨lo,hi,[((0,0),0),((1,1),2),((2,2),2),((3,3),0)],[]⟩

def direct (e : JointTables.Evidence) (fs : List SplitWitness.Field) (t : Nat) :=
  (JointTables.choose e fs 24 t 5).map fun z =>
    (z.spend,z.totalBenefit,z.firstChoices)

#eval show IO Unit from do
  for t in [1,2,3,4,5,6] do
    let r := direct (pilot 0 29) (archive.map finish) t
    if r != some (report 24 t 5 data) then throw (IO.userError "full table mismatch")
  let x := direct (pilot 27 27) (JointExact.visible.map JointExact.field) 4
  let y := direct (pilot 27 27) (JointExact.hidden.map JointExact.field) 4
  if x != some (JointExact.reportFor JointExact.visible) ||
     y != some (JointExact.reportFor JointExact.hidden) then
    throw (IO.userError "exact length mismatch")
  IO.println "Raw tables matched for all six durations and both exact-length populations."
  IO.println (repr ("27 bits, informative",x,"27 bits, uninformative",y))

#print axioms JointTables.computed
#print axioms JointTables.retained
#print axioms JointTables.earns
#print axioms JointTables.verified
#print axioms JointExact.complexity_exact
#print axioms JointExact.invisible
#print axioms JointExact.learn
#print axioms JointExact.deploy
#print axioms JointExact.no_rule
#print axioms Model.optimal_solve
#print axioms Model.roots_iff
#print axioms Model.within
#print axioms Model.bounded_share
#print axioms complete
#print axioms offset
#print axioms measured_bits
#print axioms compatible
#print axioms benefit
#print axioms sound
#print axioms fast
#print axioms tie
#print axioms parallel
#print axioms too_late
#print axioms different
#print axioms tighter
#print axioms resolved
#print axioms unsupported
#print axioms equal_information
#print axioms not_identified
end JointAudit
