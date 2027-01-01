import PairedBlocks
import ValueOfTime
import ExplorationPrecision

namespace UtilityAudit
open ValueOfTime Exploration ContrastPrecision PrecisionChoice ExplorationPrecision

#eval ("fee, one-round delay loss, sequential, parallel",
  [1,2,3].map fun d => (2,d,ValueOfTime.loss 2 d 0 sequential,ValueOfTime.loss 2 d 0 parallel))

#eval ("horizon, exploration slots of four, value times 20",
  ([3,4,5,6,7,12] : List (Fin 256)).map fun h =>
    (h,selected h, total (window h) (explore (window h)) lines))

#eval ("observations, aggregate marginal squares, cross product, difference SSE, sum SSE, wrong",
  scenarios.length, [("paired",report together),("separate",report apart),
    ("reference",report adjusted),("no drift",report noDrift)])

#eval ("four readings, contrast SSE x4, mean SSE x16, wrong",
  [("paired twice",PairedBlocks.report4 PairedBlocks.within),
   ("separate",PairedBlocks.report4 PairedBlocks.between),
   ("one run",PairedBlocks.report4 PairedBlocks.oneRun)])

#eval ("harm, losses times 64 for paired, separate, reference",
  [0,16].map fun h => (h,exampleLoss h))

def options := [false,true]
def allocations := options.flatMap fun a => options.flatMap fun b =>
  options.flatMap fun c => options.map fun d => (a,b,c,d)

def scoresFor (x : Bool × Bool × Bool × Bool) :=
  let (a,b,c,d) := x
  let weight := fun (n fee : Nat) => utility n fee a b c d
  (x,weight 0 0,weight 16 0,weight 4 0,weight 4 2)

#eval ("allocation, value times 1280 for paired, separate, reference, paid reference",
  allocations.map scoresFor)

#print axioms PairedBlocks.same_resources
#print axioms PairedBlocks.replication
#print axioms ValueOfTime.no_other_signal
#print axioms ValueOfTime.scientific_goal
#print axioms ValueOfTime.both_correct
#print axioms ValueOfTime.optimum
#print axioms ValueOfTime.time_gate
#print axioms ValueOfTime.serial_gate
#print axioms Exploration.expand_iff
#print axioms Exploration.zero_iff
#print axioms Exploration.portfolio
#print axioms Exploration.changing_horizon
#print axioms Exploration.unique_half
#print axioms Exploration.bundle
#print axioms ContrastPrecision.decomposition
#print axioms ContrastPrecision.contrast_gate
#print axioms ContrastPrecision.reversal
#print axioms ContrastPrecision.reference
#print axioms ContrastPrecision.affine_ambiguity
#print axioms PrecisionChoice.weight
#print axioms PrecisionChoice.unbiased
#print axioms PrecisionChoice.ledger
#print axioms PrecisionChoice.equal_time
#print axioms PrecisionChoice.reference_gate
#print axioms PrecisionChoice.economic_switch
#print axioms ExplorationPrecision.both_signs
#print axioms ExplorationPrecision.precision_changes_share
#print axioms ExplorationPrecision.baseline
end UtilityAudit
