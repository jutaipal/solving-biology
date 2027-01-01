import NextExperiment
import AdaptiveChoice

namespace ExperimentAudit
open Experiment SplitWitness DiagonalQuestions AdaptiveChoice

-- One common optimum suffices even when the full sets of optima differ.
def tie : Task Bool Bool (Fin 3) 2 where
  decisions := [0,1,2]
  questions := [false]
  observe w _ := if w then 1 else 0
  accept w p := if w then decide (p ≤ 1) else decide (1 ≤ p)

-- These worlds require different decisions but all measurements coincide.
def blind : Task Bool Bool Bool 2 := ⟨[false,true],[false,true],fun _ _ => 0,
  fun w p => decide (p = w)⟩

example : tie.recommend [true,false] = some (0,[.stop 1]) := by decide +kernel
example : blind.recommend [true,false] = none := by decide +kernel
example : ∀ n, ¬ blind.solves [true,false] n :=
  (blind.recommend_none _ 0).mp (by decide +kernel)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

example : task.recommend worlds = some (2,[.ask C]) := by decide +kernel

#eval ("two proposed completions",pair.recommend [true,false])
#eval ("six completions",task.recommend worlds)
#eval ("after C=0",task.recommend (task.branch worlds C 0))
#eval ("after C=2",task.recommend (task.branch worlds C 2))
#eval ("budget 3, all feasible first moves",task.moves worlds 3)
#eval ("world, first-row triple, costs, winner",worlds.map (fun w =>
  (w,triple w,totals (finish w),winner w)))
#eval ("hard completion, raw, X, Y, joint, separate",totals hard)
#eval ("off-diagonal replacements",hidden.map (fun q => (q,totals (foil q))))
#eval ("tied, blind",tie.recommend [true,false],blind.recommend [true,false])

#print axioms Experiment.Task.ask_iff
#print axioms Experiment.Task.can_iff
#print axioms Experiment.Task.optimal_moves
#print axioms Experiment.Task.recommend_spec
#print axioms Experiment.Task.recommend_none
#print axioms Experiment.Task.progress
#print axioms Experiment.Task.informative
#print axioms Experiment.necessary
#print axioms DiagonalQuestions.exact_twelve
#print axioms AdaptiveChoice.pair_verified
#print axioms AdaptiveChoice.one_question
#print axioms AdaptiveChoice.verified
#print axioms AdaptiveChoice.minimum
#print axioms AdaptiveChoice.best_question
#print axioms AdaptiveChoice.other_first
#print axioms AdaptiveChoice.choices
#print axioms AdaptiveChoice.equally_balanced
#print axioms AdaptiveChoice.leaves

end ExperimentAudit
