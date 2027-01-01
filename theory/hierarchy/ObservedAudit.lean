import SplitWitness
open ObservedSplit SplitWitness

#eval ("bits for raw, parameter X, parameter Y, joint, separate", totals left, totals right)
#eval ("observed diagonal", (List.finRange 4).map (diagonal left))
#eval ("distinct profiles for X and Y", counts (byX left) 0, counts (byY left) 0,
  counts (byX right) 0, counts (byY right) 0)

example : counts (byY left) 0 = 2 := by decide +kernel
example : ¬ (∃ (q : Fin 1 → Nat) (p : Labels (fun _ => 4) q),
    explains (full (byY left)) p ∧ cost 5 4 2 (fun _ => 4) q ≤ 26) := by
  have h := budget_iff 5 26 (byY left)
  rw [show width (3+1) = 2 by decide +kernel] at h
  exact fun w => (by decide +kernel : ¬ bill 5 (byY left) ≤ 26) (h.mp w)

#print axioms ObservedSplit.partial_iff
#print axioms ObservedSplit.factor_iff
#print axioms ObservedSplit.attainable
#print axioms ObservedSplit.count_lower
#print axioms ObservedSplit.identified
#print axioms ObservedSplit.count_fits
#print axioms ObservedSplit.single_beats_raw
#print axioms ObservedSplit.width_iff
#print axioms ObservedSplit.budget_iff
#print axioms ObservedSplit.lossy_iff
#print axioms ObservedSplit.raw_cost
#print axioms ObservedSplit.select_min
#print axioms ObservedSplit.global_bound
#print axioms SplitWitness.left_costs
#print axioms SplitWitness.right_costs
#print axioms SplitWitness.no_guarantee
#print axioms SplitWitness.distinguishing_query
