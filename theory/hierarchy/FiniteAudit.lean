import FlatBudget
import FlatLoss
import MatrixGraph

namespace FiniteAudit
open Flat

def keys : List Item := (List.finRange 8).map Sum.inl ++ (List.finRange 1024).map Sum.inr
def losses (f : Item → Field) := keys.map (fun a => error (target a) (f a))
def histogram (xs : List Nat) := (List.range 9).map (fun k => xs.count k)
def distances := (List.finRange 8).flatMap (fun k =>
  (List.finRange 1024).map (fun i => error (shift k) (graph (graphIndex.dec i))))

#eval ("records, literal store bits",keys.length,storeBits)
#eval ("lookup errors, counts from 0 to 8",
  histogram (losses (fun a => lookup image (addr (tags.slot a)))))
#eval ("lossy errors, counts from 0 to 8",
  histogram (losses (fun a => restore (coarsen a))))
#eval ("all cross distances, counts from 0 to 8",histogram distances)

example : ¬ ∃ D : Book Item, capped D 14 := by rw [exact_minimum]; decide
example : ∃ D : Book Item, capped D 15 := by rw [exact_minimum]; decide
example : ¬ lossy (shortTags 0) coarsen restore 4 :=
  fun bad => (by decide : ¬5 ≤ (4 : Fin 67).val) (lossy_floor _ _ _ _ bad)

def g : Graph := ((0,0),(0,4))
example : two 0 g 0 1 15 23 ∧ ¬ one 0 g 0 1 15 23 := by
  rw [two_required _ _ _ _ _ _ (by decide)]
  decide
example : ¬ two 0 g 0 2 15 23 := by rw [mixed_frontier]; decide
example : one 0 g 5 1 37 18 := by rw [single_frontier _ _ _ _ _ _ (by decide)]; decide
example : ¬ one 0 g 5 1 36 511 := by rw [single_frontier _ _ _ _ _ _ (by decide)]; decide
example : ¬ tableFits 33023 15 16 := by unfold tableFits; decide
example : tableFits 33024 15 16 ∧ ¬ (one 0 g 0 1 15 16 ∨ two 0 g 0 1 15 16) := by
  rw [table_opens _ _ _ _ _ _ _ (by decide)]
  decide

def costs (a b : Record) := (bits a b, work 1 a b)
#eval ("bits and work, MG, literal+math, literal+graph, literal only",
  [costs (.math 0) (.edges g), costs (.math 0) (.raw (graph g)),
   costs (.raw (shift 0)) (.edges g), costs (.raw (shift 0)) (.raw (graph g))])

open MatrixGraph
example : ¬ (Portfolio.pair mathCost mathCost 4 6 2 batch < M) := by decide
#eval ("matrix work, single M, single G, mixed", M,G,MG)
#eval ("setup, C, MC, GC, MGC, best",
  ([0,12,13,15,20,21,22] : List (Fin 256)).map (fun s => (s,C s,MC s,GC s,MGC s,newOptimum s)))

#print axioms Flat.distinct
#print axioms Flat.separated
#print axioms Flat.exact_minimum
#print axioms Flat.fixed_width
#print axioms Flat.flat_tie
#print axioms Flat.direct_read
#print axioms Flat.finite_counters
#print axioms Flat.two_required
#print axioms Flat.tolerance_control
#print axioms Flat.table_opens
#print axioms Flat.lossy_floor
#print axioms Flat.lossy_attained
#print axioms Portfolio.router_optimum
#print axioms Portfolio.pair_beats_best_iff
#print axioms Portfolio.separating_budget_iff
#print axioms Portfolio.addition_stops_iff
#print axioms Portfolio.all_additions_stop
#print axioms Portfolio.no_third_iff
#print axioms Portfolio.replacement_floor
#print axioms MatrixGraph.translation_exact
#print axioms MatrixGraph.budget_window
#print axioms MatrixGraph.fixed_pair_gate
#print axioms MatrixGraph.global_gate
#print axioms MatrixGraph.replacement_witness
#print axioms MatrixGraph.cost_bounds

end FiniteAudit
