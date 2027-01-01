import Discovery
import Descriptions

open Discovery Descriptions

-- Exhaust every possible record of four species, with replacement.
def wins (xs : List Nat) (r : Nat) := (draws xs (r+1)).countP agree
def weightRow (r : Nat) : List Nat :=
  [[7,7,7,7],[2,8,2,8],[1,3,2,5],[3,8,8,8]].map (fun xs => wins xs r)

example : weightRow 0 = [4,4,4,4] := by decide
example : weightRow 1 = [16,8,4,10] := by decide
example : weightRow 2 = [64,16,4,28] := by decide
example : wins [2,8,2,8] 2 = wins [8,8,2,2] 2 := by decide

-- Two attempts, two response classes versus a constant response, two
-- independent observations per attempt. Count all 8^2 histories.
def examplePool := two [7,7] [1,4] 1
def firstWins (choice : Bool) :=
  (draws examplePool 2).countP (first (won choice) miss)
example : firstWins true = 40 ∧ firstWins false = 20 := by decide

-- A shared mechanism hidden by an unnormalised context effect can lose.
example : wins [1,2,3,4] 1 < wins [2,2,7,7] 1 := by decide

-- Blind program proposal. One-bit program passes twice, the two-bit program
-- passes on one species out of two. Exactly eightfold odds in its favour.
def proposals := (draws [false,true] 2).flatMap (fun bits =>
  (draws [false,true] 2).map (fun cases => (bits,cases)))
example : proposals.countP (fun t => starts [false] t.1 && t.2.all (fun _ => true)) = 8 ∧
    proposals.countP (fun t => starts [true,false] t.1 && t.2.all id) = 1 := by decide

def firstTier (r : Nat) := (List.range 11).map (fun d => (2^(10-d))^r)
def odds (r : Nat) : Nat × Nat := ((2^10)^r, (firstTier r).sum)
example : odds 0 = (1,11) := by decide
example : odds 1 = (1024,2047) := by decide
example : odds 4 = (1099511627776,1172812402961) := by decide

-- Two local models suffice under one explicit resource constraint. A third
-- independent task with exactly the same constraint requires three.
example : CanServe 2 3 2 2 ∧ ¬CanServe 2 3 2 1 := by
  exact ⟨(exactly_m 2 3 2 (by decide)).1,
    fun h => (by decide : ¬2 ≤ 1) (supply_bound (by decide) h)⟩
example : CanServe 3 3 2 3 ∧ ¬CanServe 3 3 2 2 := by
  exact ⟨(exactly_m 3 3 2 (by decide)).1,
    fun h => (by decide : ¬3 ≤ 2) (supply_bound (by decide) h)⟩
example : treeSize (unfoldAt (doubles 10) 0) = 2047 := by
  have h := unfolding_size 10
  have num : (2:Nat)^(10+1) = 2048 := by decide
  rw [num] at h
  omega

#eval ("one, two, three observations", [weightRow 0, weightRow 1, weightRow 2])
#eval ("root wins, private wins, no winner", [firstWins true,firstWins false,
  (draws examplePool 2).length - (firstWins true + firstWins false)])
#eval ("root weight, total weight for 0/1/2/4 checks", [odds 0, odds 1, odds 2, odds 4])
#eval ("direct unfolding at 10 doublings", treeSize (unfoldAt (doubles 10) 0))

#print axioms Discovery.one_draw
#print axioms Discovery.collision
#print axioms Discovery.tier_odds
#print axioms Discovery.first_count
#print axioms Discovery.head_to_head
#print axioms Discovery.blind_program
#print axioms Discovery.first_bad_odds
#print axioms Discovery.hidden_exception
#print axioms Descriptions.either_pf
#print axioms Descriptions.one_decoder
#print axioms Descriptions.reference_pf
#print axioms Descriptions.simulate
#print axioms Descriptions.unique_shortest
#print axioms Descriptions.change_reference
#print axioms Descriptions.bounded_count
#print axioms Descriptions.exact_count_from_mass
#print axioms Descriptions.menu_pf
#print axioms Descriptions.menu_simulates
#print axioms Descriptions.menu_minima
#print axioms Descriptions.large_tie
#print axioms Descriptions.exactly_m
#print axioms Descriptions.transfer
#print axioms Descriptions.graph_to_formula
#print axioms Descriptions.formula_to_graph
#print axioms Descriptions.unfolding_size
