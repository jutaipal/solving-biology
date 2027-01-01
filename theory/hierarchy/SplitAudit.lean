import SplitCatalogue
import RoleCosts

namespace SplitAudit
open FirstSplit

example : price 8 whole = 264 ∧ price 8 twins = 272 ∧ price 8 chosen = 216 := by decide
example : packedPrice 8 whole = 200 ∧ packedPrice 8 chosen = 216 := by decide
example : optimal 32 chosen ∧ optimal 32 whole := by rw [three_optimal,one_optimal]; decide
example : ¬ optimal 33 chosen := by rw [three_optimal]; decide
example : fits (fun a b : Fin 24 => a = b) (Fin 3 × Fin 8) :=
  (adequate_iff chosen).mp (by unfold adequate; decide)
example : ¬ fits (fun a b : Fin 24 => a = b) (Fin 2 × Fin 8) := by
  rw [capacity _ (exact_count _) (by decide) _ _ (by decide)]
  decide

-- Enumerate each allowed selector/payload split independently of the proofs.
def possibilities : List Layout := (List.finRange 33).flatMap fun d =>
  (List.finRange 6).filterMap fun w =>
    if hd : 0 < d.val then
      if ht : d.val ≤ 2^(5-w.val) then some ⟨d,w,hd,ht⟩ else none
    else none

def legal := possibilities.filter (fun q => decide (24 ≤ slots q))

def winners (h : Fin 256) :=
  (legal.filter fun p => legal.all fun q => decide (price h p ≤ price h q)).map
    (fun p => (p.count.val,p.width.val,price h p))

#eval ("layouts checked, feasible",possibilities.length,legal.length)
#eval ("table fee, optimal (count, payload bits, storage bits)",
  ([0,1,8,31,32,33,255] : List (Fin 256)).map (fun h => (h,winners h)))

open RoleCosts RoleCosts.Cut
def cuts := [abc,a_bc,ab_c,ac_b,a_b_c]
def cutsAt (h : Fee) :=
  (h,cuts.map (cost h),cuts.filter fun c => cuts.all fun d => decide (cost h c ≤ cost h d))
#eval ("group fee, costs [ABC,A|BC,AB|C,AC|B,A|B|C], winners",
  ([0,7,8,9,16,31,32,33,255] : List Fee).map cutsAt)

#print axioms FirstSplit.same_cut
#print axioms FirstSplit.capacity
#print axioms FirstSplit.any_count
#print axioms FirstSplit.adequate_iff
#print axioms FirstSplit.bounds
#print axioms FirstSplit.three_optimal
#print axioms FirstSplit.one_optimal
#print axioms FirstSplit.three_required
#print axioms FirstSplit.packed_single
#print axioms RoleCosts.split_iff
#print axioms RoleCosts.all_cuts
#print axioms RoleCosts.bounded
#print axioms SplitCatalogue.exact_size
#print axioms SplitCatalogue.near_size
#print axioms SplitCatalogue.same_catalogue
end SplitAudit
