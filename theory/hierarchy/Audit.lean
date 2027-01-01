import Hierarchy

open Hierarchy

-- A discrete check in which the public one-letter genomes vary across leaves.
def genomes (s : Species 2 2) : Genome 1 := fun _ => if (s 1).val = 0 then 0 else 3

def mapsAt (d : Nat) (hd : d ≤ 2) (shared : Bool) : List (List Nat) :=
  let sp := List.ofFn (words 2 (by decide) 2).dec
  let assignments : List (Layer 2 1 d) :=
    if shared then [fun _ => 0, fun _ => 1] else List.ofFn (layerCodec 2 1 d).dec
  assignments.map fun x => sp.map fun s =>
    (responses (by decide : 0 < 2) hd genomes orient x s).val

def counts (shared : Bool) :=
  [ (mapsAt 0 (by decide) shared).eraseDups.length,
    (mapsAt 1 (by decide) shared).eraseDups.length,
    (mapsAt 2 (by decide) shared).eraseDups.length ]

example : counts false = [2, 4, 16] := by decide
example : counts true = [2, 2, 2] := by decide

-- One fewer round fails. With three bits per reply the ceiling rounds up.
example (g : Species 2 10 → Genome 1000000) :
    ¬ Solves (responses (by decide : 0 < 2) (Nat.le_refl 10) g (k := 1) orient)
      (2^3) 341 := by
  rw [genome_channel]
  decide

example (g : Species 2 10 → Genome 1000000) :
    Solves (responses (by decide : 0 < 2) (Nat.le_refl 10) g (k := 1) orient)
      (2^3) 342 := by
  rw [genome_channel]
  decide

#eval ("four leaves, distinct maps by depth", counts false)
#eval ("same tree, shared selector", counts true)
#eval ("1024 leaves, answer bits", (List.range 11).map (extra 2 1))
#eval ("1024 leaves, cumulative bits", (List.range 11).map fun d => nodes 2 (d+1))
#eval ("1024 leaves, species per selector", (List.range 11).map fun d => 2^(10-d))

#print axioms channel_iff
#print axioms cladeCodec
#print axioms level_channel_iff
#print axioms genome_channel
#print axioms local_channel
#print axioms level_success
#print axioms hierarchy_channel_iff
#print axioms optimal_targets
#print axioms marginal_ratio
#print axioms strictly_growing
#print axioms endpoints
#print axioms reach
#print axioms exhausted
#print axioms level_mean
#print axioms hierarchy_mean
#print axioms genome_only
#print axioms shared_exception
#print axioms dna_strings
