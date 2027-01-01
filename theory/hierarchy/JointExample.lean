import JointData
namespace JointExample
open JointSearch JointData AdaptiveChoice SplitWitness
def archive : List World := [0,1,2,3,4]
def other : List World := [0,2,2,5,4]
def data := sample archive 29 []
def alt := sample other 29 []

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- The reports give (research outlay, available funds), total value,
    and all optimal first actions, including any ties. -/
theorem fast : report 24 1 5 data = ((14,25),124,[.inr [.ab]]) := by decide +kernel
theorem tie : report 24 3 5 data =
    ((14,25),110,[.inr [.ab],.inr [.ab,.c]]) := by decide +kernel
theorem parallel : report 24 4 5 data = ((20,25),105,[.inr [.ab,.c]]) := by decide +kernel
theorem too_late : report 24 6 5 data = ((0,25),97,[.inl .joint]) := by decide +kernel
theorem different : report 24 4 5 alt = ((10,25),115,[.inr [.bc]]) := by decide +kernel
theorem tighter : report 24 4 5 (sample archive 27 []) = ((4,10),46,
    [.inr [.a],.inr [.c],.inr [.ab],.inr [.bc]]) := by decide +kernel

/-- Extra pilot information can make further research valueless. -/
theorem resolved : report 24 4 5 (sample archive 29 [([.ab],[2])]) =
    ((0,10),58,[.inl .joint]) := by decide +kernel

theorem unsupported : recommend archive 29 [([.ab],[1])] 24 4 5 = none := by rfl

/-- Public summary even includes the frequency of the correct decisions.
    Neither that summary nor the common pilot identifies the response law. -/
def summary (rows : List World) :=
  rows.map fun w => ((List.finRange 4).map (diagonal (finish w)),complexity w,winner w)

theorem equal_information : summary data = summary alt := by decide +kernel

private theorem conflict {X : Type} {a b : X} (f : X → Action)
    {r s : (Nat × Nat) × Int × List Action} (same : a = b)
    (x : r = ((20,25),105,[.inr [.ab,.c]]))
    (y : s = ((10,25),115,[.inr [.bc]])) :
    ¬ (f a ∈ r.2.2 ∧ f b ∈ s.2.2) := by
  rw [same,x,y]
  simp only [List.mem_singleton]
  rintro ⟨i,j⟩
  cases i.symm.trans j

theorem not_identified
    (choose : List (List V × Nat × Plan) → Nat → Nat → Nat → Action) :
    ¬ (choose (summary data) 24 4 5 ∈ (report 24 4 5 data).2.2 ∧
       choose (summary alt) 24 4 5 ∈ (report 24 4 5 alt).2.2) :=
  conflict (fun x => choose x 24 4 5) equal_information parallel different

end JointExample
