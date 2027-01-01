import PrecisionChoice

/-! Equal-budget comparison. Four readings with two per run. The last
    two independent signs are now errors of the two B readings. Use
    sums for each arm, so that the contrast is scaled by two and the
    average of all readings by four. -/
namespace PairedBlocks
open ContrastPrecision PrecisionChoice

def within (z : Scenario) : Errors :=
  (z.u+z.x + (z.v+z.y), z.u+z.r + (z.v+z.s))
def between (z : Scenario) : Errors :=
  (z.u+z.x + (z.u+z.y), z.v+z.r + (z.v+z.s))
def oneRun (z : Scenario) : Errors :=
  (z.u+z.x + (z.u+z.y), z.u+z.r + (z.u+z.s))

/-- Match A and B within each run, then replicate the complete pair.
    At the same two-run budget the grand mean is identical pointwise.
    All additive run offsets vanish from the paired contrast. -/
theorem same_resources (z : Scenario) :
    (within z).1 + (within z).2 = (between z).1 + (between z).2 ∧
    (within z).2 - (within z).1 = z.r+z.s-z.x-z.y ∧
    (between z).2 - (between z).1 = (within z).2 - (within z).1 + 2*(z.v-z.u) := by
  simp only [within,between]
  omega

def report4 (f : Scenario → Errors) :=
  (diffLoss (errors f),sumLoss (errors f),wrong 6 (errors f))

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Divide the first coordinate by 64*4, the second by 64*16 and
    the last by 64. Gap 6 on the doubled scale equals gap 3. -/
theorem replication :
    report4 within = (256,4864,0) ∧ report4 between = (4864,4864,16) ∧
    report4 oneRun = (256,9472,0) := by decide +kernel

end PairedBlocks
