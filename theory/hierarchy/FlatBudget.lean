import FlatCodes

/-!
A fixed policy provides two record tags, either math and literal,
graph and literal, or math and graph. Pure untagged literal data are
also allowed. Each record is decoded independently. A switch fee
applies between two unlike specialists, never to a subroutine.
-/
namespace Flat
abbrev Tolerance := Fin 9
abbrev Bits := Fin 65536
abbrev Work := Fin 512
abbrev Switch := Fin 256

def source : Record → Nat
  | .math _ => 1 + 3
  | .edges _ => 1 + 2*(2+3)
  | .raw _ => 1 + 8*4

/-- Each specialist pays one transfer in and one out. Maths writes
    eight rows. The graph clears eight rows and scatters two edges.
    The literal copy uses eight row reads. -/
def charge : Record → Nat
  | .math _ => 1+8+1
  | .edges _ => 1+(8+2)+1
  | .raw _ => 8

def mixed : Record → Record → Bool
  | .math _, .edges _ | .edges _, .math _ => true
  | _,_ => false

def bits (a b : Record) : Nat :=
  match a,b with
  | .raw _, .raw _ => 64
  | _,_ => source a + source b

def work (h : Switch) (a b : Record) : Nat :=
  charge a + charge b + (if mixed a b then h.val else 0)

theorem finite_counters (h : Switch) (a b : Record) :
    bits a b < 128 ∧ work h a b < 512 := by
  cases a <;> cases b <;> simp [bits,source,work,charge,mixed] <;> omega

def fits (k : V) (g : Graph) (e : Tolerance) (h : Switch)
    (B : Bits) (T : Work) (a b : Record) : Prop :=
  error (read a) (shift k) ≤ e.val ∧ error (read b) (graph g) ≤ e.val ∧
  bits a b ≤ B.val ∧ work h a b ≤ T.val

def one (k : V) (g : Graph) (e : Tolerance) (h : Switch) (B : Bits) (T : Work) :=
  ∃ a b, fits k g e h B T a b ∧ mixed a b = false

def two (k : V) (g : Graph) (e : Tolerance) (h : Switch) (B : Bits) (T : Work) :=
  ∃ a b, fits k g e h B T a b ∧ mixed a b = true

variable (k : V) (g : Graph) (e : Tolerance) (h : Switch) (B : Bits) (T : Work)

theorem single_frontier (small : e.val < 6) :
    one k g e h B T ↔
      (37 ≤ B.val ∧ 18 ≤ T.val) ∨ (64 ≤ B.val ∧ 16 ≤ T.val) := by
  constructor
  · rintro ⟨a,b,⟨ha,hb,bs,ts⟩,hm⟩
    cases a with
    | edges p =>
      rw [read,symmetric] at ha
      have := separated k p
      omega
    | math x =>
      cases b with
      | math y => have := separated y g; rw [read] at hb; omega
      | edges => contradiction
      | raw => exact Or.inl ⟨bs,ts⟩
    | raw =>
      cases b with
      | math y => have := separated y g; rw [read] at hb; omega
      | edges =>
        change 44 ≤ B.val at bs
        change 20 ≤ T.val at ts
        exact Or.inl ⟨by omega,by omega⟩
      | raw => exact Or.inr ⟨bs,ts⟩
  · have s : error (shift k) (shift k) ≤ e.val := by rw [self_error]; omega
    have r : error (graph g) (graph g) ≤ e.val := by rw [self_error]; omega
    rintro (⟨bs,ts⟩|⟨bs,ts⟩)
    · exact ⟨.math k,.raw (graph g),⟨s,r,bs,ts⟩,rfl⟩
    · exact ⟨.raw (shift k),.raw (graph g),⟨s,r,bs,ts⟩,rfl⟩

theorem mixed_frontier :
    two k g e h B T ↔ 15 ≤ B.val ∧ 22 + h.val ≤ T.val := by
  constructor
  · rintro ⟨a,b,⟨_,_,bs,ts⟩,hm⟩
    cases a <;> cases b <;> first | contradiction | exact ⟨bs,ts⟩
  · rintro ⟨bs,ts⟩
    refine ⟨.math k,.edges g,⟨?_,?_,bs,ts⟩,rfl⟩ <;> simp [read,self_error]

/-- Exact window where two specialist kinds are required by the budgets,
    even though literal cells can always be used in a single-kind policy. -/
theorem two_required (small : e.val < 6) :
    two k g e h B T ∧ ¬ one k g e h B T ↔
      15 ≤ B.val ∧ B.val < 37 ∧ 22 + h.val ≤ T.val := by
  rw [mixed_frontier, single_frontier k g e h B T small]
  omega

/-- At six errors, even two shifts can be legal for this particular pair.
    An untagged shift-only stream would be shorter still. -/
theorem tolerance_control :
    one 0 ((0,0),(0,4)) 6 0 8 20 := by
  exact ⟨.math 0,.math 0,⟨by decide,Nat.le_of_eq boundary,by decide,by decide⟩,rfl⟩

/-- The alternative physical decoder has one literal store. Its 15
    channel bits are separate from the memory required for the image.
    Under this price schedule the two eight-row reads cost 16 units. -/
def tableFits (memory : Bits) (B : Bits) (T : Work) :=
  storeBits ≤ memory.val ∧ 15 ≤ B.val ∧ 16 ≤ T.val

theorem table_opens (memory : Bits) (small : e.val < 6) :
    tableFits memory B T ∧ ¬ (one k g e h B T ∨ two k g e h B T) ↔
      33024 ≤ memory.val ∧ 15 ≤ B.val ∧ 16 ≤ T.val ∧
      T.val < 22 + h.val ∧ B.val < 64 ∧ (B.val < 37 ∨ T.val < 18) := by
  rw [mixed_frontier, single_frontier k g e h B T small]
  unfold tableFits storeBits
  omega

end Flat
