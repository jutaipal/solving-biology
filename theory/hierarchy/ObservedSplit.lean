import Hierarchy

/-!
Flat descriptions of observed responses. Each parameter block stores
literal labels. One joint table returns final outputs. There are no
programs, submodels or references to other parameter blocks in a label.
-/
namespace ObservedSplit
open Hierarchy

variable {g t b : Nat} {m r : Fin g → Nat}
abbrev Point {g : Nat} (m : Fin g → Nat) := (i : Fin g) → Fin (m i)
abbrev Labels {g : Nat} (m r : Fin g → Nat) := (i : Fin g) → Fin (m i) → Fin (r i)
abbrev Answers {g : Nat} (m : Fin g → Nat) (t b : Nat) := Point m → Fin t → Fin (b+1)
abbrev Data {g : Nat} (m : Fin g → Nat) (t b : Nat) :=
  Point m → Fin t → Option (Fin (b+1))

def address (p : Labels m r) (x : Point m) : Point r := fun i => p i (x i)

def consistent (D : Data m t b) (p : Labels m r) :=
  ∀ x y, address p x = address p y → ∀ j a c, D x j = some a → D y j = some c → a = c

def explains (D : Data m t b) (p : Labels m r) :=
  ∃ A : Answers r t b, ∀ x j a, D x j = some a → A (address p x) j = a

/-- Even on incomplete data, the exact test is agreement whenever two
    observed cells receive the same complete address. Unseen cells place
    no constraint. The proof fills unused addresses arbitrarily. -/
theorem partial_iff (D : Data m t b) (p : Labels m r) :
    explains D p ↔ consistent D p := by
  constructor
  · rintro ⟨A,h⟩ x y eq j a c ha hc
    exact (h x j a ha).symm.trans ((congrArg (fun z => A z j) eq).trans (h y j c hc))
  · intro h
    classical
    let seen := fun (z : Point r) (j : Fin t) (a : Fin (b+1)) =>
      ∃ x, address p x = z ∧ D x j = some a
    let A := fun z j => if e : ∃ a, seen z j a then Classical.choose e else 0
    refine ⟨A,?_⟩
    intro x j a ha
    have e : ∃ c, seen (address p x) j c := ⟨a,x,rfl,ha⟩
    simp only [A,dif_pos e]
    obtain ⟨y,eq,hc⟩ := Classical.choose_spec e
    exact h y x eq j _ a hc ha

def full (F : Answers m t b) : Data m t b := fun x j => some (F x j)

theorem full_iff (F : Answers m t b) (p : Labels m r) :
    explains (full F) p ↔ ∀ x y, address p x = address p y → ∀ j, F x j = F y j := by
  rw [partial_iff]
  constructor
  · exact fun h x y eq j => h x y eq j _ _ rfl rfl
  · intro h x y eq j a c ha hc
    exact (Option.some.inj ha).symm.trans ((h x y eq j).trans (Option.some.inj hc))

def put (x : Point m) (i : Fin g) (a : Fin (m i)) : Point m :=
  fun j => if h : i = j then h ▸ a else x j

/-- All contexts for a prospective parameter value. The overwritten
    coordinate in x is redundant and has no effect on equality. -/
def profile (F : Answers m t b) (i : Fin g) (a : Fin (m i)) : Answers m t b :=
  fun x => F (put x i a)

def respects (F : Answers m t b) (p : Labels m r) :=
  ∀ i a c, p i a = p i c → profile F i a = profile F i c

/-- A componentwise criterion for a complete table. Changing one
    coordinate at a time is a proof device. The final decoder is flat. -/
theorem factor_iff (F : Answers m t b) (p : Labels m r) :
    explains (full F) p ↔ respects F p := by
  rw [full_iff]
  constructor
  · intro h i a c eq
    funext x j
    apply h (put x i a) (put x i c) _ j
    funext k
    by_cases e : i = k
    · subst k
      simpa [address,put] using eq
    · simp [address,put,e]
  · intro h x y eq j
    let z (n : Nat) : Point m := fun i => if i.val < n then y i else x i
    have step (n : Nat) (hn : n < g) : F (z n) j = F (z (n+1)) j := by
      let i : Fin g := ⟨n,hn⟩
      have left : put (z n) i (x i) = z n := by
        funext k
        by_cases e : i = k
        · subst k
          simp [put,z,i]
        · simp [put,e]
      have right : put (z n) i (y i) = z (n+1) := by
        funext k
        by_cases e : i = k
        · subst k
          simp [put,z,i]
        · have ne : k.val ≠ n := fun v => e (Fin.ext v.symm)
          simp only [put, dif_neg e,z]
          split <;> split <;> first | rfl | omega
      have same := congrFun (congrFun (h i (x i) (y i) (congrFun eq i)) (z n)) j
      simp only [profile,left,right] at same
      exact same
    have path (n : Nat) (hn : n ≤ g) : F x j = F (z n) j := by
      induction n with
      | zero => simp [z]
      | succ n ih => exact (ih (by omega)).trans (step n (by omega))
    have last : z g = y := by funext i; simp [z,i.isLt]
    rw [← last]
    exact path g (Nat.le_refl _)

end ObservedSplit
