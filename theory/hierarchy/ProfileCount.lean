import ObservedSplit

namespace ObservedSplit
open Hierarchy
variable {g t b n : Nat} {m r : Fin g → Nat} {X : Type}

/-- Decidable comparison of complete profiles by enumerating finite
    coordinates. This is the reference calculation, with no statistics. -/
def joinPoint (m : Fin (g+1) → Nat) (a : Fin (m 0))
    (v : Point (fun i : Fin g => m i.succ)) : Point m :=
  Fin.cases (motive := fun i => Fin (m i)) a v

def allPoints : {k : Nat} → (sizes : Fin k → Nat) → (P : Point sizes → Prop) →
    ((x : Point sizes) → Decidable (P x)) → Decidable (∀ x, P x)
  | 0, _, P, d =>
    let nil := fun i : Fin 0 => Fin.elim0 i
    letI := d nil
    decidable_of_iff (P nil) (by
      constructor
      · intro h x
        have eq : x = nil := by funext i; exact Fin.elim0 i
        rw [eq]; exact h
      · exact fun h => h nil)
  | k+1, sizes, P, d =>
    let tail := fun i : Fin k => sizes i.succ
    letI : ∀ a : Fin (sizes 0), Decidable (∀ v : Point tail, P (joinPoint sizes a v)) :=
      fun a => allPoints tail (fun v => P (joinPoint sizes a v)) (fun v => d _)
    decidable_of_iff (∀ a v, P (joinPoint sizes a v)) (by
      constructor
      · intro h x
        have eq : joinPoint sizes (x 0) (fun i => x i.succ) = x := by
          funext i
          cases i using Fin.cases <;> rfl
        exact eq ▸ h (x 0) (fun i => x i.succ)
      · exact fun h a v => h _)

instance decideProfile : DecidableEq (Answers m t b) := fun F G =>
  letI := allPoints m (fun x => ∀ j, F x j = G x j) (fun _ => inferInstance)
  decidable_of_iff (∀ x j, F x j = G x j)
    ⟨fun h => funext fun x => funext (h x), fun h => by rw [h]; simp⟩

def unique [DecidableEq X] : List X → List X
  | [] => []
  | a :: xs => if a ∈ xs then unique xs else a :: unique xs

theorem unique_spec [DecidableEq X] (xs : List X) :
    (unique xs).Nodup ∧ ∀ a, a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    rw [unique]
    split
    · rename_i ha
      refine ⟨ih.1,?_⟩
      intro z
      rw [ih.2,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ ha) id⟩
    · rename_i no
      simp [List.nodup_cons,ih.1,ih.2,no]

theorem get_inj (xs : List X) (nd : xs.Nodup) : OneToOne xs.get := by
  induction xs with
  | nil => intro i; exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j
      change x = xs.get j at eq
      exact False.elim (no (eq.symm ▸ List.get_mem xs j))
    · rename_i i
      change xs.get i = x at eq
      exact False.elim (no (eq ▸ List.get_mem xs i))
    · exact congrArg Fin.succ (ih nd _ _ eq)

def catalogue [DecidableEq X] (f : Fin n → X) := unique (List.ofFn f)

theorem in_catalogue [DecidableEq X] (f : Fin n → X) (z : X) :
    z ∈ catalogue f ↔ ∃ i, f i = z := by
  unfold catalogue
  rw [(unique_spec _).2,List.mem_iff_get]
  constructor
  · rintro ⟨i,hi⟩
    rw [List.get_eq_getElem,List.getElem_ofFn] at hi
    exact ⟨_,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨⟨i.val,by simp⟩,?_⟩
    rw [List.get_eq_getElem,List.getElem_ofFn]
    exact hi

def counts (F : Answers m t b) (i : Fin g) := (catalogue (profile F i)).length

/-- Each label of an exact explanation identifies at most one profile.
    The lower bound applies to any relabelling and any joint decoder. -/
theorem count_lower (F : Answers m t b) (p : Labels m r) (ok : explains (full F) p)
    (i : Fin g) : counts F i ≤ r i := by
  let f := profile F i
  let xs := catalogue f
  have cover : ∀ j : Fin xs.length, ∃ a, f a = xs.get j :=
    fun j => (in_catalogue f _).mp (List.get_mem xs j)
  let rep := fun j => Classical.choose (cover j)
  have key (j) : f (rep j) = xs.get j := Classical.choose_spec (cover j)
  apply pigeon (fun j : Fin xs.length => p i (rep j))
  intro j k eq
  apply get_inj xs (unique_spec _).1
  rw [← key,← key]
  exact (factor_iff F p).mp ok i _ _ eq

/-- The separate minima can be realised simultaneously. -/
theorem attainable (F : Answers m t b) :
    ∃ p : Labels m (counts F), explains (full F) p ∧
    ∀ i a c, p i a = p i c ↔ profile F i a = profile F i c := by
  have find (i : Fin g) (a : Fin (m i)) :
      ∃ j : Fin (counts F i), (catalogue (profile F i)).get j = profile F i a :=
    List.get_of_mem ((in_catalogue _ _).mpr ⟨a,rfl⟩)
  let p : Labels m (counts F) := fun i a => Classical.choose (find i a)
  have h (i a) : (catalogue (profile F i)).get (p i a) = profile F i a :=
    Classical.choose_spec (find i a)
  have both (i a c) : p i a = p i c ↔ profile F i a = profile F i c := by
    rw [← h i a,← h i c]
    exact ⟨congrArg _,get_inj _ (unique_spec _).1 _ _⟩
  exact ⟨p,(factor_iff F p).mpr (fun i a c => (both i a c).mp),both⟩

end ObservedSplit
