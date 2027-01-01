import SplitCost

/-! Which part of a discovered representation can be identified? -/
namespace ObservedSplit
open Hierarchy
variable {g t b n : Nat} {m : Fin g → Nat}

private theorem onto_self (f : Fin n → Fin n) (inj : OneToOne f) (a : Fin n) :
    ∃ i, f i = a := by
  apply Classical.byContradiction
  intro no
  let ext := Fin.cases (motive := fun _ : Fin (n+1) => Fin n) a f
  have clash : n+1 ≤ n := by
    apply pigeon ext
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact False.elim (no ⟨_,h.symm⟩)
    · exact False.elim (no ⟨_,h⟩)
    · exact congrArg Fin.succ (inj _ _ h)
  omega

/-- At the minimum label count for a fixed cut, the equivalence classes
    are forced. Their numeric names are arbitrary. -/
theorem identified (F : Answers m t b) (p : Labels m (counts F))
    (ok : explains (full F) p) (i : Fin g) (a c : Fin (m i)) :
    p i a = p i c ↔ profile F i a = profile F i c := by
  have respectsP := (factor_iff F p).mp ok
  refine ⟨respectsP i a c,?_⟩
  intro eq
  let xs := catalogue (profile F i)
  have cover : ∀ j : Fin xs.length, ∃ x, profile F i x = xs.get j :=
    fun j => (in_catalogue _ _).mp (List.get_mem xs j)
  let rep := fun j => Classical.choose (cover j)
  have key (j) : profile F i (rep j) = xs.get j := Classical.choose_spec (cover j)
  let f : Fin xs.length → Fin xs.length := fun j => p i (rep j)
  have inj : OneToOne f := by
    intro j k e
    apply get_inj xs (unique_spec _).1
    rw [← key,← key]
    exact respectsP i _ _ e
  obtain ⟨j,hj⟩ := onto_self f inj (p i a)
  obtain ⟨k,hk⟩ := onto_self f inj (p i c)
  have same : j = k := by
    apply get_inj xs (unique_spec _).1
    rw [← key,← key,respectsP i _ _ hj,respectsP i _ _ hk,eq]
  exact hj.symm.trans ((congrArg f same).trans hk)

/-- This also guarantees that the label count fits its header. -/
theorem count_fits (F : Answers m t b) (i : Fin g) : counts F i ≤ m i := by
  let p : Labels m m := fun _ a => a
  have ok : explains (full F) p := by
    apply (factor_iff F p).mpr
    exact fun j _ _ eq => congrArg (profile F j) eq
  exact count_lower F p ok i

/-- Strict break-even for a single parameter block versus raw storage.
    Both formats pay one flag bit. H is the extra layout description. -/
theorem single_beats_raw (a H : Nat) (F : Answers (fun _ : Fin 1 => a) t b) :
    bill (1+H) F < 1 + a * (t * width (b+1)) ↔
      H + width a + a * width (counts F 0) <
        (a - counts F 0) * (t * width (b+1)) := by
  have le : counts F 0 ≤ a := count_fits F 0
  have diff := congrArg (fun u => u * (t * width (b+1))) (Nat.sub_add_cancel le)
  simp only [Nat.add_mul] at diff
  have eq : bill (1+H) F =
      1+H + (width a + a * width (counts F 0)) + counts F 0 * (t * width (b+1)) := by
    simp only [bill,cost,show List.finRange 1 = [0] by rfl,payload,cells,
      Nat.add_zero,Nat.mul_one]
    rw [Nat.mul_comm (t * width (b+1))]
  rw [eq]
  omega

end ObservedSplit
