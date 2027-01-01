import FlatCodes

/-!
At most two incorrect cells per record. A code may identify multiple
inputs with one reconstruction and may return arbitrary literal rows.
-/
namespace Flat

theorem triangle (x y z : Field) : error x z ≤ error x y + error y z := by
  have m (i : V) : miss (x i) (z i) ≤ miss (x i) (y i) + miss (y i) (z i) := by
    unfold miss
    split <;> split <;> split <;> first | omega | simp_all
  have h0 := m 0
  have h1 := m 1
  have h2 := m 2
  have h3 := m 3
  have h4 := m 4
  have h5 := m 5
  have h6 := m 6
  have h7 := m 7
  unfold error
  omega

theorem shift_distance (a b : V) (h : a ≠ b) : error (shift a) (shift b) = 8 := by
  have ne (i : V) : i+a ≠ i+b := by
    intro e
    have m : (i.val+a.val)%8 = (i.val+b.val)%8 := congrArg Fin.val e
    exact h (Fin.ext (by omega))
  simp [error,miss,shift,ne,h]

def emptyField : Field := fun _ => none

private theorem one_present (e : Edge) :
    miss (half 0 e) none + miss (half 1 e) none +
      miss (half 2 e) none + miss (half 3 e) none = 1 := by
  rcases e with ⟨⟨i,h⟩,z⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> rfl

theorem drop_edges (g : Graph) : error (graph g) emptyField = 2 :=
  congr (congrArg Nat.add (one_present g.1)) (one_present g.2)

/-- Both members of every pair use the same public code. A label is a
    complete address. No decoder has access to the other record. -/
def lossy {X : Type} (D : Book X) (send : Item → X) (out : X → Field) (b : Fin 67) :=
  (∀ x, error (target x) (out (send x)) ≤ 2) ∧
  ∀ (k : V) (i : Fin 1024), (D.size (send (.inl k))).val +
                           (D.size (send (.inr i))).val ≤ b.val

theorem lossy_floor {X : Type} (D : Book X) (send : Item → X) (out : X → Field)
    (b : Fin 67) (ok : lossy D send out b) : 5 ≤ b.val := by
  have close (u v : Item) (eq : send u = send v) : error (target u) (target v) ≤ 4 := by
    have a := ok.1 u
    have c := ok.1 v
    rw [eq] at a
    rw [symmetric] at c
    have := triangle (target u) (out (send v)) (target v)
    omega
  have inj : Hierarchy.OneToOne (fun k : V => send (.inl k)) := by
    intro i j e
    by_cases h : i = j
    · exact h
    · have c := close (.inl i) (.inl j) e
      change error (shift i) (shift j) ≤ 4 at c
      rw [shift_distance i j h] at c
      contradiction
  have diff (i : V) : send (.inl i) ≠ send (.inr 0) := by
    intro e
    have c := close (.inl i) (.inr 0) e
    change error (shift i) (graph (graphIndex.dec 0)) ≤ 4 at c
    have := separated i (graphIndex.dec 0)
    omega
  obtain ⟨k,hk⟩ := strict_count D 3 (by decide) _ inj (send (.inr 0)) diff
  obtain ⟨_,hi⟩ := strict_count D 0 (by decide) (fun _ => send (.inr 0))
    (fun i j _ => by change Fin 1 at i j; omega) (send (.inl k)) (fun _ => Ne.symm (diff k))
  have := ok.2 k 0
  omega

abbrev Nine := Sum V (Fin 1)
def coarsen : Item → Nine
  | .inl k => .inl k
  | .inr _ => .inr 0

def restore : Nine → Field
  | .inl k => shift k
  | .inr _ => emptyField

theorem lossy_attained : lossy (shortTags 0) coarsen restore 5 := by
  constructor
  · intro x
    cases x with
    | inl k => exact Nat.le_trans (Nat.le_of_eq (self_error (shift k))) (by decide)
    | inr j => exact Nat.le_of_eq (drop_edges (graphIndex.dec j))
  · exact fun _ _ => Nat.le_refl _

end Flat
