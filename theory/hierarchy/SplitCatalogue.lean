import FirstSplit
import FlatLoss

/-! Fixed data from the previous no-nesting example. Only the error
criterion and capacity of one independent decoder change. -/
namespace SplitCatalogue
open FirstSplit Flat Hierarchy

def exactField (x : Item) (f : Field) := target x = f
def nearField (x : Item) (f : Field) := error (target x) f ≤ 2

theorem exact_size : minimum exactField 1032 := by
  constructor
  · exact ⟨address,lookup image,fun x => (flat_tie.2.2 x).symm⟩
  · rintro n ⟨send,read,h⟩
    have inv (i : Fin 1032) : address (entry i) = i := by
      unfold entry
      split <;> apply Fin.ext <;> simp [address] <;> omega
    apply pigeon (fun i => send (entry i))
    intro i j eq
    have e := distinct (entry i) (entry j)
      ((h (entry i)).trans ((congrArg read eq).trans (h (entry j)).symm))
    exact (inv i).symm.trans ((congrArg address e).trans (inv j))

def nine (i : Fin 9) : Item :=
  if h : i.val < 8 then .inl ⟨i.val,h⟩ else .inr 0

def reduced : Item → Fin 9
  | .inl k => ⟨k.val,by omega⟩
  | .inr _ => 8

def coarse (i : Fin 9) : Field :=
  if h : i.val < 8 then shift ⟨i.val,h⟩ else emptyField

theorem incompatible (i j : Fin 9)
    (h : error (target (nine i)) (target (nine j)) ≤ 4) : i = j := by
  unfold nine at h
  split at h <;> split at h
  · rename_i a b
    by_cases eq : i = j
    · exact eq
    · have ne : (⟨i.val,a⟩ : V) ≠ ⟨j.val,b⟩ := fun e => eq (Fin.ext (congrArg (fun k : V => k.val) e))
      simp only [target,shift_distance _ _ ne] at h
      contradiction
  · rename_i a _
    have := separated ⟨i.val,a⟩ (graphIndex.dec 0)
    simp only [target] at h
    omega
  · rename_i _ b
    have := separated ⟨j.val,b⟩ (graphIndex.dec 0)
    rw [symmetric] at h
    simp only [target] at h
    omega
  · omega

theorem near_size : minimum nearField 9 := by
  constructor
  · refine ⟨reduced,coarse,?_⟩
    intro x
    cases x with
    | inl k => simp [nearField,reduced,coarse,k.isLt,target,self_error]
    | inr j => exact Nat.le_of_eq (drop_edges (graphIndex.dec j))
  · rintro n ⟨send,read,h⟩
    apply pigeon (fun i => send (nine i))
    intro i j eq
    apply incompatible
    have a := h (nine i)
    have b := h (nine j)
    unfold nearField at a b
    change send (nine i) = send (nine j) at eq
    rw [eq] at a
    rw [symmetric] at b
    exact Nat.le_trans (triangle _ _ _) (Nat.add_le_add a b)

theorem same_catalogue (d : Nat) (hd : 0 < d) :
    (fits exactField (Fin d × Fin 8) ↔ 129 ≤ d) ∧
    (fits nearField (Fin d × Fin 8) ↔ 2 ≤ d) := by
  rw [capacity _ exact_size (by decide) d 8 hd, capacity _ near_size (by decide) d 8 hd]
  omega

end SplitCatalogue
