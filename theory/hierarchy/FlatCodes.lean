import FlatBasis

/-!
A finite counting test against all dictionaries with independently
prefix-decodable records, including one table of literal answers.
Unused bits in a slot are padding. They cost nothing on the channel.
-/
namespace Flat
open Hierarchy

structure Book (X : Type) where
  size : X → Fin 34
  slot : X → Word 2 33
  separates : ∀ a b,
    (∀ i : Fin 33, i.val < (size a).val → i.val < (size b).val →
      slot a i = slot b i) → a = b

variable {X : Type}

def prefixIndex (D : Book X) (k : Nat) (hk : k ≤ 33) (a : X) : Fin (2^k) :=
  (words 2 (by decide) k).enc (fun i => D.slot a ⟨i.val,by omega⟩)

theorem same_prefix (D : Book X) (k : Nat) (hk : k ≤ 33) (a b : X)
    (eq : prefixIndex D k hk a = prefixIndex D k hk b)
    (short : (D.size a).val ≤ k ∨ (D.size b).val ≤ k) : a = b := by
  have h := congrArg (words 2 (by decide) k).dec eq
  unfold prefixIndex at h
  simp only [Codec.left] at h
  apply D.separates
  intro i ia ib
  exact congrFun h ⟨i.val,by omega⟩

/-- 2^k distinct items cannot all use at most k bits if even one more
    item must be distinguishable. The extra item may have a long code. -/
theorem strict_count (D : Book X) (k : Nat) (hk : k ≤ 33)
    (f : Fin (2^k) → X) (inj : OneToOne f)
    (other : X) (diff : ∀ i, f i ≠ other) :
    ∃ i, k < (D.size (f i)).val := by
  apply Classical.byContradiction
  intro neg
  have short : ∀ i, (D.size (f i)).val ≤ k := fun i => Nat.le_of_not_lt (fun h => neg ⟨i,h⟩)
  let all := Fin.cases (motive := fun _ : Fin (2^k+1) => X) other f
  have imp : 2^k+1 ≤ 2^k := by
    apply pigeon (fun i => prefixIndex D k hk (all i))
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j
      exact False.elim (diff j (same_prefix D k hk (f j) other eq.symm (Or.inl (short j))))
    · rename_i i
      exact False.elim (diff i (same_prefix D k hk (f i) other eq (Or.inl (short i))))
    · rename_i i j
      exact congrArg Fin.succ (inj i j (same_prefix D k hk (f i) (f j) eq (Or.inl (short i))))
  omega

def capped (D : Book Item) (b : Fin 67) :=
  ∀ (k : V) (i : Fin 1024), (D.size (.inl k)).val + (D.size (.inr i)).val ≤ b.val

/-- The same dictionary must accept each record on its own. Choose the
    longest shift and graph independently. Position cannot carry a tag. -/
theorem prefix_floor (D : Book Item) :
    ∃ (k : V) (i : Fin 1024), 4 ≤ (D.size (.inl k)).val ∧
      11 ≤ (D.size (.inr i)).val := by
  obtain ⟨k,hk⟩ := strict_count D 3 (by decide) Sum.inl
    (fun _ _ h => Sum.inl.inj h) (.inr 0) (by simp)
  obtain ⟨i,hi⟩ := strict_count D 10 (by decide) Sum.inr
    (fun _ _ h => Sum.inr.inj h) (.inl 0) (by simp)
  exact ⟨k,i,hk,hi⟩

/-- Two disjoint address ranges. One tag bit followed by the index.
    All digits after the specified length are zero padding. -/
def digits (k : Nat) (x : Fin (2^k)) (i : Fin 33) : Fin 2 :=
  if h : i.val - 1 < k then (words 2 (by decide) k).dec x ⟨i.val-1,h⟩ else 0

def tagBits (n : Fin 33) : Sum V (Fin (2^n.val)) → Word 2 33
  | .inl k => fun i => if i.val = 0 then 0 else digits 3 k i
  | .inr j => fun i => if i.val = 0 then 1 else digits n.val j i

def tagSize (n : Fin 33) : Sum V (Fin (2^n.val)) → Fin 34
  | .inl _ => 4
  | .inr _ => ⟨n.val+1,by omega⟩

private theorem digits_inj (k : Nat) (hk : k ≤ 32) (u v : Fin (2^k))
    (eq : ∀ i : Fin 33, 0 < i.val → i.val ≤ k → digits k u i = digits k v i) :
    u = v := by
  have h : (words 2 (by decide) k).dec u = (words 2 (by decide) k).dec v := by
    funext i
    have t := eq ⟨i.val+1,by omega⟩ (by simp) (by simp; omega)
    simpa [digits, i.isLt] using t
  have t := congrArg (words 2 (by decide) k).enc h
  simpa only [Codec.right] using t

def shortTags (n : Fin 33) : Book (Sum V (Fin (2^n.val))) where
  size := tagSize n
  slot := tagBits n
  separates := by
    intro a b h
    cases a with
    | inl k =>
      cases b with
      | inl l =>
        apply congrArg Sum.inl
        apply digits_inj 3 (by decide) k l
        intro i hp hi
        have t := h i (by change i.val < 4; omega) (by change i.val < 4; omega)
        simpa [tagBits,Nat.ne_of_gt hp] using t
      | inr j =>
        have t : (0 : Fin 2) = 1 := h 0 (by simp +decide [tagSize]) (by simp +decide [tagSize])
        contradiction
    | inr i =>
      cases b with
      | inl l =>
        have t : (1 : Fin 2) = 0 := h 0 (by simp +decide [tagSize]) (by simp +decide [tagSize])
        contradiction
      | inr j =>
        apply congrArg Sum.inr
        apply digits_inj n.val (by omega) i j
        intro x hp hi
        have t := h x (by change x.val < n.val + 1; omega) (by change x.val < n.val + 1; omega)
        simpa [tagBits,Nat.ne_of_gt hp] using t

def tags : Book Item := shortTags 10

theorem exact_minimum (b : Fin 67) : (∃ D : Book Item, capped D b) ↔ 15 ≤ b.val := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨k,i,hk,hi⟩ := prefix_floor D
    have := h k i
    omega
  · intro h
    exact ⟨tags,fun _ _ => h⟩

theorem fixed_width (D : Book Item) (w : Fin 34) (equal : ∀ x, D.size x = w) :
    22 ≤ w.val + w.val := by
  obtain ⟨_,i,_,hi⟩ := prefix_floor D
  rw [equal] at hi
  omega

/-- The single-table control. An address selects eight literal nibbles.
    The stored data contain no opcodes, function pointers or subrecords. -/
abbrev Store := Fin 1032 → V → Fin 16

def nibble : Cell → Fin 16
  | none => 8
  | some i => ⟨i.val,by omega⟩

def cell (x : Fin 16) : Cell :=
  if h : x.val < 8 then some ⟨x.val,h⟩ else none

theorem unpack (x : Cell) : cell (nibble x) = x := by
  cases x with
  | none => rfl
  | some i => simp [cell,nibble,i.isLt]

def address : Item → Fin 1032
  | .inl k => ⟨k.val,by omega⟩
  | .inr j => ⟨8+j.val,by omega⟩

def entry (a : Fin 1032) : Item :=
  if h : a.val < 8 then .inl ⟨a.val,h⟩ else .inr ⟨a.val-8,by omega⟩

theorem entry_address (a : Item) : entry (address a) = a := by
  cases a with
  | inl k => simp [address,entry,k.isLt]
  | inr j => simp [address,entry,show ¬ 8 + j.val < 8 by omega]; apply Fin.ext; simp; omega

def storeBits : Nat := 1032*8*4
def lookup (t : Store) (a : Fin 1032) : Field := fun i => cell (t a i)

/-- The right side is used only to prepare the literal memory image.
    The read operation above accepts only the memory and the address. -/
def image : Store := fun a i => nibble (target (entry a) i)

/-- The first bit selects the address range. No payload is called.
    Padding may be arbitrary because the address ignores it. -/
def getKey (n : Nat) (h : n ≤ 32) (w : Word 2 33) : Fin (2^n) :=
  (words 2 (by decide) n).enc (fun i => w ⟨i.val+1,by omega⟩)

def addr (w : Word 2 33) : Fin 1032 :=
  if w 0 = 0 then address (.inl (getKey 3 (by decide) w))
  else address (.inr (getKey 10 (by decide) w))

theorem address_ok (a : Item) (w : Word 2 33)
    (h : ∀ i : Fin 33, i.val < (tags.size a).val → w i = tags.slot a i) :
    addr w = address a := by
  cases a with
  | inl k =>
    have z : w 0 = 0 := h 0 (by change 0 < 4; decide)
    have key : getKey 3 (by decide) w = k := by
      apply (Eq.trans _ ((words 2 (by decide) 3).right k))
      apply congrArg (words 2 (by decide) 3).enc
      funext i
      rw [h _ (by change i.val+1 < 4; omega)]
      simp [tags,shortTags,tagBits,digits,i.isLt] <;> split <;> first | rfl | omega
    simp [addr,z,key]
  | inr j =>
    have z : w 0 = 1 := h 0 (by change 0 < 11; decide)
    have key : getKey 10 (by decide) w = j := by
      apply (Eq.trans _ ((words 2 (by decide) 10).right j))
      apply congrArg (words 2 (by decide) 10).enc
      funext i
      rw [h _ (by change i.val+1 < 11; omega)]
      simp [tags,shortTags,tagBits,digits,i.isLt] <;> split <;> first | rfl | omega
    simp [addr,z,key]

theorem flat_tie :
    capped tags 15 ∧ storeBits = 33024 ∧ ∀ x, lookup image (address x) = target x := by
  refine ⟨fun _ _ => Nat.le_refl _,rfl,?_⟩
  intro x
  funext i
  simp [lookup,image,entry_address,unpack]

theorem direct_read (a : Item) (w : Word 2 33)
    (h : ∀ i : Fin 33, i.val < (tags.size a).val → w i = tags.slot a i) :
    lookup image (addr w) = target a := by
  rw [address_ok a w h,flat_tie.2.2]

end Flat
