import Hierarchy

/-!
Three different counts: fields in a record, independent decoders, and
the number of reconstructions needed at the requested accuracy.
The only decoding operation is a single read at a flat address.
-/
namespace FirstSplit
open Hierarchy

variable {X Y A : Type} {n m k : Nat}

/-- One address selects one final answer. No address may call another. -/
def fits (ok : X → Y → Prop) (Addr : Type) :=
  ∃ (send : X → Addr) (read : Addr → Y), ∀ x, ok x (read (send x))

def minimum (ok : X → Y → Prop) (n : Nat) :=
  fits ok (Fin n) ∧ ∀ j, fits ok (Fin j) → n ≤ j

/-- A change of field boundaries preserves feasibility if the address
    spaces are in bijection. Both directions are explicit. -/
theorem relabel (ok : X → Y → Prop) (c : Codec A m) :
    fits ok A ↔ fits ok (Fin m) := by
  constructor
  · rintro ⟨send,read,h⟩
    refine ⟨fun x => c.enc (send x),fun i => read (c.dec i),?_⟩
    intro x
    simpa only [c.left] using (show ok x (read (send x)) from h x)
  · rintro ⟨send,read,h⟩
    refine ⟨fun x => c.dec (send x),fun i => read (c.enc i),?_⟩
    intro x
    simpa only [c.right] using (show ok x (read (send x)) from h x)

theorem same_cut (ok : X → Y → Prop) :
    fits ok (Fin 3 × Fin 8) ↔ fits ok (Fin 3 × Fin 2 × Fin 4) := by
  let two : Codec (Fin 3 × Fin 8) 24 :=
    (Codec.fin 3).pair (Codec.fin 8) (by decide)
  let three : Codec (Fin 3 × Fin 2 × Fin 4) 24 :=
    (Codec.fin 3).pair ((Codec.fin 2).pair (Codec.fin 4) (by decide)) (by decide)
  exact (relabel ok two).trans (relabel ok three).symm

/-- n is the number of final reconstructions at the chosen tolerance.
    Every decoder may store any r answers. No free position information. -/
theorem capacity (ok : X → Y → Prop) (opt : minimum ok n) (pos : 0 < n)
    (d r : Nat) (hd : 0 < d) :
    fits ok (Fin d × Fin r) ↔ n ≤ d*r := by
  rw [relabel ok ((Codec.fin d).pair (Codec.fin r) hd)]
  constructor
  · exact opt.2 _
  · intro enough
    obtain ⟨send,read,h⟩ := opt.1
    let pad := fun i : Fin (d*r) => if a : i.val < n then (⟨i.val,a⟩ : Fin n) else ⟨0,pos⟩
    refine ⟨fun x => Fin.castLE enough (send x),fun i => read (pad i),?_⟩
    intro x
    simp only [pad, Fin.coe_castLE, dif_pos (send x).isLt]
    exact h x

theorem exact_count (n : Nat) : minimum (fun a b : Fin n => a = b) n := by
  refine ⟨⟨id,id,fun _ => rfl⟩,?_⟩
  rintro j ⟨send,read,h⟩
  apply pigeon send
  intro i l eq
  exact (h i).trans ((congrArg read eq).trans (h l).symm)

/-- Each instance has finitely many inputs. Any specified positive count
    k is the sharp minimum if the per-decoder payload is three bits. -/
theorem any_count (k d : Nat) (hk : 0 < k) (hd : 0 < d) :
    fits (fun a b : Fin (k*8) => a = b) (Fin d × Fin 8) ↔ k ≤ d := by
  rw [capacity _ (exact_count _) (by omega) d 8 hd]
  omega

/-- Illustrative hardware. Five fixed channel bits per record, split
    between a selector and a payload. All decoders have equal payload
    width. The selector can have unused values. A physical table reserves
    every payload address, including unused ones. -/
structure Layout where
  count : Fin 33
  width : Fin 6
  nonempty : 0 < count.val
  tagged : count.val ≤ 2^(5-width.val)

def slots (p : Layout) := p.count.val * 2^p.width.val
def adequate (p : Layout) := 24 ≤ slots p

theorem adequate_iff (p : Layout) :
    adequate p ↔ fits (fun a b : Fin 24 => a = b)
      (Fin p.count.val × Fin (2^p.width.val)) :=
  (capacity _ (exact_count 24) (by decide) _ _ p.nonempty).symm

def chosen : Layout := ⟨3,3,by decide,by decide⟩
def whole : Layout := ⟨1,5,by decide,by decide⟩
def twins : Layout := ⟨2,4,by decide,by decide⟩

/-- One byte per slot. The fee per table is in bits. -/
def price (h : Fin 256) (p : Layout) := 8 * slots p + h.val * p.count.val

theorem bounds (p : Layout) (h : Fin 256) :
    slots p ≤ 32 ∧ price h p < 16384 := by
  have s := Nat.mul_le_mul_right (2^p.width.val) p.tagged
  rw [← Nat.pow_add, Nat.sub_add_cancel (show p.width.val ≤ 5 by omega)] at s
  have a : slots p ≤ 32 := s
  have b := Nat.mul_le_mul (Nat.le_of_lt h.isLt) (Nat.le_of_lt p.count.isLt)
  unfold price
  omega

theorem small_full (p : Layout) (ok : adequate p) (few : p.count.val ≤ 2) :
    slots p = 32 := by
  have pos := p.nonempty
  have upper := (bounds p 0).1
  unfold adequate at ok
  unfold slots at ok upper ⊢
  have cases : p.width.val = 0 ∨ p.width.val = 1 ∨ p.width.val = 2 ∨
      p.width.val = 3 ∨ p.width.val = 4 ∨ p.width.val = 5 := by omega
  rcases cases with h|h|h|h|h|h <;> simp only [h] at ok upper ⊢ <;> omega

def optimal (h : Fin 256) (p : Layout) :=
  adequate p ∧ ∀ q, adequate q → price h p ≤ price h q

/-- Covers every layout, including those with more than three decoders. -/
theorem finalists (h : Fin 256) (q : Layout) (ok : adequate q) :
    min (price h chosen) (price h whole) ≤ price h q := by
  have pos := q.nonempty
  change min (192 + h.val * 3) (256 + h.val * 1) ≤ 8 * slots q + h.val * q.count.val
  by_cases few : q.count.val ≤ 2
  · rw [small_full q ok few]
    have := Nat.mul_le_mul_left h.val pos
    omega
  · have a := Nat.mul_le_mul_left h.val (show 3 ≤ q.count.val by omega)
    unfold adequate at ok
    omega

theorem three_optimal (h : Fin 256) : optimal h chosen ↔ h.val ≤ 32 := by
  constructor
  · intro H
    have u := H.2 whole (by unfold adequate; decide)
    change 192 + h.val * 3 ≤ 256 + h.val * 1 at u
    omega
  · intro hh
    refine ⟨by unfold adequate; decide,?_⟩
    intro q ok
    have low := finalists h q ok
    change min (192 + h.val * 3) (256 + h.val * 1) ≤ _ at low
    change 192 + h.val * 3 ≤ _
    omega

theorem one_optimal (h : Fin 256) : optimal h whole ↔ 32 ≤ h.val := by
  constructor
  · intro H
    have u := H.2 chosen (by unfold adequate; decide)
    change 256 + h.val * 1 ≤ 192 + h.val * 3 at u
    omega
  · intro hh
    refine ⟨by unfold adequate; decide,?_⟩
    intro q ok
    have low := finalists h q ok
    change min (192 + h.val * 3) (256 + h.val * 1) ≤ _ at low
    change 256 + h.val * 1 ≤ _
    omega

theorem three_required (h : Fin 256) (hp : 0 < h.val) (hs : h.val < 32)
    (q : Layout) (best : optimal h q) : q.count.val = 3 := by
  have a := best.1
  have b := best.2 chosen (by unfold adequate; decide)
  change 8 * slots q + h.val * q.count.val ≤ 192 + h.val * 3 at b
  have pos := q.nonempty
  by_cases few : q.count.val ≤ 2
  · rw [small_full q a few] at b
    have := Nat.mul_le_mul_left h.val pos
    omega
  · by_cases many : 4 ≤ q.count.val
    · have := Nat.mul_le_mul_left h.val many
      unfold adequate at a
      omega
    · omega

/-- Negative control. Allow unused addresses to take no space at all. -/
def packedPrice (h : Fin 256) (p : Layout) := 8*24 + h.val * p.count.val

theorem packed_single (h : Fin 256) (hp : 0 < h.val)
    (q : Layout) (more : 1 < q.count.val) : packedPrice h whole < packedPrice h q := by
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left more hp) _

end FirstSplit
