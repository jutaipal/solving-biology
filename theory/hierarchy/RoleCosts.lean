import Std

/-!
How much should be stored together? A field is valid for one or more
publicly known uses. When fields travel together every use of their
group carries all the fields. There is no reference to another group.
-/
namespace RoleCosts

abbrev Fee := Fin 256

/-- u and v are bit widths. The less frequently refreshed field has
    p copies and the other q copies. A group pays h overhead bits. -/
theorem split_iff (u v p q h : Fee) (order : p.val ≤ q.val) :
    p.val*u.val + q.val*v.val + 2*h.val < q.val*(u.val+v.val) + h.val ↔
      h.val < (q.val-p.val)*u.val := by
  rw [Nat.mul_add]
  have diff := congrArg (fun n => n * u.val) (Nat.sub_add_cancel order)
  simp only [Nat.add_mul] at diff
  omega

/-- A is global, B is shared in pairs of uses, C is local. All fields
    are bytes. A group is sent whenever any member needs refreshing. -/
inductive Cut where
  | abc | a_bc | ab_c | ac_b | a_b_c
  deriving DecidableEq, Repr
open Cut

def cost (h : Fee) : Cut → Nat
  | abc => 4 * (8+8+8) + h.val
  | a_bc => 1*8 + 4*(8+8) + 2*h.val
  | ab_c => 2*(8+8) + 4*8 + 2*h.val
  | ac_b => 4*(8+8) + 2*8 + 2*h.val
  | a_b_c => 1*8 + 2*8 + 4*8 + 3*h.val

def best (h : Fee) (c : Cut) := ∀ d, cost h c ≤ cost h d

theorem bounded (h : Fee) (c : Cut) : cost h c < 1024 := by
  cases c <;> simp [cost] <;> omega

theorem all_cuts (h : Fee) (c : Cut) : best h c ↔
    (c = a_b_c ∧ h.val ≤ 8) ∨ (c = ab_c ∧ 8 ≤ h.val ∧ h.val ≤ 32) ∨
    (c = abc ∧ 32 ≤ h.val) := by
  constructor
  · intro win
    have x := win abc
    have y := win ab_c
    have z := win a_b_c
    cases c <;> simp [cost] at x y z ⊢ <;> omega
  · rintro (⟨rfl,h1⟩|⟨rfl,h1,h2⟩|⟨rfl,h1⟩) d <;>
      cases d <;> simp [cost] <;> omega

/-- In particular, being a binary partition is insufficient. The
    particular choice of what to keep together also matters. -/
theorem wrong_pair (h : Fee) : cost h ab_c < cost h a_bc ∧ cost h ab_c < cost h ac_b := by
  simp [cost]

end RoleCosts
