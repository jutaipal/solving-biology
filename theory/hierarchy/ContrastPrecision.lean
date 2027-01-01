import Std

/-!
Finite error scenarios. An error pair is (error in A, error in B).
A repeated scenario represents integer weight. All comparisons of total
squared errors below assume the same total weight across designs.
-/
namespace ContrastPrecision

abbrev Errors := Int × Int

def sumOver (f : Errors → Int) : List Errors → Int
  | [] => 0
  | e::es => f e + sumOver f es

def marginal (es : List Errors) := sumOver (fun e => e.1*e.1 + e.2*e.2) es
def cross (es : List Errors) := sumOver (fun e => e.1*e.2) es
def diffLoss (es : List Errors) := sumOver (fun e => (e.2-e.1)*(e.2-e.1)) es
def sumLoss (es : List Errors) := sumOver (fun e => (e.2+e.1)*(e.2+e.1)) es

/-- Includes bias. For centred errors, cross divided by weight is the
    covariance. No independence or distributional shape assumption. -/
theorem decomposition (es : List Errors) :
    diffLoss es = marginal es - 2*cross es ∧
    sumLoss es = marginal es + 2*cross es := by
  unfold diffLoss marginal cross sumLoss
  induction es with
  | nil => simp [sumOver]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    have d : (y-x)*(y-x) = y*y + x*x - 2*(x*y) := by
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm y x]
      omega
    have a : (y+x)*(y+x) = y*y + x*x + 2*(x*y) := by
      rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm y x]
      omega
    simp only [sumOver,d,a]
    omega

/-- The exact condition accounts also for a change in marginal noise
    caused by packing more measurements into one batch. -/
theorem contrast_gate (joint separate : List Errors) :
    diffLoss joint < diffLoss separate ↔
    marginal joint - marginal separate < 2 * (cross joint - cross separate) := by
  rw [(decomposition joint).1,(decomposition separate).1]
  omega

/-- At matched marginal errors the ordering reverses for a sum or mean. -/
theorem reversal (joint separate : List Errors) (h : marginal joint = marginal separate) :
    (diffLoss joint < diffLoss separate ↔ cross separate < cross joint) ∧
    (diffLoss joint < diffLoss separate ↔ sumLoss separate < sumLoss joint) := by
  obtain ⟨a,b⟩ := decomposition joint
  obtain ⟨c,d⟩ := decomposition separate
  omega

/-- Additive offsets cancel only to the extent they are shared. -/
theorem offset (a b u v x y : Int) :
    ((b+v+y)-(a+u+x)) - (b-a) = (v-u)+(y-x) := by omega

theorem paired (a b u x y : Int) :
    ((b+u+y)-(a+u+x)) - (b-a) = y-x := by omega

/-- The same stable reference z measured in each batch removes the
    offsets, but the two reference readings contribute errors r and s. -/
theorem reference (a b z u v x y r s : Int) :
    (((b+v+y)-(z+v+s))-((a+u+x)-(z+u+r))) - (b-a) = (y-x)-(s-r) := by omega

/-- A nonzero reference z=1 does not fix an unknown slope AND
    intercept. Two calibration choices produce the same target and
    reference readings at both sites, with opposite true rankings. -/
theorem affine_ambiguity :
    ∃ (a b a' b' u v u' v' : Fin 8), a < b ∧ b' < a' ∧
      u.val*a.val + 1 = u'.val*a'.val + 3 ∧
      v.val*b.val + 4 = v'.val*b'.val + 2 ∧
      u.val*1 + 1 = u'.val*1 + 3 ∧ v.val*1 + 4 = v'.val*1 + 2 ∧
      0 < u ∧ 0 < v ∧ 0 < u' ∧ 0 < v' :=
  ⟨2,3,3,2,4,2,2,4,by decide⟩

end ContrastPrecision
