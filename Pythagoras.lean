/-
  Pythagoras in the Euclidean plane, proved in Lean 4 with no Mathlib.

  Every vector here has integer coordinates, so the whole development
  needs only Lean's core library.  The mathematics is the small amount
  of algebra a high school student does: write down the squared length
  of the hypotenuse, expand the two squares, and watch the cross terms
  cancel because the legs are perpendicular.

  There is no `sorry` and no new axiom.  `lake build` checks every step.
-/

namespace Pythagoras

/-! ## 1. The algebraic heart: expanding a square of a sum -/

/-- `(x + y) * (x + y) = x*x + x*y + y*x + y*y`.
Distributivity, twice, and nothing else. -/
theorem expand_sq (x y : Int) : (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-! ## 2. Two vectors, written as coordinates -/

/-- The dot product of the vector `(x₁, y₁)` with the vector `(x₂, y₂)`. -/
def dot (x₁ y₁ x₂ y₂ : Int) : Int := x₁ * x₂ + y₁ * y₂

/-- The squared length of the vector `(x, y)`.  A square root is not needed:
the theorem is about squares, so we stay in the integers. -/
def normSq (x y : Int) : Int := x * x + y * y

/-! ## 3. The theorem for a pair of perpendicular vectors -/

/-- If `u = (a, b)` and `v = (c, d)` are perpendicular, that is `dot u v = 0`,
then `u + v` has squared length `|u|² + |v|²`.

This is the law of cosines with the cosine equal to zero. -/
theorem pythagoras_dot (a b c d : Int) (h : dot a b c d = 0) :
    normSq (a + c) (b + d) = normSq a b + normSq c d := by
  unfold dot at h
  unfold normSq
  rw [expand_sq, expand_sq]
  rw [Int.mul_comm c a, Int.mul_comm d b]
  omega

/-! ## 4. The same statement for a difference: the hypotenuse -/

/-- If `u = (a, b)` and `v = (c, d)` are perpendicular, then `u - v` also has
squared length `|u|² + |v|²`.

Two legs `u` and `v` drawn from the same corner have the hypotenuse `u - v`,
so this is the form used for a triangle. -/
theorem pythagoras_sub (a b c d : Int) (h : dot a b c d = 0) :
    normSq (a - c) (b - d) = normSq a b + normSq c d := by
  have h' : dot a b (-c) (-d) = 0 := by
    unfold dot at h ⊢
    rw [Int.mul_neg, Int.mul_neg]
    omega
  have key := pythagoras_dot a b (-c) (-d) h'
  unfold normSq at key
  rw [Int.neg_mul_neg, Int.neg_mul_neg] at key
  exact key

/-! ## 5. A record type, so the theorem can be quoted in words -/

/-- A vector of the plane with integer coordinates. -/
structure Vec2 where
  x : Int
  y : Int

namespace Vec2

/-- The dot product of two plane vectors. -/
def dot (u v : Vec2) : Int := Pythagoras.dot u.x u.y v.x v.y

/-- The squared length of a plane vector. -/
def normSq (u : Vec2) : Int := Pythagoras.normSq u.x u.y

/-- The vector from `v` to `u`, that is `u - v`. -/
def sub (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩

end Vec2

/-- Pythagoras, quoted the way a mathematician says it: if two vectors of the
plane are perpendicular, then the squared length of their difference is the
sum of their squared lengths. -/
theorem pythagoras (u v : Vec2) (h : Vec2.dot u v = 0) :
    Vec2.normSq (Vec2.sub u v) = Vec2.normSq u + Vec2.normSq v :=
  pythagoras_sub u.x u.y v.x v.y h

/-! ## 6. The version a geometry student recognises: three points -/

/-- Three points `A = (x₁, y₁)`, `B = (x₂, y₂)`, `C = (x₃, y₃)` with a right
angle at `C`.  Then the square on the hypotenuse `AB` is the sum of the
squares on the legs `CA` and `CB`. -/
theorem pythagoras_triangle (x₁ y₁ x₂ y₂ x₃ y₃ : Int)
    (h : dot (x₁ - x₃) (y₁ - y₃) (x₂ - x₃) (y₂ - y₃) = 0) :
    normSq (x₁ - x₂) (y₁ - y₂)
      = normSq (x₁ - x₃) (y₁ - y₃) + normSq (x₂ - x₃) (y₂ - y₃) := by
  have hx : x₁ - x₂ = (x₁ - x₃) - (x₂ - x₃) := by omega
  have hy : y₁ - y₂ = (y₁ - y₃) - (y₂ - y₃) := by omega
  rw [hx, hy]
  exact pythagoras_sub (x₁ - x₃) (y₁ - y₃) (x₂ - x₃) (y₂ - y₃) h

/-! ## 7. Sanity checks on concrete numbers -/

/-- A right triangle that is not drawn on the axes: `C = (0, 0)`, `A = (3, 4)`,
`B = (-4, 3)`.  The two legs are perpendicular, `dot u v = 0`. -/
example : dot 3 4 (-4) 3 = 0 := by decide

/-- The same triangle: the legs have squared length `25` and `25`, and the
hypotenuse `A - B = (7, 1)` has squared length `50`. -/
example : normSq 3 4 + normSq (-4) 3 = normSq 7 1 := by decide

/-- The general theorem applied to that triangle, which forces Lean to run the
real proof, not just the arithmetic check. -/
example : normSq (3 - (-4)) (4 - 3) = normSq (3 - 0) (4 - 0) + normSq (-4 - 0) (3 - 0) := by
  have hperp : dot (3 - 0) (4 - 0) (-4 - 0) (3 - 0) = 0 := by decide
  exact pythagoras_triangle 3 4 (-4) 3 0 0 hperp

end Pythagoras

#print axioms Pythagoras.expand_sq
#print axioms Pythagoras.pythagoras_dot
#print axioms Pythagoras.pythagoras_sub
#print axioms Pythagoras.pythagoras
#print axioms Pythagoras.pythagoras_triangle
