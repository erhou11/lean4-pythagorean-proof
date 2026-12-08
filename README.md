# Pythagoras in Lean 4, checked by the kernel

[![build](https://github.com/erhou11/lean4-pythagorean-proof/actions/workflows/build.yml/badge.svg)](https://github.com/erhou11/lean4-pythagorean-proof/actions/workflows/build.yml)

A complete, machine-checked proof of the Pythagorean theorem in Lean 4, together with a
step by step explanation for people who know high school geometry but have never seen a
proof assistant.

There is no `sorry` in the file, no new axiom, and no dependency other than Lean's own
standard library: the whole project builds in a few seconds.

```
Pythagoras.lean     the proof (127 lines, comments included)
lakefile.lean       the Lake build definition, with no dependencies
lean-toolchain      pins Lean 4.7.0
README.md           this document
```

## 1. Check it yourself

Versions used and verified:

| Item | Version |
| --- | --- |
| Lean | `4.7.0`, commit `6fce8f7d5cd1`, `x86_64-unknown-linux-gnu` |
| Build tool | `lake`, shipped with Lean 4.7.0 |
| Mathlib | not used |
| Dependencies | none |

Commands, from a machine with [elan](https://github.com/leanprover/elan) installed:

```bash
git clone https://github.com/erhou11/lean4-pythagorean-proof
cd lean4-pythagorean-proof
lake build
```

`lean-toolchain` contains the single line `leanprover/lean4:v4.7.0`, so `lake` downloads
exactly that version on first use if it is missing. Nothing else is fetched: with no
Mathlib there is no multi gigabyte cache to download and no version puzzle to solve.

If elan is not installed yet, the official installer is:

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
```

A successful build prints messages of this shape, one per theorem, which are the axiom
audits written at the bottom of `Pythagoras.lean`:

```
'Pythagoras.expand_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.pythagoras_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.pythagoras_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.pythagoras_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those three names are Lean's standard axioms, the ones that turn Lean's type theory into
ordinary mathematics. They are not introduced by this file, and `sorryAx` is absent,
which is the real test: `sorry` is the only way a Lean proof can silently skip work, and
it would show up in that list. Section 5.4 explains what the kernel and the axioms mean.

## 2. The statement

The statement I prove, in Lean:

```lean
theorem pythagoras_triangle (x₁ y₁ x₂ y₂ x₃ y₃ : Int)
    (h : dot (x₁ - x₃) (y₁ - y₃) (x₂ - x₃) (y₂ - y₃) = 0) :
    normSq (x₁ - x₂) (y₁ - y₂)
      = normSq (x₁ - x₃) (y₁ - y₃) + normSq (x₂ - x₃) (y₂ - y₃)
```

Read aloud, with a pencil in hand:

* Three points of the plane: `A = (x₁, y₁)`, `B = (x₂, y₂)`, `C = (x₃, y₃)`.
* `normSq (x₁ - x₃) (y₁ - y₃)` is the squared length of the vector from `C` to `A`,
  that is the square on the leg `CA`, and similarly for `CB`.
* `dot (x₁ - x₃) (y₁ - y₃) (x₂ - x₃) (y₂ - y₃)` is the dot product of those two legs.
  The hypothesis `h` says this dot product is zero, which is exactly the statement that
  the angle at `C` is a right angle.
* The conclusion says the square on the hypotenuse `AB` equals the sum of the squares on
  the two legs.

The vector form is proved too, and it is the cleanest way to say the theorem:

```lean
theorem pythagoras (u v : Vec2) (h : Vec2.dot u v = 0) :
    Vec2.normSq (Vec2.sub u v) = Vec2.normSq u + Vec2.normSq v
```

If two vectors are perpendicular, then the squared length of their difference is the sum
of their squared lengths. A right triangle is the picture behind that sentence: two legs
drawn from the same corner, and the hypotenuse closing the triangle.

### Why integer coordinates

The theorem is about squared lengths, so no square root is ever needed, and with integer
coordinates no real number is needed either. Everything stays in `Int`, where addition and
multiplication are exact and every fact used is a lemma about integers. That is why the
development is short, has no dependencies, and builds in seconds.

The scope is honest: this proves the theorem for right triangles whose three vertices
have integer coordinates, which is the algebra at the heart of the general statement, and
the same twenty lines go through over the real numbers once Mathlib supplies `ℝ` and its
ring lemmas. Nothing about the argument changes, only the type of the numbers.

## 3. The proof as a mathematician would say it

Write the two legs as vectors from the corner `C`:

```
u = A - C = (a, b)        v = B - C = (c, d)
```

The perpendicularity hypothesis is

```
u . v = a*c + b*d = 0
```

The hypotenuse is the segment from `B` to `A`, that is the vector `u - v`:

```
u - v = (a - c, b - d)
```

Now compute its squared length. Expand the two squares:

```
|u - v|² = (a - c)² + (b - d)²
         = (a² - 2ac + c²) + (b² - 2bd + d²)
         = (a² + b²) + (c² + d²) - 2(ac + bd)
         = |u|² + |v|² - 2(u . v)
```

The last line is the law of cosines in disguise, with `2(u . v)` playing the part of
`2|u||v|cos θ`. Since `u . v = 0` the whole cross term vanishes:

```
|u - v|² = |u|² + |v|²
```

That is the theorem. Two remarks about it:

1. The only algebra is distributivity, applied twice per square. There is no continuity,
   no limit, and no picture that has to be trusted.
2. The step where geometry enters is exactly one line: `ac + bd = 0`. Everything else is
   arithmetic. This is why a formal proof of the theorem is short, and also why it is a
   good first formalisation: the mathematics is not hidden behind technique.

## 4. The same steps in the Lean file

The file is organised so that each mathematical step owns one declaration. Reading them
in order is reading the proof.

### Step A: the algebraic engine, `expand_sq`

```lean
theorem expand_sq (x y : Int) : (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega
```

`x * x + x * y + y * x + y * y` is `(x + y)²` written without powers, which keeps the
proof close to the algebra on paper. `rw` rewrites the goal with the named lemmas: first
`Int.add_mul` distributes `(x + y) * z`, then `Int.mul_add` twice distributes `x * (x + y)`
and `y * (x + y)`. After those three rewrites the left side is a sum of four products in
a different order from the right side, and `omega`, a decision procedure for linear
arithmetic over the integers, sees that the two sides are the same sum.

### Step B: vectors as coordinates

```lean
def dot (x₁ y₁ x₂ y₂ : Int) : Int := x₁ * x₂ + y₁ * y₂
def normSq (x y : Int) : Int := x * x + y * y
```

Two `def`s: the dot product of `(x₁, y₁)` and `(x₂, y₂)`, and the squared length of
`(x, y)`. A `def` is a definition, not a proof: it names something so the statements
below can be short.

### Step C: perpendicular vectors,

```lean
theorem pythagoras_dot (a b c d : Int) (h : dot a b c d = 0) :
    normSq (a + c) (b + d) = normSq a b + normSq c d := by
  unfold dot at h
  unfold normSq
  rw [expand_sq, expand_sq]
  rw [Int.mul_comm c a, Int.mul_comm d b]
  omega
```

This is the sum version, `|u + v|² = |u|² + |v|²`, which is what you get when the two
perpendicular legs are attached nose to tail. Line by line:

* `unfold dot at h` replaces `dot a b c d` in the hypothesis by `a * c + b * d`, so the
  hypothesis becomes the arithmetic fact `a * c + b * d = 0`.
* `unfold normSq` does the same in the goal: squared lengths become sums of squares.
* `rw [expand_sq, expand_sq]` expands `(a + c) * (a + c)` and `(b + d) * (b + d)` using
  Step A. Note that Lean matches `expand_sq` against a sum, so `x` becomes `a` and `y`
  becomes `c` for the first rewrite, and `b`, `d` for the second.
* `rw [Int.mul_comm c a, Int.mul_comm d b]` flips the two cross products into the same
  order on both sides, so that the arithmetic that follows is about identical terms.
* `omega` finishes. Everything now is linear in the four atoms `a*a`, `a*c`, `c*c`, `b*b`,
  `b*d`, `d*d`, and the hypothesis `a * c + b * d = 0` is exactly the relation between
  them that makes the cross terms cancel.

### Step D: the difference, which is the hypotenuse

```lean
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
```

`u - v` is `u + (-v)`, so this reduces the difference case to Step C applied to `v`
negated. Three small moves, and each one is named after the mathematical fact it uses:

* `have h'` establishes that `(a, b)` is still perpendicular to `(-c, -d)`. Flipping the
  signs of one vector does not change a right angle. `Int.mul_neg` turns `a * -c` into
  `-(a * c)`, and `omega` then rewrites the hypothesis into the new form.
* `have key := pythagoras_dot a b (-c) (-d) h'` invokes Step C with those arguments. The
  result is a theorem about `normSq (a + -c) (b + -d)`.
* `rw [Int.neg_mul_neg, Int.neg_mul_neg] at key` turns `(-c) * (-c)` into `c * c` and the
  same for `d`, after which the goal and the invoked theorem are literally the same
  statement, and `exact key` closes it. Lean treats `a - c` and `a + -c` as the same term
  here, which is why no extra step is needed to convert between them.

### Step E: the quotable statement, in the `Vec2` record

```lean
structure Vec2 where
  x : Int
  y : Int

namespace Vec2

def dot (u v : Vec2) : Int := Pythagoras.dot u.x u.y v.x v.y

def normSq (u : Vec2) : Int := Pythagoras.normSq u.x u.y

def sub (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩

end Vec2

theorem pythagoras (u v : Vec2) (h : Vec2.dot u v = 0) :
    Vec2.normSq (Vec2.sub u v) = Vec2.normSq u + Vec2.normSq v :=
  pythagoras_sub u.x u.y v.x v.y h
```

`structure` bundles the two coordinates into one object with named fields, and `⟨..., ...⟩`
builds a value of that type. The theorem is then one line: hand the coordinates of `u`
and `v` to Step D, since `Vec2.dot u v` and `Pythagoras.dot u.x u.y v.x v.y` are the same
definition unfolded. This declaration exists for readability: statements about `Vec2` read
like statements about vectors.

### Step F: the triangle version

```lean
theorem pythagoras_triangle (x₁ y₁ x₂ y₂ x₃ y₃ : Int)
    (h : dot (x₁ - x₃) (y₁ - y₃) (x₂ - x₃) (y₂ - y₃) = 0) :
    normSq (x₁ - x₂) (y₁ - y₂)
      = normSq (x₁ - x₃) (y₁ - y₃) + normSq (x₂ - x₃) (y₂ - y₃) := by
  have hx : x₁ - x₂ = (x₁ - x₃) - (x₂ - x₃) := by omega
  have hy : y₁ - y₂ = (y₁ - y₃) - (y₂ - y₃) := by omega
  rw [hx, hy]
  exact pythagoras_sub (x₁ - x₃) (y₁ - y₃) (x₂ - x₃) (y₂ - y₃) h
```

The only new content is bookkeeping: the leg vectors are measured from `C`, while the
hypotenuse is measured between `A` and `B`, and `x₁ - x₂ = (x₁ - x₃) - (x₂ - x₃)` is the
statement that subtracting intermediate points cancels. `omega` proves both coordinate
identities, then `rw` puts them into the goal, and Step D applies.

### Step G: three checks on real numbers

```lean
example : dot 3 4 (-4) 3 = 0 := by decide

example : normSq 3 4 + normSq (-4) 3 = normSq 7 1 := by decide

example : normSq (3 - (-4)) (4 - 3) = normSq (3 - 0) (4 - 0) + normSq (-4 - 0) (3 - 0) := by
  have hperp : dot (3 - 0) (4 - 0) (-4 - 0) (3 - 0) = 0 := by decide
  exact pythagoras_triangle 3 4 (-4) 3 0 0 hperp
```

The triangle with `C = (0, 0)`, `A = (3, 4)`, `B = (-4, 3)` is a right triangle that is
not aligned with the axes. Its legs have squared length `25` and `25`, and the hypotenuse
`A - B = (7, 1)` has squared length `49 + 1 = 50`. So `25 + 25 = 50`, a small case a reader
can check by hand.

`decide` is a tactic that closes a goal by computation: the statement is a closed
arithmetic fact, Lean evaluates it, and the answer is `true`. The third example is the
interesting one: it supplies the perpendicularity hypothesis and then applies the general
theorem, so Lean has to run the real proof as well as the arithmetic.

## 5. Lean for beginners

### 5.1 What a proof assistant is

A proof assistant is a program that checks proofs. You write the statement and the proof
in a formal language, and the program either accepts the whole thing or reports an error
at a specific line. It has no opinion about whether the statement is interesting, and it
does not look for proofs for you. Its value is that acceptance is mechanical: no step can
be waved through, no case can be forgotten, and the proof survives changes to the
statement.

Lean 4 is a programming language and a proof assistant at once. The same language that
defines `dot` and `normSq` as programs is used to state and prove theorems about them,
and the proofs are checked by Lean's kernel, a small program that only knows how to verify
that a term has a given type.

### 5.2 Types and propositions

Every expression in Lean has a type. `3` has type `Int`, `normSq` has type
`Int → Int → Int` (take two integers, give back one), and `Vec2` is a type whose values
are coordinate pairs.

The key idea is that a proposition is also a type, and a proof is a value of that type.
So:

```lean
theorem expand_sq (x y : Int) : (x + y) * (x + y) = x * x + x * y + y * x + y * y
```

says: for every pair of integers `x` and `y`, there is a value of the type
`(x + y) * (x + y) = x * x + x * y + y * x + y * y`. That type is the proposition, and
the `:= by` block that follows is the value of the type, that is the proof. `Prop` is the
type of propositions themselves. This is the "propositions as types" correspondence, and
it is why the same `:=` assigns a value to a program and a proof to a theorem.

Because propositions are types, they can mention the objects they speak about: `h` in
`pythagoras_dot` has type `dot a b c d = 0`, a proposition that depends on the four
numbers in scope. Types that depend on values in this way are what "dependent type
theory" means, and they are what lets a theorem state something about its own arguments.

### 5.3 Tactics

A proof can be written as an explicit term, but that gets unreadable quickly. Lean also
offers tactics: commands that describe how to build the proof term step by step, working
on a goal. At each point Lean shows the goal, the statement still to be proved, and the
hypotheses available. The tactics used in this file are the everyday ones:

| Tactic | What it does |
| --- | --- |
| `rw [h]` | rewrite the goal using the equation `h`, left to right |
| `unfold f` | replace a defined name `f` by its definition |
| `have h : P := proof` | prove a helper statement `P` and name it `h` |
| `exact e` | close the goal with the term `e`, if its type is the goal |
| `omega` | decide linear arithmetic over the integers, including hypotheses |
| `decide` | close a goal by evaluating it, when the answer is computable |

A `by` block is read top to bottom. `rw [expand_sq, expand_sq]` is two rewrites in the
order written. After the last tactic the goal must be closed, or Lean reports what is
left. Underneath, every tactic produces a proof term, and the kernel checks that term.
Tactics are conveniences; the kernel is what makes the result trustworthy.

### 5.4 The kernel, axioms, and `sorry`

Lean's kernel is small: it knows how to check that a term has a type, how to unfold
definitions, how to reduce computations, and how to handle inductive types. The
elaborator, the tactics, and the pretty printer are large and complicated programs that
run outside the kernel. If a tactic is buggy it will fail to produce a proof, but it
cannot produce a false theorem, because whatever it produces still has to pass the kernel.

Two terms need care. First, `sorry`: writing `sorry` in place of a proof makes Lean accept
the file with a warning, and the theorem then depends on the axiom `sorryAx`. That is the
honest way to mark unfinished work, and it is also the one way a file like this could
cheat. `#print axioms` is the check: it lists the axioms a theorem depends on, and
`sorryAx` in that list means something is unfinished. The file in this repository prints
that audit for each theorem, and none of them mentions `sorryAx`.

Second, the axioms that Lean's own standard library uses:

* `propext`, propositional extensionality: two propositions that imply each other are
  equal as propositions.
* `Classical.choice`, the ability to pick an element from a nonempty type.
* `Quot.sound`, the rule for equality of quotient classes.

These are the axioms of ordinary mathematics, and they are used by practically every Lean
proof that does arithmetic or sets. They are not new axioms of this development: this file
introduces no axiom of its own, it only uses the library's.

### 5.5 Mathlib

Mathlib is Lean's community mathematics library: analysis, algebra, topology, number
theory, combinatorics, and the lemmas that connect them, written by hundreds of
contributors and organised with typeclasses so that a theorem about groups applies to any
group that appears. It is one of the largest bodies of formalised mathematics in the
world, with over a million lines and hundreds of thousands of theorems, and a project that
requires it usually depends on a specific commit and downloads a prebuilt cache.

With Mathlib available, the proof in this repository shortens to a couple of lines, using
`inner_add_add_self` or the inner product space machinery. I deliberately did not do that:
the point of this entry is to show the mathematics, not to call a library. A reader can
open `Pythagoras.lean`, see the distributivity, see the cross terms cancel, and know that
nothing was hidden. Section 7 says what changes with Mathlib.

## 6. Where Lean is used beyond this puzzle

Lean was designed for mathematics, and it is now used wherever a claim needs a machine
checked proof.

**Research mathematics.** The Liquid Tensor Experiment, a challenge posed by Peter Scholze
in 2020, was completed in Lean in 2022: a substantial theorem in condensed mathematics,
checked by the kernel. The Sphere Eversion project formalised the existence of a
sphere eversion in Lean 4. A large collaborative project to formalise the proof of
Fermat's Last Theorem is under way, as is work on Fermat's Last Theorem for regular primes.
The pattern is that formalisation finds gaps: statements that everyone believed for the
wrong reason, and definitions that were never precise enough to be checked.

**Software.** Lean 4 is a practical programming language, and its proofs can be about
running code. Amazon's Cedar policy language ships with a Lean 4 model of its semantics
and machine checked proofs of its guarantees, which is the kind of work that used to
require a bespoke verification tool. Proof producing checkers, compilers, and protocol
implementations are a growing area, because a Lean proof can be checked by a small trusted
kernel instead of an entire toolchain.

**Hardware.** Giving a circuit or a processor a formal semantics and proving that the
implementation refines the specification is a standard use of proof assistants, and Lean's
metaprogramming and its ability to compile to efficient code make it increasingly
attractive there; the established tools in that space are Coq, Isabelle, and ACL2.

**Cryptography.** Cryptographic proofs are famously error prone, and formalisation is one
answer. Lean libraries for probabilistic reasoning and for zero knowledge proof systems
are being built, and the general pattern, state the security game as a proposition and
prove the reduction, is the same as the triangle above, only longer.

**AI and theorem proving.** Lean is the target language of a large part of the machine
learning for mathematics community, because a Lean file is both a problem statement and a
checkable answer. DeepMind's AlphaProof reached silver medal level at the International
Mathematical Olympiad in 2024 by producing Lean proofs, and benchmarks such as miniF2F
measure how often a model can close a Lean goal. Having a checker in the loop changes the
training problem: a wrong proof is not a plausible answer, it is a compile error.

**Teaching.** Formal proof is now taught with Lean in university courses, and the book
"Mathematics in Lean" is a worked introduction. The beginner section above is a miniature
of that experience: the goal state, the tactics, and the kernel make the rules of
mathematics explicit, which is exactly what a student who is confused about what a proof
is needs to see.

## 7. Honest notes and what I would add next

* Scope. The theorem is proved for integer coordinates. The general statement about a
  right triangle in the Euclidean plane is the same argument over `ℝ`, and Mathlib (or a
  self contained construction of the reals) supplies the type. No step of the proof would
  change. The vector form in Section 2 is coordinate free in the sense that it talks about
  vectors rather than points, but the vectors still live in the integer lattice.
* Axioms. As Section 5.4 explains, the audit lists `propext`, `Classical.choice` and
  `Quot.sound`, all from Lean's standard library, and no `sorryAx`.
* A Mathlib version. With Mathlib pinned to a version compatible with Lean 4.7.0, the
  theorem is one `calc` chain over `inner_add_add_self`, but a reader then has to trust
  the library instead of reading the algebra. I preferred the version that a person can
  check by hand.
* What could be added. A version over `ℝ` with Mathlib, a version with the Euclidean
  distance rather than its square, and the converse (if the squares add up then the angle
  is right) via the law of cosines. All three are exercises in the same file.
