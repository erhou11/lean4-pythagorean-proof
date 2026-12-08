import Lake
open Lake DSL

/-- A self-contained development: no Mathlib, no dependencies. -/
package «pythagoras» where

/-- The file `Pythagoras.lean`, built by `lake build`. -/
@[default_target]
lean_lib Pythagoras where
