import Mathlib

-- Smoke test: Mathlib loads and a Mathlib tactic works.
example : (2 : ℕ) + 2 = 4 := by norm_num
