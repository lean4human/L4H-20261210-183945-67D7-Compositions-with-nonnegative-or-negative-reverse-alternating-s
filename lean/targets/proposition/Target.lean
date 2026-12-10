import Mathlib

-- Section 1: reverse-alternating sum R = sum_{i=1}^k (-1)^(k-i) c_i of a finite
-- sequence (empty sum 0); the 0-based index i corresponds to i+1, so the exponent
-- k-(i+1) is k-1-i.
def revAltSum (l : List ℕ) : ℤ :=
  ∑ i : Fin l.length, (-1 : ℤ) ^ (l.length - 1 - (i : ℕ)) * (l.get i : ℤ)

-- Corollary 8: H(m), compositions (c_1, ..., c_k) of m with reverse-alternating sum
-- nonnegative.
def H (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Composition m => 0 ≤ revAltSum c.blocks)).card

-- Corollary 8: J(m), compositions of m with reverse-alternating sum negative.
def J (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Composition m => revAltSum c.blocks < 0)).card

def wishpool_target_prop : Prop :=
  H 0 = 1 ∧ J 0 = 0 ∧
  (∀ m : ℕ, 1 ≤ m →
    H m = ∑ j ∈ Finset.range (m / 2 + 1), Nat.choose (m - 1) j ∧
    (J m : ℤ) = 2 ^ (m - 1) - (H m : ℤ)) ∧
  -- the explicit even-index forms used for the A114121 and A008549 identifications
  (∀ r : ℕ, 1 ≤ r →
    2 * (H (2 * r) : ℤ) = 2 * 4 ^ (r - 1) + (Nat.choose (2 * r) r : ℤ) ∧
    (J (2 * r) : ℤ) = 4 ^ (r - 1) - (Nat.choose (2 * r - 1) (r - 1) : ℤ))
