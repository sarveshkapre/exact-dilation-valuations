module

public import Certificate

@[expose] public section

namespace BinaryPartitionCongruences

private theorem twice_le_twoPow (v : ℕ) : 2 * v ≤ 2 ^ v := by
  induction v with
  | zero => decide
  | succ v ih =>
    by_cases h : v = 0
    · subst v
      decide
    · rw [pow_succ]
      omega

/-- Weight of a degree-j contribution from a nonpositive Laurent power
times the a-th monomial of the normalized numerator. -/
theorem laurent_weight (j a i v : ℕ) (hj : 2 ≤ j) (hia : i ≤ a)
    (hv : 2 ^ v ≤ a) :
    j - 1 ≤ (a - v - 1) + (2 * j - i - 1) := by
  have h := (twice_le_twoPow v).trans hv
  omega

private theorem twoPow_large (j : ℕ) (hj : 4 ≤ j) :
    2 * j ≤ 2 ^ (j - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = d + 4 := ⟨j - 4, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d.succ + 4 - 1 = (d + 4 - 1) + 1 by omega, pow_succ]
    omega

private theorem twoPow_strict (j : ℕ) (hj : 4 ≤ j) :
    2 * j + 1 < 2 ^ j := by
  have h := twoPow_large j hj
  rw [show j = (j - 1) + 1 by omega, pow_succ]
  omega

theorem high_unshifted_weight (j a v : ℕ) (hj : 4 ≤ j) (ha : a ≤ 2 * j)
    (hv : 2 ^ v ≤ a) :
    j ≤ (a - v - 1) + (2 * j - a - 1) := by
  rcases eq_or_lt_of_le ha with rfl | haStrict
  · have bound : v ≤ j - 1 := by
      by_contra! h
      have hpow : (2 : ℕ) ^ j ≤ 2 ^ v :=
        pow_le_pow_right₀ (by decide) (by omega)
      have hlarge := twoPow_strict j hj
      omega
    omega
  · have bound : v ≤ j - 2 := by
      by_contra! h
      have hpow : (2 : ℕ) ^ (j - 1) ≤ 2 ^ v :=
        pow_le_pow_right₀ (by decide) (by omega)
      have hlarge := twoPow_large j hj
      omega
    omega

theorem high_shifted_weight (j a v : ℕ) (hj : 4 ≤ j) (ha : a ≤ 2 * j + 1)
    (hv : 2 ^ v ≤ a) :
    j ≤ (a - v - 1) + (2 * j - a) := by
  have bound : v ≤ j - 1 := by
    by_contra! h
    have hpow : (2 : ℕ) ^ j ≤ 2 ^ v :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hlarge := twoPow_strict j hj
    omega
  omega

def subtractionRow (degree length : ℕ) : List ℤ :=
  (List.range length).map fun a => entry a degree - entry (a + 1) degree

theorem fixedCoefficientRows :
    subtractionRow 2 5 = [0, -2, 5, -4, 1] ∧
    subtractionRow 3 7 = [0, 0, -4, 12, -13, 6, -1] := by
  decide +kernel

theorem lowDegreeResidues (q2 q3 q4 q5 q6 q7 : ℤ)
    (h2 : ∃ u : ℤ, q2 = 2 * u + 1) (h3 : 4 ∣ q3) (h4 : 2 ∣ q4)
    (h5 : 16 ∣ q5) (h6 : 16 ∣ q6) (h7 : 64 ∣ q7) :
    4 ∣ (-2 * q2 + 5 * q3 - 4 * q4 + q5 - 2) ∧
    8 ∣ (-4 * q3 + 12 * q4 - 13 * q5 + 6 * q6 - q7) := by
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h3
  obtain ⟨w, hw⟩ := h4
  obtain ⟨x, hx⟩ := h5
  obtain ⟨y, hy⟩ := h6
  obtain ⟨z, hz⟩ := h7
  constructor
  · refine ⟨-u - 1 + 5 * v - 2 * w + 4 * x, ?_⟩
    rw [hu, hv, hw, hx]
    ring
  · refine ⟨-2 * v + 3 * w - 26 * x + 12 * y - 8 * z, ?_⟩
    rw [hv, hw, hx, hy, hz]
    ring

/-- An exact 2-power slot, expressed without a convention at zero. -/
def ExactPowerTwo (r : ℕ) (x : ℤ) : Prop := ∃ z : ℤ, x = 2 ^ r * (1 + 2 * z)

theorem add_consecutive_powers (r : ℕ) (first second : ℤ)
    (h₁ : ExactPowerTwo r first) (h₂ : ExactPowerTwo (r + 1) second) :
    ExactPowerTwo r (first + second) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨a + 1 + 2 * b, ?_⟩
  rw [ha, hb, pow_succ]
  ring

#print axioms laurent_weight
#print axioms high_unshifted_weight
#print axioms high_shifted_weight
#print axioms fixedCoefficientRows
#print axioms lowDegreeResidues
#print axioms add_consecutive_powers

end BinaryPartitionCongruences
