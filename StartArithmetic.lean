module

public import PartitionSeries
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Tactic

@[expose] public section

namespace BinaryDilation.Basis

/-- If a = 2^w b with b odd, the normalized absolute coefficient
2^a * choose c a / 2^(v+1) is integral and divisible by 2^(a-w-1).
The sign (-1)^a in the manuscript does not affect divisibility. -/
theorem normalized_binomial {c a v w b : ℕ} (hc : 0 < c) (hc₂ : 2^v ∣ c)
    (ha : a = 2^w*b) (hb : Odd b) :
    ∃ q : ℕ, 2^a*c.choose a = 2^(v+1)*q ∧ 2^(a-w-1) ∣ q := by
  have hbpos : 0 < b := by obtain ⟨t, ht⟩ := hb; omega
  have hsize : 2^w ≤ a := by rw [ha]; exact Nat.le_mul_of_pos_right _ hbpos
  have hw : w < a := lt_of_lt_of_le w.lt_two_pow_self hsize
  have hca : c*(c-1).choose (a-1) = c.choose a*a := by
    cases c with
    | zero => omega
    | succ c =>
      cases a with
      | zero => omega
      | succ a => exact Nat.add_one_mul_choose_eq c a
  have hdiv : 2^v ∣ b*(2^w*c.choose a) := by
    calc
      2^v ∣ c*(c-1).choose (a-1) := dvd_mul_of_dvd_left hc₂ _
      _ = b*(2^w*c.choose a) := by rw [hca, ha]; ring
  obtain ⟨z,hz⟩ := (hb.coprime_two_left.pow_left v).dvd_of_dvd_mul_left hdiv
  refine ⟨2^(a-w-1)*z, ?_, dvd_mul_right _ _⟩
  calc
    2^a*c.choose a = 2^(a-w)*(2^w*c.choose a) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hw.le]
    _ = 2^(v+1)*(2^(a-w-1)*z) := by
      rw [hz, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
      congr 2
      omega

/-- The top-bit binomial that survives the penultimate section is odd. -/
theorem top_choose_mod_two (r c : ℕ) (lo : 2^r ≤ c) (hi : c < 2^(r+1)) :
    c.choose (2^r) % 2 = 1 := by
  induction r generalizing c with
  | zero =>
    have h : c = 1 := by norm_num at lo hi; omega
    subst c; decide
  | succ r ih =>
    have h₁ : 2^r ≤ c/2 := by rw [pow_succ] at lo; omega
    have h₂ : c/2 < 2^(r+1) := by rw [pow_succ] at hi; omega
    have h₃ : (2^(r+1) : ℕ) % 2 = 0 := by simp [pow_succ]
    have h₄ : (2^(r+1) : ℕ) / 2 = 2^r := by simp [pow_succ]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=c) (k:=2^(r+1))
    simpa only [Nat.ModEq, h₃, h₄, Nat.choose_zero_right, one_mul, ih (c/2) h₁ h₂] using h

/-- Parity of every colored count, including beyond the degree c. -/
theorem count_binomial_parity (c n : ℕ) :
    ∃ z : ℤ, count c n = (c.choose n : ℤ) + 2*z := by
  obtain ⟨t, ht⟩ := B_parity
  let X₀ : Series := PowerSeries.X
  have hbase : (2:Series) ∣ B-(1+X₀) := ⟨t-X₀, by dsimp [X₀]; rw [ht]; ring⟩
  obtain ⟨d,hd⟩ := hbase.trans (sub_dvd_pow_sub_pow B (1+X₀) c)
  have hp := congrArg (PowerSeries.coeff n)
    (show ((↑((1+Polynomial.X : Polynomial ℤ)^c)) : Series) = (1+X₀)^c by simp [X₀])
  rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow] at hp
  refine ⟨PowerSeries.coeff n d, ?_⟩
  have h := congrArg (PowerSeries.coeff n) hd
  rw [map_sub, ← hp, two_mul, map_add] at h
  change PowerSeries.coeff n (B^c) = _
  omega

/-- At the level immediately before each threshold, the n=1 difference is odd. -/
theorem threshold_sharp (r c : ℕ) (lo : 2^r ≤ c) (hi : c < 2^(r+1)) :
    Odd (count c (2^(r+1)) - count c (2^r)) ∧
    Odd (count c (2^(r+2)) - count c (2^r)) := by
  have hsmall : Odd (c.choose (2^r)) := Nat.odd_iff.mpr (top_choose_mod_two r c lo hi)
  obtain ⟨t,ht⟩ := hsmall
  obtain ⟨a,ha⟩ := count_binomial_parity c (2^r)
  have hu (k : ℕ) (hk : c < 2^k) : Odd (count c (2^k)-count c (2^r)) := by
    obtain ⟨b,hb⟩ := count_binomial_parity c (2^k)
    rw [Nat.choose_eq_zero_of_lt hk] at hb
    use b-a-t-1
    rw [ha,hb,ht]
    push_cast
    ring
  refine ⟨hu _ hi, hu _ ?_⟩
  rw [show r+2 = (r+1)+1 by omega, pow_succ]
  omega

#print axioms threshold_sharp
#print axioms normalized_binomial
#print axioms top_choose_mod_two
end BinaryDilation.Basis
