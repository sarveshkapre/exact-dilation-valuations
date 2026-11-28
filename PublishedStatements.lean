module

public import SevenLift

@[expose] public section

namespace BinaryDilation

/-- The printed 5.6, including every natural argument and the original two scale indices. -/
def Published56 : Prop := ∀ m k n : ℕ, 0 < m → m + 2 ≤ k →
  count (2^m-1) (2^(k+1)*n) ≡ count (2^m-1) (2^(k-1)*n)
    [ZMOD (2:ℤ)^(4*((k+1)/2)-2)]

/-- All three odd-index counterfamilies refute the specific moduli printed in 5.6. -/
theorem seven_refutes_predicted_moduli (n : ℕ) (hn : Odd n) :
    ¬ (count 7 (64*n) ≡ count 7 (16*n) [ZMOD 1024]) ∧
    ¬ (count 7 (128*n) ≡ count 7 (32*n) [ZMOD 1024]) ∧
    ¬ (count 7 (256*n) ≡ count 7 (64*n) [ZMOD 16384]) := by
  obtain ⟨a,b,c⟩ := seven_odd n hn
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  obtain ⟨_,hc⟩ := c
  norm_num at ha hb hc
  refine ⟨fun h => ha ?_, fun h => hb ?_, fun h => hc ?_⟩
  · exact dvd_trans (by norm_num : (256 : ℤ) ∣ 1024) (Int.modEq_iff_dvd.mp h.symm)
  · exact Int.modEq_iff_dvd.mp h.symm
  · exact dvd_trans (by norm_num : (8192 : ℤ) ∣ 16384) (Int.modEq_iff_dvd.mp h.symm)

/-- Disproof of the quantified statement by its admissible specialization (3,5,1). -/
theorem published56_false : ¬ Published56 := by
  intro h
  have hspecial := h 3 5 1 (by decide) (by decide)
  apply counterexample_5_6
  convert Int.modEq_iff_dvd.mp hspecial.symm using 1
  norm_num

#print axioms seven_refutes_predicted_moduli
#print axioms published56_false
end BinaryDilation
