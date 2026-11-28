module

public import Seeds
public import UniversalSeed
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace BinaryDilation
open BinaryPartitionCongruences (ExactPowerTwo)
open _root_.BinaryDilation.Basis

/-- Both valuation formulas at all subsequent scales. Writing n = 2^h q with q odd
covers all positive arguments, without assigning a valuation to zero. -/
def AtAllScales (c s m : ℕ) : Prop :=
  ∀ j h q : ℕ, Odd q →
    ExactPowerTwo (m+j+h+1)
      (count c (2^(s+j+1)*(2^h*q)) - count c (2^(s+j)*(2^h*q))) ∧
    ExactPowerTwo (m+j+h+1)
      (count c (2^(s+j+2)*(2^h*q)) - count c (2^(s+j)*(2^h*q)))

theorem allScales_of_seed {c s m : ℕ} (he : Even c) (hs : Seed c s m) :
    AtAllScales c s m := fun j h q hq =>
  ⟨even_single_from_seed he hs j h q hq, even_double_from_seed he hs j h q hq⟩

theorem verified_even_colors :
    AtAllScales 2 2 2 ∧ AtAllScales 4 3 3 ∧ AtAllScales 6 3 2 ∧ AtAllScales 8 4 4 :=
  ⟨allScales_of_seed (by decide) sample_seeds.1,
   allScales_of_seed (by decide) sample_seeds.2.1,
   allScales_of_seed (by decide) sample_seeds.2.2.1,
   allScales_of_seed (by decide) sample_seeds.2.2.2⟩

/-- Recover the usual valuation from the exact odd cofactor. -/
theorem valuation_of_exact {e : ℕ} {x : ℤ} (he : ExactPowerTwo e x) : padicValInt 2 x = e := by
  obtain ⟨z, rfl⟩ := he
  have hpow : (2:ℤ)^e ≠ 0 := by positivity
  have hx : (2:ℤ)^e*(1+2*z) ≠ 0 := mul_ne_zero hpow (by omega)
  have hlow : (2:ℤ)^e ∣ (2:ℤ)^e*(1+2*z) := dvd_mul_right _ _
  have hhigh : ¬ (2:ℤ)^(e+1) ∣ (2:ℤ)^e*(1+2*z) := by
    rintro ⟨t,ht⟩
    rw [pow_succ, mul_assoc] at ht
    have := mul_left_cancel₀ hpow ht
    omega
  have hl := (padicValInt_dvd_iff (p:=2) e _).mp hlow
  have hh := mt (padicValInt_dvd_iff (p:=2) (e+1) _).mpr hhigh
  omega

/-- The two assertions of Theorem 1, with their original k and positive n. -/
def Valuations (c s d : ℕ) : Prop := ∀ k n : ℕ, 0 < n →
  (s ≤ k → padicValInt 2 (count c (2^(k+1)*n) - count c (2^k*n)) =
    k+1-d+padicValInt 2 n) ∧
  (s+1 ≤ k → padicValInt 2 (count c (2^(k+1)*n) - count c (2^(k-1)*n)) =
    k-d+padicValInt 2 n)

theorem valuations_of_seed {c s m d : ℕ} (he : Even c) (hs : Seed c s m) (hd : s=m+d) :
    Valuations c s d := by
  intro k n hn
  obtain ⟨h,q,hq,hnq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hval : padicValInt 2 n = h := by
    apply valuation_of_exact
    obtain ⟨t,ht⟩ := hq
    refine ⟨(t:ℤ), ?_⟩
    rw [hnq, ht]
    push_cast
    ring
  rw [hval, hnq]
  constructor
  · intro hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    have hl := valuation_of_exact (even_single_from_seed he hs j h q hq)
    convert hl using 1
    omega
  · intro hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    have hl := valuation_of_exact (even_double_from_seed he hs j h q hq)
    rw [show s+1+j+1 = s+j+2 by omega, show s+1+j-1 = s+j by omega]
    convert hl using 1
    omega

theorem verified_even_valuations :
    Valuations 2 2 0 ∧ Valuations 4 3 0 ∧ Valuations 6 3 1 ∧ Valuations 8 4 0 :=
  ⟨valuations_of_seed (by decide) sample_seeds.1 (by decide),
   valuations_of_seed (by decide) sample_seeds.2.1 (by decide),
   valuations_of_seed (by decide) sample_seeds.2.2.1 (by decide),
   valuations_of_seed (by decide) sample_seeds.2.2.2 (by decide)⟩

/-- Theorem 1 for all even color counts, using the binary length of the odd part. -/
theorem even_color_valuations {c v u : ℕ} (hv : 0<v) (hu : Odd u) (h : c=2^v*u) :
    Valuations c (c.log2+1) u.log2 := by
  have up : 0<u := by obtain ⟨b,hb⟩ := hu; omega
  have cp : 0<c := by rw [h]; positivity
  have hl := Nat.log2_self_le cp.ne'
  have hh := Nat.lt_log2_self (n:=c)
  have hlog : c.log2=v+u.log2 := by
    apply (Nat.log2_eq_iff cp.ne').2
    rw [pow_add, show v+u.log2+1=v+(u.log2+1) by omega, pow_add, h]
    exact ⟨Nat.mul_le_mul_left _ (Nat.log2_self_le up.ne'),
      Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity)⟩
  have he : Even c := by
    rw [even_iff_two_dvd]
    exact (pow_dvd_pow 2 (show 1 ≤ v by omega) |>.trans (show 2^v ∣ c from ⟨u,h⟩) : 2^1 ∣ c)
  exact valuations_of_seed he (universal_seed hv hu h hl hh) (by omega)

/-- Gawron–Miska–Ulas, Conjecture 5.5, including n = 0. -/
theorem conjecture_5_5 (m k n : ℕ) (hm : 0<m) (hk : m+2 ≤ k) :
    count (2^m) (2^(k+1)*n) ≡ count (2^m) (2^(k-1)*n) [ZMOD (2:ℤ)^k] := by
  by_cases hn : n=0
  · simp [hn]
  have h := even_color_valuations (c:=2^m) (u:=1) hm (by decide) (by simp)
  have hd := (h k n (Nat.pos_of_ne_zero hn)).2 (by rw [Nat.log2_two_pow]; omega)
  simp only [show Nat.log2 1 = 0 from rfl, Nat.sub_zero] at hd
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply (padicValInt_dvd_iff (p:=2) k _).mpr
  exact Or.inr (by omega)

/-- The same congruence on coefficients of the two finite geometric products.
Any cutoff large enough for the upper index suffices for both. -/
theorem conjecture_5_5_product (m k n H : ℕ) (hm : 0<m) (hk : m+2 ≤ k)
    (hH : 2^(k+1)*n < 2^H) :
    PowerSeries.coeff (2^(k+1)*n) (product (2^m) H) ≡
      PowerSeries.coeff (2^(k-1)*n) (product (2^m) H) [ZMOD (2:ℤ)^k] := by
  have hl : 2^(k-1)*n < 2^H := lt_of_le_of_lt
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) (by omega))) hH
  simpa only [← count_from_product _ _ _ hH, ← count_from_product _ _ _ hl]
    using conjecture_5_5 m k n hm hk

#print axioms conjecture_5_5_product
#print axioms conjecture_5_5
#print axioms even_color_valuations
#print axioms verified_even_valuations
#print axioms valuations_of_seed
#print axioms verified_even_colors
#print axioms allScales_of_seed
end BinaryDilation
