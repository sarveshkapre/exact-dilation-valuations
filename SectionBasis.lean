module

public import PartitionSeries
public import Certificate

@[expose] public section

namespace BinaryDilation
open BinaryPartitionCongruences (entry entry_support entry_dvd)

namespace Basis
open Polynomial
abbrev Poly := Polynomial ℤ
local notation "T" => (Polynomial.X : Poly)
noncomputable def atY : Poly →+* Series := eval₂RingHom PowerSeries.C Y

noncomputable def F : ℕ → Poly
  | 0 => 1
  | 1 => T
  | i+2 => T * (2*F (i+1) - F i)

theorem F_coeff (i j : ℕ) : (F i).coeff j = entry i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    match i with
    | 0 => simp [F, entry, coeff_one]
    | 1 => simp [F, entry, coeff_X, eq_comm]
    | i+2 =>
      cases j with
      | zero => simp [F, entry]
      | succ j =>
        rw [F, coeff_X_mul, coeff_sub, coeff_ofNat_mul, ih (i+1) (by omega),
          ih i (by omega), entry]

theorem F_one (i : ℕ) : (F i).eval 1 = 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => simp [F]
    | 1 => simp [F]
    | i+2 => simp [F, ih (i+1) (by omega), ih i (by omega)]

theorem evenPart_twice (f : Series) : evenPart (2*f) = 2*evenPart f := by
  simp only [two_mul, evenPart_add]

theorem F_semantics (i : ℕ) : atY (F i) = evenPart (Y^i) := by
  have hx : Y^2 = expand₂ Y * (2*Y-1) := by
    calc
      Y^2 = (expand₂ Y*(1+PowerSeries.X))*Y := by
        rw [← Y_split, pow_two]
      _ = _ := by linear_combination -(expand₂ Y)*Y_inv
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => rw [F, map_one, pow_zero]; simpa only [map_one] using (evenPart_expand 1).symm
    | 1 => ext n; simp [F, atY]
    | i+2 =>
      have hp : Y^(i+2) = expand₂ Y * (2*Y^(i+1)-Y^i) := by
        rw [pow_add, hx, pow_succ]; ring
      rw [F, map_mul, map_sub, map_mul, map_ofNat, ih (i+1) (by omega), ih i (by omega),
        hp, evenPart_pull, evenPart_sub, evenPart_twice]
      simp [atY]

noncomputable def shift (c : ℕ) (p : Poly) := Polynomial.divX^[c] p

theorem shift_coeff (c j : ℕ) (p : Poly) : (shift c p).coeff j = p.coeff (j+c) := by
  induction c generalizing j with
  | zero => simp [shift]
  | succ c ih =>
    change ((divX^[c+1]) p).coeff j = _
    rw [Function.iterate_succ_apply', coeff_divX]
    change (shift c p).coeff (j+1) = _
    rw [ih, show j+1+c = j+(c+1) by omega]

theorem unshift_F (c i : ℕ) : T^c * shift c (F (2*c+i)) = F (2*c+i) := by
  ext j
  by_cases hj : c ≤ j
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    subst j
    rw [add_comm c d, mul_comm, coeff_mul_X_pow, shift_coeff]
  · have hz := entry_support (2*c+i) j (by omega)
    simp [coeff_X_pow_mul', hj, F_coeff, hz]

/-- Matrix of the normalised section in powers of y. -/
noncomputable def A (c : ℕ) (p : Poly) :=
  p.sum fun i a => C a * shift c (F (2*c+i))

theorem A_coeff (c j : ℕ) (p : Poly) :
    (A c p).coeff j = ∑ i ∈ p.support, p.coeff i * entry (2*c+i) (j+c) := by
  simp [A, Polynomial.sum, shift_coeff, F_coeff]

theorem A_one (c : ℕ) (p : Poly) : (A c p).eval 1 = p.eval 1 := by
  have hs (i : ℕ) : (shift c (F (2*c+i))).eval 1 = 1 := by
    have h := congrArg (Polynomial.eval (1:ℤ)) (unshift_F c i)
    simpa [F_one] using h
  calc
    _ = ∑ i ∈ p.support, p.coeff i := by simp [A, Polynomial.sum, eval_finsetSum, hs]
    _ = _ := by simp [eval_eq_sum, Polynomial.sum]

theorem A_zero (c : ℕ) (p : Poly) (hz : p.coeff 0 = 0) : (A c p).coeff 0 = 0 := by
  rw [A_coeff]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i=0
  · simp [hi,hz]
  · simp [entry_support (2*c+i) c (by omega)]

theorem evenPart_sum {ι} (s : Finset ι) (f : ι → Series) :
    evenPart (∑ i ∈ s, f i) = ∑ i ∈ s, evenPart (f i) := by
  ext n; rw [coeff_evenPart, map_sum, map_sum]; simp only [coeff_evenPart]

/-- The polynomial transformation acts on the actual section of the partition series. -/
theorem A_semantics (c : ℕ) (p : Poly) :
    evenPart (B^c*Y^c*atY p) = B^c*Y^c*atY (A c p) := by
  have hmono (i : ℕ) : Y^c * atY (shift c (F (2*c+i))) = evenPart (Y^(2*c+i)) := by
    have h := congrArg atY (unshift_F c i)
    simpa only [map_mul, map_pow, show atY T = Y by simp [atY], F_semantics] using h
  have hexp (q : Poly) : atY q = ∑ i ∈ q.support, PowerSeries.C (q.coeff i)*Y^i := by
    change Polynomial.eval₂ PowerSeries.C Y q = _
    rw [eval₂_eq_sum, Polynomial.sum]
  have hmul (a : ℤ) (f : Series) : evenPart (PowerSeries.C a*f) = PowerSeries.C a*evenPart f := by
    simpa only [PowerSeries.expand_C] using evenPart_pull (PowerSeries.C a) f
  conv_lhs => rw [color_dilate c, hexp p]
  rw [show expand₂ (B^c)*Y^c*Y^c = expand₂ (B^c)*Y^(2*c) by rw [two_mul, pow_add]; ring,
    mul_assoc, evenPart_pull, Finset.mul_sum, evenPart_sum]
  simp only [A, Polynomial.sum, map_sum, map_mul,
    show ∀ a : ℤ, atY (C a) = PowerSeries.C a from fun a => by simp [atY]]
  rw [mul_assoc (B^c)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Y^(2*c)*(PowerSeries.C (p.coeff i)*Y^i) =
      PowerSeries.C (p.coeff i)*Y^(2*c+i) by rw [pow_add]; ring, hmul, ← hmono]
  ring

end Basis
end BinaryDilation
