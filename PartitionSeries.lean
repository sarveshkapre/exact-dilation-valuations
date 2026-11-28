module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic

@[expose] public section

/-! Binary partitions. The one-color recurrence counts partitions by removing a one
or halving all their parts. Independent colors correspond to a Cauchy power. -/

namespace BinaryDilation

open PowerSeries
abbrev Series := PowerSeries ℤ
local notation "X₀" => (X : Series)

def binary : ℕ → ℤ
  | 0 => 1
  | n + 1 => binary n + if 2 ∣ n + 1 then binary ((n + 1) / 2) else 0
termination_by n => n

noncomputable def B : Series := mk binary
noncomputable def Y : Series := mk fun _ => 1
noncomputable def count (c n : ℕ) : ℤ := coeff n (B ^ c)
noncomputable abbrev expand₂ := expand (R := ℤ) 2 (by decide)
noncomputable def evenPart (f : Series) : Series := mk fun n => coeff (2*n) f
noncomputable def oddPart (f : Series) : Series := mk fun n => coeff (2*n+1) f

@[simp] theorem coeff_B (n : ℕ) : coeff n B = binary n := coeff_mk _ _
@[simp] theorem coeff_Y (n : ℕ) : coeff n Y = 1 := coeff_mk _ _
@[simp] theorem coeff_evenPart (n : ℕ) (f : Series) : coeff n (evenPart f) = coeff (2*n) f :=
  coeff_mk _ _

theorem Y_inv : Y * (1 - X₀) = 1 := by
  ext n
  cases n with
  | zero => rw [mul_sub, mul_one, map_sub, coeff_Y, coeff_zero_eq_constantCoeff]; simp
  | succ n => simp [mul_sub, coeff_succ_mul_X, coeff_one]

theorem B_equation : B * (1 - X₀) = expand₂ B := by
  ext n
  cases n with
  | zero => simp [mul_sub]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_B, coeff_B, binary,
      coeff_expand]
    split_ifs <;> simp_all

theorem B_dilate : B = expand₂ B * Y := by
  rw [← B_equation, mul_assoc, mul_comm (1 - X₀), Y_inv, mul_one]

theorem Y_split : Y = expand₂ Y * (1 + X₀) := by
  have h := congrArg (fun z : Series => expand₂ z) Y_inv
  have h' : expand₂ Y * (1 - X₀^2) = 1 := by simpa using h
  calc
    Y = Y * (expand₂ Y * (1 - X₀^2)) := by rw [h', mul_one]
    _ = (Y * (1 - X₀)) * (expand₂ Y * (1 + X₀)) := by ring
    _ = _ := by rw [Y_inv, one_mul]

theorem expand_split (f : Series) :
    f = expand₂ (evenPart f) + expand₂ (oddPart f) * X := by
  ext n
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have he : n = 2*m := by omega
    rw [he]
    cases m with
    | zero => rw [map_add, coeff_expand_mul, coeff_evenPart]; simp
    | succ m =>
      rw [map_add, coeff_expand_mul, coeff_evenPart]
      rw [show 2*(m+1) = (2*m+1)+1 by omega, coeff_succ_mul_X,
        coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
  · have he : n = 2*m+1 := by omega
    rw [he]
    rw [map_add, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add, coeff_succ_mul_X,
      coeff_expand_mul, oddPart, coeff_mk]

@[simp] theorem evenPart_add (f g : Series) : evenPart (f+g) = evenPart f + evenPart g := by
  ext; simp
@[simp] theorem evenPart_sub (f g : Series) : evenPart (f-g) = evenPart f - evenPart g := by
  ext; simp
@[simp] theorem evenPart_expand (f : Series) : evenPart (expand₂ f) = f := by
  ext; simp
@[simp] theorem evenPart_expand_X (f : Series) : evenPart (expand₂ f * X) = 0 := by
  ext n
  cases n with
  | zero => simp [coeff_mul]
  | succ m =>
    rw [coeff_evenPart, show 2*(m+1) = (2*m+1)+1 by omega,
      coeff_succ_mul_X, coeff_expand_of_not_dvd _ _ _ (by omega), map_zero]

theorem evenPart_pull (f g : Series) : evenPart (expand₂ f * g) = f * evenPart g := by
  conv_lhs => rw [expand_split g]
  rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, evenPart_add, evenPart_expand,
    evenPart_expand_X, add_zero]

theorem evenPart_C (a : ℤ) : evenPart (C a) = C a := by
  simpa only [expand_C] using evenPart_expand (C a)

theorem evenPart_pow (k n : ℕ) (f : Series) :
    coeff n (evenPart^[k] f) = coeff (2^k*n) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_evenPart, ih, pow_succ, mul_assoc]

theorem binary_even (n : ℕ) (hn : 2 ≤ n) : 2 ∣ binary n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => norm_num [binary]
    | 3 => norm_num [binary]
    | n+4 =>
      rw [binary]
      apply dvd_add (ih _ (by omega) (by omega))
      split_ifs
      · exact ih _ (by omega) (by omega)
      · simp

theorem B_parity : ∃ t : Series, B = (1 - X) + 2*t := by
  let h : ℕ → ℤ := fun n => coeff n (B - (1-X₀))
  have hd (n : ℕ) : 2 ∣ h n := by
    cases n with
    | zero => simp [h, coeff_one, coeff_X, binary]
    | succ n =>
      cases n with
      | zero => norm_num [h, coeff_one, coeff_X, binary]
      | succ n => simpa [h, coeff_one, coeff_X] using binary_even (n+2) (by omega)
  refine ⟨mk (fun n => h n / 2), ?_⟩
  ext n
  have hx := Int.ediv_mul_cancel (hd n)
  rw [two_mul, map_add, map_add, coeff_mk]
  dsimp [h] at hx ⊢
  simp only [map_sub, coeff_B] at hx ⊢
  omega

theorem unitParity (c : ℕ) : ∃ t : Series, B^c * Y^c = 1 + 2*t := by
  obtain ⟨t, ht⟩ := B_parity
  have hb : B * Y = 1 + 2*(t*Y) := by rw [ht]; linear_combination Y_inv
  induction c with
  | zero => exact ⟨0, by ring⟩
  | succ c ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u + t*Y + 2*u*(t*Y), ?_⟩
    rw [pow_succ, pow_succ, show B^c * B * (Y^c * Y) = (B^c*Y^c)*(B*Y) by ring, hu, hb]
    ring

theorem coeff_kernel (n : ℕ) : coeff n (Y^2 * X₀) = (n : ℤ) := by
  cases n with
  | zero => simp [coeff_mul]
  | succ n => rw [coeff_succ_mul_X, pow_two, coeff_mul]; simp

/-- The finite product with parts 1, 2, ..., 2^(h-1), each in c colors.
The expansion doubles all existing part sizes and the new factor adds the ones. -/
noncomputable def product (c : ℕ) : ℕ → Series
  | 0 => 1
  | h+1 => expand₂ (product c h) * Y^c

theorem color_dilate (c : ℕ) : B^c = expand₂ (B^c) * Y^c := by
  calc
    B^c = (expand₂ B * Y)^c := congrArg (· ^ c) B_dilate
    _ = _ := by rw [mul_pow, map_pow]

theorem count_from_product (c h n : ℕ) (hn : n < 2^h) :
    count c n = coeff n (product c h) := by
  induction h generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    have hb : constantCoeff B = 1 := by rw [← coeff_zero_eq_constantCoeff, coeff_B, binary]
    simp [count, product, hb]
  | succ h ih =>
    rw [count, color_dilate, product, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := Finset.mem_antidiagonal.mp hij
    rw [coeff_expand, coeff_expand]
    split_ifs
    · have hn' : ij.1 / 2 < 2^h := by rw [pow_succ] at hn; omega
      rw [← ih _ hn', count]
    · rfl

end BinaryDilation
