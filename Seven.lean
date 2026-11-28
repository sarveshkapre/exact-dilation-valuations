module

public import PartitionSeries

@[expose] public section

/-! Section numerators in the x-basis. All lists store coefficients in ascending order. -/
namespace BinaryDilation
open PowerSeries
local notation "X₀" => (X : Series)

namespace Numerator
noncomputable def eval : List ℤ → Series
  | [] => 0
  | a :: t => C a + X * eval t

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def scale (r : ℤ) (p : List ℤ) := p.map (r * ·)

def linearPow (r : ℤ) : ℕ → List ℤ → List ℤ
  | 0, p => p
  | j+1, p => let u := linearPow r j p; plus u (0 :: scale r u)

def takeEven : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: takeEven t

def row (c : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | j+1 => takeEven (linearPow 1 (c*(j+1)) (row c j))

theorem eval_plus (p q : List ℤ) : eval (plus p q) = eval p + eval q := by
  induction p generalizing q with
  | nil => simp [eval, plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, eval]
    | cons b q => simp [plus, eval, ih]; ring

theorem eval_scale (r : ℤ) (p : List ℤ) : eval (scale r p) = C r * eval p := by
  induction p with
  | nil => simp [eval, scale]
  | cons a p ih =>
    change C (r*a) + X * eval (scale r p) = C r * (C a + X * eval p)
    rw [map_mul, ih]; ring

theorem eval_linearPow (r : ℤ) (j : ℕ) (p : List ℤ) :
    eval (linearPow r j p) = (1 + C r * X₀)^j * eval p := by
  induction j with
  | zero => simp [linearPow]
  | succ j ih => rw [linearPow, eval_plus, eval, eval_scale, ih, pow_succ, map_zero]; ring

theorem eval_takeEven (p : List ℤ) : eval (takeEven p) = evenPart (eval p) := by
  match p with
  | [] => ext; simp [eval, takeEven]
  | [a] => simpa only [eval, takeEven, mul_zero, add_zero] using (evenPart_C a).symm
  | a :: b :: t =>
    change C a + X * eval (takeEven t) = evenPart (C a + X * (C b + X * eval t))
    rw [eval_takeEven t]
    have hb : evenPart (C b * X₀) = 0 := by
      simpa only [expand_C] using evenPart_expand_X (C b)
    rw [show C a + X₀ * (C b + X₀ * eval t) = (C a + C b * X) + expand₂ X₀ * eval t
      by rw [expand_X]; ring, evenPart_add, evenPart_add, evenPart_C, hb, evenPart_pull, add_zero]

theorem section_row (c j : ℕ) : evenPart^[j] (B^c) = B^c * Y^(c*j) * eval (row c j) := by
  induction j with
  | zero => simp [row, eval]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, row, eval_takeEven, eval_linearPow, map_one, one_mul]
    rw [← evenPart_pull]
    congr 1
    have hy (d : ℕ) : Y^d = expand₂ (Y^d) * (1 + X₀)^d := by
      calc
        _ = (expand₂ Y * (1+X₀))^d := congrArg (·^d) Y_split
        _ = _ := by rw [mul_pow, map_pow]
    calc
      B^c * Y^(c*j) * eval (row c j) =
          expand₂ (B^c) * Y^(c*(j+1)) * eval (row c j) := by
        conv_lhs => rw [color_dilate]
        rw [Nat.mul_succ, pow_add]; ring
      _ = _ := by
        conv_lhs => rw [hy]
        rw [map_mul]; ring

theorem eval_divisible (m : ℤ) (p : List ℤ) (h : ∀ a ∈ p, m ∣ a) :
    ∃ t : Series, eval p = C m * t := by
  induction p with
  | nil => exact ⟨0, by simp [eval]⟩
  | cons a p ih =>
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨t, ht⟩ := ih (fun b hbp => h b (by simp [hbp]))
    exact ⟨C b + X * t, by rw [eval, hb, map_mul, ht]; ring⟩

/-- Clear the denominator of the difference between sections l+2 and l
and subtract the predicted leading residue. -/
def residual (l e : ℕ) : List ℤ :=
  plus (row 7 (l+2)) <| plus (scale (-1) (linearPow (-1) 14 (row 7 l)))
      (scale (-(2^e)) (0 :: linearPow (-1) (7*l+5) [1]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem finite_identities :
    (∀ a ∈ residual 4 7, (256 : ℤ) ∣ a) ∧
    (∀ a ∈ residual 5 9, (1024 : ℤ) ∣ a) ∧
    (∀ a ∈ residual 6 12, (8192 : ℤ) ∣ a) := by
  decide +kernel

theorem eval_residual (l e : ℕ) :
    eval (residual l e) = eval (row 7 (l+2)) - (1-X₀)^14 * eval (row 7 l) -
      (2:Series)^e * X * (1-X₀)^(7*l+5) := by
  simp only [residual, eval_plus, eval_scale, eval, eval_linearPow, map_one, map_zero,
    map_neg, map_pow, map_ofNat, one_mul, mul_zero, add_zero, zero_add, mul_one, neg_mul]
  simp only [← sub_eq_add_neg]
  ring

end Numerator

theorem cancel_geometric (a b : ℕ) : Y^(a+b) * (1-X₀)^b = Y^a := by
  rw [pow_add, mul_assoc, ← mul_pow, Y_inv, one_pow, mul_one]

/-- Coefficient congruence before specialising to odd n. -/
theorem seven_from_certificate (l e : ℕ)
    (hd : ∀ a ∈ Numerator.residual l e, (2:ℤ)^(e+1) ∣ a) (n : ℕ) :
    ∃ z : ℤ, count 7 (2^(l+2)*n) - count 7 (2^l*n) =
      2^e * (n : ℤ) + 2^(e+1)*z := by
  obtain ⟨s, hs⟩ := Numerator.eval_divisible _ _ hd
  rw [Numerator.eval_residual, map_pow, map_ofNat] at hs
  obtain ⟨t, ht⟩ := unitParity 7
  let M := B^7 * Y^(7*(l+2))
  have ha : M * (1-X₀)^14 = B^7 * Y^(7*l) := by
    dsimp [M]; rw [show 7*(l+2) = 7*l+14 by omega, mul_assoc, cancel_geometric]
  have hb : M * (1-X₀)^(7*l+5) = (1+2*t) * Y^2 := by
    dsimp [M]
    rw [show 7*(l+2) = 9+(7*l+5) by omega, mul_assoc, cancel_geometric, ← ht]
    ring
  let q := M*s + t*(Y^2*X₀)
  have hS : evenPart^[l+2] (B^7) - evenPart^[l] (B^7) =
      (2:Series)^e*(Y^2*X) + 2^(e+1)*q := by
    rw [Numerator.section_row, Numerator.section_row]
    change M * _ - B^7 * Y^(7*l) * _ = _
    rw [← ha]
    have hraw := congrArg (M * ·) hs
    dsimp [q]
    rw [pow_succ] at hraw ⊢
    linear_combination hraw + (2:Series)^e * X * hb
  refine ⟨coeff n q, ?_⟩
  have hc := congrArg (coeff n) hS
  have hpow (r : ℕ) : (2:Series)^r = C ((2:ℤ)^r) := by simp
  simpa only [map_sub, evenPart_pow, count, map_add, hpow, coeff_C_mul, coeff_kernel] using hc

theorem seven_families (n : ℕ) :
    (∃ z : ℤ, count 7 (64*n) - count 7 (16*n) = 128*n + 256*z) ∧
    (∃ z : ℤ, count 7 (128*n) - count 7 (32*n) = 512*n + 1024*z) ∧
    (∃ z : ℤ, count 7 (256*n) - count 7 (64*n) = 4096*n + 8192*z) :=
  ⟨seven_from_certificate 4 7 Numerator.finite_identities.1 n,
   seven_from_certificate 5 9 Numerator.finite_identities.2.1 n,
   seven_from_certificate 6 12 Numerator.finite_identities.2.2 n⟩

/-- Exact divisibility, with no convention for the valuation of zero. -/
def HasOrder (e : ℕ) (z : ℤ) : Prop := (2:ℤ)^e ∣ z ∧ ¬ (2:ℤ)^(e+1) ∣ z

theorem seven_odd (n : ℕ) (hn : Odd n) :
    HasOrder 7 (count 7 (64*n) - count 7 (16*n)) ∧
    HasOrder 9 (count 7 (128*n) - count 7 (32*n)) ∧
    HasOrder 12 (count 7 (256*n) - count 7 (64*n)) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := seven_families n
  obtain ⟨m, hm⟩ := hn
  have h : (n : ℤ) = 2*(m : ℤ)+1 := by exact_mod_cast hm
  unfold HasOrder
  norm_num at ha hb hc ⊢
  omega

theorem counterexample_5_6 : ¬ (1024 : ℤ) ∣ count 7 64 - count 7 16 := by
  have h := (seven_odd 1 (by decide)).1.2
  norm_num at h
  omega

#print axioms seven_odd
#print axioms counterexample_5_6
#print axioms count_from_product
#print axioms seven_families
end BinaryDilation
