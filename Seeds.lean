module

public import Propagation
public import Seven

@[expose] public section

/-! A sound, executable test of the one initial polynomial identity for a
specified color count. The polynomial candidate is untrusted input. -/

namespace BinaryDilation.Basis
open Polynomial
open Numerator (row plus scale linearPow)
local notation "T" => (Polynomial.X : Poly)
local notation "X₀" => (PowerSeries.X : Series)

noncomputable def asPoly : List ℤ → Poly
  | [] => 0
  | a::p => C a + T*asPoly p

theorem coeff_asPoly (p : List ℤ) (j : ℕ) : (asPoly p).coeff j = p[j]?.getD 0 := by
  induction p generalizing j with
  | nil => simp [asPoly]
  | cons a p ih =>
    cases j with
    | zero => simp [asPoly]
    | succ j => rw [asPoly, coeff_add, coeff_C, coeff_X_mul, ih]; simp

theorem asPoly_one (p : List ℤ) : (asPoly p).eval 1 = p.sum := by
  induction p with
  | nil => simp [asPoly]
  | cons a p ih => simp [asPoly, ih]

/-- Numerator of p(Y) over Y^d, obtained by clearing all denominators. -/
def clearAt : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, a::_ => [a]
  | d+1, a::p => plus (linearPow (-1) (d+1) [a]) (clearAt d p)

theorem clear_sound (d : ℕ) (p : List ℤ) (h : p.length ≤ d+1) :
    Y^d * Numerator.eval (clearAt d p) = atY (asPoly p) := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => simp [clearAt, Numerator.eval, asPoly]
    | cons a p =>
      have hp : p = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at h; omega)
      subst p; simp [clearAt, Numerator.eval, asPoly, atY]
  | succ d ih =>
    cases p with
    | nil => simp [clearAt, Numerator.eval, asPoly]
    | cons a p =>
      have ht : p.length ≤ d+1 := by simpa using h
      have hunit : Y^(d+1)*(1-X₀)^(d+1) = 1 := by rw [← mul_pow,Y_inv,one_pow]
      have hC : atY (C a) = PowerSeries.C a := by change Polynomial.eval₂ _ _ (C a) = _; rw [eval₂_C]
      simp only [clearAt, Numerator.eval_plus, Numerator.eval_linearPow, Numerator.eval,
        map_neg, map_one, mul_zero, add_zero, neg_one_mul, ← sub_eq_add_neg, asPoly, map_add,
        map_mul, hC, show atY T = Y by simp [atY]]
      rw [mul_add, ← mul_assoc, hunit, one_mul, pow_succ, mul_right_comm, ih p ht]
      ring

def initialResidual (c s : ℕ) (p : List ℤ) : List ℤ :=
  plus (row c (s+1)) (plus (scale (-1) (linearPow (-1) c (row c s)))
      (scale (-1) (clearAt (c*s) p)))

def entryAt (p : List ℤ) (j : ℕ) : ℤ := p[j]?.getD 0

def validSeed (c s m : ℕ) (p : List ℤ) : Bool :=
  decide (p.length ≤ c*s+1) &&
  (initialResidual c s p).all (· == 0) && (entryAt p 0 == 0) && (p.sum == 0) &&
  (entryAt p 2 % (2^(m+2):ℤ) == 2^(m+1)) &&
  (List.range p.length).all fun j => decide (3 ≤ j → (2:ℤ)^(m+j) ∣ entryAt p j)

theorem eval_zero_of_all (p : List ℤ) (h : p.all (· == 0) = true) : Numerator.eval p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [Numerator.eval, h.1, ih h.2]

theorem seed_certificate {c s m : ℕ} (p : List ℤ) (h : validSeed c s m p = true) :
    Seed c s m := by
  simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hid⟩, h0⟩, h1⟩, h2⟩, hrest⟩ := h
  refine ⟨asPoly p, ⟨by simpa [coeff_asPoly,entryAt] using h0, (asPoly_one p).trans h1,
    ?_, ?_⟩, ?_⟩
  · use entryAt p 2 / (2:ℤ)^(m+2)
    have hd := Int.emod_add_mul_ediv (entryAt p 2) ((2:ℤ)^(m+2))
    rw [h2] at hd
    change (asPoly p).coeff 2 = _
    rw [coeff_asPoly]
    change entryAt p 2 = _
    linear_combination -hd
  · intro j hj
    by_cases hjl : j < p.length
    · have hv := List.all_eq_true.mp hrest j (List.mem_range.mpr hjl)
      simpa [coeff_asPoly,entryAt] using (of_decide_eq_true hv) hj
    · simp [coeff_asPoly, List.getElem?_eq_none (by omega : p.length ≤ j)]
  · have hz := eval_zero_of_all _ hid
    simp only [initialResidual, Numerator.eval_plus, Numerator.eval_scale, Numerator.eval_linearPow,
      map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at hz
    have hh : Numerator.eval (row c (s+1)) =
        (1-X₀)^c * Numerator.eval (row c s) + Numerator.eval (clearAt (c*s) p) := by
      linear_combination hz
    rw [Numerator.section_row, Numerator.section_row, hh, Nat.mul_succ, pow_add]
    have hu : Y^c*(1-X₀)^c = 1 := by rw [← mul_pow,Y_inv,one_pow]
    have hp := clear_sound (c*s) p hl
    linear_combination B^c * Y^(c*s) * Numerator.eval (row c s) * hu + B^c*Y^c*hp

/-- The y-basis recurrence proposes a witness. Its x-basis reconstruction
is checked by validSeed, independently of how the witness was produced. -/
def candidate (c s : ℕ) : List ℤ :=
  let step := BinaryPartitionCongruences.extract (BinaryPartitionCongruences.rows (c*(s+1))) c
  let lower := step^[s] [1]
  (plus (step lower) (scale (-1) lower)).drop c

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem sample_seeds : Seed 2 2 2 ∧ Seed 4 3 3 ∧ Seed 6 3 2 ∧ Seed 8 4 4 := by
  refine ⟨seed_certificate (candidate 2 2) ?_, seed_certificate (candidate 4 3) ?_,
    seed_certificate (candidate 6 3) ?_, seed_certificate (candidate 8 4) ?_⟩ <;> decide +kernel

#print axioms seed_certificate
#print axioms sample_seeds
end BinaryDilation.Basis
