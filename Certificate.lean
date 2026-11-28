module

public import Mathlib.Tactic

@[expose] public section

namespace BinaryPartitionCongruences

/-- A single coefficient of the power-sum recurrence for even extraction. -/
def entry : ℕ → ℕ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | 1, d => if d = 1 then 1 else 0
  | _ + 2, 0 => 0
  | n + 2, d + 1 => 2 * entry (n + 1) d - entry n d

/-- The coefficient bound used in the contraction proof. -/
theorem entry_dvd (l d : ℕ) : (2 : ℤ) ^ (2 * d - (l + 1)) ∣ entry l d := by
  induction l using Nat.strong_induction_on generalizing d with
  | ind l ih =>
    rcases l with _ | _ | l
    · rcases d with _ | d
      · simp [entry]
      · simp [entry]
    · rcases eq_or_ne d 1 with rfl | hd
      · simp [entry]
      · simp [entry, hd]
    rcases d with _ | d
    · simp [entry]
    · rw [entry]
      apply dvd_sub
      · have h := ih (l + 1) (by omega) d
        have hmul := mul_dvd_mul_left (2 : ℤ) h
        have hpow : (2 : ℤ) ^ ((2 * d - (l + 1 + 1)) + 1) ∣
            2 * entry (l + 1) d := by
          simpa [pow_succ, mul_comm] using hmul
        exact (pow_dvd_pow 2 (by omega)).trans hpow
      · have h := ih l (by omega) d
        rwa [show 2 * (d + 1) - (l + 2 + 1) = 2 * d - (l + 1) by omega]

theorem entry_support (l d : ℕ) (h : 2 * d < l) : entry l d = 0 := by
  induction l using Nat.strong_induction_on generalizing d with
  | ind l ih =>
    rcases l with _ | _ | l
    · omega
    · have hd : d ≠ 1 := by omega
      simp [entry, hd]
    rcases d with _ | d
    · simp [entry]
    · rw [entry, ih (l + 1) (by omega) d (by omega), ih l (by omega) d (by omega)]
      norm_num

abbrev Coefficients := List ℤ

def plus : Coefficients → Coefficients → Coefficients
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: plus as bs

def scale (m : ℤ) (p : Coefficients) : Coefficients := p.map (m * ·)

def rows (maxPower : ℕ) : List Coefficients :=
  (((List.range maxPower).foldl (fun rs _ =>
    let current := rs[0]?.getD []
    let previous := rs[1]?.getD []
    (0 :: plus (scale 2 current) (scale (-1) previous)) :: rs)
    [[0, 1], [1]]).reverse)

def extract (table : List Coefficients) (c : ℕ) (p : Coefficients) : Coefficients :=
  p.zipIdx.foldl (fun result (b, i) => plus result (scale b (table[c + i]?.getD []))) []

def difference (table : List Coefficients) (c level : ℕ) : Coefficients :=
  let applyOnce := extract table c
  let lower := applyOnce^[level - 1] [1]
  plus (applyOnce^[2] lower) (scale (-1) lower)

def sevenColorResidue (table : List Coefficients) (level exponent : ℕ) : Bool :=
  let p := difference table 7 level
  let unit : ℤ := 2 ^ exponent
  let modulo := 2 * unit
  decide (9 < p.length) && p.zipIdx.all fun (value, i) =>
    value % modulo == (if i = 8 ∨ i = 9 then unit else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sevenColorCertificates :
    let table := rows 56
    sevenColorResidue table 5 7 = true ∧ sevenColorResidue table 6 9 = true ∧
      sevenColorResidue table 7 12 = true := by
  decide +kernel

#print axioms entry_dvd
#print axioms entry_support
#print axioms sevenColorCertificates

end BinaryPartitionCongruences
