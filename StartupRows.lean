module
public import StartupResidue
@[expose] public section
namespace BinaryDilation.Basis
open Polynomial BinaryPartitionCongruences
local notation "T" => (Polynomial.X : Poly)
local notation "X₀" => (PowerSeries.X : Series)
local notation "K" => (PowerSeries.C (R:=ℤ))

noncomputable def stepRow (c : ℕ) (p : Poly) := p.sum fun i a => C a*F (c+i)
noncomputable def rawRow (c k : ℕ) : Poly := (stepRow c)^[k] 1

theorem raw_succ (c k) : rawRow c (k+1) = stepRow c (rawRow c k) := Function.iterate_succ_apply' ..

theorem raw_semantics (c k : ℕ) : evenPart^[k] (B^c) = B^c*atY (rawRow c k) := by
  induction k with
  | zero => simp [rawRow]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,raw_succ]
    conv_lhs => rw [color_dilate c,mul_assoc,evenPart_pull,expand_atY,Finset.mul_sum,evenPart_sum]
    simp only [stepRow,Polynomial.sum,map_sum,map_mul,F_semantics,
      show ∀ z : ℤ, atY (C z)=K z from fun z => by simp [atY]]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [mul_left_comm,even_scalar,pow_add]

theorem raw_support (c k i : ℕ) (h : c < 2^k*(c-i)) : (rawRow c k).coeff i = 0 := by
  induction k generalizing i with
  | zero => simp at h;omega
  | succ k ih =>
    rw [raw_succ,stepRow,Polynomial.sum,finsetSum_coeff]
    apply Finset.sum_eq_zero; intro b _
    rw [coeff_C_mul,F_coeff]
    by_cases hb : 2*i<c+b
    · rw [entry_support _ _ hb,mul_zero]
    · have hi : i<c := by by_contra! hh; simp [Nat.sub_eq_zero_of_le hh] at h
      have hd : 2*(c-i) ≤ c-b := by omega
      have hl := Nat.mul_le_mul_left (2^k) hd
      rw [pow_succ,mul_assoc] at h
      rw [ih _ (by omega),zero_mul]

theorem mass_ne (c : ℕ) : B^c*Y^c ≠ 0 := by
  apply mul_ne_zero <;> apply pow_ne_zero <;> intro h
  all_goals have hh := congrArg (PowerSeries.coeff 0) h
  all_goals simp [binary] at hh

noncomputable def state (c k : ℕ) : Series := (jump c)^[k] ((1-X₀)^c)
theorem state_succ (c k) : state c (k+1)=jump c (state c k) := Function.iterate_succ_apply' ..

theorem state_semantics (c k : ℕ) : evenPart^[k] (B^c) = B^c*Y^c*state c k := by
  induction k with
  | zero => simp [state,mul_assoc,←mul_pow,Y_inv]
  | succ k ih => rw [Function.iterate_succ_apply',ih,section_mass,state_succ]

theorem state_polynomial {c s : ℕ} (hs : c<2^s) :
    state c s = atY (shift c (rawRow c s)) := by
  let p := rawRow c s
  have he : T^c*shift c p=p := by
    ext i
    by_cases hi : c ≤ i
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [add_comm c d,mul_comm,coeff_mul_X_pow,shift_coeff]
    · simp only [coeff_X_pow_mul',ite_eq_right hi]
      symm; apply raw_support
      exact hs.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  apply mul_left_cancel₀ (mass_ne c)
  rw [← state_semantics, raw_semantics]
  change B^c*atY p = _
  conv_lhs => rw [← he,map_mul,map_pow,show atY T=Y by simp [atY]]
  ring

theorem A_constant_even {c : ℕ} (he : Even c) (p : Poly) : (A c p).coeff 0 = p.coeff 0 := by
  rw [A_coeff,zero_add,Finset.sum_eq_single 0]
  · simp [ (edge_entries c).1,he.neg_one_pow]
  · intro b _ hb
    simp [entry_support (2*c+b) c (by omega)]
  · intro h; simp [notMem_support_iff.mp h]

end BinaryDilation.Basis
