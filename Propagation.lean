module

public import SectionBasis
public import EvenColors

@[expose] public section

namespace BinaryDilation.Basis
open Polynomial
open BinaryPartitionCongruences (entry entry_dvd entry_support ExactPowerTwo add_consecutive_powers)
local notation "T" => (Polynomial.X : Poly)

/-- An integral description of 2^m times the marked lattice coset in the paper. -/
structure Leading (m : ℕ) (p : Poly) : Prop where
  zero : p.coeff 0 = 0
  one : p.eval 1 = 0
  second : ∃ z : ℤ, p.coeff 2 = 2^(m+1)*(1+2*z)
  high : ∀ j, 3 ≤ j → (2:ℤ)^(m+j) ∣ p.coeff j

private theorem recover_linear {p : Poly} {a : ℤ} (hp : p.eval 1 = 0)
    (hd : ∀ i, i ≠ 1 → a ∣ p.coeff i) : ∀ i, a ∣ p.coeff i := by
  intro i
  by_cases hi : i = 1
  · subst i
    by_cases h1 : 1 ∈ p.support
    · have hsum : ∑ i ∈ p.support, p.coeff i = 0 := by simpa [eval_eq_sum, Polynomial.sum] using hp
      have hh := Finset.sum_erase_add _ (fun i => p.coeff i) h1
      have he : a ∣ ∑ i ∈ p.support.erase 1, p.coeff i := by
        apply Finset.dvd_sum
        intro i h
        exact hd _ (Finset.mem_erase.mp h).1
      rw [hsum] at hh
      exact (dvd_neg.mpr he) |> (fun h => by rwa [show -(∑ i ∈ p.support.erase 1, p.coeff i) =
          p.coeff 1 by omega] at h)
    · simp [notMem_support_iff.mp h1]
  · exact hd i hi

theorem leading_common {p : Poly} {m : ℕ} (h : Leading m p) (j : ℕ) :
    (2:ℤ)^(m+1) ∣ p.coeff j := by
  apply recover_linear h.one _ j
  intro i hi
  rcases i with _ | _ | i
  · simp [h.zero]
  · omega
  · by_cases h2 : i=0
    · subst i; obtain ⟨z,hz⟩ := h.second; exact ⟨_, hz⟩
    · exact (pow_dvd_pow _ (show m+1 ≤ m+(i+2) by omega)).trans (h.high _ (by omega))

theorem edge_entries (a : ℕ) :
    entry (2*a) a = (-1:ℤ)^a ∧
    entry (2*a+1) (a+1) = (-1:ℤ)^a*(2*a+1) ∧
    entry (2*a) (a+1) = -(-1:ℤ)^a*2*a^2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hz := entry_support (2*a+1) a (by omega)
    have h1 : entry (2*(a+1)) (a+1) = (-1:ℤ)^(a+1) := by
      change 2*entry (2*a+1) a - entry (2*a) a = _
      rw [hz, ih.1, pow_succ]; ring
    refine ⟨h1, ?_, ?_⟩
    · change 2*entry (2*(a+1)) (a+1) - entry (2*a+1) (a+1) = _
      rw [h1, ih.2.1, pow_succ]; push_cast; ring
    · change 2*entry (2*a+1) (a+1) - entry (2*a) (a+1) = _
      rw [ih.2.1, ih.2.2, pow_succ]; push_cast; ring

theorem propagate {c m : ℕ} {p : Poly} (he : Even c) (h : Leading m p) :
    Leading (m+1) (A c p) := by
  have hweight (i : ℕ) : (2:ℤ) ^ (m+(i-1)) ∣ p.coeff i := by
    by_cases hi : i ≤ 2
    · exact (pow_dvd_pow 2 (by omega)).trans (leading_common h i)
    · exact (pow_dvd_pow 2 (by omega)).trans (h.high _ (by omega))
  refine ⟨A_zero _ _ h.zero, (A_one _ _).trans h.one, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := h.second
    have h2 : 2 ∈ p.support := by
      rw [mem_support_iff, hz]
      exact mul_ne_zero (by positivity) (by omega)
    have ht : ∃ d : ℤ, entry (2*c+2) (2+c) = 2+4*d := by
      obtain ⟨w,hw⟩ := he
      have hneg : (-1:ℤ)^c = 1 := Even.neg_one_pow ⟨w,hw⟩
      have hh := (edge_entries (c+1)).2.2
      rw [show 2*(c+1) = 2*c+2 by omega, show c+1+1=2+c by omega, pow_succ, hneg] at hh
      use 2*(w:ℤ)^2+2*w
      rw [hh,hw]; push_cast; ring
    obtain ⟨d,hd⟩ := ht
    have hdiff : (2:ℤ)^(m+3) ∣
        ∑ i ∈ p.support.erase 2, p.coeff i * entry (2*c+i) (2+c) := by
      apply Finset.dvd_sum
      intro i hi
      have hn := (Finset.mem_erase.mp hi).1
      rcases i with _ | _ | i
      · simp [h.zero]
      · have hh := mul_dvd_mul (leading_common h 1) (entry_dvd (2*c+1) (2+c))
        rw [show 2*(2+c) - (2*c+1+1) = 2 by omega, ← pow_add] at hh
        exact hh
      · exact dvd_mul_of_dvd_left ((pow_dvd_pow 2 (by omega)).trans (h.high (i+2) (by omega))) _
    obtain ⟨w,hw⟩ := hdiff
    rw [A_coeff, ← Finset.sum_erase_add _ _ h2, hw, hz, hd]
    refine ⟨w+z+d+2*z*d, ?_⟩
    ring
  · intro j hj
    rw [A_coeff]
    apply Finset.dvd_sum
    intro i _
    have hh := mul_dvd_mul (hweight i) (entry_dvd (2*c+i) (j+c))
    rw [← pow_add] at hh
    exact (pow_dvd_pow 2 (by omega)).trans hh

theorem leading_residue {p : Poly} {m : ℕ} (h : Leading m p) :
    ∃ q : Poly, p = C ((2:ℤ)^(m+1))*(T^2-T) + C ((2:ℤ)^(m+2))*q := by
  let r := p-C ((2:ℤ)^(m+1))*(T^2-T)
  have hr : r.eval 1 = 0 := by simp [r,h.one]
  have hr' : C ((2:ℤ)^(m+2)) ∣ r := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr (recover_linear hr _)
    intro i hi
    rcases i with _ | _ | i
    · simp [r,h.zero]
    · omega
    · by_cases h0 : i=0
      · subst i; obtain ⟨z,hz⟩ := h.second
        use z
        change p.coeff 2 - (C _ * (T^2-T)).coeff 2 = _
        rw [coeff_C_mul, coeff_sub, coeff_X_pow_self, coeff_X, hz]
        norm_num; ring
      · change (2:ℤ)^(m+2) ∣ p.coeff (i+2) - (C _ * (T^2-T)).coeff (i+2)
        rw [coeff_C_mul, coeff_sub]
        simpa [coeff_X_pow, coeff_X, h0] using
          ((pow_dvd_pow (2:ℤ) (show m+2 ≤ m+(i+2) by omega)).trans (h.high _ (by omega)))
  obtain ⟨q,hq⟩ := hr'
  exact ⟨q, by dsimp [r] at hq; linear_combination hq⟩

/-- The initial row is the single unbounded input to the level propagation. -/
def Seed (c s m : ℕ) : Prop :=
  ∃ p : Poly, Leading m p ∧
    (evenPart^[s+1] (B^c) - evenPart^[s] (B^c)) = B^c*Y^c*atY p

theorem seed_next {c s m : ℕ} (he : Even c) (hs : Seed c s m) : Seed c (s+1) (m+1) := by
  obtain ⟨p,hp,hs⟩ := hs
  refine ⟨A c p, propagate he hp, ?_⟩
  rw [← A_semantics, ← hs, evenPart_sub]
  simp only [Function.iterate_succ_apply']

theorem seed_iterate {c s m : ℕ} (he : Even c) (hs : Seed c s m) (j : ℕ) :
    Seed c (s+j) (m+j) := by
  induction j with
  | zero => exact hs
  | succ j ih => exact seed_next he ih

theorem seed_read {c s m : ℕ} (h : Seed c s m) (n : ℕ) :
    ∃ z : ℤ, count c (2^(s+1)*n) - count c (2^s*n) = 2^(m+1)*(n:ℤ) + 2^(m+2)*z := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq⟩ := leading_residue hp
  obtain ⟨t,ht⟩ := unitParity c
  have hgeom : Y^2-Y = Y^2*PowerSeries.X := by linear_combination Y*Y_inv
  have htwo : atY (C (2:ℤ)) = (2:Series) := by change Polynomial.eval₂ _ _ (C _) = _; rw [eval₂_C, map_ofNat]
  rw [ht, hq] at hs
  simp only [map_add, map_mul, htwo, map_sub, map_pow,
    show atY T = Y by simp [atY], hgeom] at hs
  let z := t*(Y^2*PowerSeries.X) + (1+2*t)*atY q
  have hx : evenPart^[s+1] (B^c) - evenPart^[s] (B^c) =
      (2:Series)^(m+1)*(Y^2*PowerSeries.X) + 2^(m+2)*z := by
    rw [hs]; dsimp [z]; ring
  have hcast (r : ℕ) : (2:Series)^r = PowerSeries.C ((2:ℤ)^r) := by simp
  exact ⟨PowerSeries.coeff n z, by simpa only [count, map_add, map_sub, evenPart_pow, hcast,
    PowerSeries.coeff_C_mul, coeff_kernel] using congrArg (PowerSeries.coeff n) hx⟩

/-- Writing the positive argument as 2^h times an odd q incorporates its valuation. -/
theorem even_single_from_seed {c s m : ℕ} (he : Even c) (hs : Seed c s m)
    (j h q : ℕ) (hq : Odd q) :
    ExactPowerTwo (m+j+h+1)
      (count c (2^(s+j+1)*(2^h*q)) - count c (2^(s+j)*(2^h*q))) := by
  obtain ⟨w,hw⟩ := hq
  obtain ⟨z,hz⟩ := seed_read (seed_iterate he hs (j+h)) q
  have ha : 2^(s+(j+h)+1)*q = 2^(s+j+1)*(2^h*q) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  have hb : 2^(s+(j+h))*q = 2^(s+j)*(2^h*q) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [ha,hb] at hz
  use (w:ℤ)+z
  rw [hz,hw]
  push_cast; ring

theorem even_double_from_seed {c s m : ℕ} (he : Even c) (hs : Seed c s m)
    (j h q : ℕ) (hq : Odd q) :
    ExactPowerTwo (m+j+h+1)
      (count c (2^(s+j+2)*(2^h*q)) - count c (2^(s+j)*(2^h*q))) := by
  have lo := even_single_from_seed he hs j h q hq
  have hi := even_single_from_seed he hs (j+1) h q hq
  rw [show m+(j+1)+h+1 = m+j+h+1+1 by omega] at hi
  convert add_consecutive_powers _ _ _ lo hi using 1; ring_nf

#print axioms propagate
#print axioms even_double_from_seed
end BinaryDilation.Basis
