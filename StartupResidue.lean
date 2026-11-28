module
public import StartupFilter
@[expose] public section
namespace BinaryDilation.Basis
open Polynomial BinaryPartitionCongruences
local notation "T" => (Polynomial.X : Poly)
local notation "X₀" => (PowerSeries.X : Series)
local notation "K" => (PowerSeries.C (R:=ℤ))

noncomputable def principal (c v : ℕ) : Poly :=
  ∑ a ∈ Finset.range (width c), C (qterm c v a)*(F (a-1)-F a)

theorem principal_semantics (c v : ℕ) :
    atY (principal c v) = force c v (1-X₀) - force c v 1 := by
  have h₁ := force_monomial c v 1
  have h₀ := force_monomial c v 0
  simp only [pow_one] at h₁
  simp only [pow_zero,mul_one] at h₀
  rw [h₁,h₀,← Finset.sum_sub_distrib]
  simp only [principal,map_sum,map_mul,map_sub,F_semantics]
  apply Finset.sum_congr rfl
  intro a _
  cases a with
  | zero => simp [qterm,atY]
  | succ a =>
    rw [show Y^(a+1)*(1-X₀) = Y^a by rw [pow_succ,mul_assoc,Y_inv,mul_one]]
    simp [atY,mul_sub]

theorem principal_coeff (c v j : ℕ) : (principal c v).coeff j =
    ∑ a ∈ Finset.range (width c), qterm c v a * (entry (a-1) j - entry a j) := by
  simp [principal,F_coeff]

theorem principal_small (c v j : ℕ) (hj : j ≤ 3) : (principal c v).coeff j =
    ∑ a ∈ Finset.range 8, qterm c v a * (entry (a-1) j - entry a j) := by
  rw [principal_coeff]; symm
  apply Finset.sum_subset (Finset.range_mono (by unfold width;omega))
  intro a _ h
  simp only [Finset.mem_range] at h
  simp [entry_support (a-1) j (by omega), entry_support a j (by omega)]

theorem qterm_numeric {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (w b : ℕ) (hb : Odd b) :
    (2:ℤ)^((2^w*b)-w-1) ∣ qterm c v (2^w*b) := by
  have hbpos : 0<b := by obtain ⟨t,ht⟩ := hb;omega
  have ha : 0<2^w*b := by positivity
  obtain ⟨q,hq,hd⟩ := normalized_binomial hc hv (a:=2^w*b) rfl hb
  have hspec := (qterm_spec hc hv ha).1
  have he : qterm c v (2^w*b) = (-1:ℤ)^(2^w*b)*q := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^(v+1)≠0)
    rw [hspec,show (-2:ℤ)=(-1)*2 by decide,mul_pow,mul_assoc]
    rw [show (2:ℤ)^(2^w*b)*((c.choose (2^w*b):ℕ):ℤ) = 2^(v+1)*q by exact_mod_cast hq]
    ring
  rw [he]; exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _

theorem principal_low {c v u : ℕ} (hc : 0<c) (he : Even c) (hu : Odd u) (h : c=2^v*u) :
    4 ∣ (principal c v).coeff 2 - 2 ∧ 8 ∣ (principal c v).coeff 3 := by
  have hv : 2^v ∣ c := ⟨u,h⟩
  have h₂ : Odd (qterm c v 2) := by
    rw [qterm_two h hc]
    exact (show Odd (u:ℤ) by exact_mod_cast hu).mul (by
      obtain ⟨z,hz⟩ := he
      use (z:ℤ)-1; rw [hz]; push_cast;ring)
  have hq := lowDegreeResidues _ _ _ _ _ _ h₂
    (qterm_numeric hc hv 0 3 (by decide)) (qterm_numeric hc hv 2 1 (by decide))
    (qterm_numeric hc hv 0 5 (by decide)) (qterm_numeric hc hv 1 3 (by decide))
    (qterm_numeric hc hv 0 7 (by decide))
  rw [principal_small c v 2 (by decide),principal_small c v 3 (by decide)]
  norm_num [Finset.sum_range_succ, entry] at *
  constructor <;> obtain ⟨a,ha⟩ := hq.1 <;> obtain ⟨b,hb⟩ := hq.2
  · exact ⟨a, by linear_combination ha⟩
  · exact ⟨b, by linear_combination hb⟩

theorem principal_high {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (j : ℕ) (hj : 4 ≤ j) :
    (2:ℤ)^j ∣ (principal c v).coeff j := by
  rw [principal_coeff]; apply Finset.dvd_sum; intro a _
  by_cases h : a=0
  · simp [h,qterm]
  obtain ⟨w,hw,hd⟩ := (qterm_spec hc hv (Nat.pos_of_ne_zero h)).2
  rw [mul_sub]
  apply dvd_sub
  · by_cases hs : a ≤ 2*j+1
    · have hh := mul_dvd_mul hd (entry_dvd (a-1) j)
      rw [← pow_add] at hh
      have := high_shifted_weight j a w hj hs hw
      exact (pow_dvd_pow _ (by omega)).trans hh
    · simp [entry_support (a-1) j (by omega)]
  · by_cases hs : a ≤ 2*j
    · have hh := mul_dvd_mul hd (entry_dvd a j)
      rw [← pow_add] at hh
      have := high_unshifted_weight j a w hj hs hw
      exact (pow_dvd_pow _ (by omega)).trans hh
    · simp [entry_support a j (by omega)]
end BinaryDilation.Basis
