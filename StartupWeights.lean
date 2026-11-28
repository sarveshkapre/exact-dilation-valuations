module
public import StartupSeries
@[expose] public section
namespace BinaryDilation.Basis
open Polynomial BinaryPartitionCongruences
local notation "T" => (Polynomial.X : Poly)
local notation "X₀" => (PowerSeries.X : Series)
local notation "I₀" => (1-X₀)
local notation "K" => (PowerSeries.C (R:=ℤ))

def qterm (c v a : ℕ) : ℤ :=
  if a=0 then 0 else (-2)^a*(c.choose a:ℤ) / 2^(v+1)

theorem qterm_spec {c v a : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (ha : 0<a) :
    2^(v+1)*qterm c v a = (-2:ℤ)^a*c.choose a ∧
    ∃ w : ℕ, 2^w ≤ a ∧ (2:ℤ)^(a-w-1) ∣ qterm c v a := by
  obtain ⟨w,b,hb,he⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  obtain ⟨q,hq,hdiv⟩ := normalized_binomial hc hv he hb
  have hz : (-2:ℤ)^a*c.choose a = ((-1:ℤ)^a * q)*2^(v+1) := by
    have ht : (2:ℤ)^a*c.choose a = 2^(v+1)*q := by exact_mod_cast hq
    rw [show (-2:ℤ)=(-1)*2 by norm_num,mul_pow,mul_assoc,ht]; ring
  have hq' : qterm c v a = (-1:ℤ)^a*q := by
    simp [qterm,ha.ne',hz,Int.mul_ediv_cancel _ (by positivity : (2:ℤ)^(v+1)≠0)]
  rw [hq',hz]
  refine ⟨by ring, w, ?_, dvd_mul_of_dvd_right (by exact_mod_cast hdiv) _⟩
  rw [he]; apply Nat.le_mul_of_pos_right
  obtain ⟨z,h⟩ := hb; omega

theorem qterm_two {c v u : ℕ} (h : c=2^v*u) (hc : 0<c) :
    qterm c v 2 = (u:ℤ)*((c:ℤ)-1) := by
  have he := (qterm_spec hc (show 2^v ∣ c from ⟨u,h⟩) (a:=2) (by decide)).1
  have hb : (c.choose 2:ℤ)*2 = (c:ℤ)*((c:ℤ)-1) := by
    cases c with
    | zero => omega
    | succ t =>
      have hh := Nat.add_one_mul_choose_eq t 1
      simp at hh
      rw [show ((t.succ:ℕ):ℤ)-1=(t:ℤ) by push_cast;ring]
      exact_mod_cast (by simpa [mul_comm] using hh.symm : (t+1).choose 2*2=(t+1)*t)
  have hcast : (c:ℤ)=2^v*(u:ℤ) := by exact_mod_cast h
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^(v+1)≠0)
  rw [he,pow_succ]
  linear_combination 2*hb + 2*((c:ℤ)-1)*hcast

def width (c : ℕ) := c+8
noncomputable def Q (c v : ℕ) : Poly :=
  ∑ a ∈ Finset.range (width c), C (qterm c v a)*T^a

theorem Q_spec {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (he : Even c) :
    (2*T-1)^c = 1+C ((2:ℤ)^(v+1))*Q c v := by
  have hx : 2*T-1 = -((-2:Poly)*T+1) := by ring
  rw [hx,he.neg_pow,add_pow]
  ext a
  simp only [one_pow,mul_one,mul_pow,Q,Finset.mul_sum,finsetSum_coeff,coeff_add,
    coeff_C_mul, coeff_one]
  have hbin (i : ℕ) :
      (((-2:Poly)^i*T^i)*(c.choose i:ℕ)).coeff a =
        if i=a then (-2:ℤ)^i*c.choose i else 0 := by
    rw [show (-2:Poly)^i*T^i*(c.choose i:ℕ)= C ((-2:ℤ)^i*c.choose i)*T^i by simp; ring,
      coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp_all
  simp only [hbin, Finset.sum_ite_eq',Finset.mem_range,coeff_X_pow]
  classical
  by_cases h0 : a=0
  · subst a; simp [width,qterm]
  · have hh := (qterm_spec hc hv (Nat.pos_of_ne_zero h0)).1
    by_cases ha : a≤c
    · simp [show a<c+1 by omega,show a<width c by unfold width;omega,h0,hh]
    · have hz := Nat.choose_eq_zero_of_lt (by omega : c<a)
      simp [show ¬a<c+1 by omega,h0,qterm,hz]

noncomputable def jump (c : ℕ) (f : Series) := evenPart ((2*Y-1)^c*f)

theorem section_mass (c : ℕ) (f : Series) :
    evenPart (B^c*Y^c*f) = B^c*Y^c*jump c f := by
  have he : Y^2 = expand₂ Y*(2*Y-1) := by
    calc
      Y^2 = (expand₂ Y*(1+X₀))*Y := by rw [← Y_split,pow_two]
      _ = _ := by linear_combination -(expand₂ Y)*Y_inv
  have hm : B*Y=expand₂ (B*Y)*(2*Y-1) := by
    conv_lhs => rw [B_dilate]
    rw [map_mul]; linear_combination (expand₂ B)*he
  have hmc : B^c*Y^c = expand₂ (B^c*Y^c)*(2*Y-1)^c := by
    simpa only [mul_pow,map_mul,map_pow] using congrArg (·^c) hm
  conv_lhs => rw [hmc, mul_assoc, evenPart_pull]
  rfl

theorem jump_y (c : ℕ) (p : Poly) : jump c (atY p) = atY (A c p) := by
  have hne : B^c*Y^c ≠ 0 := by
    apply mul_ne_zero <;> apply pow_ne_zero <;> intro h
    all_goals have h' := congrArg (PowerSeries.coeff 0) h
    all_goals simp [binary] at h'
  exact mul_left_cancel₀ hne ((section_mass c _).symm.trans (A_semantics c p))
end BinaryDilation.Basis
