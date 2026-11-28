module
public import StartupWeights
@[expose] public section
namespace BinaryDilation.Basis
open Polynomial BinaryPartitionCongruences
local notation "T" => (Polynomial.X : Poly)
local notation "X₀" => (PowerSeries.X : Series)
local notation "I₀" => (1-X₀)
local notation "K" => (PowerSeries.C (R:=ℤ))

noncomputable def force (c v : ℕ) (f : Series) := evenPart (atY (Q c v)*f)

theorem force_monomial (c v b : ℕ) :
    force c v (I₀^b) = ∑ a ∈ Finset.range (width c),
      K (qterm c v a) * evenPart (Y^a*I₀^b) := by
  simp only [force,Q,map_sum,map_mul,map_pow,Finset.sum_mul,evenPart_sum,
    show atY T=Y by simp [atY], show ∀ z : ℤ, atY (C z)=K z from fun z => by simp [atY],
    mul_assoc,even_scalar]

theorem bound_force_monomial {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (b : ℕ) :
    Bound 0 (force c v (I₀^b)) := by
  rw [force_monomial]
  apply bound_sum; intro a _
  rw [cancel_YI]
  split_ifs with hb
  · rw [← F_semantics, ← show atY (C (qterm c v a)) = K (qterm c v a) by simp [atY], ← map_mul]
    apply bound_y
    intro j hj
    rw [coeff_C_mul,F_coeff,Nat.add_zero]
    by_cases ha : a=0
    · simp [ha,qterm]
    obtain ⟨w,hw,hd⟩ := (qterm_spec hc hv (Nat.pos_of_ne_zero ha)).2
    have hh := mul_dvd_mul hd (entry_dvd (a-b) j)
    rw [← pow_add] at hh
    apply (pow_dvd_pow _ ?_).trans hh
    have := laurent_weight j a (a-b) w hj (by omega) hw
    omega
  · apply bound_scale
    have he := thin_spec ((1-T)^(b-a))
    have hh := bound_poly 0 (thin ((1-T)^(b-a)))
    rw [he] at hh; simpa using hh

theorem bound_force {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (u : Poly) :
    Bound 0 (force c v (u : Series)) := by
  let t := u.comp (1-T)
  have hu : (u : Series) = ∑ i ∈ t.support, K (t.coeff i)*I₀^i := by
    change _ = t.sum (fun i a => K a*I₀^i)
    rw [← eval₂_eq_sum, show t=u.comp (1-T) from rfl,eval₂_comp]
    simpa using (eval₂_C_X_eq_coe (φ:=u)).symm
  rw [hu]
  simp only [force,Finset.mul_sum,evenPart_sum]
  apply bound_sum
  intro i _
  rw [mul_left_comm,even_scalar]
  exact bound_scale _ (bound_force_monomial hc hv i)

theorem jump_decomp {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (he : Even c) (f : Series) :
    jump c f = evenPart f + K ((2:ℤ)^(v+1))*force c v f := by
  have h := congrArg atY (Q_spec hc hv he)
  simp only [map_pow,map_sub,map_add,map_one,map_mul,map_ofNat,show atY T=Y by simp [atY]] at h
  rw [show (2:Series)^(v+1)=K ((2:ℤ)^(v+1)) by simp] at h
  simp only [jump,h,add_mul,one_mul,mul_assoc,evenPart_add,even_scalar,force]

theorem bound_doubled {v f} (h : Bound 0 f) : Bound 1 (K ((2:ℤ)^(v+1))*f) := by
  obtain ⟨u,p,rfl,hp⟩ := h
  let a : ℤ := 2^(v+1)
  refine ⟨C a*u,C a*p,?_,?_⟩
  · simp only [Polynomial.coe_mul,Polynomial.coe_C,map_mul,show ∀ z : ℤ, atY (C z)=K z from fun z => by simp [atY],mul_add,a]
  · intro j hj
    rw [coeff_C_mul]
    have hh := mul_dvd_mul (dvd_refl a) (hp j hj)
    dsimp [a] at hh; rw [← pow_add] at hh
    exact (pow_dvd_pow _ (by omega)).trans hh

theorem bound_jump {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (he : Even c) {f} (hf : Bound 0 f) :
    Bound 1 (jump c f) := by
  obtain ⟨u,p,rfl,hp⟩ := hf
  rw [show jump c ((u : Series)+atY p)=jump c u+jump c (atY p) by simp [jump,mul_add],
    jump_decomp hc hv he, ← thin_spec,jump_y]
  apply bound_add (bound_add (bound_poly _ _) (bound_doubled (bound_force hc hv u)))
  apply bound_y; intro j hj
  rw [A_coeff]
  apply Finset.dvd_sum; intro i _
  have hi : (2:ℤ)^(i-1) ∣ p.coeff i := by
    by_cases h : 2 ≤ i
    · exact hp i h
    · simp [show i-1=0 by omega]
  have hh := mul_dvd_mul hi (entry_dvd (2*c+i) (j+c))
  rw [← pow_add] at hh
  exact (pow_dvd_pow _ (by omega)).trans hh

theorem bound_weaken {f} (hf : Bound 1 f) : Bound 0 f := by
  obtain ⟨u,p,h,hp⟩ := hf
  exact ⟨u,p,h,fun j hj => (pow_dvd_pow _ (by omega)).trans (hp j hj)⟩

end BinaryDilation.Basis
