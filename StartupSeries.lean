module
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Propagation
public import StartArithmetic
@[expose] public section
namespace BinaryDilation.Basis
open Polynomial
open BinaryPartitionCongruences
local notation "T" => (Polynomial.X : Poly)
local notation "X₀" => (PowerSeries.X : Series)
local notation "I₀" => (1-X₀)
local notation "K" => (PowerSeries.C (R:=ℤ))

theorem atY_inj : Function.Injective atY := by
  apply (injective_iff_map_eq_zero atY).2
  intro p
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro hp
    by_contra hn
    have he : p.eval 1 = 0 := by
      have heval : (PowerSeries.constantCoeff (R:=ℤ)).comp atY = evalRingHom (1:ℤ) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [atY]
        · simp [atY, ← PowerSeries.coeff_zero_eq_constantCoeff]
      change evalRingHom (1:ℤ) p = 0
      rw [← heval, RingHom.comp_apply, hp, map_zero]
    obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr he)
    have hq0 : q ≠ 0 := by intro h; simp [hq,h] at hn
    have hdeg := natDegree_mul (X_sub_C_ne_zero (1:ℤ)) hq0
    rw [← hq, natDegree_X_sub_C, hd] at hdeg
    have hY : Y - 1 ≠ 0 := by
      intro h
      have hh := congrArg (PowerSeries.coeff 1) h
      norm_num [PowerSeries.coeff_one] at hh
    rw [hq, map_mul] at hp
    have he' : atY (T-C 1) = Y-1 := by simp [atY]
    rw [he'] at hp
    exact hq0 (ih q.natDegree (by omega) q rfl ((mul_eq_zero.mp hp).resolve_left hY))

theorem even_scalar (a : ℤ) (f : Series) : evenPart (K a*f) = K a * evenPart f := by
  simpa only [PowerSeries.expand_C] using evenPart_pull (K a) f

noncomputable def thin (u : Poly) : Poly :=
  u.sum fun i a => if 2 ∣ i then monomial (i/2) a else 0

theorem thin_spec (u : Poly) : (↑(thin u) : Series) = evenPart (u : Series) := by
  ext n
  simp only [Polynomial.coeff_coe, coeff_evenPart, thin, Polynomial.sum, finsetSum_coeff]
  classical
  calc
    _ = ∑ i ∈ u.support, if i=2*n then u.coeff i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 2 ∣ i
      · rw [ite_eq_left hi, coeff_monomial, Finsupp.single_apply]; split_ifs <;> omega
      · simp [hi, show i≠2*n by intro hh; subst i; simp at hi]
    _ = _ := by simp [mem_support_iff]; aesop

theorem cancel_YI (a b : ℕ) : Y^a * I₀^b =
    if b ≤ a then Y^(a-b) else I₀^(b-a) := by
  split_ifs with h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, Nat.add_sub_cancel_left]
    calc _ = (Y*I₀)^b*Y^d := by rw [mul_pow]; ring
         _ = _ := by simp [Y_inv]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ b)
    rw [pow_add, Nat.add_sub_cancel_left, ← mul_assoc, ← mul_pow, Y_inv, one_pow, one_mul]

/-- An ordinary polynomial in x carries no positive Laurent degrees in y. -/
def Bound (r : ℕ) (f : Series) : Prop :=
  ∃ (u p : Poly), f = (u : Series) + atY p ∧
    ∀ j, 2 ≤ j → (2:ℤ)^(j-1+r) ∣ p.coeff j

theorem bound_poly (r : ℕ) (u : Poly) : Bound r (u : Series) :=
  ⟨u,0,by simp,by simp⟩

theorem bound_y {r : ℕ} {p : Poly} (h : ∀ j, 2 ≤ j → (2:ℤ)^(j-1+r) ∣ p.coeff j) :
    Bound r (atY p) := ⟨0,p,by simp,h⟩

theorem bound_add {r f g} (hf : Bound r f) (hg : Bound r g) : Bound r (f+g) := by
  obtain ⟨u,p,rfl,hp⟩ := hf; obtain ⟨w,q,rfl,hq⟩ := hg
  exact ⟨u+w,p+q, by simp; ring, fun j hj => by rw [coeff_add]; exact dvd_add (hp _ hj) (hq _ hj)⟩

theorem bound_sub {r f g} (hf : Bound r f) (hg : Bound r g) : Bound r (f-g) := by
  obtain ⟨u,p,rfl,hp⟩ := hf; obtain ⟨w,q,rfl,hq⟩ := hg
  exact ⟨u-w,p-q, by simp; ring, fun j hj => by rw [coeff_sub]; exact dvd_sub (hp _ hj) (hq _ hj)⟩

theorem bound_scale {r f} (a : ℤ) (hf : Bound r f) : Bound r (K a*f) := by
  obtain ⟨u,p,rfl,hp⟩ := hf
  exact ⟨C a*u,C a*p,by simp only [Polynomial.coe_mul, Polynomial.coe_C, map_mul, show atY (C a)=K a by simp [atY], mul_add],fun j hj => by simp [dvd_mul_of_dvd_right (hp _ hj)]⟩

theorem bound_sum {ι} {r} (s : Finset ι) (f : ι → Series) (h : ∀ i ∈ s, Bound r (f i)) :
    Bound r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_poly r 0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact bound_add (h _ (by simp)) (ih (by aesop))

theorem expand_atY (p : Poly) : atY p = ∑ i ∈ p.support, K (p.coeff i)*Y^i := by
  change eval₂ PowerSeries.C Y p = _
  rw [eval₂_eq_sum, Polynomial.sum]

/-- A Laurent polynomial with two expressions has unique coefficients in positive degrees. -/
theorem positive_coeff {p q u : Poly} (h : atY p = (u : Series)+atY q) {j : ℕ} (hj : 0<j) :
    p.coeff j = q.coeff j := by
  let d := u.natDegree
  let lift := ∑ i ∈ u.support, C (u.coeff i)*T^(d-i)*(T-1)^i
  have hdeg : lift.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := le_natDegree_of_mem_supp i hi
    dsimp [d] at *
    calc
      _ ≤ (C (u.coeff i)*T^(u.natDegree-i)).natDegree + ((T-1)^i).natDegree := natDegree_mul_le
      _ ≤ (u.natDegree-i) + i := Nat.add_le_add (by grw [natDegree_C_mul_le]; simp)
        (by simp [show (T-1).natDegree=1 from natDegree_X_sub_C 1])
      _ = _ := by omega
  have hX : Y*X₀ = Y-1 := by linear_combination -Y_inv
  have hl : atY lift = Y^d * (u : Series) := by
    conv_rhs => rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← sum_C_mul_X_pow_eq u, Polynomial.sum, map_sum]
    simp only [lift, map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, Finset.mul_sum,
      show atY T=Y by simp [atY], show ∀ a : ℤ, atY (C a)=K a from fun a => by simp [atY]]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ d := le_natDegree_of_mem_supp _ hi
    rw [← hX, mul_pow]
    have he := pow_add Y (d-i) i
    rw [Nat.sub_add_cancel hi'] at he
    linear_combination -(K (u.coeff i)*X₀^i)*he
  have he : T^d*(p-q) = lift := atY_inj (by rw [map_mul,map_pow,map_sub,h,hl,show atY T=Y by simp [atY]]; ring)
  have hc := congrArg (fun z : Poly => z.coeff (j+d)) he
  rw [mul_comm, coeff_mul_X_pow, coeff_sub, coeff_eq_zero_of_natDegree_lt (p:=lift) (by omega)] at hc
  omega
end BinaryDilation.Basis
