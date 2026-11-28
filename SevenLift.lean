module

public import Seeds
public import Dilation

@[expose] public section

namespace BinaryDilation.SevenLift
open Polynomial BinaryPartitionCongruences BinaryDilation.Basis
local notation "T" => (Polynomial.X : Poly)
/- The two phases use different coefficient divisibility weights. The scale-seven
seed enters a stable pair of residue classes, supported in degrees 2 through 5
after weighting. The next section raises the exponent by 2 or 3. -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def wt (s : Bool) (i : ℕ) : ℕ :=
  if i ≤ 2 then 0 else (if i = 3 then 2 else i) + (if s then 1 else 0)
def gain (s : Bool) : ℕ := if s then 3 else 2
def mat (i j : ℕ) : ℤ := entry (14+i) (7+j) - entry 15 (7+j)
def bit (i : ℕ) : ℤ := if 2 ≤ i ∧ i ≤ 5 then 1 else 0
def model (s : Bool) (i : ℕ) : ℤ := 2^(wt s i) * bit i

theorem mat_bound (s : Bool) (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    (2:ℤ)^(gain s + wt (!s) j) ∣ 2^(wt s i) * mat i j := by
  by_cases h : 8 ≤ j
  · have dd : (2:ℤ)^(2*j-(i+1)) ∣ mat i j := by
      apply dvd_sub
      · simpa only [show 2*(7+j)-(14+i+1) = 2*j-(i+1) by omega] using entry_dvd (14+i) (7+j)
      · exact (pow_dvd_pow 2 (by omega : 2*j-(i+1) ≤ 2*(7+j)-(15+1))).trans (entry_dvd 15 (7+j))
    have hh := mul_dvd_mul (dvd_refl ((2:ℤ)^wt s i)) dd
    rw [← pow_add] at hh
    apply (pow_dvd_pow 2 ?_).trans hh
    cases s <;> simp [wt,gain] <;> split_ifs <;> omega
  · by_cases big : 14 ≤ i
    · apply dvd_mul_of_dvd_left (pow_dvd_pow 2 ?_)
      cases s <;> simp [wt,gain] <;> split_ifs <;> omega
    · have cert : ∀ s : Bool, ∀ i : Fin 14, ∀ j : Fin 8, 2 ≤ i.val → 2 ≤ j.val →
          (2:ℤ)^(gain s + wt (!s) j) ∣ 2^(wt s i) * mat i j := by decide +kernel
      exact cert s ⟨i,by omega⟩ ⟨j,by omega⟩ hi hj

def image (s : Bool) (j : ℕ) : ℤ := ∑ i ∈ Finset.range 6, model s i * mat i j

theorem model_step (s : Bool) (j : ℕ) (hj : 2 ≤ j) :
    (2:ℤ)^(gain s + wt (!s) j + 1) ∣ image s j - 2^(gain s)*model (!s) j := by
  by_cases h : j < 14
  · have cert : ∀ s : Bool, ∀ j : Fin 14, 2 ≤ j.val →
        (2:ℤ)^(gain s + wt (!s) j + 1) ∣ image s j - 2^(gain s)*model (!s) j := by decide +kernel
    exact cert s ⟨j,h⟩ hj
  · have high (l d : ℕ) (hd : l < d) : entry l d = 0 := by
      induction l using Nat.strong_induction_on generalizing d with
      | ind l ih =>
        match l,d with
        | 0,d => simp [entry,show d ≠ 0 by omega]
        | 1,d => simp [entry,show d ≠ 1 by omega]
        | l+2,d+1 => rw [entry, ih (l+1) (by omega) d (by omega), ih l (by omega) d (by omega)]; simp
    have hz : image s j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      simp [mat,high (14+i) (7+j) (by omega),high 15 (7+j) (by omega)]
    simp [hz,model,bit,show ¬j≤5 by omega]

structure Good (s : Bool) (e : ℕ) (p : Poly) : Prop where
  zero : p.coeff 0 = 0
  one : p.eval 1 = 0
  row : ∀ j, 2 ≤ j → (2:ℤ)^(e + wt s j + 1) ∣ p.coeff j - 2^e*model s j

theorem good_step {s e p} (hp : Good s e p) : Good (!s) (e+gain s) (A 7 p) := by
  refine ⟨A_zero _ _ hp.zero,(A_one _ _).trans hp.one,?_⟩
  intro j hj
  let S := p.support ∪ Finset.range 6
  have extend (f : ℕ → ℤ) : ∑ i ∈ p.support, p.coeff i * f i = ∑ i ∈ S, p.coeff i * f i := by
    apply Finset.sum_subset (Finset.subset_union_left)
    intro i _ hi
    simp [notMem_support_iff.mp hi]
  have mass : ∑ i ∈ S, p.coeff i = 0 := by
    have hu := extend (fun _ => 1)
    simpa [eval_eq_sum,Polynomial.sum,← (by simpa using hu : ∑ i ∈ p.support, p.coeff i = ∑ i ∈ S, p.coeff i)] using hp.one
  have lhs : (A 7 p).coeff j = ∑ i ∈ S, p.coeff i * mat i j := by
    rw [A_coeff,extend]
    simp only [mat,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,zero_mul,sub_zero]
    simp [Nat.add_comm]
  have rhs : image s j = ∑ i ∈ S, model s i * mat i j := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    simp [model,bit,show ¬i≤5 by simp only [Finset.mem_range] at hi; omega]
  have err : (2:ℤ)^(e + gain s + wt (!s) j + 1) ∣
      (A 7 p).coeff j - 2^e*image s j := by
    rw [lhs,rhs,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    by_cases hi : 2 ≤ i
    · obtain ⟨z,hz⟩ := hp.row i hi
      obtain ⟨u,hu⟩ := mat_bound s i j hi hj
      use z*u
      rw [← mul_assoc, ← sub_mul,hz,show e+wt s i+1=e+1+wt s i by omega,pow_add,
        show e+gain s+wt (!s) j+1=e+1+(gain s+wt (!s) j) by omega,pow_add]
      linear_combination (2:ℤ)^(e+1)*z*hu
    · interval_cases i <;> simp [hp.zero,model,bit,mat]
  have hm := mul_dvd_mul (dvd_refl ((2:ℤ)^e)) (model_step s j hj)
  rw [← pow_add,show e+(gain s+wt (!s) j+1)=e+gain s+wt (!s) j+1 by omega] at hm
  convert dvd_add err hm using 1; ring

def seedList : List ℤ :=
  let step := BinaryPartitionCongruences.extract (BinaryPartitionCongruences.rows 56) 7
  let lo := step^[6] [1]
  (Numerator.plus (step (step lo)) (Numerator.scale (-1) lo)).drop 7

noncomputable def delta (l : ℕ) := evenPart^[l+2] (B^7) - evenPart^[l] (B^7)
def State (l e : ℕ) (s : Bool) := ∃ p, Good s e p ∧ delta l = B^7 * Y^7 * atY p

theorem start : State 6 12 false := by
  let p := seedList
  have chk : p.length ≤ 50 ∧ entryAt p 0 = 0 ∧ p.sum = 0 ∧
      ((List.range p.length).all (fun j => decide (2 ≤ j →
      (2:ℤ)^(12 + wt false j + 1) ∣ entryAt p j - 2^12*model false j))) = true ∧
      (Numerator.plus (Numerator.row 7 8)
        (Numerator.plus (Numerator.scale (-1) (Numerator.linearPow (-1) 14 (Numerator.row 7 6)))
        (Numerator.scale (-1) (clearAt 49 p)))).all (· == 0) = true := by decide +kernel
  obtain ⟨hlen,h0,h1,hcoef,hid⟩ := chk
  refine ⟨asPoly p,⟨by simpa [coeff_asPoly,entryAt] using h0,(asPoly_one p).trans h1,?_⟩,?_⟩
  · intro j hj
    by_cases h : j < p.length
    · exact (coeff_asPoly p j) ▸ (of_decide_eq_true (List.all_eq_true.mp hcoef j (List.mem_range.mpr h)) hj)
    · have hh : 6 ≤ p.length := by decide +kernel
      simp [coeff_asPoly,List.getElem?_eq_none (by omega : p.length ≤ j),model,bit,show ¬ j≤5 by omega]
  · have hz := eval_zero_of_all _ hid
    simp only [Numerator.eval_plus,Numerator.eval_scale,Numerator.eval_linearPow,map_neg,map_one,
      neg_one_mul,← sub_eq_add_neg] at hz
    have eq : Numerator.eval (Numerator.row 7 8) =
        (1-PowerSeries.X)^14 * Numerator.eval (Numerator.row 7 6) + Numerator.eval (clearAt 49 p) := by
      linear_combination hz
    have hu : Y^14*(1-PowerSeries.X)^14=1 := by rw [← mul_pow,Y_inv,one_pow]
    have hc := clear_sound 49 p hlen
    unfold delta
    rw [Numerator.section_row,Numerator.section_row]
    norm_num1
    rw [eq]
    linear_combination B^7 * Y^42 * Numerator.eval (Numerator.row 7 6) * hu + B^7 * Y^7 * hc

theorem advance {l e s} (h : State l e s) : State (l+1) (e+gain s) (!s) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨A 7 p, good_step hp,?_⟩
  rw [← A_semantics,← he]
  simp only [delta,evenPart_sub,Function.iterate_succ_apply']


theorem read_state {l m s} (h : State l (m+1) s) (n : ℕ) :
    ∃ z : ℤ, count 7 (2^(l+2)*n) - count 7 (2^l*n) = 2^(m+1)*(n:ℤ) + 2^(m+2)*z := by
  obtain ⟨p,hp,hs⟩ := h
  unfold delta at hs
  have lead : Leading m p := by
    refine ⟨hp.zero,hp.one,?_,?_⟩
    · obtain ⟨z,hz⟩ := hp.row 2 (by decide)
      simp [model,wt,bit] at hz
      use z
      linear_combination hz
    · intro j hj
      have small : m+j ≤ m+1+wt s j := by cases s <;> simp [wt] <;> split_ifs <;> omega
      have h1 := ((pow_dvd_pow (2:ℤ) (by omega : m+j ≤ m+1+wt s j+1)).trans (hp.row j (by omega)))
      have h2 : (2:ℤ)^(m+j) ∣ 2^(m+1)*model s j := by
        rw [model,← mul_assoc,← pow_add]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ small) _
      simpa using dvd_add h1 h2
  obtain ⟨q,hq⟩ := leading_residue lead
  obtain ⟨t,ht⟩ := unitParity 7
  have hgeom : Y^2-Y = Y^2*PowerSeries.X := by linear_combination Y*Y_inv
  have htwo : atY (C (2:ℤ)) = (2:Series) := by change Polynomial.eval₂ _ _ (C _) = _; rw [eval₂_C, map_ofNat]
  rw [ht, hq] at hs
  simp only [map_add, map_mul, htwo, map_sub, map_pow,
    show atY T = Y by simp [atY], hgeom] at hs
  let z := t*(Y^2*PowerSeries.X) + (1+2*t)*atY q
  have hx : evenPart^[l+2] (B^7) - evenPart^[l] (B^7) =
      (2:Series)^(m+1)*(Y^2*PowerSeries.X) + 2^(m+2)*z := by
    rw [hs]; dsimp [z]; ring
  have hcast (r : ℕ) : (2:Series)^r = PowerSeries.C ((2:ℤ)^r) := by simp
  exact ⟨PowerSeries.coeff n z, by simpa only [count, map_add, map_sub, evenPart_pow, hcast,
    PowerSeries.coeff_C_mul, coeff_kernel] using congrArg (PowerSeries.coeff n) hx⟩


theorem exact_state {l m s} (h : State l (m+1) s) {n : ℕ} (hn : Odd n) :
    HasOrder (m+1) (count 7 (2^(l+2)*n) - count 7 (2^l*n)) := by
  obtain ⟨z,hz⟩ := read_state h n
  obtain ⟨u,hu⟩ := hn
  have hn' : (n:ℤ) = 2*(u:ℤ)+1 := by exact_mod_cast hu
  rw [hz,hn',show m+2=m+1+1 by omega,pow_succ (2:ℤ) (m+1)]
  have pos : (0:ℤ)<2^(m+1) := by positivity
  constructor
  · exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rintro ⟨v,hv⟩
    have hh : (2:ℤ)^(m+1)*(2*(u:ℤ)+1+2*z) = 2^(m+1)*(2*v) := by linear_combination hv
    have := mul_left_cancel₀ (ne_of_gt pos) hh
    omega

theorem odd_states (r : ℕ) : State (6+2*r) (12+5*r) false := by
  induction r with
  | zero => simpa using start
  | succ r ih =>
    have h := advance (advance ih)
    convert h using 1 <;> simp [gain]; omega

def exponent (k : ℕ) := (5*k-11)/2
noncomputable def difference (k n : ℕ) := count 7 (2^(k+1)*n) - count 7 (2^(k-1)*n)

theorem seven_all {k n : ℕ} (hk : 5 ≤ k) (hn : Odd n) :
    HasOrder (exponent k) (difference k n) := by
  by_cases h5 : k=5
  · subst k; exact (seven_odd n hn).1
  by_cases h6 : k=6
  · subst k; exact (seven_odd n hn).2.1
  let r := (k-7)/2
  have h := odd_states r
  unfold exponent difference
  by_cases ho : k = 7+2*r
  · have hh : State (6+2*r) ((11+5*r)+1) false := by convert h using 1; omega
    rw [show k+1=(6+2*r)+2 by omega, show k-1=6+2*r by omega, show (5*k-11)/2=(11+5*r)+1 by omega]
    exact exact_state hh hn
  · have hh : State (7+2*r) ((13+5*r)+1) true := by
      convert advance h using 1 <;> first | rfl | (simp only [gain, Bool.false_eq_true,ite_false]; omega) | omega
    have he : k = 8+2*r := by dsimp [r] at *; omega
    rw [show k+1=(7+2*r)+2 by omega, show k-1=7+2*r by omega, show (5*k-11)/2=(13+5*r)+1 by omega]
    exact exact_state hh hn

theorem seven_gain_five {k n : ℕ} (hk : 5 ≤ k) (hn : Odd n) :
    HasOrder (exponent k) (difference k n) ∧ HasOrder (exponent k + 5) (difference (k+2) n) := by
  refine ⟨seven_all hk hn,?_⟩
  rw [show exponent k+5=exponent (k+2) by unfold exponent; omega]
  exact seven_all (by omega) hn

theorem shift_argument (k t q : ℕ) (hk : 1 ≤ k) :
    difference k (2^t*q) = difference (k+t) q := by
  unfold difference
  rw [←mul_assoc,←pow_add,←mul_assoc,←pow_add]
  rw [show k+1+t=k+t+1 by omega,show k-1+t=k+t-1 by omega]

/-- The five-factor gain for every positive argument, including even arguments. -/
theorem seven_gain_positive {k n : ℕ} (hk : 5 ≤ k) (hn : 0 < n) :
    ∃ e, HasOrder e (difference k n) ∧ HasOrder (e+5) (difference (k+2) n) := by
  obtain ⟨t,q,hq,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
  rw [shift_argument k t q (by omega),shift_argument (k+2) t q (by omega),
    show k+2+t=k+t+2 by omega]
  exact ⟨exponent (k+t),seven_gain_five (by omega) hq⟩

/-- Theorem 2 in the paper, including all even positive arguments. -/
theorem seven_valuation {k n : ℕ} (hk : 5 ≤ k) (hn : 0 < n) :
    padicValInt 2 (difference k n) = exponent (k + padicValInt 2 n) := by
  obtain ⟨h,q,hq,hnq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hv : padicValInt 2 n = h := by
    apply valuation_of_exact
    obtain ⟨t,ht⟩ := hq
    refine ⟨(t:ℤ), ?_⟩
    rw [hnq, ht]
    push_cast
    ring
  rw [hv, hnq, shift_argument k h q (by omega)]
  obtain ⟨low,high⟩ := seven_all (show 5 ≤ k+h by omega) hq
  have hl := (padicValInt_dvd_iff (p:=2) _ _).mp low
  have hh := mt (padicValInt_dvd_iff (p:=2) _ _).mpr high
  have nz : difference (k+h) q ≠ 0 := by intro hz; exact high (hz ▸ dvd_zero _)
  omega

#print axioms seven_valuation
#print axioms seven_all
#print axioms seven_gain_positive
#print axioms seven_gain_five
end
end BinaryDilation.SevenLift
