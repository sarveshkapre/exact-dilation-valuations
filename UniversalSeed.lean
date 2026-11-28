module
public import StartupRows
@[expose] public section
namespace BinaryDilation.Basis
open Polynomial BinaryPartitionCongruences
local notation "T" => (Polynomial.X : Poly)
local notation "X₀" => (PowerSeries.X : Series)
local notation "K" => (PowerSeries.C (R:=ℤ))

noncomputable def base (c k : ℕ) := evenPart^[k] ((1-X₀)^c)
noncomputable def correction (c v : ℕ) : ℕ → Series
  | 0 => 0
  | k+1 => jump c (correction c v k) + force c v (base c k)

theorem base_polynomial (c k : ℕ) : ∃ u : Poly, base c k = (u : Series) := by
  induction k with
  | zero => exact ⟨(1-T)^c,by simp [base]⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨thin u, by rw [base,Function.iterate_succ_apply']; change evenPart (base c k)=_
                      rw [hu,thin_spec]⟩

theorem correction_bound {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (he : Even c) (k : ℕ) :
    Bound 0 (correction c v k) := by
  induction k with
  | zero => simpa [correction] using bound_poly 0 0
  | succ k ih =>
    obtain ⟨u,hu⟩ := base_polynomial c k
    rw [correction,hu]
    exact bound_add (bound_weaken (bound_jump hc hv he ih)) (bound_force hc hv u)

theorem state_base {c v : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (he : Even c) (k : ℕ) :
    state c k = base c k + K ((2:ℤ)^(v+1))*correction c v k := by
  induction k with
  | zero => simp [state,base,correction]
  | succ k ih =>
    rw [state_succ,ih,correction]
    have hadd (f g : Series) : jump c (f+g)=jump c f+jump c g := by simp [jump,mul_add]
    have hmul (a : ℤ) (f : Series) : jump c (K a*f)=K a*jump c f := by
      simp only [jump,mul_left_comm ((2*Y-1)^c) (K a),even_scalar]
    rw [hadd,hmul,jump_decomp hc hv he]
    rw [show base c (k+1)=evenPart (base c k) from Function.iterate_succ_apply' ..]
    ring

theorem base_coeff {c : ℕ} (he : Even c) (k n : ℕ) :
    PowerSeries.coeff n (base c k) = (-1:ℤ)^(c-2^k*n)*(c.choose (2^k*n):ℤ) := by
  rw [base,evenPart_pow]
  have hs : (1-X₀)^c = ((↑((T+C (-1))^c : Poly)) : Series) := by
    rw [show 1-X₀ = -(X₀+K (-1)) by simp;ring, he.neg_pow];simp
  rw [hs,Polynomial.coeff_coe,coeff_X_add_C_pow]

theorem base_terminal {c r : ℕ} (he : Even c) (lo : 2^r ≤ c) (hi : c < 2^(r+1)) :
    ∃ N : ℤ, Odd N ∧ base c r = 1+K N*X₀ ∧ base c (r+1)=1 ∧ base c (r+2)=1 := by
  let N := (-1:ℤ)^(c-2^r)*(c.choose (2^r):ℤ)
  have hod : Odd (c.choose (2^r)) := Nat.odd_iff.mpr (top_choose_mod_two r c lo hi)
  refine ⟨N,(show Odd (-1:ℤ) by decide).pow.mul (by exact_mod_cast hod), ?_, ?_, ?_⟩
  · ext n
    rw [base_coeff he]
    cases n with
    | zero => simp [he.neg_one_pow]
    | succ n =>
      cases n with
      | zero => simp [N,PowerSeries.coeff_one]
      | succ n =>
        have hh : c<2^r*(n+2) := by
          rw [pow_succ] at hi
          exact hi.trans_le (Nat.mul_le_mul_left _ (by omega))
        rw [map_add,PowerSeries.coeff_C_mul]
        simp [Nat.choose_eq_zero_of_lt hh,PowerSeries.coeff_one,PowerSeries.coeff_X]
  all_goals
    ext n
    rw [base_coeff he]
    cases n with
    | zero => simp [PowerSeries.coeff_one,he.neg_one_pow]
    | succ n =>
      have hh (i : ℕ) (h : c<2^i) : c<2^i*(n+1) :=
        h.trans_le (Nat.le_mul_of_pos_right _ (by omega))
      first
      | simp [Nat.choose_eq_zero_of_lt (hh (r+1) hi), PowerSeries.coeff_one]
        done
      | have hi' : c<2^(r+2) := by rw [show r+2=(r+1)+1 by omega,pow_succ];omega
        simp [Nat.choose_eq_zero_of_lt (hh (r+2) hi'),PowerSeries.coeff_one]

theorem startup_comparison {c v r : ℕ} (hc : 0<c) (hv : 2^v ∣ c) (he : Even c)
    (lo : 2^r ≤ c) (hi : c < 2^(r+1)) :
    ∃ (N : ℤ) (f : Series), Odd N ∧ Bound 1 f ∧
      state c (r+2)-state c (r+1) = K ((2:ℤ)^(v+1))*(f+K N*atY (principal c v)) := by
  obtain ⟨N,hn,hr,hr1,hr2⟩ := base_terminal he lo hi
  refine ⟨N, jump c (correction c v (r+1)) - jump c (correction c v r),hn,
    bound_sub (bound_jump hc hv he (correction_bound hc hv he _))
      (bound_jump hc hv he (correction_bound hc hv he _)), ?_⟩
  have hf : force c v (1+K N*X₀)=force c v 1+K N*force c v X₀ := by
    simp only [force,mul_add,mul_left_comm (atY (Q c v)) (K N),evenPart_add,even_scalar]
  have hg : force c v (1-X₀)=force c v 1-force c v X₀ := by simp [force,mul_sub]
  rw [state_base hc hv he,state_base hc hv he,hr1,hr2,principal_semantics,hg]
  rw [show correction c v (r+2)=jump c (correction c v (r+1))+force c v (base c (r+1)) from rfl]
  -- Subtract consecutive recurrences. The correction at r+1 occurs on both sides.
  simp only [show correction c v (r+1)=jump c (correction c v r)+force c v (base c r) from rfl,hr1,hr,hf]
  ring

/-- The initial identity of Section 3 for an arbitrary positive even color count.
The two dyadic inequalities specify the top bit without a logarithm convention. -/
theorem universal_seed {c v u r : ℕ} (hv : 0<v) (hu : Odd u) (hcu : c=2^v*u)
    (lo : 2^r ≤ c) (hi : c<2^(r+1)) : Seed c (r+1) (v+1) := by
  have hc : 0<c := lt_of_lt_of_le (by positivity : 0<2^r) lo
  have hd : 2^v ∣ c := ⟨u,hcu⟩
  have he : Even c := by
    rw [even_iff_two_dvd]
    exact (pow_dvd_pow 2 (show 1 ≤ v by omega) |>.trans hd : 2^1 ∣ c)
  let t := shift c (rawRow c (r+1))
  let p := A c t-t
  have ht : state c (r+1)=atY t := state_polynomial hi
  have hst : state c (r+2)-state c (r+1)=atY p := by
    rw [state_succ,ht,jump_y,map_sub]
  obtain ⟨N,f,ho,hf,hcomp⟩ := startup_comparison hc hd he lo hi
  obtain ⟨w,g,hfg,hweight⟩ := hf
  let ρ : ℤ := 2^(v+1)
  have hrepr : atY p = ((C ρ*w : Poly) : Series)+atY (C ρ*(g+C N*principal c v)) := by
    rw [← hst,hcomp,hfg]
    simp only [Polynomial.coe_mul,Polynomial.coe_C,map_mul,map_add,
      show ∀ a : ℤ, atY (C a)=K a from fun a => by simp [atY],ρ]
    ring
  have hcoeff (j : ℕ) (hj : 0<j) : p.coeff j = ρ*(g.coeff j+N*(principal c v).coeff j) := by
    simpa only [coeff_C_mul,coeff_add] using positive_coeff hrepr hj
  obtain ⟨hl,h₃⟩ := principal_low hc he hu hcu
  refine ⟨p, ⟨by simp [p,A_zero_const],by simp [p,A_one],?_,?_⟩, ?_⟩
  · obtain ⟨a,ha⟩ := hl
    obtain ⟨b,hb⟩ := hweight 2 (by decide)
    obtain ⟨z,hz⟩ := ho
    rw [hcoeff 2 (by decide),hz,hb,show (principal c v).coeff 2 = 2+4*a by omega]
    refine ⟨b + z + a*(2*z+1),?_⟩
    dsimp [ρ]; rw [pow_succ (2:ℤ) (v+1)];ring
  · intro j hj
    have hp : (2:ℤ)^j ∣ (principal c v).coeff j := by
      rcases eq_or_lt_of_le hj with h|h
      · subst j; exact h₃
      · exact principal_high hc hd _ h
    have hg := hweight j (by omega)
    rw [show j-1+1=j by omega] at hg
    rw [hcoeff _ (by omega),pow_add]
    exact mul_dvd_mul_left ρ (dvd_add hg (dvd_mul_of_dvd_right hp _))
  · rw [state_semantics,state_semantics,←mul_sub,hst]
where
  A_zero_const (p : Poly) : (A c p).coeff 0 = p.coeff 0 := by
    have he : Even c := by
      rw [even_iff_two_dvd]
      exact (pow_dvd_pow 2 (show 1 ≤ v by omega) |>.trans (show 2^v ∣ c from ⟨u,hcu⟩) : 2^1 ∣ c)
    rw [A_coeff,Finset.sum_eq_single 0]
    · simp [(edge_entries c).1,he.neg_one_pow]
    · intro i _ hz; simp [entry_support (2*c+i) c (by omega)]
    · intro hz; simp [notMem_support_iff.mp hz]

#print axioms universal_seed
end BinaryDilation.Basis
