/-
Copyright (c) 2026 Sarvesh Kapre. Released under the MIT license.
-/
module

public import PartitionSeries
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace DilationChallenge
open BinaryDilation (count)

theorem even {c v u : ℕ} (hv : 0 < v) (hu : Odd u) (h : c = 2^v*u) :
    ∀ k n : ℕ, 0 < n →
      (c.log2+1 ≤ k → padicValInt 2 (count c (2^(k+1)*n) - count c (2^k*n)) =
        k+1-u.log2+padicValInt 2 n) ∧
      (c.log2+1+1 ≤ k → padicValInt 2 (count c (2^(k+1)*n) - count c (2^(k-1)*n)) =
        k-u.log2+padicValInt 2 n) := by sorry

theorem sharp {r c : ℕ} (lo : 2^r ≤ c) (hi : c < 2^(r+1)) :
    Odd (count c (2^(r+1)) - count c (2^r)) ∧
    Odd (count c (2^(r+2)) - count c (2^r)) := by sorry

theorem printed55 (m k n : ℕ) (hm : 0 < m) (hk : m+2 ≤ k) :
    count (2^m) (2^(k+1)*n) ≡ count (2^m) (2^(k-1)*n) [ZMOD (2:ℤ)^k] := by sorry

theorem sevenResidues (n : ℕ) :
    (∃ z : ℤ, count 7 (64*n) - count 7 (16*n) = 128*n + 256*z) ∧
    (∃ z : ℤ, count 7 (128*n) - count 7 (32*n) = 512*n + 1024*z) ∧
    (∃ z : ℤ, count 7 (256*n) - count 7 (64*n) = 4096*n + 8192*z) := by sorry

theorem printed56False :
    ¬ (∀ m k n : ℕ, 0 < m → m+2 ≤ k →
      count (2^m-1) (2^(k+1)*n) ≡ count (2^m-1) (2^(k-1)*n)
        [ZMOD (2:ℤ)^(4*((k+1)/2)-2)]) := by sorry

end DilationChallenge
