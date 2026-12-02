import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1
open OMA.S_oeis_a340230

def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  min ((2*p+3).factorization 5) 3 = 0 → Good 7 (4*p) → 213536830501 ≤ 4*p

def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  min ((2*p+3).factorization 5) 3 = 1 → Good 7 (4*p) → 213536830501 ≤ 4*p

def H3 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  min ((2*p+3).factorization 5) 3 = 2 → Good 7 (4*p) → 213536830501 ≤ 4*p

def H4 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  min ((2*p+3).factorization 5) 3 = 3 → Good 7 (4*p) → 213536830501 ≤ 4*p

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1.H2 := by
  intro a b c d p hp ho g
  have le := min_le_right ((2*p+3).factorization 5) 3
  let k := min ((2*p+3).factorization 5) 3
  have eq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by dsimp [k]; omega
  rcases eq with h | h | h | h
  · exact a p hp ho h g
  · exact b p hp ho h g
  · exact c p hp ho h g
  · exact d p hp ho h g
end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1
