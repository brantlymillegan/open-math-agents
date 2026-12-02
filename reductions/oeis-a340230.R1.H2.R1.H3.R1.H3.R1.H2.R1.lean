import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1

open OMA.S_oeis_a340230

private theorem part_bound (q : ℕ) (pos : 0 < q) (ub : q ≤ 213536830506) :
    (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 4322971159405098555016844682960662088394814334126440048030673623466624578466489016696463617 := by
  have h (p : ℕ) : p ^ q.factorization p ≤ 213536830506 :=
    (Nat.le_of_dvd pos (Nat.ordProj_dvd q p)).trans ub
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
  calc
    _ ≤ 213536830506 * 213536830506 * 213536830506 * 213536830506 * 213536830506 * 213536830506 * 213536830506 * 213536830506 := by
      simp only [Nat.mul_assoc]
      gcongr <;> exact h _
    _ < _ := by decide

def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  0 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 80223 →
  Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  80223 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 862125 →
  Good 7 m → 213536830501 ≤ m

def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  862125 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 2537535 →
  Good 7 m → 213536830501 ≤ m

def H4 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  2537535 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 4322971159405098555016844682960662088394814334126440048030673623466624578466489016696463617 →
  Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 m hm cases good
  by_cases endpt : 213536830501 ≤ m
  · exact endpt
  have route (q : ℕ) (kind : (m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨
      (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) (div : 3 ∣ q)
      (pos : 0 < q) (ub : q ≤ 213536830506) : 213536830501 ≤ m := by
    let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
    have bot : 0 ≤ x := Nat.zero_le _
    have top : x < 4322971159405098555016844682960662088394814334126440048030673623466624578466489016696463617 := part_bound q pos ub
    by_cases c0 : x < 80223
    · exact h1 q m hm kind div (show 0 ≤ x by omega) (show x < 80223 by omega) good
    by_cases c1 : x < 862125
    · exact h2 q m hm kind div (show 80223 ≤ x by omega) (show x < 862125 by omega) good
    by_cases c2 : x < 2537535
    · exact h3 q m hm kind div (show 862125 ≤ x by omega) (show x < 2537535 by omega) good
    exact h4 q m hm kind div (show 2537535 ≤ x by omega) (show x < 4322971159405098555016844682960662088394814334126440048030673623466624578466489016696463617 by omega) good
  rcases cases with ⟨odd,k,div⟩ | ⟨even,k,div⟩
  · exact route (m+6) (Or.inl ⟨odd,k,rfl⟩) div (by omega) (by omega)
  · exact route (m+5) (Or.inr ⟨even,k,rfl⟩) div (by omega) (by omega)

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1
