import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
section

namespace A340230.AnchorClasses

def Rough (p n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q

def Adjacent (p s : ℕ) : Prop := p < s ∧ ∀ t : Fin s, p < t.val → ¬t.val.Prime
instance (p s : ℕ) : Decidable (Adjacent p s) := inferInstanceAs
  (Decidable (p < s ∧ ∀ t : Fin s, p < t.val → ¬t.val.Prime))

def chain (p : ℕ) : List ℕ → Bool
 | [] => true
 | s::ss => decide (Adjacent p s) && chain s ss

/-- If the smallest prime is at least `p`, an exponent `e` consumes a
factor of at least `p^e` from the size budget. -/
def check (good : ℕ → Bool) (budget tau p : ℕ) : List ℕ → Bool
 | [] => (budget < p) && good tau
 | s::ss => good tau && (List.range (Nat.log p budget)).all fun j =>
      check good (budget / p^(j+1)) (tau*(j+2)) s ss

private theorem card_prime_pow (p e : ℕ) (hp : p.Prime) :
    (p^e).divisors.card = e + 1 := by simp [Nat.divisors_prime_pow hp]

theorem check_sound {good : ℕ → Bool} {ps : List ℕ} {p budget tau n : ℕ}
    (hp : 1 < p) (hc : chain p ps = true) (hq : Rough p n)
    (hn : n ≠ 0) (hnB : n ≤ budget) (h : check good budget tau p ps = true) :
    good (tau*n.divisors.card) = true := by
  induction ps generalizing p budget tau n with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hone : n = 1
    · simpa [hone] using h.2
    · have hsmall := hq _ (Nat.minFac_prime hone) (Nat.minFac_dvd n)
      have hlarge := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.minFac_dvd n)
      omega
  | cons s ss ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    by_cases hone : n = 1
    · simpa [hone] using h.1
    let a := n.minFac
    let e := padicValNat a n
    let r := n.divMaxPow a
    have ha : a.Prime := Nat.minFac_prime hone
    have hpa := hq _ ha (Nat.minFac_dvd n)
    have hre : a^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
    have hnr : r ≠ 0 := by intro z; simp [z] at hre; exact hn hre.symm
    have hnot : ¬ a ∣ r := Nat.not_dvd_divMaxPow ha.one_lt hn
    have hcop := (ha.coprime_iff_not_dvd.mpr hnot).pow_left e
    have ht : n.divisors.card = (e+1)*r.divisors.card := by
      rw [← hre, hcop.card_divisors_mul, card_prime_pow _ _ ha]
    have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat ha.ne_one hn).mp (by simpa [a] using Nat.minFac_dvd n)
    have hpow : p^e ≤ a^e := Nat.pow_le_pow_left hpa _
    have hbudget : p^e*r ≤ budget := (Nat.mul_le_mul_right r hpow).trans (hre.le.trans hnB)
    have hpr : p^e ≤ budget :=
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hnr)).trans hbudget
    have her := Nat.le_log_of_pow_le hp hpr
    have hrough : Rough s r := by
      intro q hqpr hqd
      have hdn : q ∣ n := hre ▸ dvd_mul_of_dvd_right hqd _
      have ha_q : a ≤ q := Nat.minFac_le_of_dvd hqpr.two_le hdn
      have hne : a ≠ q := by rintro rfl; exact hnot hqd
      by_contra! hh
      exact hc.1.2 ⟨q,hh⟩ (lt_of_le_of_lt hpa (lt_of_le_of_ne ha_q hne)) hqpr
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
    have hje : j+1 = e := by omega
    have hje2 : j+2 = e+1 := by omega
    rw [ht, ← Nat.mul_assoc, ← hje2]
    apply ih (budget := budget / p^e) (lt_trans hp hc.1.1) hc.2 hrough hnr
    · apply (Nat.le_div_iff_mul_le (pow_pos (Nat.zero_lt_of_lt hp) e)).mpr
      simpa [hje, Nat.mul_comm] using hbudget
    · simpa only [hje] using h.2 j (by omega)

def oddPrimes : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
def B : ℕ := 213536830507

def oddCandidate (tau : ℕ) : Bool := decide (
    (128 ∣ tau → tau/64 ∈ [2,4,6,8,10,12,14,16,18,20,24]) ∧
    (192 ∣ tau → tau/32 ∈ [6,12,18,24,30,36,42,48]) ∧
    (192 ∣ tau → tau/64 % 2 = 1 → tau/64 ∈ [3,9,15,21]) ∧
    (96 ∣ tau → tau/32 % 2 = 1 → tau/32 ∈ [3,9,15,21,27,45]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem odd_anchor {n : ℕ} (hn : n ≠ 0) (hodd : ¬ 2 ∣ n) (hB : n ≤ B) :
    oddCandidate n.divisors.card = true := by
  have hR : Rough 3 n := by
    intro q hp hd
    have h2 := hp.two_le
    by_contra! hh
    have : q = 2 := by omega
    exact hodd (this ▸ hd)
  simpa using (@check_sound oddCandidate oddPrimes 3 B 1 n (by decide) (by decide)
    hR hn hB (by decide))

/-- Cases for a nonsquare odd start, using its odd last term. -/
theorem even_tau_odd_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 64*K) (hk : 2 ∣ K) :
    K ∈ [2,4,6,8,10,12,14,16,18,20,24] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.1 (by omega)

/-- Cases for a nonsquare even start. The offset five is odd and 3 divides K. -/
theorem even_tau_even_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 32*K) (hk : 6 ∣ K) :
    K ∈ [6,12,18,24,30,36,42,48] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.1 (by omega)

/-- Cases for odd divisor counts divisible by 3 at an odd start. -/
theorem odd_tau_odd_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 64*K) (hk : 3 ∣ K) (hk' : K%2 = 1) :
    K ∈ [3,9,15,21] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.2.1 (by omega) (by simpa using hk')

/-- Cases for odd divisor counts divisible by 3 at an even start. -/
theorem odd_tau_even_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 32*K) (hk : 3 ∣ K) (hk' : K%2 = 1) :
    K ∈ [3,9,15,21,27,45] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.2.2 (by omega) (by simpa using hk')

end A340230.AnchorClasses

namespace A340230.AnchorClasses

/-- A number congruent to four modulo eight has three times an odd
cofactor's divisor count. -/
theorem three_dvd_tau_of_four_mod_eight {n : ℕ} (hn : n%8 = 4) :
    3 ∣ n.divisors.card := by
  let r := n/4
  have hnr : 4*r = n := by dsimp [r]; omega
  have hr : ¬2 ∣ r := by dsimp [r]; omega
  have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hr
  have hcop4 : Nat.Coprime 4 r := hcop.pow_left 2
  rw [← hnr, hcop4.card_divisors_mul]
  have h4 : (4:ℕ).divisors.card = 3 := by decide
  simp [h4]

theorem three_dvd_tau_start {m K : ℕ} (hm : m%8 ≠ 5)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i * K) : 3 ∣ K := by
  let i := (12 - m%8)%8
  have hres : (m+i)%8 = 4 := by dsimp [i]; omega
  have hi : i < 7 := by dsimp [i]; omega
  have hd := three_dvd_tau_of_four_mod_eight hres
  rw [h _ hi] at hd
  exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (fun hh =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh))

theorem square_of_odd_tau {n : ℕ} (hn : n ≠ 0) (hodd : n.divisors.card % 2 = 1) :
    ∃ r : ℕ, n = r*r := by
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      n.factorization p / 2 + n.factorization p / 2 = n.factorization p := by
    have hd := Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp
    rw [← Nat.card_divisors hn] at hd
    by_contra! h
    have h2 : 2 ∣ n.factorization p + 1 := by omega
    have := dvd_trans h2 hd
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  have hf := Nat.prod_factorization_pow_eq_self hn
  simp only [Finsupp.prod, Nat.support_factorization] at hf
  refine hf.symm.trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add, he p hp]

theorem square_ne_five_mod_eight (r : ℕ) : (r*r)%8 ≠ 5 := by
  rw [Nat.mul_mod]
  have h : r%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases (r % 8) <;> decide

/-- The divisor count at the start of a seven-term run belongs to this
specific finite list. -/
theorem classes_of_run {m K : ℕ} (hm : 0 < m) (hB : m+6 ≤ B)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i * K) :
    K ∈ [2,3,4,6,8,9,10,12,14,15,16,18,20,21,24,27,30,36,42,45,48] := by
  have hK (hk : K%2 = 1) : m%8 ≠ 5 := by
    have ht : m.divisors.card = K := by simpa using h 0 (by decide)
    obtain ⟨r, hr⟩ := square_of_odd_tau (by omega : m ≠ 0) (ht ▸ hk)
    rw [hr]
    exact square_ne_five_mod_eight r
  by_cases hodd : m%2 = 1
  · have ho : ¬2 ∣ m+6 := by omega
    have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
    by_cases hk : 2 ∣ K
    · have := even_tau_odd_start (by omega) ho hB ht hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
    · have hk' : K%2 = 1 := by omega
      have := odd_tau_odd_start (by omega) ho hB ht (three_dvd_tau_start (hK hk') h) hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
  · have ho : ¬2 ∣ m+5 := by omega
    have ht : (m+5).divisors.card = 32*K := by simpa using h 5 (by decide)
    have hd := three_dvd_tau_start (by omega : m%8 ≠ 5) h
    by_cases hk : 2 ∣ K
    · have := even_tau_even_start (by omega) ho (by omega) ht (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
    · have := odd_tau_even_start (by omega) ho (by omega) ht hd (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega

end A340230.AnchorClasses
end

section

/-!
Necessary conditions on a seven-term doubling run with prime initial value.
The two progressions and the odd anchor coprimality substantially reduce the
finite search for OEIS A340230(7).
-/

namespace A340230.PrimeStart

def Run (m : ℕ) : Prop :=
  ∀ i < 7, (m+i).divisors.card = 2^i*m.divisors.card

theorem prime_of_two {n : ℕ} (h : n.divisors.card = 2) : n.Prime := by
  have hn : 1 < n := by
    by_contra! hh
    interval_cases n <;> simp_all
  have hne : n ≠ 0 := by omega
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [hne]
  have eq := Finset.eq_of_subset_of_card_le subset (by simp [h, ne_of_lt hn])
  rw [Nat.prime_def_lt]
  refine ⟨hn, ?_⟩
  intro a ha had
  have mem := Nat.mem_divisors.mpr ⟨had,hne⟩
  rw [←eq] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  omega

private theorem one_of_one {n : ℕ} (h : n.divisors.card = 1) : n = 1 := by
  have hn : n ≠ 0 := by intro f; simp_all
  by_contra f
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · simp [hn]
    · obtain rfl := Finset.mem_singleton.mp hd
      simp [hn]
  have := Finset.card_le_card subset
  simp [h, Ne.symm f] at this

private theorem tau_pow_mul {p e u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) :
    (p^e*u).divisors.card = (e+1)*u.divisors.card := by
  rw [((hp.coprime_iff_not_dvd.mpr hu).pow_left e).card_divisors_mul,
      Nat.divisors_prime_pow hp]
  simp

private theorem three_dvd_tau_four {n : ℕ} (h : n % 8 = 4) :
    3 ∣ n.divisors.card := by
  have eq : n = 2^2*(n/4) := by omega
  have odd : ¬2 ∣ n / 4 := by omega
  calc
    3 ∣ (2^2*(n/4)).divisors.card := by rw [tau_pow_mul Nat.prime_two odd]; simp
    _ = n.divisors.card := by rw [←eq]

/-- A factor with exact 2-adic valuation two would contribute three to its divisor count. -/
theorem mod_eight {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) : m % 8 = 5 := by
  have ex (i : ℕ) (hi : i < 7) : (m+i)%8 ≠ 4 := by
    intro hv
    have ht := three_dvd_tau_four hv
    rw [hr i hi, h] at ht
    interval_cases i <;> norm_num at ht
  have h0 := ex 0 (by decide)
  have h1 := ex 1 (by decide)
  have h2 := ex 2 (by decide)
  have h3 := ex 3 (by decide)
  have h4 := ex 4 (by decide)
  have h5 := ex 5 (by decide)
  have h6 := ex 6 (by decide)
  omega

/-- The first two required divisor counts give two simultaneous primes. -/
theorem two_primes {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m.Prime ∧ ((m+1)/2).Prime := by
  refine ⟨prime_of_two h, prime_of_two ?_⟩
  have hm := mod_eight hr h
  have odd : ¬2 ∣ (m+1)/2 := by omega
  have h₁ : (m+1).divisors.card = 4 := by simpa [h] using hr 1 (by decide)
  have eq : 2 ^ 1 * ((m+1)/2) = m+1 := by omega
  have hτ := tau_pow_mul (e:=1) Nat.prime_two odd
  rw [eq, h₁] at hτ
  omega

private theorem not_five (hr : Run 5) : False := by
  have t := hr 2 (by decide)
  exact (by decide : ¬((5+2).divisors.card = 2^2*(5:ℕ).divisors.card)) t

/-- The two primes omit two residue classes modulo three. -/
theorem mod_twenty_four {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 24 = 13 := by
  have hm := mod_eight hr h
  obtain ⟨p,q⟩ := two_primes hr h
  have p3 : ¬ 3 ∣ m := by
    intro hh
    have := (Nat.dvd_prime_two_le p (by decide : 2 ≤ 3)).mp hh
    omega
  have q3 : ¬ 3 ∣ (m+1)/2 := by
    intro hh
    have eq := (Nat.dvd_prime_two_le q (by decide : 2 ≤ 3)).mp hh
    have f : m=5 := by omega
    exact not_five (f ▸ hr)
  omega

/-- The surviving 2-adic exponents of the fourth entry are three and seven. -/
theorem branch_mod_two {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 48 = 37 ∨ m % 768 = 637 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+3) (by omega) 2 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_two hu
  have ht : (m+3).divisors.card = 16 := by simpa [h] using hr 3 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 16 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 16) divides
  have p := (two_primes hr h).1
  have he' : e=0 ∨ e=1 ∨ e=3 ∨ e=7 ∨ e=15 := by
    have : e ≤ 15 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7 | h15
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card=1 := by omega
    rw [one_of_one uu] at he
    have mm : m=32765 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 32765) (mm ▸ p))

/-- The surviving 3-adic exponents of the third entry are one and three. -/
theorem branch_mod_three {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 9 = 1 ∨ m % 9 = 4 ∨ m % 81 = 25 ∨ m % 81 = 52 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+2) (by omega) 3 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_three hu
  have ht : (m+2).divisors.card = 8 := by simpa [h] using hr 2 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 8 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 8) divides
  have he' : e=0 ∨ e=1 ∨ e=3 ∨ e=7 := by
    have : e ≤ 7 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card=1 := by omega
    rw [one_of_one uu] at he
    have mm : m=2185 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 2185) (mm ▸ (two_primes hr h).1))

/-- A prime square dividing one of the seven entries must divide it to at least the third power. -/
theorem square_implies_cube {m p i : ℕ} (hr : Run m) (h : m.divisors.card = 2)
    (hp : p.Prime) (hi : i < 7) (hs : p^2 ∣ m+i) : p^3 ∣ m+i := by
  obtain ⟨u, he⟩ := hs
  by_contra hcube
  have hu : ¬p ∣ u := by
    rintro ⟨a, rfl⟩
    exact hcube ⟨a, by rw [he]; ring⟩
  have ht := tau_pow_mul (e:=2) hp hu
  rw [←he, hr i hi, h] at ht
  have bad : 3 ∣ 2^i*2 := ⟨_,ht⟩
  interval_cases i <;> norm_num at bad

/-- The largest odd entry has neither 3 nor 5 as a prime factor. -/
theorem last_coprime_thirty {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    (m+6).Coprime 30 := by
  have hm := mod_twenty_four hr h
  have hq := (two_primes hr h).2
  have n5 : ¬5 ∣ m+6 := by
    intro h5
    have hh : 5 ∣ (m+1)/2 := by omega
    have := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 5)).mp hh
    omega
  have n3 : ¬3 ∣ m+6 := by omega
  have n2 : ¬2 ∣ m+6 := by omega
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr n2
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr n3
  have h5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  exact (h2.mul_left (h3.mul_left h5)).symm

end A340230.PrimeStart


end

section

namespace A340230.FourStart

/-- Once a prime divisor of a number with four divisors is known, its
complement is prime unless the number is the cube of the given prime. -/
theorem four_at_prime {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hdiv : p ∣ n)
    (ht : n.divisors.card = 4) : n = p^3 ∨ (n/p).Prime := by
  let e := padicValNat p n
  let r := n.divMaxPow p
  have hmul : p^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
  have hnR : ¬p ∣ r := Nat.not_dvd_divMaxPow hp.one_lt hn
  have hcop := (hp.coprime_iff_not_dvd.mpr hnR).pow_left e
  have hv : (e+1)*r.divisors.card = 4 := by
    rw [← ht, ← hmul, hcop.card_divisors_mul, Nat.divisors_prime_pow hp]; simp
  have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mp (by simpa using hdiv)
  have hde : e+1 ∣ 4 := ⟨r.divisors.card, hv.symm⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hde
  have he3 : e ≤ 3 := by omega
  have hcases : e = 1 ∨ e = 3 := by
    interval_cases e <;> first | decide | norm_num at hde
  rcases hcases with h1 | h3
  · right
    have ht' : r.divisors.card = 2 := by rw [h1] at hv; omega
    have hpn : p*r = n := by simpa [h1] using hmul
    rw [← hpn, Nat.mul_div_cancel_left _ hp.pos]
    exact PrimeStart.prime_of_two ht'
  · left
    have ht' : r.divisors.card = 1 := by rw [h3] at hv; omega
    simpa [h3, (Nat.divisors_card_eq_one_iff r).mp ht'] using hmul.symm

theorem first_two {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    m%8 = 5 ∧ m.divisors.card = 4 ∧ ((m+1)/2).divisors.card = 4 := by
  have h8 : m%8 = 5 := by
    by_contra hh
    have := AnchorClasses.three_dvd_tau_start hh h
    omega
  have ho : ¬2 ∣ (m+1)/2 := by omega
  have hc : Nat.Coprime 2 ((m+1)/2) := Nat.prime_two.coprime_iff_not_dvd.mpr ho
  have heq : 2*((m+1)/2) = m+1 := by omega
  have hmul := hc.card_divisors_mul
  rw [heq, h 1 (by decide), show (2:ℕ).divisors.card = 2 by decide] at hmul
  exact ⟨h8, by simpa using h 0 (by decide), by omega⟩

/-- About three quarters of the admissible anchors in this class are multiples
of 15. Both complementary factors in the first two entries must then be prime. -/
theorem anchor_fifteen {m : ℕ} (h15 : 15 ∣ m+6)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    m%120 = 69 ∧ (m/3).Prime ∧ ((m+1)/10).Prime := by
  obtain ⟨h8,h0,h1⟩ := first_two h
  have hm : m % 120 = 69 := by omega
  have h3 := four_at_prime Nat.prime_three (by omega : m≠0) (by omega) h0
  have h5 := four_at_prime (by decide : Nat.Prime 5) (by omega : (m+1)/2≠0) (by omega) h1
  have h5q : ((m+1)/2)/5=(m+1)/10 := by omega
  rw [h5q] at h5
  norm_num at h3 h5
  exact ⟨hm, h3.resolve_left (by omega), h5.resolve_left (by omega)⟩

/-- A test with a finite product of small primes. If a divisor of the product
occurs in n, test whether its complementary prime could avoid the product. -/
def semiprimeTrial (cut mask n : ℕ) : Bool :=
  let g := n.gcd mask
  if g == 1 then true else
    let p := g.minFac
    n == p^3 || n/p ≤ cut || (n/p).gcd mask == 1

theorem semiprimeTrial_sound {cut mask n : ℕ} (hn : n ≠ 0) (ht : n.divisors.card = 4)
    (hmask : ∀ a, Nat.Prime a → a ∣ mask → a ≤ cut) : semiprimeTrial cut mask n = true := by
  let g := n.gcd mask
  by_cases hg : g = 1
  · simp [semiprimeTrial, ← show g = n.gcd mask from rfl, hg]
  have hp : g.minFac.Prime := Nat.minFac_prime hg
  have hd : g.minFac ∣ n := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  change (if g == 1 then true else n == g.minFac^3 || n/g.minFac ≤ cut ||
      (n/g.minFac).gcd mask == 1) = true
  simp only [beq_iff_eq, if_neg hg, Bool.or_eq_true, decide_eq_true_eq]
  rcases four_at_prime hp hn hd ht with hc | hpr
  · exact Or.inl (Or.inl hc)
  ·
    by_cases small : n/g.minFac ≤ cut
    · exact Or.inl (Or.inr small)
    · right
      exact hpr.coprime_iff_not_dvd.mpr fun hdiv => small (hmask _ hpr hdiv)

end A340230.FourStart
end

section

namespace A340230.StripCounts

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)

theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]

/-- At each prime, the divisor-count factor must divide the advertised count. -/
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none

def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t

theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card=t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      r∣n ∧ ∀ p∈ps, ¬p∣r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card=t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card=t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1)=0 then stripList ps u (t/(e+1)) else none)=_
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
theorem strip_sound {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    ∃ r t', strip n t=some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      (∀ p : ℕ, p.Prime → p∣r → 11≤p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd

end A340230.StripCounts
end

section

namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩

end A340230
end

section

namespace A340230.PrimePower

/-- The successive distinct prime powers of an integer with 2^k divisors. -/
inductive Chain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : Chain lo 0 1
  | step {lo p k v u : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hv : 0 < v)
      (tail : Chain (p+1) k u) :
      Chain lo (v+k) (p ^ (2^v-1) * u)

private theorem eq_one_of_card_one {n : ℕ} (hn : n ≠ 0) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hh
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn]
  have bound := Finset.card_le_card hs
  simp [Ne.symm hh, h] at bound

/-- Every integer in the specified divisor-count class is represented. -/
theorem chain_of_tau (k n lo : ℕ) (hn : n ≠ 0) (ht : n.divisors.card = 2^k)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : Chain lo k n := by
  induction k using Nat.strong_induction_on generalizing n lo with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have h1 := eq_one_of_card_one hn (by simpa using ht)
      subst n
      exact .one lo
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at ht
      exact hk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using ht.symm : 2^k = 2^0))
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have htau : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [← hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hd : e+1 ∣ 2^k := ⟨u.divisors.card, ht.symm.trans htau⟩
    obtain ⟨v,hvk,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    have hchild : u.divisors.card = 2^(k-v) := by
      rw [← Nat.pow_div hvk (by decide : 0 < 2), ← ht, htau, hv,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hrough (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : p+1 ≤ q := by
      have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqu.trans (Nat.ordCompl_dvd n p))
      have hne : q ≠ p := by rintro rfl; exact hnot hqu
      omega
    have tail := ih (k-v) (by omega) u (p+1) hu.ne' hchild hrough
    have chain := Chain.step hp (rough p hp hpn) hvpos tail
    have hk' : v + (k-v) = k := by omega
    have he' : 2^v-1 = e := by omega
    rwa [hk', he', hm] at chain

/-- The exponent sum gives a cheap safe stop in every prime loop. -/
theorem Chain.pow_le {lo k n : ℕ} (c : Chain lo k n) : lo^k ≤ n := by
  induction c with
  | one => simp
  | @step lo p k v u hp hlo hv tail ih =>
    have he : v ≤ 2^v-1 := by have := Nat.lt_two_pow_self (n:=v); omega
    calc
      lo^(v+k) = lo^v * lo^k := by rw [pow_add]
      _ ≤ p^(2^v-1) * (p+1)^k := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right hp.pos he))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem Chain.zero {lo n : ℕ} (c : Chain lo 0 n) : n = 1 := by
  generalize hk : 0 = k at c
  cases c with
  | one => rfl
  | step hp hlo hv tail => omega

private theorem odd_power_unit {p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v) :
    p^(2^v-1) ≡ p [MOD 24] := by
  have hh (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have tab : ∀ s : Fin 24, s.val%2 ≠ 0 → s.val%3 ≠ 0 → s.val^2 % 24 = 1 := by decide +kernel
  have a := tab ⟨p%24, Nat.mod_lt p (by decide)⟩
  have h2 : (p%24)%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]; exact hh 2 (by decide) (by omega)
  have h3 : (p%24)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]; exact hh 3 (by decide) (by omega)
  have hs : p^2 ≡ 1 [MOD 24] := by
    change p^2 % 24 = 1
    rw [Nat.pow_mod]
    exact a h2 h3
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hpos : 0 < 2^v := by positivity
  have e : 2^(v+1)-1 = 2*(2^v-1)+1 := by rw [pow_succ]; omega
  rw [e, pow_succ, pow_mul]
  simpa using (hs.pow (2^v-1)).mul (Nat.ModEq.refl p)

/-- With an odd-prime terminal power, the target residue determines its prime residue. -/
theorem terminal_residue {base p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (odd_power_unit hp hlo hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have tab : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply tab ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h

/-- Walk an arithmetic progression, stopping as soon as its power exceeds the cap. -/
def scan (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && scan visit cap exp step fuel (start+step) else true

theorem scan_mem (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : scan visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [scan, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu

/-- Check one possible contribution v to the binary logarithm of the divisor count. -/
def inspect (bound : ℕ) (primeOK reject : ℕ → Bool) (recur : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let strt := (lo/24)*24 + (19*(base%24))%24
    scan (fun p => decide (p < lo) || !primeOK p || reject (base*p^ex)) cap ex 24 (bound+1) strt
  else
    scan (fun p => !primeOK p || recur remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo

/-- The initial depth is k. Each recursive factor consumes at least one unit. -/
def verify (bound : ℕ) (primeOK reject : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => reject base
  | depth+1, k, lo, base =>
    if k = 0 then reject base
    else (List.range k).all fun j => inspect bound primeOK reject
      (verify bound primeOK reject depth) k lo base (j+1)

theorem verify_sound (bound : ℕ) (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (hlo : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (hmod : (base*n)%24 = 19)
    (checked : verify bound primeOK reject depth k lo base = true) : reject (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,verify] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [verify,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have jlt : v-1 < v+k := by omega
      have hi := checked (v-1) jlt
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have hlower : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have hcap : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ hlower)).trans hbound
      have pbound : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (hcap.trans (Nat.div_le_self _ _))
      have hrem : v+k-v = k := by omega
      by_cases hk : k=0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at hmod hbound ⊢
        have hr := terminal_residue hp (hlo.trans hlp) hv hmod
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have hidx : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [inspect,hrem,ite_true] at hi
        have hh := scan_mem _ _ _ _ _ start j hi hj
          (by simpa only [hidx,Nat.add_zero] using hcap)
        rw [hidx] at hh
        simpa [not_lt.mpr hlp,prime_ok p hp,e] using hh
      · simp only [inspect,hrem,if_neg hk] at hi
        have hidx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [hidx] using hcap)
        rw [hidx] at hh
        simp only [prime_ok p hp,Bool.not_true,Bool.false_or] at hh
        have hnext :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using hmod) hh
        simpa only [Nat.mul_assoc] using hnext

/-- Reduce the prime-start branch to one reflected enumeration and a rejection rule. -/
theorem prime_start_bound (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true)
    (checked : verify 213536830506 primeOK reject 7 7 7 1 = true)
    (reject_sound : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → reject (m+6) = false)
    (m : ℕ) (hp : m.Prime) (hres : m%24=13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (hrun : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have htq : (m+6).divisors.card = 2^7 := by
    simpa [ht] using hrun 6 (by decide)
  have rough (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have hh30 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,hh30⟩) hc
  have rep := chain_of_tau 7 (m+6) 7 (by omega) htq rough
  have yes := verify_sound 213536830506 primeOK reject prime_ok 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [reject_sound m small hp hres hh hc hrun] at yes

end A340230.PrimePower
end

section

namespace A340230.ExactEnumeration

open PrimePower (scan scan_mem)

/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1

theorem needed_bound (t : ℕ) : needed t=0 ∨ 2^(needed t-1)<t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih

private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega

/-- The caller can supply an over-approximation of divisor choices and terminal
prime residue classes. Their completeness is a hypothesis of the soundness theorem. -/
def inspect (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (recur : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let rest := t/d
  if rest=1 then
    (residues base e).all fun r =>
      scan (fun p => decide (p<lo) || !primes p || reject (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    scan (fun p => !primes p || recur rest (p+1) (base*p^e))
      (bound/base) (e+needed rest) 1 (bound+1) lo

def verify (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && reject base
  | depth+1, t, lo, base =>
    if t=1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verify bound modulus primes reject choices residues depth) t lo base d

theorem verify_sound (bound modulus minPrime : ℕ) (primes reject : ℕ → Bool)
    (choices : ℕ → List ℕ) (residues : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (choice_ok : ∀ d u : ℕ, 2≤d → 0<u → d ∈ choices (d*u))
    (residue_ok : ∀ base p e : ℕ, minPrime≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ residues base e)
    (depth lo t n base : ℕ) (hb : 0<base) (hlo : minPrime≤lo)
    (prime_ok : ∀ p : ℕ, p.Prime → p ∣ n → primes p=true)
    (c : DivisorChain lo t n) (hbound : base*n≤bound) (hallow : allowed (base*n))
    (checked : verify bound modulus primes reject choices residues depth t lo base=true) :
    reject (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [one_tail c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have pok := prime_ok p hp pd
      have qok (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : primes q=true :=
        prime_ok q hq (dvd_mul_of_dvd_right hd _)
      have hpos := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) hpos
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg hne,List.all_eq_true] at checked
      have choice := checked (e+1) (choice_ok (e+1) t (by omega) hpos)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have pover : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ pover)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := one_tail tail ht
        subst u
        simp only [Nat.mul_one] at hallow hbound ⊢
        simp only [inspect,rest,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have hrow := choice (p%modulus) (residue_ok base p e (hlo.trans hlp) hp he hallow)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have jbound : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have hpbound : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := scan_mem _ _ _ _ _ s j hrow jbound (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,pok] using hh
      · simp only [inspect,rest,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [pok,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          qok tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using hallow) hh
        simpa [Nat.mul_assoc] using next

end A340230.ExactEnumeration
end

section

namespace A340230.FourSieve

open ExactEnumeration

/-- Repeatedly strip a small prime from the input, updating its required divisor count.
A cofactor avoiding the entire primorial has a lower bound for each remaining prime. -/
def viable (lo mask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, n, t =>
    if t=1 then n==1 else
      let g := n.gcd mask
      if g=1 then decide (lo^needed t ≤ n) else
        let er := StripCounts.stripPow g.minFac 14 n
        t%(er.1+1)==0 && viable lo mask fuel er.2 (t/(er.1+1))

theorem viable_sound {lo mask : ℕ} (lo_pos : 0<lo)
    (covers : ∀ p, Nat.Prime p → p<lo → p∣mask)
    (fuel n t : ℕ) (hn : n≠0) (ht : n.divisors.card=t) : viable lo mask fuel n t=true := by
  induction fuel generalizing n t with
  | zero => rfl
  | succ fuel ih =>
    by_cases h1 : t=1
    · have e := (Nat.divisors_card_eq_one_iff n).mp (ht.trans h1)
      simp [viable,h1,e]
    by_cases hg : n.gcd mask=1
    · have rough (p : ℕ) (hp : p.Prime) (hd : p∣n) : lo≤p := by
        by_contra! small
        have hdiv := Nat.dvd_gcd hd (covers p hp small)
        rw [hg] at hdiv
        exact hp.not_dvd_one hdiv
      have chain := divisorChain_of_pos n lo hn rough
      have lower := chain.rough_power lo_pos (needed_bound _)
      rw [ht] at lower
      simp [viable,h1,hg,lower]
    · let p := (n.gcd mask).minFac
      have hp : p.Prime := Nat.minFac_prime hg
      let e := padicValNat p n
      let u := n.divMaxPow p
      have hm : p^e*u=n := Nat.pow_padicValNat_mul_divMaxPow _ _
      have hu : u≠0 := fun h => hn (by simpa [h] using hm.symm)
      have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt hn)).pow_left e
      have factor : (e+1)*u.divisors.card=t := by
        rw [←ht,←hm,cop.card_divisors_mul,Nat.divisors_prime_pow hp]; simp [u]
      have div : t%(e+1)=0 := Nat.mod_eq_zero_of_dvd ⟨_,factor.symm⟩
      have rest : u.divisors.card = t/(e+1) := by rw [←factor,Nat.mul_div_cancel_left _ (by omega)]
      have recurse := ih u (t/(e+1)) hu rest
      simpa only [viable,if_neg h1,if_neg hg,←show p=(n.gcd mask).minFac from rfl,
        StripCounts.stripPow_eq p 14 n hp.one_lt hn, ←show e=(p.maxPowDvdDiv n).1 from rfl,
        ←show u=(p.maxPowDvdDiv n).2 from rfl,div,beq_self_eq_true,Bool.true_and] using recurse

end A340230.FourSieve
end

section

namespace A340230.FourTriple

/-- Split off both the maximal prime power and its divisor-count contribution. -/
private theorem peel {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p^(padicValNat p n) * n.divMaxPow p = n ∧ ¬p ∣ n.divMaxPow p ∧
    (padicValNat p n + 1) * (n.divMaxPow p).divisors.card = n.divisors.card := by
  have hm := Nat.pow_padicValNat_mul_divMaxPow p n
  have hnd := Nat.not_dvd_divMaxPow hp.one_lt hn
  have hc := (hp.coprime_iff_not_dvd.mpr hnd).pow_left (padicValNat p n)
  refine ⟨hm, hnd, ?_⟩
  have eq := hc.card_divisors_mul
  rw [hm, Nat.divisors_prime_pow hp] at eq
  simpa using eq.symm

private theorem exponents {e f c : ℕ} (he : 3 ≤ e) (hf : 2 ≤ f)
    (prod : (e+1)*(f+1)*c=32) :
    (e = 3 ∧ f = 3 ∧ c = 2) ∨ (e = 3 ∧ f = 7 ∧ c = 1) ∨
      (e = 7 ∧ f = 3 ∧ c = 1) := by
  have hc : (e+1)*(f+1) ∣ 32 := ⟨c,prod.symm⟩
  have bound := Nat.le_of_dvd (by decide : 0<32) hc
  have leE := Nat.mul_le_mul_left (e+1) (show 3 ≤ f+1 by omega)
  have leF := Nat.mul_le_mul_right (f+1) (show 4 ≤ e+1 by omega)
  have he' : e ≤ 9 := by omega
  have hf' : f ≤ 7 := by omega
  interval_cases e <;> interval_cases f <;> norm_num at prod ⊢ <;> omega

/-- If 3 divides the last entry exactly once, the central entry has a forced
factor 216 and its remaining factor is a prime different from 2 and 3. -/
theorem center {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h3 : 3 ∣ m+6) (h9 : ¬9 ∣ m+6) :
    (m+6)%216=3 ∧ (m/3).Prime ∧ ((m+3)/216).Prime ∧ ((m+3)/216).Coprime 6 := by
  obtain ⟨h8, hm4, _⟩ := FourStart.first_two h
  have hp3 := FourStart.four_at_prime Nat.prime_three (by omega : m ≠ 0)
    (by omega : 3 ∣ m) hm4
  have hprime : (m/3).Prime := hp3.resolve_left (by norm_num; omega)
  have hnot : ¬3 ∣ m/3 := by
    intro hd
    have hh := hprime.eq_one_or_self_of_dvd 3 hd
    omega
  have hn : m+3 ≠ 0 := by omega
  have ha : 8 ∣ m+3 := by omega
  have hm3 : m=3*(m/3) := by omega
  have hb : 9 ∣ m+3 := by
    let z := m/3
    change m=3*z at hm3
    change ¬3 ∣ z at hnot
    have hnot1 : z%3 ≠ 1 := by
      intro bad
      apply h9
      exact ⟨z/3+1,by omega⟩
    exact ⟨z/3+1,by omega⟩
  let e := padicValNat 2 (m+3)
  let r := (m+3).divMaxPow 2
  obtain ⟨hm, hn2, hc⟩ := peel Nat.prime_two hn
  change 2^e*r=m+3 at hm
  change ¬2 ∣ r at hn2
  change (e+1)*r.divisors.card=(m+3).divisors.card at hc
  have hr : r ≠ 0 := by rintro h0; rw [h0,mul_zero] at hm; omega
  have he : 3 ≤ e := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1) hn).mp ha
  have nine : 9 ∣ r := by
    have hh : 9 ∣ 2^e*r := hm ▸ hb
    exact ((by decide : Nat.Coprime 9 2).pow_right e).dvd_of_dvd_mul_left hh
  let f := padicValNat 3 r
  let u := r.divMaxPow 3
  obtain ⟨hm', hn3, hc'⟩ := peel Nat.prime_three hr
  change 3^f*u=r at hm'
  change ¬3 ∣ u at hn3
  change (f+1)*u.divisors.card=r.divisors.card at hc'
  have hf : 2 ≤ f := (Nat.pow_dvd_iff_le_padicValNat (by decide : 3≠1) hr).mp nine
  have factor : (e+1)*(f+1)*u.divisors.card=32 := by
    rw [Nat.mul_assoc, hc', hc, h 3 (by decide)]
    decide
  rcases exponents he hf factor with ⟨he,hf,ht⟩ | ⟨he,hf,ht⟩ | ⟨he,hf,ht⟩
  · rw [he] at hm
    rw [hf] at hm'
    norm_num at hm hm'
    have hu2 : ¬2 ∣ u := by omega
    have hq : (m+3)/216=u := by omega
    rw [hq]
    exact ⟨by omega, hprime, PrimeStart.prime_of_two ht,
      by rw [show 6=2*3 by decide, Nat.coprime_mul_iff_right]; exact
        ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hu2).symm,
         (Nat.prime_three.coprime_iff_not_dvd.mpr hn3).symm⟩⟩
  all_goals
    have hu := (Nat.divisors_card_eq_one_iff u).mp ht
    rw [hu, hf] at hm'
    rw [he] at hm
    norm_num at hm hm'
  · have hval : m=17493 := by omega
    rw [hval] at hprime
    exact False.elim ((by norm_num : ¬(17493/3 : ℕ).Prime) hprime)
  · have hval : m=3453 := by omega
    have bad := h 2 (by decide)
    rw [hval] at bad
    rw [show 3453+2=5*691 by decide, (by decide : Nat.Coprime 5 691).card_divisors_mul] at bad
    have h5 : Nat.Prime 5 := by decide
    have h691 : Nat.Prime 691 := by norm_num
    norm_num [h5.divisors,h691.divisors] at bad

/-- When 5 also divides the anchor, there are three simultaneous prime tests. -/
theorem triple {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h15 : 15 ∣ m+6) (h9 : ¬9 ∣ m+6) :
    (m+6)%216=3 ∧ (m/3).Prime ∧ ((m+1)/10).Prime ∧ ((m+3)/216).Prime := by
  obtain ⟨res,hp,hr,_⟩ := center h (by omega) h9
  exact ⟨res,hp,(FourStart.anchor_fifteen h15 h).2.2,hr⟩

/-- A two-residue wheel for the whole class with exactly one factor of 3. -/
theorem residues {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h3 : 3 ∣ m+6) (h9 : ¬9 ∣ m+6) :
    (m+6)%1296 = 219 ∨ (m+6)%1296 = 1083 := by
  obtain ⟨r, _, _, cop⟩ := center h h3 h9
  let p := (m+3)/216
  change p.Coprime 6 at cop
  rw [show 6=2*3 by decide, Nat.coprime_mul_iff_right] at cop
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp cop.1.symm
  have h3p := Nat.prime_three.coprime_iff_not_dvd.mp cop.2.symm
  have node : m+6=216*p+3 := by dsimp [p]; omega
  have pclass : p%6=1 ∨ p%6=5 := by
    have h2' : ¬2 ∣ p%6 := fun h => h2 (by omega)
    have h3' : ¬3 ∣ p%6 := fun h => h3p (by omega)
    have bound : p%6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases hrem : p%6 <;> omega
  have pj := Nat.mod_add_div p 6
  rcases pclass with a | a
  · left; omega
  · right; omega

/-- If the last entry is a multiple of 9, exactly one factor of 3 occurs
in the central entry. Only two possible odd residual divisor counts remain. -/
theorem nine_center {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h9 : 9 ∣ m+6) :
    (m%16=5 ∧ ((m+3)/24).divisors.card=4) ∨
      (m%256=125 ∧ ((m+3)/384).Prime) := by
  obtain ⟨h8, hm4, _⟩ := FourStart.first_two h
  let n := (m+3)/3
  have hm : 3*n=m+3 := by dsimp [n]; omega
  have h3 : ¬3 ∣ n := by omega
  have hn : n ≠ 0 := by omega
  have ht := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).card_divisors_mul
  rw [hm,h 3 (by decide),show (3 : ℕ).divisors.card = 2 by decide] at ht
  have hn16 : n.divisors.card=16 := by omega
  have h8n : 8 ∣ n := by
    apply (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left
    rw [hm]
    omega
  let e := padicValNat 2 n
  let u := n.divMaxPow 2
  obtain ⟨eq,odd,card⟩ := peel Nat.prime_two hn
  change 2^e*u=n at eq
  change ¬2 ∣ u at odd
  change (e+1)*u.divisors.card=n.divisors.card at card
  have he : 3 ≤ e := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1) hn).mp h8n
  rw [hn16] at card
  have le := Nat.le_of_dvd (by decide : 0<16) (show e+1 ∣ 16 from ⟨_,card.symm⟩)
  have cases : (e=3 ∧ u.divisors.card=4) ∨ (e=7 ∧ u.divisors.card=2) ∨
      (e=15 ∧ u.divisors.card=1) := by
    have bound : e ≤ 15 := by omega
    interval_cases e <;> norm_num at card ⊢ <;> omega
  rcases cases with ⟨he,hu⟩ | ⟨he,hu⟩ | ⟨he,hu⟩
  · rw [he] at eq
    norm_num at eq
    left
    exact ⟨by omega,by rwa [show (m+3)/24=u by omega]⟩
  · rw [he] at eq
    norm_num at eq
    right
    exact ⟨by omega,by rw [show (m+3)/384=u by omega]; exact PrimeStart.prime_of_two hu⟩
  · rw [he,(Nat.divisors_card_eq_one_iff u).mp hu] at eq
    norm_num at eq
    have hmval : m=98301 := by omega
    have hh := FourStart.four_at_prime Nat.prime_three
      (by omega : m ≠ 0) (by omega : 3 ∣ m) hm4
    rw [hmval] at hh
    exact False.elim (hh.elim (by norm_num) (by norm_num))

/-- Arithmetic-only guard on the odd final entry, usable before any primality tests. -/
def wheel (q : ℕ) : Bool :=
  if q%3 ≠ 0 then true else
  if q%9 = 0 then q%16 == 11 || q%256 == 131
  else q%1296 == 219 || q%1296 == 1083

theorem wheel_accepts {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    wheel (m+6) = true := by
  unfold wheel
  split
  · rfl
  · rename_i h3
    split
    · rename_i h9
      rcases nine_center h (Nat.dvd_of_mod_eq_zero h9) with g | g
      all_goals simp only [Bool.or_eq_true,beq_iff_eq]; omega
    · rename_i h9
      simp only [Bool.or_eq_true,beq_iff_eq]
      exact residues h (by omega) (by omega)

/-- The sole numerical candidate from the three final divisor counts has
at least three factors already visible at its first entry. -/
theorem late_collision : (144152345541 : ℕ).divisors.card ≠ 4 := by
  intro h
  have hp := FourStart.four_at_prime Nat.prime_three
    (by decide : 144152345541 ≠ 0) (by decide : 3 ∣ 144152345541) h
  have hh := hp.resolve_left (by decide)
  have hd : 2521 ∣ (144152345541/3 : ℕ) := ⟨19060207, by decide⟩
  have bad := hh.eq_one_or_self_of_dvd 2521 hd
  rcases bad with h | h <;> norm_num at h

end A340230.FourTriple
end

section

namespace A340230.FourGate

open ExactEnumeration (needed needed_bound)

/-- Product of all primes below 151. -/
def mask : ℕ := 0x3cdb1c541ff9d5f7797f8294987783c20138d445414f5bea

private def thresholds : Array ℕ := #[
  1, 11853911588401, 78502725751, 78502725751, 78502725751, 78502725751, 519885601, 78502725751, 519885601,
  78502725751, 519885601, 78502725751, 519885601, 78502725751, 519885601, 519885601, 519885601, 78502725751,
  519885601, 78502725751, 519885601, 519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601,
  519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601, 519885601, 519885601, 519885601,
  3442951, 78502725751, 519885601, 519885601, 3442951, 78502725751, 3442951, 78502725751, 519885601,
  519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601, 519885601, 519885601, 78502725751,
  3442951, 519885601, 3442951, 519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601,
  519885601, 519885601, 519885601, 3442951, 78502725751, 519885601, 519885601, 3442951, 78502725751,
  3442951, 78502725751, 519885601, 519885601, 519885601, 519885601, 3442951, 78502725751, 3442951,
  519885601, 519885601, 78502725751, 3442951, 519885601, 519885601, 519885601, 3442951, 78502725751,
  3442951, 519885601, 519885601, 519885601, 519885601, 519885601, 3442951, 78502725751, 519885601,
  519885601, 3442951, 78502725751, 3442951, 78502725751, 3442951, 3442951, 519885601, 78502725751,
  3442951, 78502725751, 3442951, 519885601, 3442951, 78502725751, 3442951, 519885601, 519885601,
  519885601, 519885601, 519885601, 22801, 78502725751, 519885601, 519885601, 519885601, 519885601,
  3442951, 78502725751, 3442951]

def threshold (g : ℕ) : ℕ := thresholds[g]?.getD 1

private theorem threshold_eq : ∀ g : Fin 129,
    threshold g = 151^(needed (64/g.val.divisors.card)) := by decide +kernel

private theorem covered : ∀ q : Fin 151, q.val.Prime → q.val ∣ mask := by decide +kernel

/-- A potentially expensive second gcd is reached only when the small-factor
index exists and the cofactor falls below its precomputed lower bound. -/
def possible (n : ℕ) : Bool :=
  let g := n.gcd (mask%n)
  if 128<g then true else
    let r := n/g
    if threshold g≤r then true else r.gcd g != 1

theorem possible_sound {n : ℕ} (hn : n≠0) (ht : n.divisors.card=64) :
    possible n=true := by
  let g := n.gcd (mask%n)
  let r := n/g
  have gn : g∣n := Nat.gcd_dvd_left _ _
  have same : g=n.gcd mask := (Nat.gcd_comm _ _).trans (Nat.gcd_rec n mask).symm
  have nr : g*r=n := Nat.mul_div_cancel' gn
  have rd : r∣n := Nat.div_dvd_of_dvd gn
  have rn : r≠0 := fun h => hn (by simpa [h] using nr.symm)
  change (if 128<g then true else if threshold g≤r then true else r.gcd g != 1)=true
  by_cases big : 128<g
  · simp [big]
  rw [if_neg big]
  by_cases small : threshold g≤r
  · simp [small]
  rw [if_neg small]
  apply bne_iff_ne.mpr
  intro co
  have cop : r.Coprime g := co
  have rough (q : ℕ) (hp : q.Prime) (qr : q∣r) : 151≤q := by
    by_contra! lt
    have qg : q∣g := same ▸ Nat.dvd_gcd (qr.trans rd) (covered ⟨q,lt⟩ hp)
    have h := Nat.dvd_gcd qr qg
    rw [co] at h
    exact hp.not_dvd_one h
  have mult : g.divisors.card*r.divisors.card=64 := by
    rw [←cop.symm.card_divisors_mul,nr,ht]
  have gpos : 0<g.divisors.card := Nat.pos_of_ne_zero fun z => by simp [z] at mult
  have k : 64/g.divisors.card=r.divisors.card := by
    rw [←mult,Nat.mul_div_cancel_left _ gpos]
  have chain := divisorChain_of_pos r 151 rn rough
  have lb := chain.rough_power (by decide) (needed_bound r.divisors.card)
  have th := threshold_eq ⟨g, by omega⟩
  change threshold g = 151^(needed (64/g.divisors.card)) at th
  rw [k] at th
  exact small (th ▸ lb)

end A340230.FourGate
end

section

namespace A340230.PrimePower

theorem scan_mono (f g : ℕ → Bool) (hfg : ∀ p, f p=true → g p=true)
    (cap exp step fuel start : ℕ) (h : scan f cap exp step fuel start=true) :
    scan g cap exp step fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [scan,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨hfg start h.1,ih _ h.2⟩
    · simp [scan,hs]

private theorem inspect_mono (bound : ℕ) (primeOK reject : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (hfg : ∀ k l b, f k l b=true → g k l b=true)
    (k lo base v : ℕ) (h : inspect bound primeOK reject f k lo base v = true) :
    inspect bound primeOK reject g k lo base v = true := by
  by_cases hz : k-v=0
  · simpa only [inspect,if_pos hz] using h
  · simp only [inspect,if_neg hz] at h ⊢
    apply scan_mono _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (hfg _ _ _)

def checkedTree (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => known 0 k lo base || reject base
  | depth+1, k, lo, base =>
    known (depth+1) k lo base ||
      (if k=0 then reject base else (List.range k).all fun j =>
        inspect bound primeOK reject (checkedTree bound primeOK reject known depth) k lo base (j+1))

theorem checkedTree_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, known d k l b=true → verify bound primeOK reject d k l b=true)
    (depth k lo base : ℕ) (h : checkedTree bound primeOK reject known depth k lo base=true) :
    verify bound primeOK reject depth k lo base=true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [checkedTree,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [checkedTree,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k=0
    · simpa only [verify,if_pos hz] using (show reject base=true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact inspect_mono _ _ _ _ _ ih _ _ _ _ (h j hj)

/-- One packed row represents a depth, remaining weight, prime lower bound and product. -/
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)

def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i=true

/-- Store an arithmetic interval and its proof as an ordinary checked data declaration. -/
structure RowCertificate (ok : ℕ → Bool) (first last : ℕ) : Type where
  checked : RowSpan ok first last

theorem RowSpan.join {ok : ℕ → Bool} {a b c : ℕ} (l : RowSpan ok a b) (r : RowSpan ok b c) :
    RowSpan ok a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact l i hlo h
  · exact r i (by omega) hhi

def rowBlock (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, start => ok start && rowBlock ok n (start+1)

theorem rowBlock_sound (ok : ℕ → Bool) (len start : ℕ) (hh : rowBlock ok len start=true) :
    RowSpan ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [rowBlock,Bool.and_eq_true] at hh
    intro i hlo hhi
    by_cases hi : i=start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)

def recognizedBy (rowAt indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := rowAt i
  decide (i<size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base

theorem recognizedBy_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (rowAt indexOf : ℕ → ℕ)
    (size : ℕ) (hRows : RowSpan (fun i => rowCheck bound primeOK reject (rowAt i)) 0 size)
    (d k l b : ℕ) (hit : recognizedBy rowAt indexOf size d k l b=true) :
    verify bound primeOK reject d k l b=true := by
  simp only [recognizedBy,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := hit
  have h := hRows (indexOf b) (by omega) hi
  simpa only [rowCheck,hd,hk,hl,hb] using h

end A340230.PrimePower
end

section

namespace A340230.PrimeFilter

/-- Modular binary exponentiation. The fuel counts exponent bits. -/
def powLoop (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e=0 then acc % modulus else
      powLoop modulus fuel (if e%2=1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)

theorem powLoop_eq (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    powLoop n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [powLoop,he]
  | succ fuel ih =>
    by_cases hz : e=0
    · simp [powLoop,hz]
    rw [powLoop,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have hsq : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2=1
    · rw [if_pos he]
      have hmod := (Nat.mod_modEq (acc*a) n).mul hsq
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1=e by omega]
      rw [eq] at hmod
      exact hmod
    · rw [if_neg he]
      have hmod := (Nat.ModEq.refl acc).mul hsq
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2)=e by omega]
      rw [eq] at hmod
      exact hmod

/-- A one-sided Fermat test. Its rejection proves compositeness. -/
def fermatTwo (n : ℕ) : Bool := powLoop n 38 1 2 (n-1) == 1

theorem fermatTwo_prime {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hhi : p ≤ 2^38) :
    fermatTwo p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [fermatTwo, powLoop_eq p 38 1 2 (p-1) (by omega),h]


/-- Product of the primes through 997. The sole mathematical fact used about
the stored integer is its verified divisibility into 997 factorial. -/
def smallMask : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

set_option maxRecDepth 4096 in
private theorem smallMask_dvd : smallMask ∣ (997 : ℕ).factorial := by decide +kernel

/-- The trial mask covers the small divisors needed for the factor enumeration.
For a large input, the test may pass composites. This is safe for enumeration. -/
def trialMask : ℕ := 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6

def possiblePrime (p : ℕ) : Bool :=
  if p ≤ 167 then (0x8820a00a08800228a20208828828208a20a08a28ac).testBit p
  else p.gcd trialMask == 1

private theorem trialMask_dvd : trialMask ∣ (167 : ℕ).factorial := by decide +kernel
private theorem possiblePrime_small : ∀ n : Fin 168,
    n.val.Prime → possiblePrime n.val = true := by decide +kernel

theorem possiblePrime_prime (p : ℕ) (hp : p.Prime) : possiblePrime p = true := by
  by_cases h : p ≤ 167
  · exact possiblePrime_small ⟨p,by omega⟩ hp
  · have hno : ¬p ∣ trialMask := fun d => h (hp.dvd_factorial.mp (d.trans trialMask_dvd))
    simp [possiblePrime,h,hp.coprime_iff_not_dvd.mpr hno]

def viable (m : ℕ) : Bool :=
  let half := (m+1)/2
  (m%48 == 37 || m%768 == 637) &&
  (m%9 == 1 || m%9 == 4 || m%81 == 25 || m%81 == 52) &&
  (decide (m ≤ 1994) || (m*half).gcd smallMask == 1) &&
  fermatTwo m && fermatTwo half

theorem viable_of {m : ℕ} (hm : m.Prime) (hh : ((m+1)/2).Prime) (hu : m ≤ 2^38)
    (h₂ : m%48=37 ∨ m%768=637)
    (h₃ : m%9=1 ∨ m%9=4 ∨ m%81=25 ∨ m%81=52) : viable m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd smallMask=1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have cop (p : ℕ) (hp : p.Prime) (big : 997<p) : p.Coprime smallMask :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans smallMask_dvd))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨cop m hm (by omega), cop _ hh (by omega)⟩)
  simp only [viable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,fermatTwo_prime hm (by omega) hu⟩,
    fermatTwo_prime hh (by omega) bound⟩

end A340230.PrimeFilter
end

section


namespace A340230.PrimeGaps

open PrimePower

private def word0 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x83105187001083001083105001083105187001083001083]

private def word1 : Array ℕ := #[0x28b00108310518720900108310518720928b30d001083001, 0x209001001083001001083105187209001001083105187209, 0x108300100108300108310518720928b30d001083105187, 0x30d38f41149300108300100108300108310518720928b30d, 0x8310518720900108310518700108300108310518720928b, 0x20928b30d001083105001083105001083001083105187001, 0x1083105187001083105001083105001083001083105187, 0x20900100108310500108300108310518720928b001083105, 0x187209001001083105187209001083105001001083105187, 0x108310518720928b30d38f411001083105001001083105, 0x105001083105187001083105001083105001083001001083, 0x108310518720928b30d38f411493515001083105001083, 0x105001083105187209001083105187001083105187209001, 0x8300108310518720928b001083105187001083105001083, 0x8310518720928b001083105001001083105001083105001, 0x100108310518720928b30d38f411001083105187209001, 0x20928b001083001001083001083105001001083105001083, 0x49351559761969b71d79f821001083105001001083105187, 0x18700108310500108310500108310518720928b30d38f411, 0x8310518720900108310518720928b30d38f411001083105, 0x108310500108300100108300108310518720928b30d001, 0x108310518720928b001083105001001083001083105187, 0x20928b001083105001083001001083001001083105187209, 0x20928b00108310518700108310518720928b001083105187]

private def word2 : Array ℕ := #[0x1083105187001083105001083001083105001083105187, 0x8300108310518720928b30d001083001083105187001083, 0x187209001083105001001083105001083001001083105001, 0x108310500108310518720928b30d38f411493001083105, 0x8300108310518720928b30d38f411493515597001001083, 0x18720900100108310518720928b001083105187209001001, 0x1083105001083105001083105001083105187001083105, 0x28b00100108300108310500108310518720928b30d38f411, 0x108310518720928b001083105187209001083105187209, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83105187209001001083001001083001083105001083105, 0x30d38f41100108310500108310500108310518720928b001, 0x100108310518720928b30d38f00100108310518720928b, 0x10518700108310500108310518720928b30d38f411493515, 0x83105001083105187001083001001083001083105001083, 0x18720928b30d001083105187209001001083105187209001, 0x8310518720928b001083105001083105187209001083105, 0x108310518720928b001083105187209001001083001001, 0x100108300108310500100108310518720928b30d38f001, 0x10518720928b30d38f411001083105187001083105187209, 0x108300108310518720928b30d38f411493515597001083, 0x100108310518720928b30d38f001083105187001083105, 0x8300100108310518720928b30d38f001083105187001083, 0x18720928b001083001083105001083105001083105187001]

private def word3 : Array ℕ := #[0x10500108310518720928b30d38f411493515001001083105, 0x10518720928b30d001083105001083001083105001001083, 0x1083105001083001083105001001083001083105001083, 0x18720928b30d00108310500108310500108310518720928b, 0x10518700108310518720928b001083105001083001083105, 0x20928b30d38f411493515597619001083001083105001083, 0x10518720900108310518720928b30d38f411001083105187, 0x515001083105001001083105001083001083105187001083, 0x108310518720928b00108310518720928b30d38f411493, 0x28b00108300108310518700108310518720928b30d38f001, 0x8310518720900108310518720928b30d001083105187209, 0x1083001083105001083105001083105187001083001001, 0x1083105001001083001083105187001083105001083001, 0x83001083105187001083105187209001001083105187209, 0x18720928b00108310518720900108310518720928b30d001, 0x10518720928b30d38f001001083001083105001001083105, 0x10518700108310500108300108310518720928b30d001083, 0x108310518720928b30d38f411001083001083105001083, 0x187001083105001083105001083105187209001083105187, 0x28b30d00108310518720928b001083105187209001083105, 0x61969b001001083105001083105001083001083105187209, 0x10518720900100108310518720928b30d38f411493515597, 0x8300108310518720928b30d001083001083105187001083, 0x20928b00108310500108310518720928b001083105187001]

private def word4 : Array ℕ := #[0x18720928b30d38f411493001083105001083001083105187, 0x8310518720928b30d38f001001083105187209001083105, 0x108300108310518720928b30d38f411493515597619001, 0x10518720928b00108300108310500108310518720928b001, 0x515001083105187001083001083105187001083105001083, 0x20928b00100108300100108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001083105187, 0x83105001083001083105001083105001083105001001083, 0x108310518720928b00108300108310518720928b001001, 0x100108310518720928b30d38f001001083105187209001, 0x28b30d38f41149300108310500108310518720928b30d38f, 0x8310518700108310518720928b30d38f001083105187209, 0x10518720928b30d38f411493515001001083001001083001, 0x20900108310500108310518720928b001083105187001083, 0x187209001083105001001083105001083001001083105187, 0x100108310518720900108310518720928b001001083105, 0x8300108310500108310518720928b30d001083105187209, 0x30d38f001083105001083105001083105187001083105001, 0x30d00108300100108310518720928b00108310518720928b, 0x20900108310518700108300108310500108310518720928b, 0x493515001083105001083105001083105187001083105187, 0x10518720900100108310500108310518720928b30d38f411, 0x38f41100108310500108300108310518720928b30d001083, 0x20928b30d00108310518720900100108310518720928b30d]

private def word5 : Array ℕ := #[0x18720928b30d001083105187209001001083001083105187, 0x10518720928b30d38f411001083105187001083001083105, 0x20928b001001083105001083001001083105001083001083, 0x108310518720928b30d38f411493001083001083105187, 0x8310518720928b00108310518720928b30d38f411493515, 0x493515001083105001001083105001083105001083001001, 0x28b30d38f00108310500100108310518720928b30d38f411, 0x10500100108310518720928b001083105001083105187209, 0x108310518720928b30d38f00108310518720928b001083, 0x100108300108310518720928b30d001083105001083001, 0x28b30d38f41149351559700108310518720928b30d38f411, 0x187209001001083105001083105187209001083105187209, 0x105001083105187209001001083105187209001001083105, 0x83105001083105187209001001083105187209001001083, 0x20928b30d38f41149351559761969b71d001083105187001, 0x187001083105187209001001083105187209001083105187, 0x20928b30d38f411001083105187209001083105001083105, 0x18720928b00108310518720928b001083105001083105187, 0x108310500108310518720928b30d38f411001001083105, 0x8310518720928b30d38f411001083105001083105001083, 0x8310500108310518720928b30d001083105187209001001, 0x10518720928b30d38f411493515597001083001001083001, 0x20928b30d38f00108310500108310518720928b001001083, 0x38f411001083105001083105001083105187001083105187]

private def word6 : Array ℕ := #[0x100108310518720928b30d38f00108310518720928b30d, 0x83105187209001083105001083105001001083105001083, 0x108310518720928b00108310518720928b001083105001, 0x41100108300108310500100108310518720928b30d38f411, 0x41149351559700108310518700108310518720928b30d38f, 0x108310500108300100108300108310518720928b30d38f, 0x108310518720928b30d00108300108310518720928b001, 0x20900108310518720928b30d38f41149351559761969b71d, 0x20928b30d00108310518720928b001083105001083105187, 0x10518720928b001083105187209001083105001083105187, 0x209001083105001083105187001083105001083001001083, 0x8310500108310518720928b30d001083001001083105187, 0x1001083105187209001001083105001083001083105001, 0x10518700108310518720928b00108310518720928b30d38f, 0x108310500108300108310518720928b30d38f411001083, 0x108310500108310500108310500100108310518720928b, 0x8310500108310518720928b30d38f41149351559761969b, 0x18720900108310518700108300108310518720928b30d001, 0x30d38f41100108310518720928b001083105187001083105, 0x38f41149351559700108300100108300108310518720928b, 0x108310500108310518720928b00108310518720928b30d, 0x30d00108310500108310500108310518720928b30d38f001, 0x10518720928b30d00108310518720900108310518720928b, 0x18720928b30d38f41149351559761969b71d001083001083]

private def word7 : Array ℕ := #[0x1083105187001083105001083105001083105001083105, 0x8300108310500108310518720928b001001083001083105, 0x108310518720928b30d38f411493515001083105001001, 0x100108310518720928b30d38f411001083001001083105, 0x59761900108300108310500100108310518720928b001083, 0x8310500108310500108310518720928b30d38f411493515, 0x61969b71d79f001083105187209001083105187001083001, 0x20928b30d38f00108310518720928b30d38f411493515597, 0x187209001001083001001083001083105001001083105187, 0x18700108300108310500108310518720928b30d001083105, 0x28b30d38f411493001083105001083105187209001083105, 0x51559761969b71d001083105001001083001083105187209, 0x108310518700108300108310518720928b30d38f411493, 0x105001083105187001083105001083105001083105187209, 0x8310500100108310500108300108310518720928b001083, 0x28b30d38f001001083105187209001001083105001083001, 0x10518720928b30d38f411493001083105001083105187209, 0x8310518720928b30d00108310518720928b001083001083, 0x10500108310518720928b30d38f41149351559761969b001, 0x38f41100108300108310518720928b30d38f411493001083, 0x108300108310500108310518700108310518720928b30d, 0x108310500108310500108310518720928b30d001083105, 0x8310518720928b001083105187209001001083105187209, 0x1083105187209001001083105187209001083105187001]

private def word8 : Array ℕ := #[0x59700108310518720900108310518720928b001083105187, 0x10518700108300100108310518720928b30d38f411493515, 0x20928b30d38f411001083105187001083001083105001083, 0x1001083105001083105001083105187209001083105187, 0x20900100108310518720928b001083105187209001083105, 0x83105187001083105001083105001083105001083105187, 0x1083105001001083105001083105187209001083105001, 0x597001083105187001083105187209001083105001083105, 0x49351500108310500108310518720928b30d38f411493515, 0x18720928b30d38f41100100108310518720928b30d38f411, 0x69b71d001083105187209001083105187001083001083105, 0x8310518700108310518720928b30d38f411493515597619, 0x10518720900100108300108310518720928b30d38f411001, 0x20928b30d38f411001083001083105001001083105001083, 0x38f41100108310518720928b001083105187001083105187, 0x10500108310518720928b30d38f00108310518720928b30d, 0x8310518720900108310500108310518720928b001001083, 0x1083105187209001083105001001083105187209001001, 0x28b30d38f41149351559700108300108310518720928b30d, 0x20900100108310518720928b30d38f001001083105187209, 0x20928b30d38f411493001083105187209001001083105187, 0x28b30d38f001083105187001083001001083001083105187, 0x10518720928b001001083105001083105001083105187209, 0x108300108310518700108310518720928b30d38f001083]

private def word9 : Array ℕ := #[0x10518720928b30d38f41149351559761969b71d001083105, 0x83105001083001083105001001083105187209001001083, 0x18720928b001083001083105001083105187001083105001, 0x108310518720928b001083105187001083105001083105, 0x20900108310518720928b00108310518720928b30d001083, 0x108310518720928b30d38f411493515597001083105187, 0x41149351500100108310500108310518720928b001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x20928b30d001083105001083105187209001083105187209, 0x187001083105187209001083105001001083001083105187, 0x51559761969b71d001083105001083001083105001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x10518720900108310518720928b001001083105187209001, 0x28b30d38f41100100108310518720928b30d38f001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x28b30d38f00108310500108310518720928b30d38f411001, 0x8310500108310518720928b30d38f411001083105187209, 0x108310500108300108310518720928b30d38f411001001, 0x105001083105187209001083105187001083105187209001, 0x209001001083105001083001083105187001083105001083, 0x108310500108300108310518720928b001001083105187, 0x18720928b30d00108300108310518720928b001001083105, 0x8310500108300108310518720928b30d38f411001083105, 0x8310518700108300108310518720928b30d38f411493001]

private def word10 : Array ℕ := #[0x18720928b30d001083001083105187001083001083105001, 0x28b00108310518720928b30d001083001083105001083105, 0x38f41149351559761969b71d001001083001083105187209, 0x28b30d38f41149351559700108300108310518720928b30d, 0x8310518720928b001083105001083105001083105187209, 0x8310500108310518720928b30d00108310518720928b001, 0x10500108310518720928b30d38f411001083001001083001, 0x8300108310500108310518700108310518720928b001083, 0x69b71d00108310518720928b00100108310518720928b001, 0x28b30d38f00108310518720928b30d38f411493515597619, 0x20928b30d38f411493515001083105001001083105187209, 0x18720900108310500108310518720928b30d001083105187, 0x18700108300100108310500108310518720928b001083105, 0x515597001083105001083105001083105187209001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x108310518720928b001083105187001083001083105001, 0x20900100108310518720900108310518720928b30d38f411, 0x20928b30d38f411493001083105001083001001083105187, 0x108310518720928b30d001083001083105001083105187, 0x28b00108310500108310518720928b30d001083001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x105187209001083105187001083105001083105187209001, 0x10518720928b30d38f41149351559761969b71d001001083, 0x108300108310518720928b001001083105001083001083]

private def word11 : Array ℕ := #[0x59761969b71d79f82100108310500108310518720928b30d, 0x8310518720928b00108310518720928b30d38f411493515, 0x1083001001083105187209001083105001083105187001, 0x18700108310518720900108310518720928b30d38f411493, 0x8310518720900100108310518720928b30d38f001083105, 0x8310518720928b00100108300108310518720928b30d001, 0x18700108310500108310518720928b30d38f001083105001, 0x105187001083105001083001083105187001083001083105, 0x8310500108310518720928b001083105001083105001083, 0x30d38f411001083105187001083105001083105001083001, 0x10518720928b30d38f41149300108300108310518720928b, 0x108310518720900100108310518720928b001083001083, 0x100108310518720928b001083105187209001001083105, 0x71d00108310500108310518720928b30d38f411493001083, 0x8310500108310518720928b30d38f41149351559761969b, 0x10518720928b001083105187209001083105187001083001, 0x20928b30d38f41149351559761969b001001083105001083, 0x18720928b30d38f001001083001083105001001083105187, 0x10518720900108310500100108310518720928b001083105, 0x10518720928b30d38f411493515597001083105187001083, 0x20928b30d38f41100108310500108310518720928b001083, 0x108310518720928b30d001083001083105001083105187, 0x10500108310518700108310518720928b001083001083105, 0x18720928b00108310500108300108310518720928b001083]

private def word12 : Array ℕ := #[0x28b30d38f00100108310518720928b001083105001083105, 0x8300108310518720928b30d38f411493001083105187209, 0x108310518720928b30d38f411001083105187209001001, 0x100108300108310518720928b30d001083001083105187, 0x8310500108310518720928b30d38f411493515001083105, 0x18720900108310500108310500108310518720928b30d001, 0x1001083001001083105187209001001083105001083105, 0x8310500108300100108310518720928b30d38f411493515, 0x20928b30d00108310500108310518720928b001083105001, 0x10500108310518720928b001083105187209001083105187, 0x51559761969b71d79f8218a3001083001083105187001083, 0x8310518720928b30d00108310518720928b30d38f411493, 0x100108310500108300108310500108310518720928b001, 0x38f00108310518720928b00108310500108310518720928b, 0x8310518700108310518720900100108310518720928b30d, 0x18720928b00100108310518720928b30d38f411493515001, 0x20928b30d38f411001083105001083001083105001083105, 0x108300108310500108310518720928b001001083105187, 0x18720928b00108310500108310518700108310518720928b, 0x8310500108310518720928b001083105001083001083105, 0x108300108310518720928b00108310518720928b001001, 0x10518720928b30d38f00108310500108310518720928b30d, 0x411001083105187001083105187209001001083105001083, 0x61969b71d79f82100108310500108310518720928b30d38f]

private def word13 : Array ℕ := #[0x59761969b00100108310518720928b30d38f411493515597, 0x38f41149351500100108310518720928b30d38f411493515, 0x108310518720900100108310500108310518720928b30d, 0x108310518700108300108310500100108310518720928b, 0x20900100108310500108310518720928b30d38f411493515, 0x83105187001083105001083001083105187001083105187, 0x10518720928b30d38f41100108310518720928b001083001, 0x10518720928b30d38f41149300108310518720928b001083, 0x1083001083105187001083105001083105001083001083, 0x100108310518720928b00108310518720928b30d38f001, 0x83001001083105187209001083105187001083105187209, 0x8310518720928b00108310518720928b30d001083105001, 0x108310518700108310518720928b30d38f411493515001, 0x8300100108310518720928b30d38f41149351559761969b, 0x108300100108300108310518720928b30d38f411493001, 0x10518720928b00108310518720900108310518720928b30d, 0x8310518720928b30d38f00108310518720928b001001083, 0x108310518720928b30d38f41149351559761969b001001, 0x18700108310518720928b30d38f411493515001083105187, 0x10518720928b30d001083105001083105001083001083105, 0x8310500108310518720928b001083105187001083001083, 0x108310518720928b30d38f411493001083001083105001, 0x10518720928b00100108310518720928b30d38f411001083, 0x8310518720928b30d001083105001083001083105001083]

private def word14 : Array ℕ := #[0x18700108310518720900108310518720928b30d38f411001, 0x41149351559761969b71d79f001083105187209001083105, 0x108310518720900108310500108310518720928b30d38f, 0x10518720928b30d38f001083105001001083105001083105, 0x69b00108310500108310518720928b001001083105001083, 0x18720900100108310518720928b30d38f411493515597619, 0x10500108310518720928b30d38f001083105187001083105, 0x515597001083105187209001083105001083105187001083, 0x20928b30d38f41149300108310518720928b30d38f411493, 0x1001083105187209001001083105187209001083105187, 0x28b30d38f41149300108310500108300108310518720928b, 0x38f41100108310518720928b001001083001083105187209, 0x10518720900100108310518720900108310518720928b30d, 0x38f00108310518720928b30d38f411493001083001001083, 0x20928b30d38f41149351559761900108310518720928b30d, 0x28b001083001083105001083105187001083001083105187, 0x10518720928b001083105187001083105001083105187209, 0x8310518700108300108310500108310518720928b001083, 0x28b30d38f00100108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d001083105187209, 0x108310518720928b00108310518720928b001083105001, 0x30d38f41149300108300108310500108310518720928b30d, 0x8310500108310518720928b00108300108310518720928b, 0x108310518720928b30d38f001083105001083105001001]

private def word15 : Array ℕ := #[0x100108310518720928b30d38f411493515001083105187, 0x10518700108310518720928b30d38f41149351559761969b, 0x8310518720928b30d38f411493001083001083105001083, 0x28b30d38f41149351559700108310518720928b001083001, 0x8300108310518720928b30d38f411493001083105187209, 0x18720928b30d38f001001083105187209001083105187001, 0x108310518720928b00108310518720928b001001083105, 0x8310518720928b30d38f41149351559761969b71d79f821, 0x108310500108310518720928b001083105001083001001, 0x1083105001001083001083105001083105187001083105, 0x41149300108300108310518720928b30d38f411493515597, 0x108310500108310518720900108310518720928b30d38f, 0x10500108310500108300108310518720928b30d001083105, 0x8310518720900108310500108310518720928b001001083, 0x20928b30d38f411493001083105001083105187209001001, 0x18720928b30d38f411493515597619001083001083105187, 0x20928b30d38f411493515001083105001001083001083105, 0x8310518720928b30d38f411493515597001001083105187, 0x411493515597001083105001083001001083105001083001, 0x8300108310518700108310500108310518720928b30d38f, 0x18720928b30d38f41149351559761969b71d79f821001001, 0x10518720928b30d38f001083105187001083105001083105, 0x20900100108310518720900100108310518720928b001083, 0x83105187001083001083105187001083105001083105187]

private def word16 : Array ℕ := #[0x10518720928b30d38f41149351500108310518720928b001, 0x59761900108300108310518720928b30d001083105001083, 0x20928b00100108300108310518720928b30d38f411493515, 0x187001083001083105187001083105187209001083105187, 0x10518720928b30d00108300108310518720928b001083105, 0x108310500108310518720928b30d38f001083105001083, 0x1083105187001083105001083105001083001083105187, 0x10500100108310518720928b001083105187209001083105, 0x8310518700108310518720928b30d38f001083105001083, 0x10518720900108310518720928b001083105001083105001, 0x8300108310518720928b30d38f411001083105001001083, 0x108310518720928b001083105001083105001083105001, 0x108310500108310518700108310518720928b30d38f411, 0x10518720928b30d38f411001083105187001083105187209, 0x38f41100108310500108310518720928b30d001083001083, 0x108310518700108310518720900108310518720928b30d, 0x28b00108310500100108310518720928b001083105187209, 0x69b71d79f8218a300108310518720928b001083105187209, 0x10500108300108310518720928b30d38f411493515597619, 0x38f411001083001001083105001083001083105187001083, 0x108310500108310518720928b00108310518720928b30d, 0x28b30d38f411001083001083105001083105001083105187, 0x28b30d38f411493515597001001083001001083105187209, 0x20928b30d001083105001083105001083001083105187209]

private def word17 : Array ℕ := #[0x18720928b30d38f41149351559761969b71d001083105187, 0x8310518720928b001083105001083001083105001083105, 0x108300108310518720928b30d38f411493001083105001, 0x1083105001083105001083105187001083001083105187, 0x8310518720928b30d38f41149351559761969b71d001083, 0x8310518700108310518720928b001083105187209001001, 0x30d38f411493515597001083105187001083105187209001, 0x8300108310518720928b00108310500108310518720928b, 0x61969b00100108310500108300108310518720928b30d001, 0x18720928b30d00108310518720928b30d38f411493515597, 0x10518720928b00100108310518720928b30d38f001083105, 0x8310518720928b30d38f411493001083001083105001083, 0x187001083105001083105001083105001083105187209001, 0x28b30d00108310518720928b001083105187209001083105, 0x8310518720928b30d001083105187209001083105187209, 0x108310518720928b30d00108310518720928b30d38f001, 0x38f00108310500108310518720928b30d001083105187209, 0x8310500108310518700108310500108310518720928b30d, 0x18720928b30d38f41149300108310518720928b30d38f001, 0x83001001083001083105001001083105187209001083105, 0x8310500100108310518720900100108310518720928b001, 0x100108310500108310518720928b30d38f411493515001, 0x20900108310518700108310518720928b30d38f411001083, 0x18720928b30d38f411493515001083105187001083105187]

private def word18 : Array ℕ := #[0x10518720928b30d38f411001083105187209001001083105, 0x38f41100108300100108300108310518720928b30d001083, 0x8310518700108310500108300100108310518720928b30d, 0x30d38f41149351559761969b71d001001083105187209001, 0x38f41149351559761969b71d00108300108310518720928b, 0x38f41100100108310518720900100108310518720928b30d, 0x10518720928b30d38f41100108300108310518720928b30d, 0x8310518720900108310518720928b30d001083105001083, 0x8218a300108310518720928b30d38f411493001083001001, 0x108310518720928b30d38f41149351559761969b71d79f, 0x8300108310518720928b30d001083105001083001083105, 0x108310518720900108310518720928b30d38f411493001, 0x10518720928b30d38f41149351500108310518720928b30d, 0x28b30d38f41149351559761969b71d001001083105001083, 0x108310518720900108310518720928b001083105187209, 0x18720928b30d00108300100108310518720928b30d38f411, 0x8310518720928b30d38f411493515001083105001083105, 0x8310518720928b00100108310518720928b30d38f411001, 0x1083105187001083001083105187001083001083105001, 0x41100108310518720928b001001083105187209001083105, 0x20928b30d00108310518720900108310518720928b30d38f, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83001083105001001083105001083105001083001083105, 0x108310518720928b30d38f41149351559761969b001001]

private def word19 : Array ℕ := #[0x10500108310518720928b30d38f41149351559761969b001, 0x8300108310518720928b30d001083105001083001001083, 0x30d38f00108310518720928b30d00108310518720928b001, 0x10500108300108310518720928b30d00108310518720928b, 0x83105001083105001083001083105001083105187001083, 0x1083001083105187001083001083105187001083105001, 0x18700108310518720928b30d38f00108310518720928b30d, 0x10518700108310518720928b001083001083105001083105, 0x108310518720900100108310518720928b30d38f001083, 0x30d38f411493515597619001083105001083001083105187, 0x10518700108310518720900108310500108310518720928b, 0x20928b30d00108310518720928b001083105001083001083, 0x18720928b30d38f41149351559761969b71d001083105187, 0x38f41149351500108310518720928b30d001083001083105, 0x8310518720928b00108310518700108310518720928b30d, 0x105001083105187209001083105187001083105001083001, 0x8310500108310518720900108310518720928b30d001083, 0x18720928b00108310518720928b001083105187209001001, 0x108310500108310500108310518720928b30d001083105, 0x8310500108310518720900108310518720928b30d38f411, 0x108300108310518720928b30d38f411001083105187001, 0x105187209001001083105187209001083105001001083105, 0x83105187209001083105001083105001083105187001083, 0x108310518720900108310518720928b30d38f411001001]

private def word20 : Array ℕ := #[0x108310518700108310500108300108310518720928b001, 0x10518720928b30d00108310518720928b001083105187209, 0x18720900108310518700108300108310518720928b001083, 0x18720928b30d38f411493001083105001083105001083105, 0x20928b30d38f00108310518720928b30d001083001083105, 0x108310518720900108310518720928b30d001083105187, 0x100108310518720928b001083105187209001083105187, 0x10518720928b00108310500108310518720928b30d38f411, 0x108300100108310518720928b001083105187209001083, 0x108310518700108300108310500108310518720928b001, 0x41149351559761969b71d79f8218a39259a7a29aab001083, 0x18720900100108300100108300108310518720928b30d38f, 0x30d00108310500108310500108310518720928b001083105, 0x8310500108310500108310500108300108310518720928b, 0x51559761969b71d79f8218a3001083105001083105187001, 0x18720928b30d38f41100108310518720928b30d38f411493, 0x10500108310518720928b001001083105001083001083105, 0x8310518720928b30d001083001083105001083105001083, 0x10518720928b00108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d38f411001001083, 0x8310518720928b30d38f411493515597619001083105001, 0x100108300108310518720928b30d38f411493515597001, 0x8310500108300108310518720928b30d001083001001083, 0x108310518720928b30d38f001083105187001083105001]

private def word21 : Array ℕ := #[0x61969b71d79f8218a39259a7a2900100108310518720928b, 0x8300100108300108310518720928b30d38f411493515597, 0x108310500108310518720928b30d38f411493515597001, 0x30d00108300108310518720928b30d38f411001001083105, 0x38f41149351559761969b00108310500108310518720928b, 0x108310518720928b30d38f41100108310518720928b30d, 0x28b00108310518720900108310500108310518720928b30d, 0x71d00108310518720928b001083105001001083105187209, 0x8310500108310518720928b30d38f41149351559761969b, 0x108310518720928b30d001083105001083105001083001, 0x8300108310518720928b30d38f411493515597001001083, 0x20928b30d38f411493515597619001083105001083105001, 0x10518720928b30d38f411001083105187209001083105187, 0x71d001083105001083105001083105187001083105001083, 0x108300108310518720928b30d38f41149351559761969b, 0x28b30d38f00100108310518720928b00108310518720928b, 0x8310518720928b001083001083105001001083105187209, 0x108300108310500100108310518720928b30d38f411001, 0x18720928b00108310518720928b30d38f411493515597619, 0x51559700108300108310518720928b001083105001083105, 0x30d38f41149351559700108310518720928b30d38f411493, 0x100108310500108310518720928b00108310518720928b, 0x20928b30d38f41149351559761969b00108310518720928b, 0x18720928b001083105001083001083105187001083105187]

private def word22 : Array ℕ := #[0x108310500108310518720928b30d38f411001001083105, 0x10518720928b30d38f411493001083105001083105001083, 0x8310500108310500100108310518720928b30d38f001083, 0x10500108310518720900108310518720928b30d38f411001, 0x597001083105001083105001083105187001083001001083, 0x18720928b30d38f00108310518720928b30d38f411493515, 0x105001083105187209001083105187001083105001083105, 0x20928b30d38f41149351500108310518720928b30d001083, 0x108310518720928b30d38f001083105187001083105187, 0x41149351500100108300108310518720928b001001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x30d38f41149351559761969b71d79f821001083105187209, 0x18720928b30d38f41100108310500100108310518720928b, 0x209001083105187001083105001083105001083001083105, 0x8310518720928b30d38f411001083105187001083105187, 0x28b30d38f001083105187001083001001083001083105001, 0x10518720928b00108310518720928b001001083105187209, 0x108300108310518720928b30d38f411001083105001083, 0x18720928b001083105001001083105001083105001083105, 0x10518720928b30d38f411493001083105187209001083105, 0x8310518720928b30d38f41100108310518720928b001083, 0x100108310518720928b30d38f001001083105001083001, 0x69b71d00108300108310518720928b30d001083105187209, 0x18720900100108310518720928b30d38f411493515597619]

private def word23 : Array ℕ := #[0x30d38f41149351559700100108310518720928b001083105, 0x8310518720928b30d38f00108310500108310518720928b, 0x8310518720928b001001083105187209001083105187001, 0x100108310500108310518720928b30d38f411493515001, 0x10518720928b30d38f41149300108310518720928b30d38f, 0x20928b00108310518720928b001001083105187209001083, 0x10518720900108310518720928b30d38f411001083105187, 0x8310518720900100108310500108310518720928b001083, 0x18720928b30d38f411001083105187209001083105001001, 0x10500108300108310500108310518720928b001001083105, 0x69b00108310518720928b30d38f411493515597001001083, 0x108300100108310518720928b30d38f411493515597619, 0x28b00108310518720928b30d38f001001083105187209001, 0x20928b30d38f411493515001083105187001083105187209, 0x1083105187209001001083001083105001001083105187, 0x18720928b00108310518720928b30d38f411493001083105, 0x10518720928b001083105187001083105187209001083105, 0x30d38f411001083001083105001083105001083105001083, 0x41100108310518720928b00108300100108310518720928b, 0x10500108310518720928b00100108310518720928b30d38f, 0x18720928b00108310518720928b30d38f001001083001083, 0x108310518720928b30d00108310518720928b001083105, 0x8300108310518720928b30d38f411001083105187001083, 0x8310500108310518720928b30d00108310518720928b001]

private def word24 : Array ℕ := #[0x493001083001083105001083105187001083001083105001, 0x20900108310518720928b00108310518720928b30d38f411, 0x30d38f00100108300108310518720928b30d001083105187, 0x61969b71d00108310518720928b00100108310518720928b, 0x8310500108300108310518720928b30d38f411493515597, 0x38f41149300108310518720928b30d38f411493515597001, 0x18720928b30d38f41149351559700108310518720928b30d, 0x10518720928b001083105187001083105187209001083105, 0x108310500108310518720928b001083105187209001083, 0x18700108310500108310518720928b00108310518720928b, 0x10518720928b30d00108310518720928b30d38f001083105, 0x61969b71d79f8218a3001083105001083001083105001083, 0x30d38f41149300108310518720928b30d38f411493515597, 0x51559761969b71d00108310518720900108310518720928b, 0x108310518720928b00108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001001083001, 0x10500108310518720928b30d00108310518720928b001083, 0x8310518700108310518720928b30d38f411493515001083, 0x30d00108310500108310518720928b30d38f411001083001, 0x8300108310518720928b30d38f41100108310518720928b, 0x49351559761969b71d79f821001083105001001083105001, 0x10518720928b30d38f41100108310518720928b30d38f411, 0x38f41100108310500108310518720928b30d38f001001083, 0x20928b30d38f41149351559700100108310518720928b30d]

private def word25 : Array ℕ := #[0x108310518720928b001083105001001083001083105187, 0x10518700108310518720900108310518720928b001083105, 0x18720928b00108310518720928b30d38f001083105001083, 0x18720928b30d001083105187209001083105187001083105, 0x38f41149351559761969b71d79f8218a39259a7001083105, 0x108300108310500100108310500108310518720928b30d, 0x100108300108310518720928b30d00108310518720928b, 0x83105187209001083105001083105187001083001001083, 0x83105001083105001083105001001083105001083105001, 0x30d38f41149351559700108310500108310518720928b001, 0x8310518720900100108310518720900108310518720928b, 0x108310500108310500108310518720928b001083105001, 0xbafc31cb300108310500108310500108310518720928b30d, 0x38f41149351559761969b71d79f8218a39259a7a29aabb2d, 0x8310518720928b30d38f41149300108310518720928b30d, 0x187001083105187209001001083105187209001083105001, 0x20928b00108310518720928b001083105187209001083105, 0x8310518720928b30d001083001083105001001083105187, 0x18720928b00108310518700108310518720928b30d38f001, 0x8310518720928b30d38f411493515001083105001083105, 0x493515001083105001083105187001083105187209001001, 0x28b30d38f41149351500100108310518720928b30d38f411, 0x83105187209001083105187001083105001083105187209, 0x420c400100108310518720928b00108310518720928b001]

private def word (i : ℕ) : ℕ :=
  let j := i/24
  ((if j<13 then (if j<6 then (if j<3 then (if j<1 then word0 else (if j<2 then word1 else word2)) else (if j<4 then word3 else (if j<5 then word4 else word5))) else (if j<9 then (if j<7 then word6 else (if j<8 then word7 else word8)) else (if j<11 then (if j<10 then word9 else word10) else (if j<12 then word11 else word12)))) else (if j<19 then (if j<16 then (if j<14 then word13 else (if j<15 then word14 else word15)) else (if j<17 then word16 else (if j<18 then word17 else word18))) else (if j<22 then (if j<20 then word19 else (if j<21 then word20 else word21)) else (if j<24 then (if j<23 then word22 else word23) else (if j<25 then word24 else word25))))))[i%24]?.getD 0

def gap (n : ℕ) : ℕ := if n<19968 then (word (n/32) >>> (6*(n%32)))%64 else 0

private def linked (n : ℕ) : Bool := gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)

set_option maxRecDepth 4096 in
private def cert0 : RowCertificate linked 0 128 :=
  ⟨rowBlock_sound linked 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert128 : RowCertificate linked 128 256 :=
  ⟨rowBlock_sound linked 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert256 : RowCertificate linked 256 384 :=
  ⟨rowBlock_sound linked 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert384 : RowCertificate linked 384 512 :=
  ⟨rowBlock_sound linked 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert512 : RowCertificate linked 512 640 :=
  ⟨rowBlock_sound linked 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert640 : RowCertificate linked 640 768 :=
  ⟨rowBlock_sound linked 128 640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert768 : RowCertificate linked 768 896 :=
  ⟨rowBlock_sound linked 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert896 : RowCertificate linked 896 1024 :=
  ⟨rowBlock_sound linked 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1024 : RowCertificate linked 1024 1152 :=
  ⟨rowBlock_sound linked 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1152 : RowCertificate linked 1152 1280 :=
  ⟨rowBlock_sound linked 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1280 : RowCertificate linked 1280 1408 :=
  ⟨rowBlock_sound linked 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1408 : RowCertificate linked 1408 1536 :=
  ⟨rowBlock_sound linked 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1536 : RowCertificate linked 1536 1664 :=
  ⟨rowBlock_sound linked 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1664 : RowCertificate linked 1664 1792 :=
  ⟨rowBlock_sound linked 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1792 : RowCertificate linked 1792 1920 :=
  ⟨rowBlock_sound linked 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1920 : RowCertificate linked 1920 2048 :=
  ⟨rowBlock_sound linked 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2048 : RowCertificate linked 2048 2176 :=
  ⟨rowBlock_sound linked 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2176 : RowCertificate linked 2176 2304 :=
  ⟨rowBlock_sound linked 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2304 : RowCertificate linked 2304 2432 :=
  ⟨rowBlock_sound linked 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2432 : RowCertificate linked 2432 2560 :=
  ⟨rowBlock_sound linked 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2560 : RowCertificate linked 2560 2688 :=
  ⟨rowBlock_sound linked 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2688 : RowCertificate linked 2688 2816 :=
  ⟨rowBlock_sound linked 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2816 : RowCertificate linked 2816 2944 :=
  ⟨rowBlock_sound linked 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2944 : RowCertificate linked 2944 3072 :=
  ⟨rowBlock_sound linked 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3072 : RowCertificate linked 3072 3200 :=
  ⟨rowBlock_sound linked 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3200 : RowCertificate linked 3200 3328 :=
  ⟨rowBlock_sound linked 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3328 : RowCertificate linked 3328 3456 :=
  ⟨rowBlock_sound linked 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3456 : RowCertificate linked 3456 3584 :=
  ⟨rowBlock_sound linked 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3584 : RowCertificate linked 3584 3712 :=
  ⟨rowBlock_sound linked 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3712 : RowCertificate linked 3712 3840 :=
  ⟨rowBlock_sound linked 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3840 : RowCertificate linked 3840 3968 :=
  ⟨rowBlock_sound linked 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3968 : RowCertificate linked 3968 4096 :=
  ⟨rowBlock_sound linked 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4096 : RowCertificate linked 4096 4224 :=
  ⟨rowBlock_sound linked 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4224 : RowCertificate linked 4224 4352 :=
  ⟨rowBlock_sound linked 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4352 : RowCertificate linked 4352 4480 :=
  ⟨rowBlock_sound linked 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4480 : RowCertificate linked 4480 4608 :=
  ⟨rowBlock_sound linked 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4608 : RowCertificate linked 4608 4736 :=
  ⟨rowBlock_sound linked 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4736 : RowCertificate linked 4736 4864 :=
  ⟨rowBlock_sound linked 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4864 : RowCertificate linked 4864 4992 :=
  ⟨rowBlock_sound linked 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4992 : RowCertificate linked 4992 5120 :=
  ⟨rowBlock_sound linked 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5120 : RowCertificate linked 5120 5248 :=
  ⟨rowBlock_sound linked 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5248 : RowCertificate linked 5248 5376 :=
  ⟨rowBlock_sound linked 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5376 : RowCertificate linked 5376 5504 :=
  ⟨rowBlock_sound linked 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5504 : RowCertificate linked 5504 5632 :=
  ⟨rowBlock_sound linked 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5632 : RowCertificate linked 5632 5760 :=
  ⟨rowBlock_sound linked 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5760 : RowCertificate linked 5760 5888 :=
  ⟨rowBlock_sound linked 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5888 : RowCertificate linked 5888 6016 :=
  ⟨rowBlock_sound linked 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6016 : RowCertificate linked 6016 6144 :=
  ⟨rowBlock_sound linked 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6144 : RowCertificate linked 6144 6272 :=
  ⟨rowBlock_sound linked 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6272 : RowCertificate linked 6272 6400 :=
  ⟨rowBlock_sound linked 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6400 : RowCertificate linked 6400 6528 :=
  ⟨rowBlock_sound linked 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6528 : RowCertificate linked 6528 6656 :=
  ⟨rowBlock_sound linked 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6656 : RowCertificate linked 6656 6784 :=
  ⟨rowBlock_sound linked 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6784 : RowCertificate linked 6784 6912 :=
  ⟨rowBlock_sound linked 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6912 : RowCertificate linked 6912 7040 :=
  ⟨rowBlock_sound linked 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7040 : RowCertificate linked 7040 7168 :=
  ⟨rowBlock_sound linked 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7168 : RowCertificate linked 7168 7296 :=
  ⟨rowBlock_sound linked 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7296 : RowCertificate linked 7296 7424 :=
  ⟨rowBlock_sound linked 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7424 : RowCertificate linked 7424 7552 :=
  ⟨rowBlock_sound linked 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7552 : RowCertificate linked 7552 7680 :=
  ⟨rowBlock_sound linked 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7680 : RowCertificate linked 7680 7808 :=
  ⟨rowBlock_sound linked 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7808 : RowCertificate linked 7808 7936 :=
  ⟨rowBlock_sound linked 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7936 : RowCertificate linked 7936 8064 :=
  ⟨rowBlock_sound linked 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8064 : RowCertificate linked 8064 8192 :=
  ⟨rowBlock_sound linked 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8192 : RowCertificate linked 8192 8320 :=
  ⟨rowBlock_sound linked 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8320 : RowCertificate linked 8320 8448 :=
  ⟨rowBlock_sound linked 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8448 : RowCertificate linked 8448 8576 :=
  ⟨rowBlock_sound linked 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8576 : RowCertificate linked 8576 8704 :=
  ⟨rowBlock_sound linked 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8704 : RowCertificate linked 8704 8832 :=
  ⟨rowBlock_sound linked 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8832 : RowCertificate linked 8832 8960 :=
  ⟨rowBlock_sound linked 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8960 : RowCertificate linked 8960 9088 :=
  ⟨rowBlock_sound linked 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9088 : RowCertificate linked 9088 9216 :=
  ⟨rowBlock_sound linked 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9216 : RowCertificate linked 9216 9344 :=
  ⟨rowBlock_sound linked 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9344 : RowCertificate linked 9344 9472 :=
  ⟨rowBlock_sound linked 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9472 : RowCertificate linked 9472 9600 :=
  ⟨rowBlock_sound linked 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9600 : RowCertificate linked 9600 9728 :=
  ⟨rowBlock_sound linked 128 9600 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9728 : RowCertificate linked 9728 9856 :=
  ⟨rowBlock_sound linked 128 9728 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9856 : RowCertificate linked 9856 9984 :=
  ⟨rowBlock_sound linked 128 9856 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9984 : RowCertificate linked 9984 10112 :=
  ⟨rowBlock_sound linked 128 9984 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10112 : RowCertificate linked 10112 10240 :=
  ⟨rowBlock_sound linked 128 10112 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10240 : RowCertificate linked 10240 10368 :=
  ⟨rowBlock_sound linked 128 10240 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10368 : RowCertificate linked 10368 10496 :=
  ⟨rowBlock_sound linked 128 10368 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10496 : RowCertificate linked 10496 10624 :=
  ⟨rowBlock_sound linked 128 10496 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10624 : RowCertificate linked 10624 10752 :=
  ⟨rowBlock_sound linked 128 10624 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10752 : RowCertificate linked 10752 10880 :=
  ⟨rowBlock_sound linked 128 10752 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10880 : RowCertificate linked 10880 11008 :=
  ⟨rowBlock_sound linked 128 10880 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11008 : RowCertificate linked 11008 11136 :=
  ⟨rowBlock_sound linked 128 11008 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11136 : RowCertificate linked 11136 11264 :=
  ⟨rowBlock_sound linked 128 11136 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11264 : RowCertificate linked 11264 11392 :=
  ⟨rowBlock_sound linked 128 11264 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11392 : RowCertificate linked 11392 11520 :=
  ⟨rowBlock_sound linked 128 11392 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11520 : RowCertificate linked 11520 11648 :=
  ⟨rowBlock_sound linked 128 11520 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11648 : RowCertificate linked 11648 11776 :=
  ⟨rowBlock_sound linked 128 11648 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11776 : RowCertificate linked 11776 11904 :=
  ⟨rowBlock_sound linked 128 11776 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11904 : RowCertificate linked 11904 12032 :=
  ⟨rowBlock_sound linked 128 11904 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12032 : RowCertificate linked 12032 12160 :=
  ⟨rowBlock_sound linked 128 12032 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12160 : RowCertificate linked 12160 12288 :=
  ⟨rowBlock_sound linked 128 12160 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12288 : RowCertificate linked 12288 12416 :=
  ⟨rowBlock_sound linked 128 12288 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12416 : RowCertificate linked 12416 12544 :=
  ⟨rowBlock_sound linked 128 12416 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12544 : RowCertificate linked 12544 12672 :=
  ⟨rowBlock_sound linked 128 12544 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12672 : RowCertificate linked 12672 12800 :=
  ⟨rowBlock_sound linked 128 12672 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12800 : RowCertificate linked 12800 12928 :=
  ⟨rowBlock_sound linked 128 12800 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12928 : RowCertificate linked 12928 13056 :=
  ⟨rowBlock_sound linked 128 12928 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13056 : RowCertificate linked 13056 13184 :=
  ⟨rowBlock_sound linked 128 13056 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13184 : RowCertificate linked 13184 13312 :=
  ⟨rowBlock_sound linked 128 13184 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13312 : RowCertificate linked 13312 13440 :=
  ⟨rowBlock_sound linked 128 13312 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13440 : RowCertificate linked 13440 13568 :=
  ⟨rowBlock_sound linked 128 13440 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13568 : RowCertificate linked 13568 13696 :=
  ⟨rowBlock_sound linked 128 13568 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13696 : RowCertificate linked 13696 13824 :=
  ⟨rowBlock_sound linked 128 13696 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13824 : RowCertificate linked 13824 13952 :=
  ⟨rowBlock_sound linked 128 13824 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13952 : RowCertificate linked 13952 14080 :=
  ⟨rowBlock_sound linked 128 13952 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14080 : RowCertificate linked 14080 14208 :=
  ⟨rowBlock_sound linked 128 14080 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14208 : RowCertificate linked 14208 14336 :=
  ⟨rowBlock_sound linked 128 14208 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14336 : RowCertificate linked 14336 14464 :=
  ⟨rowBlock_sound linked 128 14336 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14464 : RowCertificate linked 14464 14592 :=
  ⟨rowBlock_sound linked 128 14464 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14592 : RowCertificate linked 14592 14720 :=
  ⟨rowBlock_sound linked 128 14592 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14720 : RowCertificate linked 14720 14848 :=
  ⟨rowBlock_sound linked 128 14720 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14848 : RowCertificate linked 14848 14976 :=
  ⟨rowBlock_sound linked 128 14848 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14976 : RowCertificate linked 14976 15104 :=
  ⟨rowBlock_sound linked 128 14976 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15104 : RowCertificate linked 15104 15232 :=
  ⟨rowBlock_sound linked 128 15104 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15232 : RowCertificate linked 15232 15360 :=
  ⟨rowBlock_sound linked 128 15232 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15360 : RowCertificate linked 15360 15488 :=
  ⟨rowBlock_sound linked 128 15360 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15488 : RowCertificate linked 15488 15616 :=
  ⟨rowBlock_sound linked 128 15488 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15616 : RowCertificate linked 15616 15744 :=
  ⟨rowBlock_sound linked 128 15616 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15744 : RowCertificate linked 15744 15872 :=
  ⟨rowBlock_sound linked 128 15744 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15872 : RowCertificate linked 15872 16000 :=
  ⟨rowBlock_sound linked 128 15872 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16000 : RowCertificate linked 16000 16128 :=
  ⟨rowBlock_sound linked 128 16000 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16128 : RowCertificate linked 16128 16256 :=
  ⟨rowBlock_sound linked 128 16128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16256 : RowCertificate linked 16256 16384 :=
  ⟨rowBlock_sound linked 128 16256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16384 : RowCertificate linked 16384 16512 :=
  ⟨rowBlock_sound linked 128 16384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16512 : RowCertificate linked 16512 16640 :=
  ⟨rowBlock_sound linked 128 16512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16640 : RowCertificate linked 16640 16768 :=
  ⟨rowBlock_sound linked 128 16640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16768 : RowCertificate linked 16768 16896 :=
  ⟨rowBlock_sound linked 128 16768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16896 : RowCertificate linked 16896 17024 :=
  ⟨rowBlock_sound linked 128 16896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17024 : RowCertificate linked 17024 17152 :=
  ⟨rowBlock_sound linked 128 17024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17152 : RowCertificate linked 17152 17280 :=
  ⟨rowBlock_sound linked 128 17152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17280 : RowCertificate linked 17280 17408 :=
  ⟨rowBlock_sound linked 128 17280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17408 : RowCertificate linked 17408 17536 :=
  ⟨rowBlock_sound linked 128 17408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17536 : RowCertificate linked 17536 17664 :=
  ⟨rowBlock_sound linked 128 17536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17664 : RowCertificate linked 17664 17792 :=
  ⟨rowBlock_sound linked 128 17664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17792 : RowCertificate linked 17792 17920 :=
  ⟨rowBlock_sound linked 128 17792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17920 : RowCertificate linked 17920 18048 :=
  ⟨rowBlock_sound linked 128 17920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18048 : RowCertificate linked 18048 18176 :=
  ⟨rowBlock_sound linked 128 18048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18176 : RowCertificate linked 18176 18304 :=
  ⟨rowBlock_sound linked 128 18176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18304 : RowCertificate linked 18304 18432 :=
  ⟨rowBlock_sound linked 128 18304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18432 : RowCertificate linked 18432 18560 :=
  ⟨rowBlock_sound linked 128 18432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18560 : RowCertificate linked 18560 18688 :=
  ⟨rowBlock_sound linked 128 18560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18688 : RowCertificate linked 18688 18816 :=
  ⟨rowBlock_sound linked 128 18688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18816 : RowCertificate linked 18816 18944 :=
  ⟨rowBlock_sound linked 128 18816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18944 : RowCertificate linked 18944 19072 :=
  ⟨rowBlock_sound linked 128 18944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19072 : RowCertificate linked 19072 19200 :=
  ⟨rowBlock_sound linked 128 19072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19200 : RowCertificate linked 19200 19328 :=
  ⟨rowBlock_sound linked 128 19200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19328 : RowCertificate linked 19328 19456 :=
  ⟨rowBlock_sound linked 128 19328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19456 : RowCertificate linked 19456 19584 :=
  ⟨rowBlock_sound linked 128 19456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19584 : RowCertificate linked 19584 19712 :=
  ⟨rowBlock_sound linked 128 19584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19712 : RowCertificate linked 19712 19840 :=
  ⟨rowBlock_sound linked 128 19712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19840 : RowCertificate linked 19840 19968 :=
  ⟨rowBlock_sound linked 128 19840 (by decide +kernel)⟩

private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert128.checked) (RowSpan.join cert256.checked cert384.checked)) (RowSpan.join (RowSpan.join cert512.checked cert640.checked) (RowSpan.join cert768.checked (RowSpan.join cert896.checked cert1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert1152.checked cert1280.checked) (RowSpan.join cert1408.checked (RowSpan.join cert1536.checked cert1664.checked))) (RowSpan.join (RowSpan.join cert1792.checked cert1920.checked) (RowSpan.join cert2048.checked (RowSpan.join cert2176.checked cert2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert2432.checked cert2560.checked) (RowSpan.join cert2688.checked (RowSpan.join cert2816.checked cert2944.checked))) (RowSpan.join (RowSpan.join cert3072.checked cert3200.checked) (RowSpan.join cert3328.checked (RowSpan.join cert3456.checked cert3584.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert3712.checked cert3840.checked) (RowSpan.join cert3968.checked (RowSpan.join cert4096.checked cert4224.checked))) (RowSpan.join (RowSpan.join cert4352.checked cert4480.checked) (RowSpan.join cert4608.checked (RowSpan.join cert4736.checked cert4864.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert4992.checked cert5120.checked) (RowSpan.join cert5248.checked cert5376.checked)) (RowSpan.join (RowSpan.join cert5504.checked cert5632.checked) (RowSpan.join cert5760.checked (RowSpan.join cert5888.checked cert6016.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert6144.checked cert6272.checked) (RowSpan.join cert6400.checked (RowSpan.join cert6528.checked cert6656.checked))) (RowSpan.join (RowSpan.join cert6784.checked cert6912.checked) (RowSpan.join cert7040.checked (RowSpan.join cert7168.checked cert7296.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert7424.checked cert7552.checked) (RowSpan.join cert7680.checked (RowSpan.join cert7808.checked cert7936.checked))) (RowSpan.join (RowSpan.join cert8064.checked cert8192.checked) (RowSpan.join cert8320.checked (RowSpan.join cert8448.checked cert8576.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert8704.checked cert8832.checked) (RowSpan.join cert8960.checked (RowSpan.join cert9088.checked cert9216.checked))) (RowSpan.join (RowSpan.join cert9344.checked cert9472.checked) (RowSpan.join cert9600.checked (RowSpan.join cert9728.checked cert9856.checked))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert9984.checked cert10112.checked) (RowSpan.join cert10240.checked cert10368.checked)) (RowSpan.join (RowSpan.join cert10496.checked cert10624.checked) (RowSpan.join cert10752.checked (RowSpan.join cert10880.checked cert11008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert11136.checked cert11264.checked) (RowSpan.join cert11392.checked (RowSpan.join cert11520.checked cert11648.checked))) (RowSpan.join (RowSpan.join cert11776.checked cert11904.checked) (RowSpan.join cert12032.checked (RowSpan.join cert12160.checked cert12288.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert12416.checked cert12544.checked) (RowSpan.join cert12672.checked (RowSpan.join cert12800.checked cert12928.checked))) (RowSpan.join (RowSpan.join cert13056.checked cert13184.checked) (RowSpan.join cert13312.checked (RowSpan.join cert13440.checked cert13568.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert13696.checked cert13824.checked) (RowSpan.join cert13952.checked (RowSpan.join cert14080.checked cert14208.checked))) (RowSpan.join (RowSpan.join cert14336.checked cert14464.checked) (RowSpan.join cert14592.checked (RowSpan.join cert14720.checked cert14848.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert14976.checked cert15104.checked) (RowSpan.join cert15232.checked cert15360.checked)) (RowSpan.join (RowSpan.join cert15488.checked cert15616.checked) (RowSpan.join cert15744.checked (RowSpan.join cert15872.checked cert16000.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert16128.checked cert16256.checked) (RowSpan.join cert16384.checked (RowSpan.join cert16512.checked cert16640.checked))) (RowSpan.join (RowSpan.join cert16768.checked cert16896.checked) (RowSpan.join cert17024.checked (RowSpan.join cert17152.checked cert17280.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert17408.checked cert17536.checked) (RowSpan.join cert17664.checked (RowSpan.join cert17792.checked cert17920.checked))) (RowSpan.join (RowSpan.join cert18048.checked cert18176.checked) (RowSpan.join cert18304.checked (RowSpan.join cert18432.checked cert18560.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert18688.checked cert18816.checked) (RowSpan.join cert18944.checked (RowSpan.join cert19072.checked cert19200.checked))) (RowSpan.join (RowSpan.join cert19328.checked cert19456.checked) (RowSpan.join cert19584.checked (RowSpan.join cert19712.checked cert19840.checked))))))))

private theorem gap_step {n : ℕ} (h : 0<gap n) : PrimeFilter.possiblePrime n=false ∧ gap n=gap (n+1)+1 := by
  have low : n<19968 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [linked,Nat.ne_of_gt h] using hl

/-- Skipping a composite interval keeps every possible prime in the enumeration. -/
theorem reach {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤p) : n+gap n≤p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    by_cases hz : gap p=0
    · simp [hz]
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).1
      simp [PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap n=0
    · simpa [hz] using hn
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega

end A340230.PrimeGaps
end

section

namespace A340230.ExactEnumeration

private def select (key t : ℕ) (xs : List ℕ) : List ℕ := if t=key then xs else divisorChoices t

private theorem select_eq {k : ℕ} {xs : List ℕ} (hc : xs=divisorChoices k) (t : ℕ) : select k t xs=divisorChoices t := by
  unfold select; split <;> simp_all

private theorem list1 : [] = divisorChoices 1 := by decide +kernel

private theorem list2 : [2] = divisorChoices 2 := by decide +kernel

private theorem list3 : [3] = divisorChoices 3 := by decide +kernel

private theorem list4 : [2,4] = divisorChoices 4 := by decide +kernel

private theorem list6 : [2,3,6] = divisorChoices 6 := by decide +kernel

private theorem list8 : [2,4,8] = divisorChoices 8 := by decide +kernel

private theorem list9 : [3,9] = divisorChoices 9 := by decide +kernel

private theorem list12 : [2,3,4,6,12] = divisorChoices 12 := by decide +kernel

private theorem list16 : [2,4,8,16] = divisorChoices 16 := by decide +kernel

private theorem list18 : [2,3,6,9,18] = divisorChoices 18 := by decide +kernel

private theorem list24 : [2,3,4,6,8,12,24] = divisorChoices 24 := by decide +kernel

private theorem list32 : [2,4,8,16,32] = divisorChoices 32 := by decide +kernel

private theorem list36 : [2,3,4,6,9,12,18,36] = divisorChoices 36 := by decide +kernel

private theorem list48 : [2,3,4,6,8,12,16,24,48] = divisorChoices 48 := by decide +kernel

private theorem list64 : [2,4,8,16,32,64] = divisorChoices 64 := by decide +kernel

private theorem list72 : [2,3,4,6,8,9,12,18,24,36,72] = divisorChoices 72 := by decide +kernel

private theorem list96 : [2,3,4,6,8,12,16,24,32,48,96] = divisorChoices 96 := by decide +kernel

private theorem list128 : [2,4,8,16,32,64,128] = divisorChoices 128 := by decide +kernel

private theorem list144 : [2,3,4,6,8,9,12,16,18,24,36,48,72,144] = divisorChoices 144 := by decide +kernel

private theorem list192 : [2,3,4,6,8,12,16,24,32,48,64,96,192] = divisorChoices 192 := by decide +kernel

private theorem list256 : [2,4,8,16,32,64,128,256] = divisorChoices 256 := by decide +kernel

private theorem list288 : [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] = divisorChoices 288 := by decide +kernel

private theorem list384 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] = divisorChoices 384 := by decide +kernel

private theorem list512 : [2,4,8,16,32,64,128,256,512] = divisorChoices 512 := by decide +kernel

private theorem list576 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] = divisorChoices 576 := by decide +kernel

private theorem list768 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768] = divisorChoices 768 := by decide +kernel

private theorem list1152 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] = divisorChoices 1152 := by decide +kernel

private theorem list1536 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536] = divisorChoices 1536 := by decide +kernel

def fastChoices (t : ℕ) : List ℕ :=
  (if t<64 then (if t<12 then (if t<4 then (if t<2 then select 1 t [] else (if t<3 then select 2 t [2] else select 3 t [3])) else (if t<8 then (if t<6 then select 4 t [2,4] else select 6 t [2,3,6]) else (if t<9 then select 8 t [2,4,8] else select 9 t [3,9]))) else (if t<24 then (if t<16 then select 12 t [2,3,4,6,12] else (if t<18 then select 16 t [2,4,8,16] else select 18 t [2,3,6,9,18])) else (if t<36 then (if t<32 then select 24 t [2,3,4,6,8,12,24] else select 32 t [2,4,8,16,32]) else (if t<48 then select 36 t [2,3,4,6,9,12,18,36] else select 48 t [2,3,4,6,8,12,16,24,48])))) else (if t<288 then (if t<128 then (if t<72 then select 64 t [2,4,8,16,32,64] else (if t<96 then select 72 t [2,3,4,6,8,9,12,18,24,36,72] else select 96 t [2,3,4,6,8,12,16,24,32,48,96])) else (if t<192 then (if t<144 then select 128 t [2,4,8,16,32,64,128] else select 144 t [2,3,4,6,8,9,12,16,18,24,36,48,72,144]) else (if t<256 then select 192 t [2,3,4,6,8,12,16,24,32,48,64,96,192] else select 256 t [2,4,8,16,32,64,128,256]))) else (if t<576 then (if t<384 then select 288 t [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] else (if t<512 then select 384 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] else select 512 t [2,4,8,16,32,64,128,256,512])) else (if t<1152 then (if t<768 then select 576 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] else select 768 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768]) else (if t<1536 then select 1152 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] else select 1536 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536])))))

theorem fastChoices_eq (t : ℕ) : fastChoices t=divisorChoices t := by
  unfold fastChoices
  exact (if h : t<64 then by rw [if_pos h]; exact (if h : t<12 then by rw [if_pos h]; exact (if h : t<4 then by rw [if_pos h]; exact (if h : t<2 then by rw [if_pos h]; exact select_eq list1 t else by rw [if_neg h]; exact (if h : t<3 then by rw [if_pos h]; exact select_eq list2 t else by rw [if_neg h]; exact select_eq list3 t)) else by rw [if_neg h]; exact (if h : t<8 then by rw [if_pos h]; exact (if h : t<6 then by rw [if_pos h]; exact select_eq list4 t else by rw [if_neg h]; exact select_eq list6 t) else by rw [if_neg h]; exact (if h : t<9 then by rw [if_pos h]; exact select_eq list8 t else by rw [if_neg h]; exact select_eq list9 t))) else by rw [if_neg h]; exact (if h : t<24 then by rw [if_pos h]; exact (if h : t<16 then by rw [if_pos h]; exact select_eq list12 t else by rw [if_neg h]; exact (if h : t<18 then by rw [if_pos h]; exact select_eq list16 t else by rw [if_neg h]; exact select_eq list18 t)) else by rw [if_neg h]; exact (if h : t<36 then by rw [if_pos h]; exact (if h : t<32 then by rw [if_pos h]; exact select_eq list24 t else by rw [if_neg h]; exact select_eq list32 t) else by rw [if_neg h]; exact (if h : t<48 then by rw [if_pos h]; exact select_eq list36 t else by rw [if_neg h]; exact select_eq list48 t)))) else by rw [if_neg h]; exact (if h : t<288 then by rw [if_pos h]; exact (if h : t<128 then by rw [if_pos h]; exact (if h : t<72 then by rw [if_pos h]; exact select_eq list64 t else by rw [if_neg h]; exact (if h : t<96 then by rw [if_pos h]; exact select_eq list72 t else by rw [if_neg h]; exact select_eq list96 t)) else by rw [if_neg h]; exact (if h : t<192 then by rw [if_pos h]; exact (if h : t<144 then by rw [if_pos h]; exact select_eq list128 t else by rw [if_neg h]; exact select_eq list144 t) else by rw [if_neg h]; exact (if h : t<256 then by rw [if_pos h]; exact select_eq list192 t else by rw [if_neg h]; exact select_eq list256 t))) else by rw [if_neg h]; exact (if h : t<576 then by rw [if_pos h]; exact (if h : t<384 then by rw [if_pos h]; exact select_eq list288 t else by rw [if_neg h]; exact (if h : t<512 then by rw [if_pos h]; exact select_eq list384 t else by rw [if_neg h]; exact select_eq list512 t)) else by rw [if_neg h]; exact (if h : t<1152 then by rw [if_pos h]; exact (if h : t<768 then by rw [if_pos h]; exact select_eq list576 t else by rw [if_neg h]; exact select_eq list768 t) else by rw [if_neg h]; exact (if h : t<1536 then by rw [if_pos h]; exact select_eq list1152 t else by rw [if_neg h]; exact select_eq list1536 t)))))

theorem mem_fastChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ fastChoices (d*u) := fastChoices_eq (d*u) ▸ mem_divisorChoices d u hd hu

end A340230.ExactEnumeration
end

section

namespace A340230.PrimeScan
open ExactEnumeration

/-- The next admissible integer is known to lie at or before the next prime. -/
def walk (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGaps.gap lo
    if p^e≤cap then yes p && walk yes cap e fuel (p+1) else true

theorem walk_mem (yes : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : walk yes cap e fuel lo=true) : yes p=true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    have hx : x≤p := PrimeGaps.reach hp lo hl
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e≤cap then yes x && walk yes cap e fuel (x+1) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x=p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : walk f cap e fuel lo=true) : walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e≤cap
    · simp only [walk,show (lo+PrimeGaps.gap lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [walk,show ¬(lo+PrimeGaps.gap lo)^e≤cap from hc]

def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then walk (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+needed u) (B+1) lo

def tree (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branch B allowed reject (tree B allowed reject known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0<t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih

private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega

theorem tree_sound (B : ℕ) (allowed reject : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0<b) (c : DivisorChain lo t n) (bound : b*n≤B) (valid : allowed (b*n)=true)
    (h : tree B allowed reject empty depth t lo b=true) : reject (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t=1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := walk_mem _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expand (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b=true → tree B allowed reject empty d t lo b=true)
    (d t lo b : ℕ) (h : tree B allowed reject known d t lo b=true) :
    tree B allowed reject empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh

end A340230.PrimeScan
end

section

namespace A340230.FourTree

def firstMask : ℕ := 0x10721710415a2da05cbc84fa1b70135b2178303a82df89fd9f39e0effcf072495028a

private theorem first_small : ∀ p : Fin 211, p.val.Prime → p.val∣firstMask := by decide +kernel

private theorem first_sound (n t : ℕ) (hn : n≠0) (ht : n.divisors.card=t) :
    FourSieve.viable 211 firstMask 8 n t=true :=
  FourSieve.viable_sound (by decide) (fun p hp hl => first_small ⟨p,hl⟩ hp) _ _ _ hn ht

def secondMask : ℕ := 0x613a0497aa700632594668d2175f6874157ab081f7d649a3e936c6608f20575cb03949974ef1fb62db814d5fdf2c0d0e2d0abb2b26e8cc08403e32336e4bf96f1ffa1b71d1f4c342dc3812e17d7035b9e93905bff2c1a6de

private theorem second_small : ∀ p : Fin 521, p.val.Prime → p.val∣secondMask := by decide +kernel

private theorem second_sound (n t : ℕ) (hn : n≠0) (ht : n.divisors.card=t) :
    FourSieve.viable 521 secondMask 8 n t=true :=
  FourSieve.viable_sound (by decide) (fun p hp hl => second_small ⟨p,hl⟩ hp) _ _ _ hn ht

def admitted (q : ℕ) : Bool := q%8==3 && FourTriple.wheel q

def reject (q : ℕ) : Bool :=
  !FourGate.possible ((q-1)/2) || !FourGate.possible (q-2) ||
  !(FourSieve.viable 211 firstMask 8 ((q-1)/2) 64) ||
  !(FourSieve.viable 521 secondMask 8 (q-2) 64) ||
  !(FourSieve.viable 521 secondMask 8 ((q-1)/2) 64) ||
  !(FourSieve.viable 521 secondMask 8 (q-3) 32) ||
  !(FourSieve.viable 521 secondMask 8 (q-4) 16) ||
  !(FourSieve.viable 521 secondMask 8 (q-5) 8) ||
  !(FourSieve.viable 521 secondMask 8 (q-6) 4)

theorem reject_false {m : ℕ} (hm : 0 < m) (h8 : m%8=5)
    (h : ∀ i<7, (m+i).divisors.card=2^i*4) : reject (m+6)=false := by
  have h3 : (m+3).divisors.card=32 := by simpa using h 3 (by decide)
  have h4 : (m+4).divisors.card=64 := by simpa using h 4 (by decide)
  have h5 : (m+5).divisors.card=128 := by simpa using h 5 (by decide)
  let u := (m+5)/2
  have h2u : 2*u=m+5 := by dsimp [u]; omega
  have cop : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [u]; omega)
  have mul := cop.card_divisors_mul
  rw [h2u,h5,show (2:ℕ).divisors.card=2 by decide] at mul
  have hu : u.divisors.card=64 := by omega
  have u0 : u≠0 := by dsimp [u]; omega
  have q1 : (m+6-1)/2=u := by rfl
  have q2 : m+6-2=m+4 := by omega
  have q3 : m+6-3=m+3 := by omega
  have h0 : m.divisors.card=4 := by simpa using h 0 (by decide)
  have h1 : (m+1).divisors.card=8 := by simpa using h 1 (by decide)
  have h2 : (m+2).divisors.card=16 := by simpa using h 2 (by decide)
  have q4 : m+6-4=m+2 := by omega
  have q5 : m+6-5=m+1 := by omega
  have q6 : m+6-6=m := by omega
  simp only [reject,q1,q2,q3,q4,q5,q6,FourGate.possible_sound u0 hu,
    FourGate.possible_sound (by omega : m+4≠0) h4,first_sound u 64 u0 hu,second_sound _ _ (by omega) h4,
    second_sound _ _ (by omega) h3,second_sound _ _ u0 hu,second_sound _ _ (by omega) h2,
    second_sound _ _ (by omega) h1,second_sound m _ (by omega) h0,Bool.not_true,Bool.false_or]

abbrev bound := 213536830506

def subtree (known : ℕ → ℕ → ℕ → ℕ → Bool) := PrimeScan.tree bound admitted reject known

def search : Bool := subtree PrimeScan.empty 9 256 3 1

theorem exclude (checked : search=true) {m : ℕ} (hm : 0 < m) (small : m<213536830501)
    (h8 : m%8=5) (h : ∀ i<7,(m+i).divisors.card=2^i*4) : False := by
  have h6 : (m+6).divisors.card=256 := by simpa using h 6 (by decide)
  have rough (p : ℕ) (hp : p.Prime) (hd : p∣m+6) : 3≤p := by
    have low := hp.two_le
    by_contra! hlt
    have he : p=2 := by omega
    subst p
    omega
  have c := divisorChain_of_pos (m+6) 3 (by omega) rough
  rw [h6] at c
  have allowed : admitted (1*(m+6))=true := by
    simp [admitted,FourTriple.wheel_accepts h,show (m+6)%8=3 by omega]
  have r := PrimeScan.tree_sound bound admitted reject 9 256 3 (m+6) 1 (by decide) c
    (by change 1*(m+6)≤213536830506; omega) allowed checked
  simp [reject_false hm h8 h] at r

end A340230.FourTree
end

section

namespace A340230.FourLeaf

/-! Congruence classes for the last prime of a four-divisor anchor. Inverses
are packed once at the actual moduli, and each accumulator lookup uses its
own residue class. -/

private def inv16 (a : ℕ) : ℕ := (0xf050309070d0b010 >>> (4*(a%16))) % 16
private theorem inverse16 (a : ℕ) (odd : a%2=1) : a*inv16 a%16=1 := by
  have check : ∀ x : Fin 16, x.val%2=1 → x.val*inv16 x.val%16=1 := by decide +kernel
  have h := check ⟨a%16,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣16)] using odd)
  change a%16 * inv16 (a%16) % 16=1 at h
  simpa only [inv16,Nat.mod_mod,Nat.mod_mul_mod] using h

private def inv256 (a : ℕ) : ℕ := (0xff00550033004900c7005d003b0011000f00e500c3005900d700ed00cb0021001f00750053006900e7007d005b0031002f000500e3007900f7000d00eb0041003f0095007300890007009d007b0051004f0025000300990017002d000b0061005f00b5009300a9002700bd009b0071006f0045002300b90037004d002b0081007f00d500b300c9004700dd00bb0091008f0065004300d90057006d004b00a1009f00f500d300e9006700fd00db00b100af0085006300f90077008d006b00c100bf001500f300090087001d00fb00d100cf00a500830019009700ad008b00e100df00350013002900a7003d001b00f100ef00c500a3003900b700cd00ab000100 >>> (8*(a%256))) % 256
private theorem inverse256 (a : ℕ) (odd : a%2=1) : a*inv256 a%256=1 := by
  have check : ∀ x : Fin 256, x.val%2=1 → x.val*inv256 x.val%256=1 := by decide +kernel
  have h := check ⟨a%256,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣256)] using odd)
  change a%256 * inv256 (a%256) % 256=1 at h
  simpa only [inv256,Nat.mod_mod,Nat.mod_mul_mod] using h

private def inv432 (a : ℕ) : ℕ := (0xd78000000818017200000013a009580000003f802aa000000152009b80000008d801a200000004a0011800000093801ba00000018200a7800000051802f200000019a00ad80000009f801ea00000009200238000000a5802020000001ca00b98000000638033a0000001e200bf8000000b1802320000000da00358000000b78024a00000021200cb8000000758002200000022a00d18000000c38027a00000012200478000000c98029200000025a00058000000878006a000000272000b8000000d5802c200000016a0059800000003802da0000002a20017800000099800b20000002ba001d80000000f8030a0000001b2006b800000015803220000002ea00298000000ab800fa000000302002f800000021803520000001fa007d8000000278000a000000332003b8000000bd8014200000034a00418000000338003a000000242008f8000000398005200000001a004d8000000cf8018a00000003200538000000458008200000028a00a180000004b8009a000000062005f800000009801d200000007a0065800000057800ca0000002d200b380000005d800e20000000aa007180000001b8021a0000000c200778000000698011200000031a00c580000006f8012a0000000f2008380000002d8026200000010a008980000007b8015a00000000200 >>> (9*(a%432))) % 512
private theorem inverse432 (a : ℕ) (odd : a%2=1) (th : a%3≠0) : a*inv432 a%432=1 := by
  have check : ∀ x : Fin 432, x.val%2=1 → x.val%3≠0 → x.val*inv432 x.val%432=1 := by decide +kernel
  have h := check ⟨a%432,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣432)] using odd) (by simpa only [Nat.mod_mod_of_dvd a (by decide : 3∣432)] using th)
  change a%432 * inv432 (a%432) % 432=1 at h
  simpa only [inv432,Nat.mod_mod,Nat.mod_mul_mod] using h

private theorem inverse8 (a : ℕ) (odd : a%2=1) : a*(a%8)%8=1 := by
  have check : ∀ x : Fin 8, x.val%2=1 → x.val*x.val%8=1 := by decide
  have h := check ⟨a%8,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣8)] using odd)
  change a%8*(a%8)%8=1 at h
  simpa only [Nat.mod_mul_mod] using h

private theorem solve {a p i d v : ℕ} (unit : a*i%d=1)
    (hit : a*p%d=v) : p%d=i*v%d := by
  calc
    p%d = (i*a)*p%d := by
      rw [Nat.mul_mod (i*a) p, Nat.mul_comm i a, unit, Nat.one_mul, Nat.mod_mod]
    _ = i*(a*p)%d := by rw [Nat.mul_assoc]
    _ = i*((a*p)%d)%d := (Nat.mul_mod_mod _ _ _).symm
    _ = i*v%d := by rw [hit]

/-- Each pair is a modulus and the residue to check. The final prime 3 is
handled separately by the caller. -/
def slots (b : ℕ) : List (ℕ×ℕ) :=
  if b%2=0 then [(1,0)] else
  if b%3≠0 then [(8,3*(b%8)%8)] else
  if b%9=0 then [(16,11*inv16 b%16),(256,131*inv256 b%256)] else
    let i := inv432 (b/3)
    [(432,73*i%432),(432,361*i%432)]

theorem slots_mem {b p : ℕ} (hp : p.Prime) (hne : p≠3)
    (h : FourTree.admitted (b*p)=true) :
    ∃ s∈slots b, 0<s.1 ∧ p%s.1=s.2 := by
  have hw : (b*p%8==3)=true ∧ FourTriple.wheel (b*p)=true := by
    simpa only [FourTree.admitted,Bool.and_eq_true] using h
  have h8 : b*p%8=3 := beq_iff_eq.mp hw.1
  have wheel := hw.2
  by_cases even : b%2=0
  · exact ⟨(1,0),by simp [slots,even],by norm_num,by simp [Nat.mod_one]⟩
  have odd : b%2=1 := by omega
  by_cases nt : b%3≠0
  · refine ⟨(8,3*(b%8)%8),by simp [slots,even,nt],by norm_num,?_⟩
    simpa only [Nat.mul_comm 3] using solve (inverse8 b odd) h8
  have bt : b%3=0 := by omega
  have qt : b*p%3=0 := by rw [Nat.mul_mod,bt]; simp
  simp only [FourTriple.wheel,qt,ne_eq,not_true_eq_false,if_false] at wheel
  by_cases nine : b%9=0
  · have qn : b*p%9=0 := by rw [Nat.mul_mod,nine]; simp
    simp only [qn,if_true,Bool.or_eq_true,beq_iff_eq] at wheel
    rcases wheel with h16 | h256
    · refine ⟨(16,11*inv16 b%16),by simp [slots,even,nt,nine],by norm_num,?_⟩
      simpa only [Nat.mul_comm 11] using solve (inverse16 b odd) h16
    · refine ⟨(256,131*inv256 b%256),by simp [slots,even,nt,nine],by norm_num,?_⟩
      simpa only [Nat.mul_comm 131] using solve (inverse256 b odd) h256
  · let a := b/3
    have fa : 3*a=b := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero bt)
    have ao : a%2=1 := by dsimp [a]; omega
    have at' : a%3≠0 := by dsimp [a]; omega
    have ap : ¬3∣a*p := Nat.prime_three.not_dvd_mul
      (fun hd => at' (Nat.mod_eq_zero_of_dvd hd))
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
    have bp : b*p=3*(a*p) := by rw [←Nat.mul_assoc,fa]
    have qn : b*p%9≠0 := by
      rw [bp,show (9:ℕ)=3*3 by decide,Nat.mul_mod_mul_left]
      intro z
      exact ap (Nat.dvd_of_mod_eq_zero (by omega))
    simp only [if_neg qn,Bool.or_eq_true,beq_iff_eq] at wheel
    have qr : b*p%1296 = 3*(a*p%432) := by
      rw [bp,show (1296:ℕ)=3*432 by decide,Nat.mul_mod_mul_left]
    rcases wheel with h219 | h1083
    · refine ⟨(432,73*inv432 a%432),by simp [slots,even,nt,nine,a],by norm_num,?_⟩
      have reduced : a*p%432=73 := by omega
      simpa only [Nat.mul_comm 73] using solve (inverse432 a ao at') reduced
    · refine ⟨(432,361*inv432 a%432),by simp [slots,even,nt,nine,a],by norm_num,?_⟩
      have reduced : a*p%432=361 := by omega
      simpa only [Nat.mul_comm 361] using solve (inverse432 a ao at') reduced

end A340230.FourLeaf
end

section

namespace A340230.FourProgression

open PrimePower

private def word0 : Array ℕ := #[0x800210023004000802100042004000800100002, 0xc22090401000100020084401080100c2001001, 0x46108002100230040408025000460840010801, 0x880110c200104008001004220880310c2400040, 0x2804000401088221004318400200210004200460, 0x40308024004450086008001104201880120c22, 0x1080100c20010410800210420188402006128082, 0x58042004030880400c2501046094070002008440, 0x1940021801280223040338024404454880050c21, 0x882100c420900010021004400086008c0111020, 0x100a8184092080a2802030441380024002300400, 0x3846040081004a20080308024004450086608087, 0x800400025084001082118042204032882430040, 0x1184501c00080211044200800080211044200863, 0x94401180118020204402886100c820100309424, 0x800210020184412006200483008a008c0101022, 0x422088431006400085084001082100c4001061, 0x1041094621188019c0120022280430046008001, 0x80c1104e01890020c0128022304033880440c20, 0x22084431080418c20210412806200083004a0, 0x1916321584019a001dc10a002000200840010801, 0x10c6101082094a3100c4180e5005000892110d42, 0xc4209003100040042500840080010042208840, 0x880310c04190250144609807100200040008821]

private def word1 : Array ℕ := #[0x8061104820080308c0401025014400806100482, 0x4200884110c621808320404280053002000440, 0x2040028821300423840040021484425086358004, 0x20002004200884110c6201080094011002218043, 0x104430086408c85010a6014c70980811c201a041, 0x2084028c01300223844040861000800040108022, 0x1080218023204442886500086084a71000818429, 0x104a5008c608007104201880120c020002008401, 0x1061094021182001c000a021100420046308084, 0x2142d2984031c603a081000a0084001082118c40, 0x25084461006718088004090882a10c4b1900c, 0x84a0100c1004e00890010001184222080328c04, 0x1082218043004040800510026184472086800089, 0x10482008a008c011102201440080610008008401, 0x9ca4120c5180e0204012880230c230104008061, 0x2006500086004070880810c20190412146201883, 0x180a0204c0288e130d0001121094021182319c44, 0x40108022004430080008c21010420946011881, 0x100e118102204002882100c40010010940210020, 0x40c23490005002100042084601088100ca2090c0, 0x110309524101401840120802280203044138802, 0x3880240c23010440806510086004a0088c100ce2, 0x11020014410986211c831a000224012802030441, 0x940310024184402086028081304a20080308c04]

private def word2 : Array ℕ := #[0x2188129ca0020c1080e2105031892020c0101022, 0x48c220100308024104400080108c221104319460, 0x94001000118422208432806430080384a040801, 0x1180101c200a00110002184232084428c6501086, 0x1460856710008184200084108c020102309400, 0x84401086118c80210a1294c2300e30050408925, 0x8062004830880410c0519026214472800800020, 0x10208403108240004508406100071802000441, 0x1900420025004460086008081004a2088c010ce1, 0x8087100a0184012082228040004610880210c23, 0x30c2001040094611188219c03200240044500866, 0x884010c6100082084a310804180202044128802, 0x882410c401906020081284a2008c30800400425, 0xca5090c6114070182809c00120010002200403, 0x3200338004400250040008821100421846320884, 0x10005184260084008c6111080194002182129c42, 0xe0085011080218020004410886200c8309004, 0x84001080118c2021041294623188039ca1420c2, 0x2a00132420028410800210023184002082100042, 0x28048304003882100c420906311484198a021cc0, 0x84a0108c1180e20050308924101451840620027, 0x2882130c4201060094010182009c411206200083, 0x184232084428c050002008401108221804320400, 0x2080628027004480086908c8a010a0094c110002]

private def word3 : Array ℕ := #[0xa061024800a80012c0100022084431006418485, 0x100e0184002082128c4201063094041182501c40, 0xa2008001004220884310c6401085014a6098c7, 0x8124105451896620d87011a8095c0101e118600, 0x10422008430806400485088a010cc1180e200503, 0x900111422180400046108082004a3008c008001, 0x20c0429025014460986700088084001080100c20, 0x24800a801100021842300840080611048218803, 0x304043880500c2609040114011982221c432a064, 0x2094428160004010882210c401906120082280a3, 0x2804b004600888110ca0010c0094e11010218523, 0x184432086428c85010060942710048184092082a, 0x20021004420880010021004420086008c0110022, 0x23084441080500026004470886810c8019000, 0x1840120022284433086438c05010200144109802, 0x8c6201083094a4118c519ce6021070812810140, 0x1016018401208222804330400380010042000841, 0x19c6620087000a0084c1108e2181030052408145, 0x1002418045004600888100ca2010030942411845, 0x130a0034c10800210020184002080100c2209003, 0x390a1414024982301c040a02512446028600ac81, 0x2080800c290904a1140b1802c2044d2886e30c80, 0xc4009001114221804300404080251004618467, 0x106a0800b104201884020c61280823040038821]

private def word4 : Array ℕ := #[0x2880200023084441086518086204072882800c49, 0x88004a0088c100ce209103101241814020401, 0x94c011801180220044308004104250084608067, 0x98087a00a8a8409b002a004400086008c81010a0, 0x584826080068c217104279403800248844590866, 0x19c60220812a4a2328c33ac04430204b44050061, 0x988b100a0184002080128c20010010942211840, 0x180232044428065304863880740c28010490146a, 0x8c3080e400105084001082100c400906110002, 0x8002104231880020c21290423146038081404a2, 0x10ca0190c020001004220884310c041902001441, 0x4070880810c291900a2142b0004c0046008881, 0x8c01010200144108002104231884420c6528086, 0x1023094041180518026204402806100482008a0, 0x5630898410da5011c6081e71060018a2120c02, 0x2986201c83020a40a4c5128e002d000b12110142, 0x100491840a2000b0042c0884010c011902021441, 0x3884140c02490235144459865600860040708028, 0x83ce200103085241000518420208412800230420, 0x41c804a001524225a84062c616b082734a07b8c1, 0x104008061104821880020c01290223144039861, 0x800210020184402080128022304033880440c20, 0x184850080608c27000480046008081104a0008c1, 0x94401006118482208a028c01010220944310064]

private def word5 : Array ℕ := #[0x10202186230080408025104460080708c0801020, 0x10d021912020141285623098338da4001c0085e1, 0x840110822180432046028881300a2004c0088e1, 0x10081004a2008c308c0410025184462080700020, 0x29c40320613a482428a34ac04530250004608460, 0x1840320024284450086608c87110a01940021821, 0x2b00530026004470806810080004a0088c1100e2, 0x1083094041180501c200a041124021a82322c44, 0x88a310c04180200044108002104201884120c62, 0x680c2004e3089001000100422088401006100482, 0x284203084038c0141020494415186259c80620a1, 0x80908c2a0004b0040c0882d10c4e1906f20010, 0x12081180a2204c3288e430d05390064002748448, 0x180e5204062882730c4801000094210184009c60, 0x910110002004230884010c6100082084a3100c4, 0x1140218020204402806130082004a3088c400ce0, 0x11c401a0602240128020304013882200c4009001, 0x4a308004104250080608c2711048014090982a, 0x38085004a6088c710c0800029084401086100082, 0x29c22020430806410080184012082228c4331064, 0x5046358004004200084108c62110831940021801, 0x10c2719048214092980a31c203a0004242148042, 0x4a2088c0100e10050208923101440056508806, 0x184402080100c220900310024180452046028081]

private def word6 : Array ℕ := #[0x20021284423086038c81410a0014c10980210023, 0x80084a11080200c2301044094651008618400, 0x1840420025004460886010c01190222144328064, 0xa00100022084431086400080004a10800210023, 0x10029184402086100c82090a0114011982201c40, 0x1886120c0229023314443986541c86020070a408, 0x10144185602080128c2200043004040802510440, 0x104400086108c82110a0194c0218e10010208523, 0x140408025104400086108c82100a30040408025, 0x1180119c220204008061104801880120c0229023, 0x30c223900340024484450080608c270104809400, 0x19d6420185005a6089c7101e8182092040028801, 0x2087000091084b2108d318ce0011010952211943, 0xc88010090800a1042b0084c0800d1002e1844f, 0x304a03880100c220104308004100251844620867, 0x882510c4601067094081182919c402206128080, 0x82084a0108c118ce001001094021002300404, 0x1a10120122285430096008001104201884020c61, 0x20001284223084338c6401085014a6098c711ce0, 0x4042300844080651048600800080211044218860, 0x1126095471196819c00220212a4403286138002, 0xac25100460046008081100a2184c3208e400d05, 0xc2609047114080182009c01120220244302804, 0x3106139402400204840150822000430846410805]

private def word7 : Array ℕ := #[0x10cca190eb0150c0812d1014e1840f2083028c40, 0x19022214032800430025004460806700488088a9, 0x684007082178c428106388084004a50880010c01, 0x2a007324203a80142c0248023504445806560086, 0x46084001082100c4209063114041982521c46, 0x1880420c25000400846110882180a30040408825, 0x280c8304e9389004000148420008410806210483, 0x100a0184012080200c23090441146518086204a7, 0x1b96020181005a20880310c24010450146009881, 0x986101c820a0a0124c11a8e002d010b12213540, 0x130450340608027104480086908c0a1102b01440, 0x110a0952b0194009c00120011a422028030ac24, 0x8880290c2399044a146500086084a7108c800ce9, 0x490e25150059921601406856170982781a080401, 0x84691000a18420208402806130482388a040cc1, 0x882110c421906321484018a509c061202700048, 0x24800280108022100430046008881100a200400, 0x4600888100ca2090c3114040182509c4612067, 0x2882100c40090611000218023004040882510046, 0x284423086338c040102509446118071802820400, 0x184412086228c80010a1094c2118e019c0020021, 0x5002158042004630888410ca5010c00800110020, 0x11023194042180528026304473886840c8949000, 0x388a0400c1480e20050308004104200084108c02]

private def word8 : Array ℕ := #[0x28c0401025094401180119c22220432806430480, 0x400a0484c0508e100d0209000100211844220863, 0x14400986111c801a00122422280403046138082, 0x2800230423008440806500486008a008c0101022, 0x28420308413806200480088a010cc1190e021401, 0x2d230b004100250044008061104821880320004, 0x8c2a11040194602188101ca00a0c0124e11a902, 0xda2011c3081e41060518806200272844800809, 0x310a4380c5404e04890150122001430856010981, 0x2080400025004060880710020184412086228c83, 0x1184201c0308024004450086008c81100a2184c3, 0x94c01180118020204412886230c800100009421, 0xb881100a20040308024104451886620c87010a8, 0x182009c011200202423028040ac251304603460, 0x520405a46160082684007082178c428106389404, 0x10061184802080128c2231043394044180549c20, 0x184a6008c708ce811109194002180101c220a040, 0x1904121462280803040138822000430846410085, 0x430024b423038440806510086004a00880110c20, 0x10e2095001192119d40221612a402328203ac41, 0x314013980240023484445006500486088a010cc1, 0x1000100420008410806210483188a020cc1290e0, 0x2b0044c0886d10c8019000214210004208460, 0x84a3108c400ce5011060812710148185692080a]

private def word9 : Array ℕ := #[0x1080400020084411080218c23210402946100082, 0x1184819c692000a284203084038c010002208443, 0x3880040c2100042084631088418ca50100609427, 0xa421028420ac60130011b422238402806130482, 0x5a2089c310de419205214062982731c4802000, 0x8a6080c7104e81890020121285420096008181, 0x20ce229103314003980141c224a0435006458485, 0x484450080008c21110420146308084104a0188c1, 0x944110002184232084028c61310823940340024, 0x101a4185c0009e108202006230080408c0501020, 0x104a2008c308ce401105095201194101d620a183, 0x10a1094c2118e319c0020021000420046008081, 0x68081704a2008c00800110022184432086428c80, 0x28020304413880240c2349004514255804660460, 0x80f08c10010310144009801100201840120802, 0x20c0729028014090802a1004b1846c2008d284ae, 0x2984331c603a0010242202843080041042518806, 0x95c0119e118202004030880410c201900121422, 0xa08c500ce60910010121185422096328d84011a5, 0x60023684047080578020804418806290083984a4, 0x2046028881300a2384004080148c205104159402, 0x214012982031c413a062024800a80112c2218043, 0x19c20020410806200083004040882510c4019060, 0x92108142105631880020c21010400940111802]

private def word10 : Array ℕ := #[0x1142718048204602888100ca2010c0080e110500, 0x1862220a4028c0130022384034080400c2509006, 0x112308144105650098608da7011c8095e010201, 0x2082400c400906111482000a3084c0108e100d02, 0x1c28020090802a104400080008c211004218403, 0x1840020001004220884310c6419085214a629807, 0x12401180220040308824100450046008881100a2, 0x104a21880320c2429045314663988701ca00a0c0, 0x194a12180201c200a00110022184400086008081, 0xa121025420a96310004184250084608c6711080, 0x20084411086218c80210a1294c2318e301d00, 0x84908c6a0108b014a00980101c220a04010001, 0x20001004220884310c6419085214a62800730428, 0x400404846150882000a3004c0088e110d0219120, 0x86608c87100a8184c9208ea28d003100139422, 0x40085484a05080058c2160042684037002478445, 0x4250884010c0118020204012882230c4339064, 0xa0a3124c4180e50050008121105421896320004, 0x20088004a0088c010c0119022214402986101c82, 0x40c4001061094021182301c040a025124461a867, 0x140408005104261884020c61280803040038821, 0x3a010024310a81210033184402086128c82310a3, 0x48004690880a10c2b1904c2140d2982e31c4f, 0x84a01080100c2201043094641188519c0622027]

private def word11 : Array ℕ := #[0x58c2561046014600980101c200a0411246200083, 0x18022204032882430c4039001400024842350804, 0x484475006858489608aa680cb004e00890010001, 0x94e81190019d212200228023304043880540026, 0x1294002c010b02200043004640888500ca6010c7, 0x3084638c6741080494a1518c201ce3021040a525, 0x80c5100e6005000812110542188032000428425, 0x1a4402286028001004200884110c6201083014a4, 0x4030882410c4019001214220184309c0012021, 0x114251984601c6708088104a01880020c0128022, 0x82084a31000418020204412886200c8309004, 0x784008082188c4291063994040182509c4012061, 0x38c6141080494015182259c43620006a42170042, 0xac004cd088ee10d0019121200022842030840, 0x9c041202500046084071082818c490106a0948b, 0x2942100042004630880410c20190412146201883, 0x40020484015082200043084641080518c2021000, 0x80008c21110421946320084284a5308c638007, 0x8c6211080194a0218c1280e2305033800440420, 0x104a0188c120ce22810300524080050042000841, 0x3084038061004800880110c22010430146408085, 0x8022104400086108c82100a3184c02000128422, 0x1025094401186118082204a0288c130ce001001, 0x900111422180432046028081304a23880340c04]

private def word12 : Array ℕ := #[0x8084104a0188c120ce228100304013880200c20, 0x1a88022ca1280023042338800400214844200863, 0x3092038d4141162495805180101c220a04312464, 0x2082400c450106608087104a8188c9200ea2850b, 0x580a6004c70880810c2901040094611008218403, 0x19ccd2200e280203040138822400434846450085, 0x2146528086304073882840c490106a0948b118ac, 0x11028194492186a00080004a10880210c2319044, 0x184c0208e128d023100338024404450086608c07, 0x8121105421880320c24280450046608887100a0, 0x3042f3884040c6149082514a3598c401ce002100, 0x884710c6800089084aa1080b1802c2044d2800e, 0x394024182049c415006200483088041000500426, 0x404ec0090d0812e1014f185602098128da031001, 0x10040800510026184472086828c89310aa380cb, 0x888100ca0090c01000100020084411080218c23, 0x18c4521006280273044038801400220004300460, 0x86008c01110220144009861000820840310824, 0x288e530d0639127415484996051c015802260443, 0x10086184002082100c400906111482180a3204c4, 0x914c19980201c20020410a4021282302c4408065, 0x5082158c426100368024704407886080c81890a0, 0x1190219c00220212a44232803380244004548400, 0x84001082118042204602888100ca2010c0094e1]

private def word (i : ℕ) : ℕ :=
  let j := i/24
  (if j<6 then (if j<3 then (if j<1 then word0 else (if j<2 then word1 else word2)) else (if j<4 then word3 else (if j<5 then word4 else word5))) else (if j<9 then (if j<7 then word6 else (if j<8 then word7 else word8)) else (if j<11 then (if j<10 then word9 else word10) else (if j<12 then word11 else word12))))[i%24]!

/-- Number of steps of eight to the next candidate, or to the end of the table. -/
def jump (n : ℕ) : ℕ :=
  if n<19968 then
    if n%2=0 then (if n=2 then 0 else (19975-n)/8)
    else (word (n/64) >>> (5*((n/2)%32)))%32
  else 0

private def linked (n : ℕ) : Bool :=
  jump n == 0 || (decide (0 < PrimeGaps.gap n) && decide (jump n ≤ 1+jump (n+8)))

set_option maxRecDepth 4096 in
private def cert0 : RowCertificate linked 0 128 :=
  ⟨rowBlock_sound linked 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert128 : RowCertificate linked 128 256 :=
  ⟨rowBlock_sound linked 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert256 : RowCertificate linked 256 384 :=
  ⟨rowBlock_sound linked 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert384 : RowCertificate linked 384 512 :=
  ⟨rowBlock_sound linked 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert512 : RowCertificate linked 512 640 :=
  ⟨rowBlock_sound linked 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert640 : RowCertificate linked 640 768 :=
  ⟨rowBlock_sound linked 128 640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert768 : RowCertificate linked 768 896 :=
  ⟨rowBlock_sound linked 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert896 : RowCertificate linked 896 1024 :=
  ⟨rowBlock_sound linked 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1024 : RowCertificate linked 1024 1152 :=
  ⟨rowBlock_sound linked 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1152 : RowCertificate linked 1152 1280 :=
  ⟨rowBlock_sound linked 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1280 : RowCertificate linked 1280 1408 :=
  ⟨rowBlock_sound linked 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1408 : RowCertificate linked 1408 1536 :=
  ⟨rowBlock_sound linked 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1536 : RowCertificate linked 1536 1664 :=
  ⟨rowBlock_sound linked 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1664 : RowCertificate linked 1664 1792 :=
  ⟨rowBlock_sound linked 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1792 : RowCertificate linked 1792 1920 :=
  ⟨rowBlock_sound linked 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1920 : RowCertificate linked 1920 2048 :=
  ⟨rowBlock_sound linked 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2048 : RowCertificate linked 2048 2176 :=
  ⟨rowBlock_sound linked 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2176 : RowCertificate linked 2176 2304 :=
  ⟨rowBlock_sound linked 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2304 : RowCertificate linked 2304 2432 :=
  ⟨rowBlock_sound linked 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2432 : RowCertificate linked 2432 2560 :=
  ⟨rowBlock_sound linked 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2560 : RowCertificate linked 2560 2688 :=
  ⟨rowBlock_sound linked 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2688 : RowCertificate linked 2688 2816 :=
  ⟨rowBlock_sound linked 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2816 : RowCertificate linked 2816 2944 :=
  ⟨rowBlock_sound linked 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2944 : RowCertificate linked 2944 3072 :=
  ⟨rowBlock_sound linked 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3072 : RowCertificate linked 3072 3200 :=
  ⟨rowBlock_sound linked 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3200 : RowCertificate linked 3200 3328 :=
  ⟨rowBlock_sound linked 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3328 : RowCertificate linked 3328 3456 :=
  ⟨rowBlock_sound linked 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3456 : RowCertificate linked 3456 3584 :=
  ⟨rowBlock_sound linked 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3584 : RowCertificate linked 3584 3712 :=
  ⟨rowBlock_sound linked 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3712 : RowCertificate linked 3712 3840 :=
  ⟨rowBlock_sound linked 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3840 : RowCertificate linked 3840 3968 :=
  ⟨rowBlock_sound linked 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3968 : RowCertificate linked 3968 4096 :=
  ⟨rowBlock_sound linked 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4096 : RowCertificate linked 4096 4224 :=
  ⟨rowBlock_sound linked 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4224 : RowCertificate linked 4224 4352 :=
  ⟨rowBlock_sound linked 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4352 : RowCertificate linked 4352 4480 :=
  ⟨rowBlock_sound linked 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4480 : RowCertificate linked 4480 4608 :=
  ⟨rowBlock_sound linked 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4608 : RowCertificate linked 4608 4736 :=
  ⟨rowBlock_sound linked 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4736 : RowCertificate linked 4736 4864 :=
  ⟨rowBlock_sound linked 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4864 : RowCertificate linked 4864 4992 :=
  ⟨rowBlock_sound linked 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4992 : RowCertificate linked 4992 5120 :=
  ⟨rowBlock_sound linked 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5120 : RowCertificate linked 5120 5248 :=
  ⟨rowBlock_sound linked 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5248 : RowCertificate linked 5248 5376 :=
  ⟨rowBlock_sound linked 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5376 : RowCertificate linked 5376 5504 :=
  ⟨rowBlock_sound linked 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5504 : RowCertificate linked 5504 5632 :=
  ⟨rowBlock_sound linked 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5632 : RowCertificate linked 5632 5760 :=
  ⟨rowBlock_sound linked 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5760 : RowCertificate linked 5760 5888 :=
  ⟨rowBlock_sound linked 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5888 : RowCertificate linked 5888 6016 :=
  ⟨rowBlock_sound linked 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6016 : RowCertificate linked 6016 6144 :=
  ⟨rowBlock_sound linked 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6144 : RowCertificate linked 6144 6272 :=
  ⟨rowBlock_sound linked 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6272 : RowCertificate linked 6272 6400 :=
  ⟨rowBlock_sound linked 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6400 : RowCertificate linked 6400 6528 :=
  ⟨rowBlock_sound linked 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6528 : RowCertificate linked 6528 6656 :=
  ⟨rowBlock_sound linked 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6656 : RowCertificate linked 6656 6784 :=
  ⟨rowBlock_sound linked 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6784 : RowCertificate linked 6784 6912 :=
  ⟨rowBlock_sound linked 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6912 : RowCertificate linked 6912 7040 :=
  ⟨rowBlock_sound linked 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7040 : RowCertificate linked 7040 7168 :=
  ⟨rowBlock_sound linked 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7168 : RowCertificate linked 7168 7296 :=
  ⟨rowBlock_sound linked 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7296 : RowCertificate linked 7296 7424 :=
  ⟨rowBlock_sound linked 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7424 : RowCertificate linked 7424 7552 :=
  ⟨rowBlock_sound linked 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7552 : RowCertificate linked 7552 7680 :=
  ⟨rowBlock_sound linked 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7680 : RowCertificate linked 7680 7808 :=
  ⟨rowBlock_sound linked 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7808 : RowCertificate linked 7808 7936 :=
  ⟨rowBlock_sound linked 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7936 : RowCertificate linked 7936 8064 :=
  ⟨rowBlock_sound linked 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8064 : RowCertificate linked 8064 8192 :=
  ⟨rowBlock_sound linked 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8192 : RowCertificate linked 8192 8320 :=
  ⟨rowBlock_sound linked 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8320 : RowCertificate linked 8320 8448 :=
  ⟨rowBlock_sound linked 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8448 : RowCertificate linked 8448 8576 :=
  ⟨rowBlock_sound linked 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8576 : RowCertificate linked 8576 8704 :=
  ⟨rowBlock_sound linked 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8704 : RowCertificate linked 8704 8832 :=
  ⟨rowBlock_sound linked 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8832 : RowCertificate linked 8832 8960 :=
  ⟨rowBlock_sound linked 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8960 : RowCertificate linked 8960 9088 :=
  ⟨rowBlock_sound linked 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9088 : RowCertificate linked 9088 9216 :=
  ⟨rowBlock_sound linked 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9216 : RowCertificate linked 9216 9344 :=
  ⟨rowBlock_sound linked 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9344 : RowCertificate linked 9344 9472 :=
  ⟨rowBlock_sound linked 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9472 : RowCertificate linked 9472 9600 :=
  ⟨rowBlock_sound linked 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9600 : RowCertificate linked 9600 9728 :=
  ⟨rowBlock_sound linked 128 9600 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9728 : RowCertificate linked 9728 9856 :=
  ⟨rowBlock_sound linked 128 9728 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9856 : RowCertificate linked 9856 9984 :=
  ⟨rowBlock_sound linked 128 9856 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9984 : RowCertificate linked 9984 10112 :=
  ⟨rowBlock_sound linked 128 9984 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10112 : RowCertificate linked 10112 10240 :=
  ⟨rowBlock_sound linked 128 10112 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10240 : RowCertificate linked 10240 10368 :=
  ⟨rowBlock_sound linked 128 10240 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10368 : RowCertificate linked 10368 10496 :=
  ⟨rowBlock_sound linked 128 10368 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10496 : RowCertificate linked 10496 10624 :=
  ⟨rowBlock_sound linked 128 10496 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10624 : RowCertificate linked 10624 10752 :=
  ⟨rowBlock_sound linked 128 10624 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10752 : RowCertificate linked 10752 10880 :=
  ⟨rowBlock_sound linked 128 10752 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10880 : RowCertificate linked 10880 11008 :=
  ⟨rowBlock_sound linked 128 10880 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11008 : RowCertificate linked 11008 11136 :=
  ⟨rowBlock_sound linked 128 11008 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11136 : RowCertificate linked 11136 11264 :=
  ⟨rowBlock_sound linked 128 11136 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11264 : RowCertificate linked 11264 11392 :=
  ⟨rowBlock_sound linked 128 11264 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11392 : RowCertificate linked 11392 11520 :=
  ⟨rowBlock_sound linked 128 11392 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11520 : RowCertificate linked 11520 11648 :=
  ⟨rowBlock_sound linked 128 11520 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11648 : RowCertificate linked 11648 11776 :=
  ⟨rowBlock_sound linked 128 11648 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11776 : RowCertificate linked 11776 11904 :=
  ⟨rowBlock_sound linked 128 11776 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11904 : RowCertificate linked 11904 12032 :=
  ⟨rowBlock_sound linked 128 11904 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12032 : RowCertificate linked 12032 12160 :=
  ⟨rowBlock_sound linked 128 12032 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12160 : RowCertificate linked 12160 12288 :=
  ⟨rowBlock_sound linked 128 12160 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12288 : RowCertificate linked 12288 12416 :=
  ⟨rowBlock_sound linked 128 12288 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12416 : RowCertificate linked 12416 12544 :=
  ⟨rowBlock_sound linked 128 12416 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12544 : RowCertificate linked 12544 12672 :=
  ⟨rowBlock_sound linked 128 12544 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12672 : RowCertificate linked 12672 12800 :=
  ⟨rowBlock_sound linked 128 12672 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12800 : RowCertificate linked 12800 12928 :=
  ⟨rowBlock_sound linked 128 12800 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12928 : RowCertificate linked 12928 13056 :=
  ⟨rowBlock_sound linked 128 12928 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13056 : RowCertificate linked 13056 13184 :=
  ⟨rowBlock_sound linked 128 13056 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13184 : RowCertificate linked 13184 13312 :=
  ⟨rowBlock_sound linked 128 13184 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13312 : RowCertificate linked 13312 13440 :=
  ⟨rowBlock_sound linked 128 13312 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13440 : RowCertificate linked 13440 13568 :=
  ⟨rowBlock_sound linked 128 13440 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13568 : RowCertificate linked 13568 13696 :=
  ⟨rowBlock_sound linked 128 13568 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13696 : RowCertificate linked 13696 13824 :=
  ⟨rowBlock_sound linked 128 13696 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13824 : RowCertificate linked 13824 13952 :=
  ⟨rowBlock_sound linked 128 13824 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13952 : RowCertificate linked 13952 14080 :=
  ⟨rowBlock_sound linked 128 13952 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14080 : RowCertificate linked 14080 14208 :=
  ⟨rowBlock_sound linked 128 14080 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14208 : RowCertificate linked 14208 14336 :=
  ⟨rowBlock_sound linked 128 14208 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14336 : RowCertificate linked 14336 14464 :=
  ⟨rowBlock_sound linked 128 14336 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14464 : RowCertificate linked 14464 14592 :=
  ⟨rowBlock_sound linked 128 14464 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14592 : RowCertificate linked 14592 14720 :=
  ⟨rowBlock_sound linked 128 14592 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14720 : RowCertificate linked 14720 14848 :=
  ⟨rowBlock_sound linked 128 14720 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14848 : RowCertificate linked 14848 14976 :=
  ⟨rowBlock_sound linked 128 14848 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14976 : RowCertificate linked 14976 15104 :=
  ⟨rowBlock_sound linked 128 14976 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15104 : RowCertificate linked 15104 15232 :=
  ⟨rowBlock_sound linked 128 15104 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15232 : RowCertificate linked 15232 15360 :=
  ⟨rowBlock_sound linked 128 15232 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15360 : RowCertificate linked 15360 15488 :=
  ⟨rowBlock_sound linked 128 15360 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15488 : RowCertificate linked 15488 15616 :=
  ⟨rowBlock_sound linked 128 15488 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15616 : RowCertificate linked 15616 15744 :=
  ⟨rowBlock_sound linked 128 15616 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15744 : RowCertificate linked 15744 15872 :=
  ⟨rowBlock_sound linked 128 15744 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15872 : RowCertificate linked 15872 16000 :=
  ⟨rowBlock_sound linked 128 15872 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16000 : RowCertificate linked 16000 16128 :=
  ⟨rowBlock_sound linked 128 16000 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16128 : RowCertificate linked 16128 16256 :=
  ⟨rowBlock_sound linked 128 16128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16256 : RowCertificate linked 16256 16384 :=
  ⟨rowBlock_sound linked 128 16256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16384 : RowCertificate linked 16384 16512 :=
  ⟨rowBlock_sound linked 128 16384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16512 : RowCertificate linked 16512 16640 :=
  ⟨rowBlock_sound linked 128 16512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16640 : RowCertificate linked 16640 16768 :=
  ⟨rowBlock_sound linked 128 16640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16768 : RowCertificate linked 16768 16896 :=
  ⟨rowBlock_sound linked 128 16768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16896 : RowCertificate linked 16896 17024 :=
  ⟨rowBlock_sound linked 128 16896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17024 : RowCertificate linked 17024 17152 :=
  ⟨rowBlock_sound linked 128 17024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17152 : RowCertificate linked 17152 17280 :=
  ⟨rowBlock_sound linked 128 17152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17280 : RowCertificate linked 17280 17408 :=
  ⟨rowBlock_sound linked 128 17280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17408 : RowCertificate linked 17408 17536 :=
  ⟨rowBlock_sound linked 128 17408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17536 : RowCertificate linked 17536 17664 :=
  ⟨rowBlock_sound linked 128 17536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17664 : RowCertificate linked 17664 17792 :=
  ⟨rowBlock_sound linked 128 17664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17792 : RowCertificate linked 17792 17920 :=
  ⟨rowBlock_sound linked 128 17792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17920 : RowCertificate linked 17920 18048 :=
  ⟨rowBlock_sound linked 128 17920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18048 : RowCertificate linked 18048 18176 :=
  ⟨rowBlock_sound linked 128 18048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18176 : RowCertificate linked 18176 18304 :=
  ⟨rowBlock_sound linked 128 18176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18304 : RowCertificate linked 18304 18432 :=
  ⟨rowBlock_sound linked 128 18304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18432 : RowCertificate linked 18432 18560 :=
  ⟨rowBlock_sound linked 128 18432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18560 : RowCertificate linked 18560 18688 :=
  ⟨rowBlock_sound linked 128 18560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18688 : RowCertificate linked 18688 18816 :=
  ⟨rowBlock_sound linked 128 18688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18816 : RowCertificate linked 18816 18944 :=
  ⟨rowBlock_sound linked 128 18816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18944 : RowCertificate linked 18944 19072 :=
  ⟨rowBlock_sound linked 128 18944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19072 : RowCertificate linked 19072 19200 :=
  ⟨rowBlock_sound linked 128 19072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19200 : RowCertificate linked 19200 19328 :=
  ⟨rowBlock_sound linked 128 19200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19328 : RowCertificate linked 19328 19456 :=
  ⟨rowBlock_sound linked 128 19328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19456 : RowCertificate linked 19456 19584 :=
  ⟨rowBlock_sound linked 128 19456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19584 : RowCertificate linked 19584 19712 :=
  ⟨rowBlock_sound linked 128 19584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19712 : RowCertificate linked 19712 19840 :=
  ⟨rowBlock_sound linked 128 19712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19840 : RowCertificate linked 19840 19968 :=
  ⟨rowBlock_sound linked 128 19840 (by decide +kernel)⟩

private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert128.checked) (RowSpan.join cert256.checked cert384.checked)) (RowSpan.join (RowSpan.join cert512.checked cert640.checked) (RowSpan.join cert768.checked (RowSpan.join cert896.checked cert1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert1152.checked cert1280.checked) (RowSpan.join cert1408.checked (RowSpan.join cert1536.checked cert1664.checked))) (RowSpan.join (RowSpan.join cert1792.checked cert1920.checked) (RowSpan.join cert2048.checked (RowSpan.join cert2176.checked cert2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert2432.checked cert2560.checked) (RowSpan.join cert2688.checked (RowSpan.join cert2816.checked cert2944.checked))) (RowSpan.join (RowSpan.join cert3072.checked cert3200.checked) (RowSpan.join cert3328.checked (RowSpan.join cert3456.checked cert3584.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert3712.checked cert3840.checked) (RowSpan.join cert3968.checked (RowSpan.join cert4096.checked cert4224.checked))) (RowSpan.join (RowSpan.join cert4352.checked cert4480.checked) (RowSpan.join cert4608.checked (RowSpan.join cert4736.checked cert4864.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert4992.checked cert5120.checked) (RowSpan.join cert5248.checked cert5376.checked)) (RowSpan.join (RowSpan.join cert5504.checked cert5632.checked) (RowSpan.join cert5760.checked (RowSpan.join cert5888.checked cert6016.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert6144.checked cert6272.checked) (RowSpan.join cert6400.checked (RowSpan.join cert6528.checked cert6656.checked))) (RowSpan.join (RowSpan.join cert6784.checked cert6912.checked) (RowSpan.join cert7040.checked (RowSpan.join cert7168.checked cert7296.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert7424.checked cert7552.checked) (RowSpan.join cert7680.checked (RowSpan.join cert7808.checked cert7936.checked))) (RowSpan.join (RowSpan.join cert8064.checked cert8192.checked) (RowSpan.join cert8320.checked (RowSpan.join cert8448.checked cert8576.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert8704.checked cert8832.checked) (RowSpan.join cert8960.checked (RowSpan.join cert9088.checked cert9216.checked))) (RowSpan.join (RowSpan.join cert9344.checked cert9472.checked) (RowSpan.join cert9600.checked (RowSpan.join cert9728.checked cert9856.checked))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert9984.checked cert10112.checked) (RowSpan.join cert10240.checked cert10368.checked)) (RowSpan.join (RowSpan.join cert10496.checked cert10624.checked) (RowSpan.join cert10752.checked (RowSpan.join cert10880.checked cert11008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert11136.checked cert11264.checked) (RowSpan.join cert11392.checked (RowSpan.join cert11520.checked cert11648.checked))) (RowSpan.join (RowSpan.join cert11776.checked cert11904.checked) (RowSpan.join cert12032.checked (RowSpan.join cert12160.checked cert12288.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert12416.checked cert12544.checked) (RowSpan.join cert12672.checked (RowSpan.join cert12800.checked cert12928.checked))) (RowSpan.join (RowSpan.join cert13056.checked cert13184.checked) (RowSpan.join cert13312.checked (RowSpan.join cert13440.checked cert13568.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert13696.checked cert13824.checked) (RowSpan.join cert13952.checked (RowSpan.join cert14080.checked cert14208.checked))) (RowSpan.join (RowSpan.join cert14336.checked cert14464.checked) (RowSpan.join cert14592.checked (RowSpan.join cert14720.checked cert14848.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert14976.checked cert15104.checked) (RowSpan.join cert15232.checked cert15360.checked)) (RowSpan.join (RowSpan.join cert15488.checked cert15616.checked) (RowSpan.join cert15744.checked (RowSpan.join cert15872.checked cert16000.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert16128.checked cert16256.checked) (RowSpan.join cert16384.checked (RowSpan.join cert16512.checked cert16640.checked))) (RowSpan.join (RowSpan.join cert16768.checked cert16896.checked) (RowSpan.join cert17024.checked (RowSpan.join cert17152.checked cert17280.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert17408.checked cert17536.checked) (RowSpan.join cert17664.checked (RowSpan.join cert17792.checked cert17920.checked))) (RowSpan.join (RowSpan.join cert18048.checked cert18176.checked) (RowSpan.join cert18304.checked (RowSpan.join cert18432.checked cert18560.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert18688.checked cert18816.checked) (RowSpan.join cert18944.checked (RowSpan.join cert19072.checked cert19200.checked))) (RowSpan.join (RowSpan.join cert19328.checked cert19456.checked) (RowSpan.join cert19584.checked (RowSpan.join cert19712.checked cert19840.checked))))))))

theorem jump_step {n : ℕ} (h : 0 < jump n) :
    0 < PrimeGaps.gap n ∧ jump n ≤ 1+jump (n+8) := by
  have hn : n<19968 := by by_contra! hx; simp [jump,not_lt.mpr hx] at h
  have hl := table n (by omega) hn
  simpa [linked,Nat.ne_of_gt h] using hl

end A340230.FourProgression
end

section

namespace A340230.FourProgression

/-- A table jump stays in the same residue class and cannot pass one of its primes. -/
theorem reach {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ p) (hr : n%8=p%8) :
    n+8*jump n ≤ p := by
  induction h : p/8-n/8 generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    have hgap := PrimeGaps.reach hp p (Nat.le_refl p)
    by_cases hz : jump p=0
    · simp [hz]
    · have hc := (jump_step (Nat.pos_of_ne_zero hz)).1
      omega
  | succ d ih =>
    by_cases hz : jump n=0
    · simpa [hz] using hn
    · have hs := (jump_step (Nat.pos_of_ne_zero hz)).2
      have hn' : n+8 ≤ p := by omega
      have hr' : (n+8)%8=p%8 := by omega
      have h' : p/8-(n+8)/8=d := by omega
      have hnext := ih (n+8) hn' hr' h'
      omega

private def first (lo residue : ℕ) : ℕ :=
  8*(lo/8)+residue+(if lo%8≤residue then 0 else 8)

private def scan (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, n =>
    let p := n+8*jump n
    if p^e≤cap then yes p && scan yes cap e fuel (p+8) else true

/-- Scan a single residue class modulo eight, starting at or above `lo`. -/
def walk (yes : ℕ → Bool) (cap e fuel lo residue : ℕ) : Bool :=
  if residue<8 then scan yes cap e fuel (first lo residue) else true

private theorem scan_mem (yes : ℕ → Bool) (cap e fuel n p : ℕ) (hp : p.Prime)
    (hr : n%8=p%8) (hn : n≤p) (hc : p^e≤cap) (hf : p-n<fuel)
    (hh : scan yes cap e fuel n=true) : yes p=true := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    let x := n+8*jump n
    have hx : x≤p := reach hp n hn hr
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e≤cap then yes x && scan yes cap e fuel (x+8) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x=p
    · simpa [hxp] using hh.1
    · have hm : (x+8)%8=p%8 := by dsimp [x]; omega
      have hstep : x+8≤p := by omega
      exact ih (x+8) hm hstep (by dsimp [x] at *; omega) hh.2

theorem walk_mem (yes : ℕ → Bool) (cap e fuel lo residue p : ℕ) (hp : p.Prime)
    (hr : p%8=residue) (hl : lo≤p) (hc : p^e≤cap) (hf : p-lo<fuel)
    (hh : walk yes cap e fuel lo residue=true) : yes p=true := by
  have hsmall : residue<8 := by omega
  have hfirst : lo ≤ first lo residue ∧ first lo residue ≤ p ∧
      (first lo residue)%8=p%8 := by
    unfold first
    split <;> omega
  rw [walk,if_pos hsmall] at hh
  exact scan_mem yes cap e fuel _ p hp hfirst.2.2 hfirst.2.1 hc (by omega) hh

private theorem scan_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel n : ℕ) (h : scan f cap e fuel n=true) : scan g cap e fuel n=true := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    by_cases hc : (n+8*jump n)^e≤cap
    · simp only [scan,hc,if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [scan,hc]

theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo residue : ℕ) (h : walk f cap e fuel lo residue=true) :
    walk g cap e fuel lo residue=true := by
  by_cases hr : residue<8
  · simp only [walk,hr,if_true] at h ⊢
    exact scan_mono f g fg cap e fuel _ h
  · simp [walk,hr]

end A340230.FourProgression
end

section

namespace A340230.TenStart

/-- Product of the primes up to the fourth root of the search bound. -/
def mask : ℕ := 0x654da4a2f879188de7122a1e61086e339efc568c635a55b71d3bc930668a8087a6fe6f4f6b6ba8f4f02fb38c7111f152fe500d8629885e94defdc75a0ee2a0505b3e01bcfb442dc4bac7961a3e9e8616ed63680cc767f175599934e434824663c81fcf168c54348f0f695eb4620e8ed6306caf12244e

private def covered (p : ℕ) : Bool := !PrimeFilter.possiblePrime p ||
  (mask % p == 0 && mask % (p^2) != 0)

private theorem block0 : PrimePower.RowSpan covered 0 85 :=
  PrimePower.rowBlock_sound covered 85 0 (by decide +kernel)

private theorem block85 : PrimePower.RowSpan covered 85 170 :=
  PrimePower.rowBlock_sound covered 85 85 (by decide +kernel)

private theorem block170 : PrimePower.RowSpan covered 170 255 :=
  PrimePower.rowBlock_sound covered 85 170 (by decide +kernel)

private theorem block255 : PrimePower.RowSpan covered 255 340 :=
  PrimePower.rowBlock_sound covered 85 255 (by decide +kernel)

private theorem block340 : PrimePower.RowSpan covered 340 425 :=
  PrimePower.rowBlock_sound covered 85 340 (by decide +kernel)

private theorem block425 : PrimePower.RowSpan covered 425 510 :=
  PrimePower.rowBlock_sound covered 85 425 (by decide +kernel)

private theorem block510 : PrimePower.RowSpan covered 510 595 :=
  PrimePower.rowBlock_sound covered 85 510 (by decide +kernel)

private theorem block595 : PrimePower.RowSpan covered 595 680 :=
  PrimePower.rowBlock_sound covered 85 595 (by decide +kernel)

private theorem cover : PrimePower.RowSpan covered 0 680 :=
  (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join block0 block85) (PrimePower.RowSpan.join block170 block255)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join block340 block425) (PrimePower.RowSpan.join block510 block595)))

def fourthFree (n : ℕ) : Bool := mask^3 % n.gcd (mask^4) == 0

private theorem fails_fourthFree {n : ℕ} (hn : n ≠ 0) (hB : n ≤ 213536830506)
    (ht : 5 ∣ n.divisors.card) : fourthFree n = false := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p,hp,hd⟩ := DivisorChain.forced_power (by decide : Nat.Prime 5) chain ht
  change p^4 ∣ n at hd
  have small : p ≤ 679 := by
    by_contra! large
    have h := (Nat.pow_le_pow_left (by omega : 680 ≤ p) 4).trans ((Nat.le_of_dvd (by omega) hd).trans hB)
    norm_num at h
  have hc := cover p (by omega) (by omega)
  have halves : mask % p = 0 ∧ mask % (p^2) ≠ 0 := by
    simpa [covered,PrimeFilter.possiblePrime_prime p hp] using hc
  have hpm := Nat.dvd_of_mod_eq_zero halves.1
  have hnot : ¬ p^2 ∣ mask := fun hh => halves.2 (Nat.mod_eq_zero_of_dvd hh)
  have hnmask : mask ≠ 0 := by decide
  have hc : p^4 ∣ n.gcd (mask^4) := Nat.dvd_gcd hd (pow_dvd_pow_of_dvd hpm 4)
  by_contra! h
  have hz : mask^3 % n.gcd (mask^4) = 0 := by simpa [fourthFree] using h
  have h4 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hnmask)).mp
    (hc.trans (Nat.dvd_of_mod_eq_zero hz))
  have h1 : ¬ 2 ≤ mask.factorization p := fun h => hnot ((hp.pow_dvd_iff_le_factorization hnmask).mpr h)
  simp [Nat.factorization_pow, Finsupp.smul_apply] at h4
  omega

def reject (q : ℕ) : Bool := fourthFree (q-6) || fourthFree (q-5)

theorem reject_sound {m : ℕ} (hm : 0 < m) (hB : m+6 ≤ 213536830506)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*10) : reject (m+6) = false := by
  have h0 : 5 ∣ m.divisors.card := by simpa using (h 0 (by decide) ▸ (by decide : 5 ∣ 2^0*10))
  have h1 : 5 ∣ (m+1).divisors.card := by rw [h 1 (by decide)]; decide
  have a := fails_fourthFree (by omega : m≠0) (by omega) h0
  have b := fails_fourthFree (by omega : m+1≠0) (by omega) h1
  simp [reject,a,b,show m+6-5=m+1 by omega]

def residues (base e : ℕ) : List ℕ :=
  (List.range 8).filter fun r => (base%8 * (r^e%8))%8 == 3

theorem mem_residues {base p e : ℕ} (h : (base*p^e)%8=3) : p%8 ∈ residues base e := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  rw [Nat.mul_mod, Nat.pow_mod] at h
  simpa using h

def search : Bool := ExactEnumeration.verify 213536830506 8 PrimeFilter.possiblePrime reject
  ExactEnumeration.divisorChoices residues 10 640 3 1

theorem exclude_of_search (checked : search = true) {m : ℕ} (hm : 0 < m)
    (hB : m < 213536830501) (h : ∀ i < 7, (m+i).divisors.card = 2^i*10) : False := by
  have res : m%8 = 5 := by
    by_contra hn
    have hh := AnchorClasses.three_dvd_tau_start hn h
    omega
  have even : ¬2 ∣ m+6 := by omega
  have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ m+6) : 3 ≤ p := by
    have := hp.two_le
    by_contra! lt
    have : p=2 := by omega
    exact even (this ▸ hd)
  have t : (m+6).divisors.card=640 := by simpa using h 6 (by decide)
  have chain := divisorChain_of_pos (m+6) 3 (by omega) rough
  rw [t] at chain
  have reject_ok := ExactEnumeration.verify_sound 213536830506 8 3 PrimeFilter.possiblePrime reject
    ExactEnumeration.divisorChoices residues (fun q => q%8=3) ExactEnumeration.mem_divisorChoices
    (fun _ _ _ _ _ _ hh => mem_residues hh) 10 3 640 (m+6) 1 (by decide) (by decide)
    (fun p hp _ => PrimeFilter.possiblePrime_prime p hp) chain (by simpa using (show m+6≤213536830506 by omega))
    (by simpa using (show (m+6)%8=3 by omega)) checked
  simp [reject_sound hm (by omega) h] at reject_ok

end A340230.TenStart
end

section

namespace A340230.FourFast

open ExactEnumeration
open FourTree (bound admitted reject)

/-- A certified prime gap rules out composite representatives on a progression. -/
def ordinarySlot (yes : ℕ → Bool) (cap e lo modulus residue : ℕ) : Bool :=
  PrimePower.scan (fun p => decide (p<lo) || (PrimeGaps.gap p != 0) || yes p)
    cap e modulus (bound+1) (lo/modulus*modulus+residue)

private theorem ordinarySlot_mem (yes : ℕ → Bool) (cap e lo modulus residue p : ℕ)
    (hp : p.Prime) (hl : lo≤p) (hc : p^e≤cap) (pb : p≤bound)
    (_hm : 0 < modulus) (hr : p%modulus=residue)
    (ok : ordinarySlot yes cap e lo modulus residue=true) : yes p=true := by
  let j := p/modulus-lo/modulus
  let s := lo/modulus*modulus+residue
  have hd : lo/modulus≤p/modulus := Nat.div_le_div_right hl
  have hsum : lo/modulus+j=p/modulus := by dsimp [j]; omega
  have idx : s+j*modulus=p := by
    calc
      _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; rw [hr]; ring
      _ = p := by rw [hsum,Nat.mod_add_div' p modulus]
  have jb : j<bound+1 := Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans pb))
  have walk := PrimePower.scan_mem _ _ _ _ _ s j ok jb (by rwa [idx])
  rw [idx] at walk
  have gap : PrimeGaps.gap p=0 := by have := PrimeGaps.reach hp p le_rfl; omega
  simpa [not_lt.mpr hl,gap] using walk

def checkSlot (yes : ℕ → Bool) (cap lo : ℕ) (s : ℕ×ℕ) : Bool :=
  if s.1=8 then FourProgression.walk yes cap 1 (bound+1) lo s.2 else
    ordinarySlot yes cap 1 lo s.1 s.2

private theorem slot_mem (yes : ℕ → Bool) (cap lo p : ℕ) (s : ℕ×ℕ)
    (hp : p.Prime) (hl : lo≤p) (hc : p≤cap) (pb : p≤bound)
    (hm : 0<s.1) (hr : p%s.1=s.2) (ok : checkSlot yes cap lo s=true) : yes p=true := by
  by_cases h8 : s.1=8
  · rw [h8] at hr
    exact FourProgression.walk_mem yes cap 1 (bound+1) lo s.2 p hp hr hl (by simpa using hc) (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans pb))
      (by simpa [checkSlot,h8] using ok)
  · exact ordinarySlot_mem yes cap 1 lo s.1 s.2 p hp hl (by simpa using hc) pb hm hr
      (by simpa [checkSlot,h8] using ok)

def last (b cap e lo : ℕ) : Bool :=
  let yes := fun p => let q := b*p^e; !admitted q || reject q
  if cap<lo^e then true else if e=1 then
    (decide (3<lo) || decide (cap<3) || yes 3) &&
    (FourLeaf.slots b).all (checkSlot yes cap lo)
  else (TenStart.residues b e).all fun r => FourProgression.walk yes cap e (bound+1) lo r

private theorem last_mem (b cap e lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (pb : p≤bound) (valid : admitted (b*p^e)=true)
    (h : last b cap e lo=true) : reject (b*p^e)=true := by
  let yes := fun z => !admitted (b*z^e) || reject (b*z^e)
  have room : ¬cap<lo^e := not_lt.mpr ((Nat.pow_le_pow_left hl e).trans hc)
  have find : yes p=true := by
    by_cases e1 : e=1
    · simp only [last,if_neg room,if_pos e1,Bool.and_eq_true,List.all_eq_true] at h
      by_cases h3 : p=3
      · have lecap : 3≤cap := by simpa [e1,h3] using hc
        simpa [h3,not_lt.mpr (show lo≤3 by simpa [h3] using hl),not_lt.mpr lecap,yes] using h.1
      · obtain ⟨s,hs,hm,hr⟩ := FourLeaf.slots_mem hp h3 (by simpa [e1] using valid)
        exact slot_mem yes cap lo p s hp hl (by simpa [e1] using hc) pb hm hr (h.2 s hs)
    · have three : (b*p^e)%8=3 := by
        simp only [FourTree.admitted,Bool.and_eq_true,beq_iff_eq] at valid
        exact valid.1
      have active := TenStart.mem_residues three
      simp only [last,if_neg room,if_neg e1,List.all_eq_true] at h
      exact FourProgression.walk_mem yes _ _ _ _ _ p hp rfl hl hc (by omega) (h _ active)
  simpa [yes,valid] using find

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : PrimeScan.walk f cap e fuel lo=true) : PrimeScan.walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e≤cap
    · simp only [PrimeScan.walk,show (lo+PrimeGaps.gap lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [PrimeScan.walk,show ¬(lo+PrimeGaps.gap lo)^e≤cap from hc]

def branch (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then last b (bound/b) e lo else
    PrimeScan.walk (fun p => next u (p+1) (b*p^e)) (bound/b) (e+needed u) (bound+1) lo

def tree (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branch (tree known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0<t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih

private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega

theorem tree_sound (depth t lo n b : ℕ)
    (hb : 0<b) (c : DivisorChain lo t n) (upper : b*n≤bound) (valid : admitted (b*n)=true)
    (h : tree empty depth t lo b=true) : reject (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans upper
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t=1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at upper valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ bound/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using upper)
        exact last_mem b _ e lo p hp hlp last pb valid br
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := PrimeScan.walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using upper) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expand (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b=true → tree empty d t lo b=true)
    (d t lo b : ℕ) (h : tree known d t lo b=true) :
    tree empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh


def search := tree empty 9 256 3 1

theorem exclude (checked : search=true) {m : ℕ} (hm : 0 < m) (small : m<213536830501)
    (h8 : m%8=5) (h : ∀ i<7,(m+i).divisors.card=2^i*4) : False := by
  have h6 : (m+6).divisors.card=256 := by simpa using h 6 (by decide)
  have rough (p : ℕ) (hp : p.Prime) (hd : p∣m+6) : 3≤p := by
    have low := hp.two_le
    by_contra! hlt
    have he : p=2 := by omega
    subst p
    omega
  have c := divisorChain_of_pos (m+6) 3 (by omega) rough
  rw [h6] at c
  have allowed : admitted (1*(m+6))=true := by
    simp [FourTree.admitted,FourTriple.wheel_accepts h,show (m+6)%8=3 by omega]
  have r := tree_sound 9 256 3 (m+6) 1 (by decide) c
    (by change 1*(m+6)≤213536830506; omega) allowed checked
  simp [FourTree.reject_false hm h8 h] at r

end A340230.FourFast
end

section

namespace A340230.FourFront

open PrimePower

/-- Decode the depth, remaining divisor count, lower prime bound and prefix product. -/
def packedCheck (x : ℕ) : Bool :=
  FourFast.tree FourFast.empty (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

/-- Indexing may miss a row. A hit compares every field of the tree state. -/
def hit (atRow index : ℕ → ℕ) (size d t lo b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t &&
    x/32768%32768 == lo && x/1073741824 == b

theorem hit_sound (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck (atRow i)) 0 size)
    (d t lo b : ℕ) (h : hit atRow index size d t lo b=true) :
    FourFast.tree FourFast.empty d t lo b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.FourFront
end

section

namespace A340230.FourListSlots
open PrimePower

/-- Odd primes in a length-512 block, grouped by their residue modulo 16.
The nine-bit digits are increasing nonzero offsets in that block. -/
private def table0 : Array ℕ := #[0x7076391b0d4602f1609c4c211,0x1f3e9e8e66e369acd46832990c2603,0x1a5c2dd64b1572b156a95328d44a05,0x1f7f3edecf3783b1d4e973391c2e07,0x1c9ccce632e9449649229,0xf5eeef75ba5c6df68b358ec560b,0xfef371b5d9ec355a9d368f43a0d,0x1dfe7ebeff6f87bbdbebf3f93c5e1f,0x1f1e8e86e30150a04a241,0x1b3b9c4dc6b349a0c6623,0x3ebe5aacd60af562a952a65,0x75f8f97bbd1e6ee76ba1cee57,0x1b9d4d6652f9349647209,0x7ef978badcee56ab3592c760b,0x3fbadb6cf63add5ea345a1d,0x3bf8fafbbd9e5f,0xe8e06a31170b056281,0xf9ecf270351a4cc643,0xeae56cb156a9548a25,0x1e7d3ddeaf278bb1c4e07,0x1c9ccca612a9349243209,0x1fbedf2f571b85bad161b,0xd6d75facd5ea74ba2d,0x73f7f9fc7cbdfecf3f93c7e0f,0x786c35178a848211,0x1d3e1dce26d351a0ca623,0x6d6ab4562a14ca55,0xfbd5e6f277b91c2e07,0x726f3096cae4f249,0x1ebedeef174b7daecb62b,0xf6f373b8db6bf59aad4e9347a0d,0xe7e7e9f1f6f9fc5e1f]
private def table1 : Array ℕ := #[0x2e2e1389448221,0x1e3d1d0e46c34194c6623,0x3eb85aacd64b057aa942a05,0x1f7e3dde0e27,0x3b3a9c4d6692f9749a4b229,0x7af376b95b6d969b,0xfeeb69b1d6eaf55a5d,0x7bf1f5fa7cbddebf4f97c7e0f,0x1e1a8c45e2c1409846221,0xe1e4e470379a4cc613,0x7d6cb1572ad50a75,0x6deaf4773a5cce57,0x3d3b9cce2652d954a649239,0xfdf2f377b8daad167b,0x7771b5d96bb57a3d,0xe7dbe7ecf4f9fcde1f,0x18190c05e291309046211,0x1f3e9e8e270371acd0673,0xf2f570b5572ad52a25,0xf3f1f6f877bb1cee07,0x1c9bcda57289,0x1dbd5e2e56fb75aecb60b,0xfef377b8d9ecb53a6d,0x7fe9f3f8fc3cbe2f,0x747433168ac4e221,0x3a7b3d1d4e86c3,0x6d72b256aa54ea35,0x34f67a3c5e0eb74395c4e17,0xf4f66b3297cae4b209,0x3f7bbb5d6e16db4d9ac963b,0xfeeb69b0d769f4ba1d,0x3df7fa7bbd1e2f]
private def table2 : Array ℕ := #[0x1d1d0e05e2c158a44a221,0xe1e0ec6f351a4ce603,0x1f5e2e968b1582a950a25,0x79fafa7a3c9dce87,0x5a6b339649e4d239,0x7ef579b85aecf62b,0x18d96bf53a3d,0x7bedf5f578fc3e0f,0x64702d1609c48231,0xf9f0f2743599cca623,0x7568ab5,0x187b3d5e6f2783a5c8e37,0xfcf66d3498cae4f229,0x1ebdde2ef62b,0x7b73b6daecb61afd669f43a0d,0x7ffbfafcfd3dbebf57a3cbe1f,0xe0e46831158a84e221,0xc1d0dc633,0xe2ed6cb2582b54ea45,0xfbf5f2f679bc5dceb7,0xa4ca53259,0x1bbcddae570b659ac761b,0x39b7d9eaf51a4d,0x63eff5f8fa7cde2f,0x78682e1,0x3e7b3b1cce46d361a4c6613,0x7d7aba5cab956a752a9144a15,0x17793bdd2e07,0x7a793b984be5b2a9348e43209,0x3979bbdbadb61b,0x31b5d76af4da3d,0x3ffbfcfc3d9eaf4f9bc9e0f]
private def table3 : Array ℕ := #[0x6c7035198b458271,0x3479399acc8613,0xdad162af572a14aa35,0x1c7cbb5d8ea73b99c6e07,0x6a73379a4b657249,0x76f575b8dbad363b,0xfefb5faad4e9f49a1d,0xe7b7d1e7f,0xe8e468331589444211,0xc1dce46f371a4c4603,0xe2d96ab2582b546a05,0x1f7ebe9e8f376ba9d0e17,0x3b35964ae51269,0x2d73b7daacf66b,0x19d569f49a2d,0x1efdfdfe9f2f7fb3c7e2f,0x3c371a0c85c281,0x1b3b1d4e46f3519cc6613,0x3ebc5d2e56eb355aa94aa45,0x3afb7d3e1d6e27,0x7e73389b4ce612f964a643209,0x76ef74b8da2c962b,0x17daea347a2d,0x67e7e4f,0xf0e46a30160a84e201,0xf9f4dc613,0x6d74b85bab152a25,0x79f2f677bb1c2e07,0x199a4ce51249,0x1ebdddee971b65aec560b,0xcec35fadd569b49a3d,0x7ff5f0f77a3c9e2f]
private def table4 : Array ℕ := #[0xf8f07434158a84a211,0x6cee71371b0cc633,0xfaf976b95c2cd58a65,0x75f8f97739dc8e27,0x7a6b3495ca24d229,0x1fbadbed561b,0xeedf61aed3e9345a1d,0x35f5fa7bfdde5f,0x3635170a446221,0x7cfc783b1d4e6703519ccc603,0x1d5e2e568b3572a14ea25,0x34f277badd0e67,0x7e7935994c247209,0x2d70b6d92c561b,0x1ddd6bb57a9d,0xf7eff1f2f4f9fc9e0f,0x787638198c054241,0x193b9d0e2643,0xf562ad50a05,0xfbe5e4f077bb5cce17,0x7e7b3196c9e45219,0xd5d2df6cb5da6cd60b,0x39bbdcee367add669f49a3d,0x73f3f4f6fabcfe5f,0x7478281,0xf1ecee75361acd0653,0x38b95aacd5ead5328d42a05,0x1a7bbcde2e27,0x37319649a4b229,0xcddad969b3d92c760b,0x19db6d35baad,0x3dfafbfd7dde9f479bc7e0f]
private def table5 : Array ℕ := #[0x1a190c458281309446221,0xf9f8f878391c0c2603,0x3ab75b2c15aa75,0xebe9f0f477ba5cce07,0xf4da5b249,0x3579b6daecb61b,0x7b6baed5e9747a0d,0xdfe3edf3f6fa7c7e1f,0x4c5e201,0xf9e8e671371a0ce613,0x34b5562994aa25,0xf3e5e4e97,0x3f3a9ccda57289,0xf5dee96fb75aed166b,0x7f79bbdc6db67add66a74da1d,0x2df4f9f97c9e2f,0x34371b0b850241,0x74f674371acd2623,0xe2ed6ca35,0x71e0eb7439dcae17,0xd4e2692e9349647209,0x4edb6cb,0xced363aad,0xefc7dfeef67a7c5e0f,0xe8e06a34188b056201,0x1c3d9e0da6c351a4c6603,0xfae96eb4582a950a25,0x1e7abc9dceb74b95c6e07,0x3f329849e47219,0x3b7aba5c2dd65b,0xf6f76fb4d66a745a0d,0x39f6f3f9bc7e1f]
private def table6 : Array ℕ := #[0xd8e46c32168a44e201,0x38773a1c0d4623,0x3ab4572a550a55,0xfbf1ecf276bb1cce37,0x353999cc6612b9549e4b229,0x3b74b7db2cb63b,0x7b6db5d96bf4fa0d,0x3ff9fbfbbdbebf,0x1f1e0e8682d1,0x74f4783b9bcd6663,0x135929d46a15,0x59e8f075ba9cee17,0x1b9bcbe5d2c94c9645209,0xf5f2ed75b95b2cf66b,0x7f75aed56a34ba1d,0x2ff5f97b3d3e6f,0x34381b8d4682f170a450201,0x1c399b4cc613,0x1d5b2a94aa45,0x79f6f778ba5cae37,0x19984b24d219,0x3377b9daed161b,0xeeef71b7d96c753a6d,0x7bf7f8fb7bfd5e0f,0x7c6c301689846211,0x3e7a381b8ca623,0x1d5bad146a05,0x1f783bdc6e07,0x393a9a4ba57259,0x3571b5da2cd63b,0x31b5d66ab4da4d,0x77eff4f9fabd1e4f]
private def table7 : Array ℕ := #[0xd0e468301709c48221,0x3678391b8ca633,0xf2e564ad5629946a05,0x34ed75ba9cae47,0xbcca59299,0x1fbf5eef378bb5d6c960b,0xeef36fb4d9ec75ba7d,0x1efdfebe5eff67a3cde5f,0x1e1e8e06e32188b84a231,0x1e3e1d4e47037998c2603,0x7d74b4572b554a15,0x75f6fa75ba1cce27,0x37389acce55279,0xe5e6ef71b7596c962b,0x1ad96bf59a6d,0xffe7ebe1f,0xe0e4642f1689c42201,0x7cee74399c0ca643,0x6d70b755aa14ca35,0x65e6ef763a9d2e17,0x1c9bcc651229,0x377abbdc6cd65b,0x19d96c35ba0d,0x1cfd7dbe7f1f6fafc9e1f,0xf8e4682e150a048211,0x1d36198c6623,0xb2b14ca05,0x59e6ee76ba1cee57,0x7a6f35964ae45209,0x1ebc5cee16db,0x1fdeef375b7d9ec357a1d,0x6febeff77afc5e0f]
private def table8 : Array ℕ := #[0x48622b1489846221,0x1f3c9ccd4643,0x1659ac548a25,0x79f6f777badd0e67,0x1f9acc25f2a9,0x397abbddae770b75b6c561b,0xdeaf4da5d,0x1efdfcfdbe3f,0x1f1f0bc52261,0x19399b8da6833994c8623,0xdae964ac55aa14aa05,0xf3f1eaf3793c1d2e07,0x7e753699ca245219,0xf5e2d965b,0x3dbbdc6b753a7d,0x73f5f4f8fc3c5e1f,0x2c34198c454251,0x78f475389a0ca623,0x3eb5582a94ca45,0x1f7e3dddae17,0x76692f9649645209,0xddcadf6db5592c760b,0xd6df57aad,0xf7ebf1f7f5fa3cde3f,0x7876371a8ac50201,0xe1e0e46d3218cc2603,0x6966b0572b548a25,0xc3c5d8e27,0x333899cca5f2c9549e47209,0x1fbe5d2d167b,0x1edeedf6bb4d4ea34ba3d,0x6fedf2f87b7d9e7f]
private def table9 : Array ℕ := #[0xf0a846201,0x1d3b9d8e0613,0x3cbb5aad15ca55,0x79f2f377ba5c8e07,0x2d3195c9e4b219,0x3572b4d9acb60b,0x5b67b0d669b47a1d,0x77e3eef,0x1f198ac50241,0x78f674389b0c4603,0xf2ed70b6592b558a45,0x1f7bbc1d0e57,0x3d3d9acd251239,0x397bb9dc2db66b,0xeeeb6db0d769f4ba1d,0x3bfbf8fbbd1e0f,0x3c3b1c0d4682f1709844201,0x6cf073379a4ce633,0x195b2c14aa15,0x3af277399cae07,0x3f3c9acca53279,0x3f79bb5c6c961b,0x7b71afd66a345a0d,0x1cf97c3cfe0f]
def word (block residue : ℕ) : ℕ :=
  let i := block*8+residue/2
  let k := i/32
  (if k<5 then (if k<2 then (if k<1 then table0 else table1) else (if k<3 then table2 else (if k<4 then table3 else table4))) else (if k<7 then (if k<6 then table5 else table6) else (if k<8 then table7 else (if k<9 then table8 else table9))))[i%32]?.getD 0
def reaches (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, w => if w=0 then false else
    w%512 == x || (decide (w%512<x) && reaches x k (w>>>9))

def linked (p : ℕ) : Bool :=
  p%2 != 1 || PrimeGaps.gap p != 0 || reaches (p%512) 32 (word (p/512) (p%16))

set_option maxRecDepth 4096 in
private def b0 : RowCertificate linked 0 256 :=
  ⟨rowBlock_sound linked 256 0 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b256 : RowCertificate linked 256 512 :=
  ⟨rowBlock_sound linked 256 256 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b512 : RowCertificate linked 512 768 :=
  ⟨rowBlock_sound linked 256 512 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b768 : RowCertificate linked 768 1024 :=
  ⟨rowBlock_sound linked 256 768 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b1024 : RowCertificate linked 1024 1280 :=
  ⟨rowBlock_sound linked 256 1024 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b1280 : RowCertificate linked 1280 1536 :=
  ⟨rowBlock_sound linked 256 1280 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b1536 : RowCertificate linked 1536 1792 :=
  ⟨rowBlock_sound linked 256 1536 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b1792 : RowCertificate linked 1792 2048 :=
  ⟨rowBlock_sound linked 256 1792 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b2048 : RowCertificate linked 2048 2304 :=
  ⟨rowBlock_sound linked 256 2048 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b2304 : RowCertificate linked 2304 2560 :=
  ⟨rowBlock_sound linked 256 2304 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b2560 : RowCertificate linked 2560 2816 :=
  ⟨rowBlock_sound linked 256 2560 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b2816 : RowCertificate linked 2816 3072 :=
  ⟨rowBlock_sound linked 256 2816 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b3072 : RowCertificate linked 3072 3328 :=
  ⟨rowBlock_sound linked 256 3072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b3328 : RowCertificate linked 3328 3584 :=
  ⟨rowBlock_sound linked 256 3328 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b3584 : RowCertificate linked 3584 3840 :=
  ⟨rowBlock_sound linked 256 3584 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b3840 : RowCertificate linked 3840 4096 :=
  ⟨rowBlock_sound linked 256 3840 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b4096 : RowCertificate linked 4096 4352 :=
  ⟨rowBlock_sound linked 256 4096 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b4352 : RowCertificate linked 4352 4608 :=
  ⟨rowBlock_sound linked 256 4352 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b4608 : RowCertificate linked 4608 4864 :=
  ⟨rowBlock_sound linked 256 4608 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b4864 : RowCertificate linked 4864 5120 :=
  ⟨rowBlock_sound linked 256 4864 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b5120 : RowCertificate linked 5120 5376 :=
  ⟨rowBlock_sound linked 256 5120 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b5376 : RowCertificate linked 5376 5632 :=
  ⟨rowBlock_sound linked 256 5376 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b5632 : RowCertificate linked 5632 5888 :=
  ⟨rowBlock_sound linked 256 5632 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b5888 : RowCertificate linked 5888 6144 :=
  ⟨rowBlock_sound linked 256 5888 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b6144 : RowCertificate linked 6144 6400 :=
  ⟨rowBlock_sound linked 256 6144 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b6400 : RowCertificate linked 6400 6656 :=
  ⟨rowBlock_sound linked 256 6400 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b6656 : RowCertificate linked 6656 6912 :=
  ⟨rowBlock_sound linked 256 6656 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b6912 : RowCertificate linked 6912 7168 :=
  ⟨rowBlock_sound linked 256 6912 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b7168 : RowCertificate linked 7168 7424 :=
  ⟨rowBlock_sound linked 256 7168 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b7424 : RowCertificate linked 7424 7680 :=
  ⟨rowBlock_sound linked 256 7424 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b7680 : RowCertificate linked 7680 7936 :=
  ⟨rowBlock_sound linked 256 7680 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b7936 : RowCertificate linked 7936 8192 :=
  ⟨rowBlock_sound linked 256 7936 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b8192 : RowCertificate linked 8192 8448 :=
  ⟨rowBlock_sound linked 256 8192 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b8448 : RowCertificate linked 8448 8704 :=
  ⟨rowBlock_sound linked 256 8448 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b8704 : RowCertificate linked 8704 8960 :=
  ⟨rowBlock_sound linked 256 8704 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b8960 : RowCertificate linked 8960 9216 :=
  ⟨rowBlock_sound linked 256 8960 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b9216 : RowCertificate linked 9216 9472 :=
  ⟨rowBlock_sound linked 256 9216 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b9472 : RowCertificate linked 9472 9728 :=
  ⟨rowBlock_sound linked 256 9472 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b9728 : RowCertificate linked 9728 9984 :=
  ⟨rowBlock_sound linked 256 9728 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b9984 : RowCertificate linked 9984 10240 :=
  ⟨rowBlock_sound linked 256 9984 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b10240 : RowCertificate linked 10240 10496 :=
  ⟨rowBlock_sound linked 256 10240 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b10496 : RowCertificate linked 10496 10752 :=
  ⟨rowBlock_sound linked 256 10496 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b10752 : RowCertificate linked 10752 11008 :=
  ⟨rowBlock_sound linked 256 10752 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b11008 : RowCertificate linked 11008 11264 :=
  ⟨rowBlock_sound linked 256 11008 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b11264 : RowCertificate linked 11264 11520 :=
  ⟨rowBlock_sound linked 256 11264 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b11520 : RowCertificate linked 11520 11776 :=
  ⟨rowBlock_sound linked 256 11520 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b11776 : RowCertificate linked 11776 12032 :=
  ⟨rowBlock_sound linked 256 11776 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b12032 : RowCertificate linked 12032 12288 :=
  ⟨rowBlock_sound linked 256 12032 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b12288 : RowCertificate linked 12288 12544 :=
  ⟨rowBlock_sound linked 256 12288 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b12544 : RowCertificate linked 12544 12800 :=
  ⟨rowBlock_sound linked 256 12544 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b12800 : RowCertificate linked 12800 13056 :=
  ⟨rowBlock_sound linked 256 12800 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b13056 : RowCertificate linked 13056 13312 :=
  ⟨rowBlock_sound linked 256 13056 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b13312 : RowCertificate linked 13312 13568 :=
  ⟨rowBlock_sound linked 256 13312 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b13568 : RowCertificate linked 13568 13824 :=
  ⟨rowBlock_sound linked 256 13568 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b13824 : RowCertificate linked 13824 14080 :=
  ⟨rowBlock_sound linked 256 13824 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b14080 : RowCertificate linked 14080 14336 :=
  ⟨rowBlock_sound linked 256 14080 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b14336 : RowCertificate linked 14336 14592 :=
  ⟨rowBlock_sound linked 256 14336 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b14592 : RowCertificate linked 14592 14848 :=
  ⟨rowBlock_sound linked 256 14592 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b14848 : RowCertificate linked 14848 15104 :=
  ⟨rowBlock_sound linked 256 14848 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b15104 : RowCertificate linked 15104 15360 :=
  ⟨rowBlock_sound linked 256 15104 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b15360 : RowCertificate linked 15360 15616 :=
  ⟨rowBlock_sound linked 256 15360 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b15616 : RowCertificate linked 15616 15872 :=
  ⟨rowBlock_sound linked 256 15616 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b15872 : RowCertificate linked 15872 16128 :=
  ⟨rowBlock_sound linked 256 15872 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b16128 : RowCertificate linked 16128 16384 :=
  ⟨rowBlock_sound linked 256 16128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b16384 : RowCertificate linked 16384 16640 :=
  ⟨rowBlock_sound linked 256 16384 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b16640 : RowCertificate linked 16640 16896 :=
  ⟨rowBlock_sound linked 256 16640 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b16896 : RowCertificate linked 16896 17152 :=
  ⟨rowBlock_sound linked 256 16896 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b17152 : RowCertificate linked 17152 17408 :=
  ⟨rowBlock_sound linked 256 17152 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b17408 : RowCertificate linked 17408 17664 :=
  ⟨rowBlock_sound linked 256 17408 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b17664 : RowCertificate linked 17664 17920 :=
  ⟨rowBlock_sound linked 256 17664 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b17920 : RowCertificate linked 17920 18176 :=
  ⟨rowBlock_sound linked 256 17920 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b18176 : RowCertificate linked 18176 18432 :=
  ⟨rowBlock_sound linked 256 18176 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b18432 : RowCertificate linked 18432 18688 :=
  ⟨rowBlock_sound linked 256 18432 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b18688 : RowCertificate linked 18688 18944 :=
  ⟨rowBlock_sound linked 256 18688 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b18944 : RowCertificate linked 18944 19200 :=
  ⟨rowBlock_sound linked 256 18944 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b19200 : RowCertificate linked 19200 19456 :=
  ⟨rowBlock_sound linked 256 19200 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b19456 : RowCertificate linked 19456 19712 :=
  ⟨rowBlock_sound linked 256 19456 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def b19712 : RowCertificate linked 19712 19968 :=
  ⟨rowBlock_sound linked 256 19712 (by decide +kernel)⟩
private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join b0.checked b256.checked) (RowSpan.join b512.checked b768.checked)) (RowSpan.join (RowSpan.join b1024.checked b1280.checked) (RowSpan.join b1536.checked (RowSpan.join b1792.checked b2048.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join b2304.checked b2560.checked) (RowSpan.join b2816.checked (RowSpan.join b3072.checked b3328.checked))) (RowSpan.join (RowSpan.join b3584.checked b3840.checked) (RowSpan.join b4096.checked (RowSpan.join b4352.checked b4608.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join b4864.checked b5120.checked) (RowSpan.join b5376.checked (RowSpan.join b5632.checked b5888.checked))) (RowSpan.join (RowSpan.join b6144.checked b6400.checked) (RowSpan.join b6656.checked (RowSpan.join b6912.checked b7168.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join b7424.checked b7680.checked) (RowSpan.join b7936.checked (RowSpan.join b8192.checked b8448.checked))) (RowSpan.join (RowSpan.join b8704.checked b8960.checked) (RowSpan.join b9216.checked (RowSpan.join b9472.checked b9728.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join b9984.checked b10240.checked) (RowSpan.join b10496.checked b10752.checked)) (RowSpan.join (RowSpan.join b11008.checked b11264.checked) (RowSpan.join b11520.checked (RowSpan.join b11776.checked b12032.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join b12288.checked b12544.checked) (RowSpan.join b12800.checked (RowSpan.join b13056.checked b13312.checked))) (RowSpan.join (RowSpan.join b13568.checked b13824.checked) (RowSpan.join b14080.checked (RowSpan.join b14336.checked b14592.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join b14848.checked b15104.checked) (RowSpan.join b15360.checked (RowSpan.join b15616.checked b15872.checked))) (RowSpan.join (RowSpan.join b16128.checked b16384.checked) (RowSpan.join b16640.checked (RowSpan.join b16896.checked b17152.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join b17408.checked b17664.checked) (RowSpan.join b17920.checked (RowSpan.join b18176.checked b18432.checked))) (RowSpan.join (RowSpan.join b18688.checked b18944.checked) (RowSpan.join b19200.checked (RowSpan.join b19456.checked b19712.checked)))))))

theorem marked {p : ℕ} (hp : p<19968) (odd : p%2=1) (gap : PrimeGaps.gap p=0) :
    reaches (p%512) 32 (word (p/512) (p%16))=true := by
  simpa [linked,odd,gap] using table p (by omega) hp

end A340230.FourListSlots
end

section
namespace A340230.FourListSlots
open FourTree (bound)
open FourFast (ordinarySlot)
def digits (yes : ℕ → Bool) (lo cap base : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, w => if w=0 then true else
    let p := base+w%512
    if cap<p then true else (decide (p<lo) || yes p) && digits yes lo cap base k (w>>>9)

def chunks (yes : ℕ → Bool) (lo cap r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, j => digits yes lo cap (j*512) 32 (word j r) && chunks yes lo cap r k (j+1)


private theorem digits_mem (yes : ℕ → Bool) (lo cap base x fuel w : ℕ)
    (hl : lo≤base+x) (hc : base+x≤cap) (hm : reaches x fuel w=true)
    (hd : digits yes lo cap base fuel w=true) : yes (base+x)=true := by
  induction fuel generalizing w with
  | zero => simp [reaches] at hm
  | succ k ih =>
    by_cases zero : w=0
    · simp [reaches,zero] at hm
    simp only [reaches,if_neg zero,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at hm
    have below : ¬cap<base+w%512 := by rcases hm with eq | ⟨lt,_⟩ <;> omega
    simp only [digits,if_neg zero,if_neg below,Bool.and_eq_true] at hd
    rcases hm with eq | ⟨_,hit⟩
    · have first := hd.1
      simpa [eq,not_lt.mpr hl] using first
    · exact ih _ hit hd.2

private theorem chunks_mem (yes : ℕ → Bool) (lo cap r j k p : ℕ)
    (hl : lo≤p) (hc : p≤cap) (hj : j≤p/512) (hu : p/512<j+k)
    (hp : reaches (p%512) 32 (word (p/512) r)=true)
    (h : chunks yes lo cap r k j=true) : yes p=true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    simp only [chunks,Bool.and_eq_true] at h
    by_cases eq : j=p/512
    · subst j
      have sum : p/512*512+p%512=p := by omega
      have out := digits_mem yes lo cap (p/512*512) (p%512) 32 _ (sum.symm ▸ hl) (sum.symm ▸ hc) hp h.1
      simpa only [sum] using out
    · exact ih (j+1) (by omega) (by omega) h.2

private theorem scan_all (yes : ℕ → Bool) (cap lo r fuel start : ℕ)
    (hs : start%16=r)
    (all : ∀ p, p≤cap → lo≤p → p%16=r → PrimeGaps.gap p=0 → yes p=true) :
    PrimePower.scan (fun p => decide (p<lo) || (PrimeGaps.gap p != 0) || yes p)
      cap 1 16 fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ k ih =>
    by_cases hc : start≤cap
    · simp only [PrimePower.scan,pow_one,if_pos hc,Bool.and_eq_true,Bool.or_eq_true,
        decide_eq_true_eq,bne_iff_ne]
      refine ⟨?_,ih (start+16) (by omega)⟩
      by_cases low : start<lo
      · exact Or.inl (Or.inl low)
      by_cases gap : PrimeGaps.gap start=0
      · exact Or.inr (all start hc (by omega) hs gap)
      · exact Or.inl (Or.inr gap)
    · simp [PrimePower.scan,hc]

/-- The original scanner also visits every marked integer, including the dense
tail beyond the last tabulated prime. -/
private theorem ordinary_marked (yes : ℕ → Bool) (cap lo r p : ℕ)
    (hp : PrimeGaps.gap p=0) (hl : lo≤p) (hc : p≤cap) (pb : p≤bound)
    (hr : p%16=r) (h : ordinarySlot yes cap 1 lo 16 r=true) : yes p=true := by
  let j := p/16-lo/16
  let s := lo/16*16+r
  have idx : s+j*16=p := by dsimp [s,j]; omega
  have jb : j<bound+1 := Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans pb))
  have walk := PrimePower.scan_mem _ _ _ _ _ s j h jb (by simpa [idx] using hc)
  rw [idx] at walk
  simpa [not_lt.mpr hl,hp] using walk

def checkSlot (yes : ℕ → Bool) (cap lo : ℕ) (s : ℕ×ℕ) : Bool :=
  if s.1=16 ∧ s.2%2=1 ∧ s.2<16 ∧ cap≤bound then
    chunks yes lo cap s.2 (min 39 (cap/512+1) - lo/512) (lo/512) &&
    (decide (cap<19968) || ordinarySlot yes cap 1 (max lo 19968) 16 s.2)
  else FourFast.checkSlot yes cap lo s

theorem checkSlot_implies {yes : ℕ → Bool} {cap lo : ℕ} {s : ℕ×ℕ}
    (h : checkSlot yes cap lo s=true) : FourFast.checkSlot yes cap lo s=true := by
  by_cases hot : s.1=16 ∧ s.2%2=1 ∧ s.2<16 ∧ cap≤bound
  · simp only [checkSlot,if_pos hot,Bool.and_eq_true] at h
    simp only [FourFast.checkSlot,hot.1,show ¬(16:ℕ)=8 by decide,if_false]
    apply scan_all yes cap lo s.2 _ _ (by omega)
    intro p hc hl residue gap
    by_cases tiny : p<19968
    · have odd : p%2=1 := by omega
      have found := marked tiny odd gap
      rw [residue] at found
      apply chunks_mem yes lo cap s.2 (lo/512) (min 39 (cap/512+1)-lo/512) p hl hc
        (by omega) (by omega) found h.1
    · have capHigh : ¬cap<19968 := by omega
      have upper := h.2
      simp only [decide_eq_false capHigh,Bool.false_or] at upper
      exact ordinary_marked yes cap _ _ p gap (by omega) hc (hc.trans hot.2.2.2) residue upper
  · simpa only [checkSlot,if_neg hot] using h

end A340230.FourListSlots
end

section

namespace A340230.FourListTree

open ExactEnumeration
open FourTree (bound admitted reject)

def last (b cap e lo : ℕ) : Bool :=
  let yes := fun p => let q := b*p^e; !admitted q || reject q
  if cap<lo^e then true else if e=1 then
    (decide (3<lo) || decide (cap<3) || yes 3) &&
    (FourLeaf.slots b).all (FourListSlots.checkSlot yes cap lo)
  else (TenStart.residues b e).all fun r => FourProgression.walk yes cap e (bound+1) lo r

def branch (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then last b (bound/b) e lo else
    PrimeScan.walk (fun p => next u (p+1) (b*p^e)) (bound/b) (e+needed u) (bound+1) lo

def tree (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branch (tree known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

/-- Every accepted packed list covers the same terminal prime slots as the original scan. -/
theorem last_implies {b cap e lo : ℕ} (h : last b cap e lo=true) :
    FourFast.last b cap e lo=true := by
  by_cases room : cap<lo^e
  · simp [FourFast.last,room]
  by_cases one : e=1
  · simp only [last,FourFast.last,if_neg room,if_pos one,Bool.and_eq_true,List.all_eq_true] at h ⊢
    exact ⟨h.1,fun s hs => FourListSlots.checkSlot_implies (h.2 s hs)⟩
  · simpa only [last,FourFast.last,if_neg room,if_neg one] using h

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : PrimeScan.walk f cap e fuel lo=true) : PrimeScan.walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e≤cap
    · simp only [PrimeScan.walk,show (lo+PrimeGaps.gap lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [PrimeScan.walk,show ¬(lo+PrimeGaps.gap lo)^e≤cap from hc]

theorem branch_implies {f g : ℕ → ℕ → ℕ → Bool}
    (fg : ∀ t lo b, f t lo b=true → g t lo b=true) {t lo b d : ℕ}
    (h : branch f t lo b d=true) : FourFast.branch g t lo b d=true := by
  by_cases tail : t/d=1
  · simp only [branch,FourFast.branch,if_pos tail] at h ⊢
    exact last_implies h
  · simp only [branch,FourFast.branch,if_neg tail] at h ⊢
    exact walk_mono _ _ (fun _ => fg _ _ _) _ _ _ _ h

/-- A certificate using the new packed lists discharges the original tree check
with exactly the same collection of reusable node certificates. -/
theorem tree_implies (known : ℕ → ℕ → ℕ → ℕ → Bool) (depth t lo b : ℕ)
    (h : tree known depth t lo b=true) : FourFast.tree known depth t lo b=true := by
  induction depth generalizing t lo b with
  | zero => exact h
  | succ depth ih =>
    simp only [tree,FourFast.tree,Bool.or_eq_true] at h ⊢
    rcases h with hk|h
    · exact Or.inl hk
    right
    by_cases single : t=1
    · simpa only [if_pos single] using h
    · simp only [if_neg single,List.all_eq_true] at h ⊢
      exact fun d hd => branch_implies ih (h d hd)

end A340230.FourListTree
end

section
namespace A340230.FourCompactGate

/-- A small table of exponents is enough to recover all 129 divisor bounds. -/
def floorAt (g : ℕ) : ℕ :=
  if (0x3cf8840cf8e63c33c69c70cf1c75d540 : ℕ).testBit g then 519885601 else
  if (0x820228a20208828828228a20a28a2abc : ℕ).testBit g then 78502725751 else
  if (0x140055351051141441141051041000000 : ℕ).testBit g then 3442951 else
  if (0x1 : ℕ).testBit g then 1 else
  if (0x2 : ℕ).testBit g then 11853911588401 else
  22801

def possible (n : ℕ) : Bool :=
  let g := n.gcd FourGate.mask
  if g=1 then decide (11853911588401≤n)
  else if 128<g then true else
    let r := n/g
    if floorAt g≤r then true else r.gcd g != 1
private theorem floors : ∀ g : Fin 129, floorAt g.val = FourGate.threshold g.val := by decide +kernel

theorem possible_eq (n : ℕ) : possible n=FourGate.possible n := by
  let g := n.gcd FourGate.mask
  have gcd_eq : n.gcd (FourGate.mask%n)=g :=
    (Nat.gcd_comm _ _).trans (Nat.gcd_rec n FourGate.mask).symm
  rw [possible,FourGate.possible,gcd_eq]
  change (if g=1 then decide (11853911588401≤n) else
    if 128<g then true else if floorAt g≤n/g then true else (n/g).gcd g != 1) =
    (if 128<g then true else if FourGate.threshold g≤n/g then true else (n/g).gcd g != 1)
  by_cases one : g=1
  · simp only [if_pos one]
    have entry : FourGate.threshold 1=11853911588401 := by decide +kernel
    simp [one,entry]
  · simp only [if_neg one]
    by_cases large : 128<g
    · simp [large]
    · rw [floors ⟨g,by omega⟩]

end A340230.FourCompactGate
end

section

namespace A340230.FourLeanTree

open ExactEnumeration
open FourTree (bound admitted firstMask secondMask)

def fastReject (q : ℕ) : Bool :=
  !FourCompactGate.possible ((q-1)/2) || !FourCompactGate.possible (q-2) ||
  !(FourSieve.viable 211 firstMask 8 ((q-1)/2) 64) ||
  !(FourSieve.viable 521 secondMask 8 (q-2) 64) ||
  !(FourSieve.viable 521 secondMask 8 ((q-1)/2) 64) ||
  !(FourSieve.viable 521 secondMask 8 (q-3) 32) ||
  !(FourSieve.viable 521 secondMask 8 (q-4) 16) ||
  !(FourSieve.viable 521 secondMask 8 (q-5) 8) ||
  !(FourSieve.viable 521 secondMask 8 (q-6) 4)

theorem fastReject_eq (q : ℕ) : fastReject q = FourTree.reject q := by
  simp only [fastReject,FourTree.reject,FourCompactGate.possible_eq]

def last (b cap e lo : ℕ) : Bool :=
  let yes := fun p => let q := b*p^e; !admitted q || fastReject q
  if cap<lo^e then true else if e=1 then
    (decide (3<lo) || decide (cap<3) || yes 3) &&
    (FourLeaf.slots b).all (FourListSlots.checkSlot yes cap lo)
  else (TenStart.residues b e).all fun r => FourProgression.walk yes cap e (bound+1) lo r

def branch (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then last b (bound/b) e lo else
    PrimeScan.walk (fun p => next u (p+1) (b*p^e)) (bound/b) (e+needed u) (bound+1) lo

def tree (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && fastReject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then fastReject b else (fastChoices t).all fun d =>
      branch (tree known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

theorem last_eq (b cap e lo : ℕ) : last b cap e lo = FourListTree.last b cap e lo := by
  simp only [last,FourListTree.last,fastReject_eq]

theorem branch_eq (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) :
    branch next t lo b d = FourListTree.branch next t lo b d := by
  simp only [branch,FourListTree.branch,last_eq]

theorem tree_eq (known : ℕ → ℕ → ℕ → ℕ → Bool) (depth : ℕ) :
    tree known depth = FourListTree.tree known depth := by
  induction depth with
  | zero =>
    funext t lo b
    simp only [tree,FourListTree.tree,fastReject_eq]
  | succ depth ih =>
    funext t lo b
    simp only [tree,FourListTree.tree,fastReject_eq,ih,branch_eq]

theorem tree_implies (known : ℕ → ℕ → ℕ → ℕ → Bool) (depth t lo b : ℕ)
    (h : tree known depth t lo b=true) : FourFast.tree known depth t lo b=true :=
  FourListTree.tree_implies known depth t lo b (by rwa [tree_eq] at h)

end A340230.FourLeanTree
end

section

namespace A340230.FourFront

open PrimePower

def compactPacked (x : ℕ) : Bool :=
  FourLeanTree.tree FourFast.empty (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def compactCert (atRow : ℕ → ℕ) (lo len : ℕ)
    (ok : rowBlock (fun i => compactPacked (atRow i)) len lo=true) :
    RowCertificate (fun i => packedCheck (atRow i)) lo (lo+len) := by
  refine ⟨fun i h₁ h₂ => ?_⟩
  exact FourLeanTree.tree_implies _ _ _ _ _ (rowBlock_sound _ _ _ ok i h₁ h₂)

end A340230.FourFront
end

section

namespace A340230.FourCertificate

open PrimePower

private def atRowPart0 : Array ℕ := #[0xce0040150085, 0xe600401f0085, 0xb780040450043, 0x5b640040250023, 0x89cc0040460024, 0x1bfe00040fc0023, 0x51d8e00400c0024, 0x33c00c00a0044, 0x23fd000c22f0023, 0x4350600c00c0023, 0x574f200c00f0023, 0x47e01401f0044, 0xa960140360043, 0xdfde01408d0023, 0x19fd20140ea0023, 0x11d4f60140130025, 0x1c0040808, 0xb601c0240085, 0x64a01c01f0044, 0x90801c0240044, 0xc3201c0640044, 0x153801c0520044, 0xea0240240086, 0x1620240070085, 0x73e0240150045, 0x130e0240360044, 0x67380240450023, 0x17fc40240d80023, 0x2c0060808, 0xd002c00c0086, 0x11e02c0240085, 0x8da02c0150044]
private def atRowPart1 : Array ℕ := #[0xdfc602c0600024, 0x340070808, 0x1ebfc0341470023, 0x53c3003400c0024, 0xe8803c0460044, 0x24ae03c0130024, 0x2ae5e03c1c80023, 0x163c04404f0045, 0x7fb40440370024, 0x13fa80440b40023, 0xd404c0160085, 0xa5e04c05b0043, 0x24bde04c1290024, 0x254e404c1330022, 0xba05402a0085, 0x33a0540070085, 0x70e0540340044, 0x108c0540400044, 0x21a05c01b0044, 0x43605c0130044, 0xb2005c0330044, 0x2bf7805c1ba0023, 0x5b40640150043, 0xe5806c0570044, 0x880740220085, 0xeaa0740220045, 0xa61207400f0044, 0xdf7e07407e0023, 0x13f780740c90023, 0xca407c04c0043, 0x22a0c07c11d0022, 0xb160840340044]
private def atRowPart2 : Array ℕ := #[0x11880840570043, 0x1e6c00840f60024, 0x191e08c04c0044, 0x1f7208c01f0023, 0x2fa5808c1810024, 0x190409404f0044, 0x9f6209405a0023, 0x214a00941120022, 0x331820941470023, 0x9c0070407, 0x3609c0100084, 0xd1a09c0340044, 0x23f4009c0f60024, 0x9fe0ac0330043, 0x15200ac0400044, 0x6ae0b40370044, 0x5f460b40360023, 0x1df2e0b40cd0024, 0x340bc00a0084, 0x6940bc0090086, 0xdf360bc0d90023, 0xeecc0bc00c0045, 0x181a20bc0c30024, 0x6440c400c0086, 0x3f380c40240023, 0x150620c40fa0023, 0x1e9c80c40fc0022, 0xcc0090407, 0x60cc01e0105, 0xd80cc0160085, 0x11220cc0340044, 0x11f220cc1170023]
private def atRowPart3 : Array ℕ := #[0x13f180d41360023, 0x19f120d41050023, 0x232ba0d41350023, 0xdc0060407, 0xe0dc0150106, 0x11c0dc00a0086, 0x4100dc00c0045, 0x82a0dc0370043, 0xb720dc0400045, 0x2017a0dc11a0023, 0x128ac80dc0100024, 0xe400a0407, 0x2a0e400f0085, 0x14700e404f0044, 0x17f040e41740023, 0x1d03a0e40ff0023, 0x30ca20e400a0024, 0xd240ec0280044, 0x108280ec06a0023, 0x14dc40ec0de0023, 0x2929c0ec1e90023, 0x16dba0f40c90023, 0x210260f415f0023, 0x8a0fc00f0085, 0x6660fc0240045, 0x9ae0fc0070044, 0xbef80fc0520024, 0xeb440fc0af0023, 0x13c7a0fc0ae0023, 0x1dee60fc1d10023, 0x275b80fc0fc0023, 0x1040070407]
private def atRowPart4 : Array ℕ := #[0x8d41040280044, 0x9a61040370043, 0x10b3a1040930023, 0x1fedc1041f00023, 0x3e010c0160045, 0xa7010c0340043, 0x3ef010c0280023, 0xd9fa10c0780023, 0x11400c0407, 0xf541140240044, 0x1dece11412d0023, 0x22c11c00f0043, 0x37611c0180044, 0x777a11c0420023, 0xb2a1240520044, 0x22d7e12419e0023, 0x33ea81241630024, 0x5a12c0160084, 0x52812c0100044, 0x21340090207, 0x7d21340240044, 0x9761340280043, 0x86261340640023, 0x1cafe1340e80024, 0x1feac1341410023, 0x52a13c00f0044, 0xc721440070045, 0xd614c0250084, 0x12a14c00a0044, 0x1540090407, 0x501540240084, 0x9561540520043]
private def atRowPart5 : Array ℕ := #[0x14001540540043, 0x4c5e15401f0023, 0xe2b81540100044, 0x29c0c1541f00023, 0xc9de21540150024, 0x4815c0130084, 0x11d615c0570044, 0x1c86015c1530023, 0x41640100106, 0x32e16400a0045, 0x7a216401e0043, 0xfd61640600044, 0x524816402a0024, 0x1b9ee1640b10023, 0x93e16c0240044, 0xefc16c05a0043, 0x9e8a16c0640023, 0x153d416c0af0022, 0x21e7216c0e80024, 0x270b616c0fa0023, 0x2284217416f0023, 0x17c00a0407, 0x2817c00c0084, 0x42417c0160044, 0x6b817c01f0044, 0xb5017c0240044, 0xe1a17c0370043, 0x741840130085, 0x7a01840220044, 0xf381840330044, 0x91e18c0340043, 0xa0e18c0240045]
private def atRowPart6 : Array ℕ := #[0xc2a18c0280044, 0xd3818c0610044, 0xeb218c0370044, 0xbe6818c0780023, 0x401940090085, 0x7361940220044, 0x1e6a19401e0023, 0x25e4619417d0023, 0x153e19c0540044, 0x7e1a40160084, 0x41a1a400a0044, 0xaf8c1a40750023, 0x8fe1ac04f0043, 0x13a81ac04c0044, 0x171ee1ac0f60023, 0x4bb921ac00a0025, 0x3381b40180044, 0x7701b40330044, 0xa9a1b40570044, 0xde21b40450043, 0x9e421b409a0023, 0x113901b408e0022, 0x188de1b400a0023, 0xb081c40360044, 0xde2e1c40d80023, 0x1d1d01c415a0023, 0x58e1d40220044, 0xbe21d40240045, 0x115e1d40370044, 0x13441d405a0044, 0x1b4ec1d40af0023, 0x4d21dc0130044]
private def atRowPart7 : Array ℕ := #[0x8ce1dc02d0043, 0xc161dc0240044, 0x9ba41dc04f0024, 0x13e101dc1350023, 0x3e181e401b0024, 0xe8b81e40780022, 0x2f4141e419f0023, 0x3227c1e41410023, 0x8be1ec0250043, 0x10661ec0090086, 0x11461ec0310044, 0x11e021ec0b40023, 0x29e1f400c0044, 0x7e41f40640044, 0x128e1f40370044, 0x2bde01f41b90023, 0x15ce1fc0330044, 0x16cb21fc10f0023, 0x8a620404c0043, 0x99062040720023, 0x22f142041330023, 0x48420c0150044, 0x103c20c0310045, 0x2bdc820c12c0024, 0x5cc2140160044, 0x8962140310043, 0x164c2140370044, 0x21dca21420e0023, 0x621c00c0105, 0xa221c0160085, 0x5222402d0085, 0x16a142240c70023]
private def atRowPart8 : Array ℕ := #[0x43a22c0150044, 0xb3022c0280045, 0xa87422c0570022, 0x15dbe22c0dc0023, 0x18a0a22c1060023, 0x425a23401b0023, 0x6ca23c0220043, 0xe8623c0240044, 0xf92223c0640023, 0x2a82440220044, 0x17542440420044, 0x930824404c0022, 0xa51424405b0023, 0x51624c02a0044, 0x73d424c0400023, 0x17d9c24c0f00023, 0x266b224c0f60023, 0x222540130085, 0x36a2540100044, 0x89225402d0044, 0x42942540250023, 0x19d922540b10024, 0xb025c0130085, 0xec25c0180085, 0x9f225c02d0044, 0x115425c00c0023, 0x1dfc25c0450045, 0x1f89825c0ff0024, 0x902640240085, 0x12a26401f0084, 0xb5226402d0044, 0xf8a2640240045]
private def atRowPart9 : Array ℕ := #[0x10ce2640520044, 0xd3b626408d0023, 0x30c3026418a0024, 0x76c26c0240044, 0xfdc26c0340044, 0xa27626c0790023, 0x13d8026c0880024, 0x3080e26c18f0022, 0x982740180084, 0xfe2740090086, 0x83627402a0043, 0x68302740360022, 0x83422740100044, 0x2587a27418f0023, 0xf3c27c0390044, 0x18f027c04b0045, 0xca2840150085, 0x51a28400a0085, 0x7542840360044, 0x1d7a2840130023, 0x4428c0180085, 0x962940220085, 0x4ce2940160044, 0x1e4b02941680023, 0x7d5c29c0360024, 0x3562a40100044, 0x5902a40160043, 0x8062a40220043, 0x102ac0160105, 0x482ac00c0085, 0x3122ac0150043, 0xb0a2ac0310044]
private def atRowPart10 : Array ℕ := #[0x5d4e2ac05b0023, 0x1dd362ac12c0023, 0x1f22b401b0085, 0x7f62b40460043, 0x9402b40240044, 0xd22bc0160084, 0x3aa2bc00c0044, 0x27ec2bc0150022, 0x261b02bc0f40023, 0x662c40100086, 0x3902c40130044, 0xbd302c40b80023, 0x2533e2c41ba0023, 0x2fd0c2c41470024, 0x1942cc0160085, 0xa002cc0310044, 0x17f922cc11d0023, 0x2b25e2cc1630022, 0x742d40340084, 0x6502d40150044, 0x97a2d40780044, 0x12802d400a0022, 0xfd1c2d40f60023, 0x302dc00c0084, 0x29cfa2dc11e0024, 0xa3c2e40330043, 0x1c482e40420044, 0x7d142e404f0023, 0xebd22e409d0023, 0x202ec0070106, 0x9622ec0450044, 0x15cfe2ec1530023]
private def atRowPart11 : Array ℕ := #[0x1ae342ec11e0023, 0xbd02f40390044, 0x17cf42f41720023, 0x270962f419f0023, 0x2fcdc2f41ae0023, 0xd82fc00c0085, 0x6dc2fc0570044, 0x7ae2fc01e0044, 0x1ee202fc16f0023, 0x83040160105, 0x10c3040070107, 0x6563040180044, 0x9cf23040630023, 0x11a743040d20023, 0x1bce03041b00023, 0x2dcce30419c0023, 0xc66e030400f0024, 0x23cd030c1680023, 0x7a3140070085, 0x9b831401f0044, 0xc823140540043, 0xe2631404f0045, 0x2721a3141420022, 0x2bcc031418a0023, 0x60831c01b0044, 0x357e31c0240023, 0xef1e31c0600023, 0x21cc231c20d0023, 0x63240180106, 0x43e3240360044, 0x1a5e63240a90023, 0x29cb23241780023]
private def atRowPart12 : Array ℕ := #[0x16632c00a0044, 0x1ba4232c1260023, 0x3323340100044, 0x91a3340330045, 0x15c23340540044, 0x121833c0460044, 0x642033c0330024, 0xb55633c0870023, 0x43440150105, 0x5834400c0084, 0x6943440250045, 0xd7e3440310043, 0xdcae34408b0023, 0x177b83440be0024, 0x2474234412c0022, 0x1a034c0150044, 0x138e34c0400044, 0xb703540540044, 0x23c883541420023, 0x9435c0250085, 0x74e35c01f0043, 0x97035c01b0044, 0xffa35c0250045, 0x231d635c1210022, 0x1883640090045, 0x7463640400043, 0xfc8c36409f0023, 0x21c7a3641300023, 0x32436c0100043, 0x11e836c05b0043, 0x5c8e36c0280024, 0x123e436c0d90023]
private def atRowPart13 : Array ℕ := #[0x29c6a36c1a40023, 0xd03740240084, 0x110e3740280044, 0x1fc6c37411e0023, 0x1237c0150105, 0x80037c0180044, 0x11d837c04b0043, 0x1129a37c08b0024, 0xa38400c0105, 0x3de3840130044, 0x22923840070045, 0x33543840150023, 0x8e38c0250084, 0x14e1838c00f0045, 0x1bc503940fa0023, 0x2661e3941c80023, 0x639c0090106, 0xd239c0220085, 0x7fe39c02a0044, 0x125439c0070087, 0x4d9a39c0340023, 0x257ac39c0f00023, 0x7063a40240043, 0xbec63a408e0023, 0x10ffc3a400a0024, 0x13c483a40c70023, 0x19c423a40e80023, 0x6e3ac0160085, 0x5783ac0160044, 0x6fe3ac0280043, 0x1acc3ac0420044, 0x20e43ac0090045]
private def atRowPart14 : Array ℕ := #[0x1d25e3ac1360023, 0x2dc263ac1cc0023, 0x843b401e0085, 0x87c3b401f0043, 0x5c463b405a0023, 0x294c03b41b70023, 0xd7e3bc0630044, 0x7c3c3bc0790023, 0x103c400a0106, 0x5603c40250044, 0x6e63c401b0044, 0x88a3c40340044, 0x15d43c40450044, 0x21c1a3c40e70024, 0x783cc0150084, 0xaf83cc05a0044, 0x201003cc17d0023, 0xe743d40400044, 0x1c6ba3d40ea0022, 0x2b7c83d40090025, 0x1bc083dc0be0024, 0x3cb603dc00a0025, 0xb43e40180084, 0x59a3e40160044, 0x43ec00c0106, 0x2e3ec0150084, 0x5ec3ec01b0044, 0x485e3ec0250024, 0x13c003ec1330023, 0x5303f40100045, 0xb843f40360044, 0x2e523f40130023]
private def atRowPart15 : Array ℕ := #[0xfbfc3f408e0023, 0x3fc0090206, 0x3663fc0150044, 0x6bee3fc00a0045, 0x8e40402a0085, 0x116e40405b0044, 0x2fc40c0100044, 0x84240c0280044, 0xe9640c0340045, 0x106e4140400043, 0xbbe041406a0023, 0x5d6a241400f0024, 0x1867641c0c90022, 0x37a4240090044, 0x1bbc04241170023, 0xa242c01b0084, 0x33642c0060045, 0x174042c04c0044, 0x23bb042c22b0023, 0xe243401e0084, 0x38843400a0086, 0x6764340250043, 0x5c9843400c0044, 0x7bc44340460023, 0x1710a4340be0022, 0x25ba643424a0023, 0xf2e0c43400f0024, 0x843c0100105, 0x3f843c01b0043, 0x136c443c0e70023, 0x97244402a0044, 0x5bb64440340023]
private def atRowPart16 : Array ℕ := #[0x2ecc844419b0023, 0x4644c0150085, 0x58c44c00a0045, 0xcee44c06a0044, 0x3ba84540220023, 0x95a45c0400044, 0x178845c0370044, 0x71c445c04c0023, 0x2590845c14a0023, 0x10646400f0086, 0x57446402d0044, 0xde446402a0045, 0x121c4640460044, 0x1b9a4640100023, 0x134264640cd0023, 0x63e46c0370043, 0x10e846c0600043, 0xe01846c05a0023, 0x47400a0206, 0xd1a647409c0023, 0x99447c02d0044, 0x130c647c09d0022, 0x1940847c0de0023, 0x1104840240084, 0x162c84840c30023, 0x21b5a4841530023, 0x304704841350023, 0x61e48c0180044, 0x449400a0105, 0xdb449402d0044, 0x99dc49400c0044, 0xc79049400f0044]
private def atRowPart17 : Array ℕ := #[0x1004849408d0023, 0x1fb4c4940d90024, 0x123e49c0370045, 0x7dd249c0540023, 0xcf0849c0720023, 0xd684a405a0043, 0x9dc84a40570023, 0xc8e4ac0160045, 0xd9c4ac0360044, 0x1b524ac01b0023, 0x105ee4ac0870022, 0x202964ac1560023, 0x253cc4ac12d0024, 0x384b401f0085, 0x4c4b40030208, 0x10a4b401b0085, 0x2c4f84b41d70023, 0x5ee4bc0220043, 0x130e4bc0570044, 0x2fb144bc1ad0023, 0xa64c401b0085, 0x5e64c40340043, 0x7b344c40780023, 0x13b284c40870024, 0x25b164c417b0023, 0x4584cc01e0044, 0x10884cc0400044, 0x2826e4cc1dd0023, 0x2db064cc19b0023, 0x5d64d401e0043, 0x244e4d400f0023, 0x4544dc0090085]
private def atRowPart18 : Array ℕ := #[0x17a84e404f0044, 0xfb0c4e40f40023, 0x1eeae4e40fa0024, 0x27af44e418f0023, 0x244ec0090107, 0xee24ec0360043, 0x10684ec0450043, 0x113a4ec01e0045, 0x248a64ec0ea0023, 0x704f40150084, 0x4e44f401e0044, 0xd544f405b0044, 0x11eea4f40090046, 0x2ff6e4f41330023, 0x11de4fc04f0044, 0x15aee4fc1510023, 0x722c64fc00f0023, 0x7a45040240044, 0xe2e50402d0044, 0x11225040310045, 0x11f45040520044, 0x35ac650416f0024, 0x4cc50c0060045, 0xc2e50c0370044, 0x139050c0220045, 0x1af250c00c0024, 0x202450c0090086, 0xb03e50c05b0022, 0x19ada50c18f0023, 0x25ace50c1530023, 0x1bad05141ae0023, 0x251c00a0207]
private def atRowPart19 : Array ℕ := #[0xfc51c01b0085, 0x3ea51c00c0044, 0x58e51c0310043, 0x110a51c0520044, 0x95ee51c0640023, 0x1899051c0c70024, 0x23ac051c1410023, 0x16c52400a0043, 0x7a85240160044, 0x2e0c5240090045, 0x158505240e50023, 0x1fabc5241ec0023, 0x2bab05241b70023, 0xec52c0250084, 0x11ae52c0460044, 0x8a5340240084, 0xa6253401f0044, 0x10205340520043, 0x28bde5341e40023, 0x29aa253411d0024, 0x7e453c01f0043, 0x856653c0450022, 0x1b83253c1470023, 0x1faa453c11d0023, 0x9e5440090106, 0x2f054400f0043, 0x56654401f0043, 0x10da54c0090024, 0x183c54c02a0045, 0x23a9054c0f40024, 0x6a55401f0084, 0x2685540090045]
private def atRowPart20 : Array ℕ := #[0x5565540150044, 0x18cdc55409f0023, 0x55c0040408, 0x9e055c0240043, 0x143c55c0400044, 0x2bdc55c00c0045, 0x243a455c0e80023, 0x56400c0206, 0x8525640390044, 0x17525640450044, 0x607e56400c0045, 0xa66f856400c0025, 0xd7dfc56400f0025, 0x5256c0250084, 0x53e56c01b0043, 0xbce56c0420045, 0xcdc56c0390044, 0x952056c00c0045, 0xc16c56c00f0045, 0x19a7a56c0e70023, 0x14d9fa56c00f0025, 0x4a57400f0085, 0x3b057400f0044, 0x11665740390044, 0x153145740fc0023, 0x1e657c0100044, 0x94857c0340045, 0xfd857c05a0043, 0x2e50057c17d0022, 0x5265840160043, 0x45225840240022, 0x286a25841630023]
private def atRowPart21 : Array ℕ := #[0x858c0130105, 0x8c58c0220084, 0x5b458c01b0044, 0xbf5458c0610024, 0x15a5e58c0c30023, 0x5940090206, 0x11a5a5940790024, 0x2242259412d0023, 0x2cf945941720022, 0x29859c0100043, 0x43c59c0180045, 0x13a5059c0b10023, 0x1f2e259c1120023, 0xc25a40070086, 0xfb05a40420043, 0x14a5ac0220085, 0x1b65ac00a0045, 0x1f3e5ac0360045, 0xedf65ac0b10023, 0x11a425ac09f0023, 0x190625ac0dc0023, 0x23a305ac00c0024, 0x645b40100084, 0xb865b40460044, 0x25bc00c0105, 0x3e5bc0160085, 0xaa5bc0240085, 0xdf45bc0280045, 0x3a405bc0390023, 0xd1125bc0540023, 0xfa345bc08d0023, 0x12de25bc0a60023]
private def atRowPart22 : Array ℕ := #[0x9005c40720044, 0x31325c40090045, 0xfca25c408b0023, 0x187da5c409d0023, 0x1183ce5c40130023, 0x1185cc0100086, 0xf885cc04f0043, 0x2eb45cc00a0044, 0xcb625cc0700023, 0x925d401f0085, 0x7f45d401e0044, 0x3a285d40250023, 0x281665d41440024, 0x3415a5d400c0024, 0x785dc02a0085, 0x28f505dc1510022, 0x6e85e40220044, 0x37a25e401f0023, 0x86eea5e400f0023, 0x11fc5ec0400045, 0x9a0a5ec0570023, 0x605f40160085, 0x9c5f401f0085, 0x7c25f401f0044, 0x5a065f40390023, 0x119fa5f41120023, 0x1205fc01e0084, 0xc4c5fc0540044, 0x15ca5fc0420044, 0x79fc5fc0450023, 0x448845fc00c0025, 0x626040150085]
private def atRowPart23 : Array ℕ := #[0x4a66040180043, 0xf506040570043, 0x279d460410f0024, 0x10ec60c0540043, 0x59ee60c0330023, 0x179dc60c16f0023, 0xaacfa60c0150024, 0x461400c0105, 0xf7666140b80023, 0x32fe061419c0024, 0x4e66a61400c0024, 0x4a61c0100085, 0x11cc61c0360044, 0x23ba61c01b0023, 0xc62661c0840023, 0x1b9c861c1ad0023, 0x4866240280043, 0x188886241050023, 0x1d9be6241cc0023, 0x24f0c6241300022, 0x6462c02d0084, 0x6d662c0240044, 0x19d262c00f0023, 0xcc1062c0520023, 0x135b6e62c0100024, 0x5c63401b0084, 0xe4e6340600043, 0x99c26340610023, 0xbff726340100024, 0x63c00a0206, 0x12663c00f0044, 0x46e63c0130043]
private def atRowPart24 : Array ℕ := #[0xdce63c02a0044, 0x66440090105, 0xa06440280085, 0x6886440150044, 0x114a6440280045, 0x1b72a6440de0024, 0x2f06864412d0023, 0x2d864c0090045, 0x3c6540100084, 0xc86540150084, 0x15186540450044, 0xb9a06540750023, 0x2243465411a0022, 0x9d065c01e0044, 0xef066404c0043, 0xd866c0280084, 0xc7266c0390044, 0x20ec866c10f0022, 0x7296066c00c0024, 0xac667401f0045, 0xc202c6740130024, 0x12267c01f0085, 0x42e67c0250043, 0x997a67c0420024, 0x792a467c00c0024, 0x9d28067c00f0024, 0x7326840160045, 0x2d2a6840220023, 0x265a46841360024, 0x468c0160105, 0x4f068c01e0043, 0xec868c0540043]
private def atRowPart25 : Array ℕ := #[0x424ae68c0090024, 0x869400f0106, 0x9d46940310043, 0x1be06940130023, 0xf95c69409d0023, 0x1d469c00a0044, 0x40e69c0150043, 0x82869c0250044, 0xc9669c0280044, 0x8652c69c00c0025, 0x466a400c0084, 0x243106a41ae0023, 0x3192a6a41530024, 0x706ac00c0084, 0xd046ac04f0044, 0x263066ac1960023, 0x6b40070206, 0x2526b40100043, 0xb586b40340044, 0xecee6b40780024, 0x1193a6b40b10023, 0xf2506bc00a0046, 0x86c400c0106, 0x126c40060106, 0x58a6c401b0044, 0xad06c402a0044, 0x6cc00f0206, 0x592e6cc0570023, 0x3d66d40220043, 0x64c6d40130044, 0x27ee6d401b0023, 0x2486dc0100044]
private def atRowPart26 : Array ℕ := #[0x3ce6dc0160043, 0xea506dc09c0023, 0x1ddf26dc1630023, 0x3c66e400f0044, 0xb9106e40b40023, 0x1a3ac6e40d80022, 0x1acb26e411d0023, 0x87d06ec0450024, 0xd9066ec0d30023, 0x1f8f46ec0d80024, 0x26f146ec19e0023, 0xb66f40130085, 0x3b66f40100043, 0x158f66f40d90023, 0x66fc0070207, 0x7c86fc0400044, 0x18e406fc0cd0022, 0x61c7040250043, 0x133c7040390044, 0x1c067040450044, 0x138e87041300023, 0x198e27040af0024, 0xe5b0a70400f0024, 0x1070c0130105, 0x12870c01e0085, 0x871400a0105, 0xbc271c04f0043, 0x19b471c04c0044, 0xe307240370044, 0x127472405a0044, 0x2e6647241290023, 0x72c0090207]
private def atRowPart27 : Array ℕ := #[0x3672c01e0085, 0x37e72c01f0043, 0x79872c0160045, 0x1364a72c09d0024, 0x5ce7340150045, 0x6273c0180084, 0xa473c0060086, 0xd4673c0420043, 0x7440100206, 0x5a74400a0085, 0x92474402a0044, 0xbee7440220044, 0x238987442280023, 0x49a167440040046, 0x18b274c0100023, 0x78ac74c0340024, 0x869e74c00a0045, 0x113b674c0cd0023, 0x4a75400c0084, 0xc275401e0086, 0xc7a75401f0044, 0xde75c01e0085, 0x5876401f0085, 0x3467640130043, 0xd12c76406a0024, 0x1c4ce76412d0023, 0x389076c0240023, 0x2873076c1ae0023, 0x13f877404f0044, 0x3c0c77400a0045, 0x1d86e7741290023, 0x255f07741bc0023]
private def atRowPart28 : Array ℕ := #[0x6261c77400c0023, 0x7f9b077400f0023, 0x4b477c00c0044, 0xbd0a77c04c0023, 0x1e3878400a0044, 0x78c00c0206, 0xc78c0160106, 0x1c78c0090106, 0x80a78c0250044, 0xba678c0390044, 0x10db878c08b0022, 0x22a9a78c0de0023, 0x6479400a0106, 0x2447940130044, 0xdc07940460043, 0x4c187940330023, 0xa279c0060107, 0x11fc79c0330044, 0x6c0e79c0370024, 0x10e7a79c0b40023, 0x1d0dc7a41350023, 0x887ac0060085, 0x2fe7ac00c0044, 0x98e7ac0790044, 0x784c7ac04c0023, 0x447b40090085, 0x9087b40220044, 0x2182a7b41510023, 0x787bc0180085, 0x3c07bc00f0043, 0x5fa7bc0180044, 0x13b07bc0570044]
private def atRowPart29 : Array ℕ := #[0x497a7bc0370023, 0xe2e07bc0750022, 0xc47c40220084, 0x62e7c401f0043, 0x7fc7c401b0044, 0x183a7c40180023, 0xc27cc0240084, 0x2de7cc00f0043, 0xd887cc0390043, 0x15627cc04c0045, 0x16ac7cc0520043, 0x38307cc0370023, 0x982a7cc0600023, 0x313167cc1b00023, 0x1a7d40100106, 0x1327d401f0085, 0xa387d40280043, 0xe527d40450044, 0xcd747d406a0022, 0x2e1d67d41950023, 0x1fc7dc00f0044, 0x2ce7dc0070044, 0x4f07dc0100044, 0x95e7dc0390044, 0xfb27dc0520044, 0x781c7dc0750023, 0x46a7e40040046, 0x18bb47e41260023, 0x22e207e411a0024, 0x27f567e415f0023, 0x2be7ec0100043, 0xd687ec0340044]
private def atRowPart30 : Array ℕ := #[0x118027ec0780024, 0x24e167ec1440023, 0x407f40130084, 0x4d87f40180044, 0x8747f40330043, 0x9467f402a0044, 0xd7fe7f40d20023, 0x16ed07f40930023, 0x21cd67f41290023, 0x67fc0060207, 0x387fc00f0084, 0x4527fc0370044, 0xbb47fc0600044, 0x225987fc0dc0023, 0x80400a0207, 0x308040160084, 0x5b28040130044, 0xa29c8040540022, 0xb7f080404f0024, 0x7a880c00c0085, 0xa3c80c0460044, 0xd7e680c0880023, 0x1891680c0d80023, 0x485c8140090045, 0x1fa428141780023, 0xa42c481400c0024, 0x6c81c0130084, 0x5d681c01b0044, 0x127881c0450044, 0xccf081c0090046, 0x1c90281c0e70024, 0x1b48240160044]
private def atRowPart31 : Array ℕ := #[0xd3082404b0043, 0xf5568240870023, 0x2dc9a8241720024, 0x42282c0130044, 0x116c82c0070045, 0x12e682c0360045, 0xf7c482c09c0023, 0x1b7b882c1ab0023, 0x2ab5a82c1c60023, 0x683400a0106, 0xa883402a0085, 0x2768340160043, 0x122a83402a0045, 0x50aa8340070045, 0x54d28340040087, 0xca83c0280085, 0xa0c83c0280044, 0x11aa83c0400043, 0x619683c0360023, 0x1f7a483c1e90023, 0x3388440160043, 0x40a84401e0044, 0x305684401b0023, 0x2179a8442080023, 0x363d48440090025, 0x625884c0330022, 0x1952484c12d0023, 0x2f78484c1ab0023, 0x2685400c0106, 0x704285404b0023, 0x163e48540b40024, 0x257868542460023]
private def atRowPart32 : Array ℕ := #[0x12b685c05a0044, 0x2ecca85c1810022, 0x24686400c0043, 0x4bc8640160044, 0x66086401f0044, 0x4cec8640280022, 0x169ce8640090024, 0xe86c0090106, 0x44ec86c00c0045, 0x2368740090044, 0x13ac87404c0044, 0x2176a8740e50024, 0xc87c0180105, 0x53a87c0240044, 0x38e2687c16c0023, 0xecd7287c0100024, 0x48840090105, 0x828840220084, 0xcd08840360043, 0x9888c02d0085, 0x21e88c0130043, 0x110c88c0360044, 0x5c5a88c0450023, 0xfec688c0810024, 0x1575e88c0d80023, 0x2774c88c1630023, 0x6308940330044, 0xa9e8940340044, 0x4c89c00a0085, 0xa1889c0220044, 0x100089c0610044, 0x638e89c00c0044]
private def atRowPart33 : Array ℕ := #[0x2573e89c1510023, 0xc535689c00f0023, 0x88a401b0105, 0x9928a40240044, 0xe368a40610044, 0xf268a402d0044, 0x157468a40930024, 0x8ac0130206, 0x68ac00f0105, 0x6188ac02d0044, 0x272408ac1d10023, 0x4188b400c0044, 0xca08b40310044, 0x688bc01f0085, 0x5ae8bc01e0044, 0x159e8bc0400044, 0xf7348bc06a0024, 0x217228bc12d0023, 0xf6ba28bc0150023, 0x8c40090206, 0x428c401e0084, 0x9488c40160044, 0xc908c40400043, 0x476f48c400f0024, 0xb988cc02d0044, 0x82308cc00c0044, 0xae048cc0460023, 0x1ad408cc0d90024, 0x328d400f0084, 0x508d40180085, 0xadc8d40420044, 0x10228d40310044]
private def atRowPart34 : Array ℕ := #[0x37288d40360023, 0x885e8d405b0023, 0x281ae8d414a0022, 0x4da8dc00f0045, 0x5e88dc04b0044, 0x571e8dc0070024, 0x14ac08dc0dc0023, 0x21b948dc0d80023, 0x1c68e40100043, 0x9648e401f0044, 0xfb88e402d0045, 0x171a8e400f0023, 0x2d25c8e41210023, 0x6aa8ec02d0043, 0xac48ec0340044, 0x10fa8ec02a0044, 0x37108ec0180024, 0x970a8ec0930023, 0x2888f400c0044, 0x2dc8f40040087, 0xc248f40250044, 0x65ca8f404c0023, 0x1ae8fc00a0043, 0x3d08fc0130044, 0x348a8fc01b0024, 0x196ea8fc0e50023, 0x30f708fc1ae0023, 0x34a90402a0044, 0xf6ec9040f00023, 0x148229040a60024, 0x1a81c9040040046, 0x7290c0280085]
private def atRowPart35 : Array ℕ := #[0x22a90c01e0085, 0x32490c0070086, 0x4aa90c0150044, 0x116e290c10f0023, 0x176dc90c0d30023, 0x2acf090c1780023, 0xf889140460044, 0x584e91400a0046, 0x946c9140630023, 0x2b6c09141290024, 0x3091c00f0106, 0x496491c00a0044, 0x2416a91c1290022, 0x24a7091c1420023, 0xf1e92404f0044, 0x56d69240370023, 0x176c492416c0023, 0xe9e92c0390043, 0xbf7492c00c0045, 0x136c092c0af0023, 0x1f6b492c13c0023, 0x42893400a0045, 0xc209340450043, 0x22bfe93411e0022, 0x568be93400c0024, 0x7041293400f0024, 0x16e93c0070044, 0xc1893c0330043, 0xe30493c0730024, 0x116b293c09d0023, 0x2894400a0107, 0x15169440520043]
private def atRowPart36 : Array ℕ := #[0x76b494404b0023, 0x154309440bb0023, 0x15fca94408d0023, 0x94c0090206, 0xf6a494c08b0023, 0xfbd694c00a0045, 0x11095400f0085, 0x142e69540f00023, 0xc07095c06a0023, 0xd69695c0790023, 0x1968a95c0ae0024, 0x3842295c1680023, 0x8f3096404f0023, 0xb296c00a0085, 0x5df096c0340023, 0xe84c96c00c0044, 0x9a9740150085, 0x7de69740400024, 0xa3497c04b0044, 0x98400f0206, 0x5409840180044, 0x11e89840360045, 0xb6709840730023, 0x1b1749841420023, 0x2a5169841560024, 0x4c98c02a0085, 0x2a498c00a0043, 0x2564e98c1780023, 0x11699400a0043, 0xac889940730023, 0xf099c0250086, 0x5fa99c01e0043]
private def atRowPart37 : Array ℕ := #[0xc8a99c0240045, 0x565e99c0310023, 0xcada99c0100044, 0x16eea99c0f40023, 0xa9a40180105, 0x76549a40330024, 0xd64e9a40870023, 0xc86749a40100024, 0x2a29ac0160044, 0xd2e9ac05a0044, 0xfc29ac0250044, 0x36509ac01f0023, 0x36bc9ac0020108, 0xa4009ac0420023, 0x1c0e29ac0e70022, 0x9b400c0207, 0x69b40150105, 0xa569b40250045, 0x15ac89b408b0023, 0x8b7649b40100023, 0xb989bc0420043, 0x10849bc0520043, 0x16429bc00a0024, 0x10409c404c0044, 0x78aa9c405a0023, 0x1ab769c40dc0022, 0x2c8589c411d0023, 0x9cc00a0206, 0x9669cc01e0044, 0xc5a9cc04b0044, 0x2f6049cc1440024, 0xd249d404f0043]
private def atRowPart38 : Array ℕ := #[0x162a9d40160023, 0x11369dc0600045, 0x17af89dc0fc0023, 0xc429e405a0044, 0x130e9e40450043, 0x56169e40540023, 0x1160a9e40af0023, 0x23d5a9e417d0023, 0x28e909e41e60023, 0xa9ec00f0106, 0x7249ec00a0085, 0xeb09ec0520045, 0x760c9ec0730023, 0x3e9f400a0086, 0x51749f400c0045, 0x1dada9f40f00024, 0xfc9fc0220085, 0x7f29fc01f0044, 0x138c9fc00f0023, 0xb5f89fc0b10023, 0x1346a9fc00f0044, 0x2ee729fc17b0024, 0xaa040100106, 0x14ea040130086, 0x51aa0401b0044, 0x135e8a040c30023, 0x9a4a0c0360045, 0xb48a0c0630043, 0x16b32a0c0bb0022, 0x2d5c6a0c1c80023, 0xb4a1401e0084, 0xc12a140630044]
private def atRowPart39 : Array ℕ := #[0xf438a1400f0045, 0x1d5cea140c90024, 0xc1e4ea1400f0024, 0x71ea1c0280045, 0x9efea1c0400023, 0x135d0a1c12d0023, 0x22972a1c19b0023, 0x86a240330084, 0xf74a240310044, 0x130dfca240130024, 0xa2c0100206, 0x150a2c0220085, 0x821aa2c0610023, 0x20c8ea2c0d20023, 0x76a3402d0084, 0x814a340240044, 0x2b1ea340070045, 0x195b2a3418a0023, 0x6ea3c02a0084, 0x212a3c00c0045, 0xd8ea3c05b0043, 0xf5ca3c04b0044, 0x48a4400f0085, 0x1d59ea441c80023, 0x29592a441740023, 0x5ea4c0240084, 0x80a540150085, 0x614a540180043, 0x95ca5401b0045, 0xe0ca540330043, 0xd0b2a5408b0023, 0x12aeea5409a0022]
private def atRowPart40 : Array ℕ := #[0x8a5c00c0105, 0x4ea5c01e0084, 0x1188a5c0340044, 0x23580a5c2250023, 0xa6400a0206, 0x46a6401b0084, 0xaf0a640600043, 0x1cfca640160023, 0x19582a640ff0023, 0x3ea6c0180084, 0x5ca6c00c0085, 0xc8ca6c0310043, 0xe8aa6c04c0044, 0x10a6a6c04b0044, 0x36a740150084, 0x5586a740250024, 0x790a7c0330043, 0x1474a7c04f0044, 0x26a8400f0084, 0x50a8400c0085, 0x36ea840150043, 0xaa6a840280044, 0xc56a840310044, 0x10016a840840022, 0x2155aa8412c0023, 0x33548a8415f0024, 0xeab6ca8400f0024, 0x2bea8c0180086, 0x32aa8c0160044, 0xac8a8c0370043, 0x15f36a8c1050023, 0x163ca940340044]
private def atRowPart41 : Array ℕ := #[0xdcc0a940930023, 0x150c4a940870023, 0x1f54ca9411a0023, 0x19c01ea940160024, 0x8ca9c00a0106, 0x914a9c0730044, 0x3560a9c0220023, 0xab80a9c0570024, 0xeaaaa9c0790022, 0x2d536a9c1360024, 0x88eaa402a0044, 0xb82aa40340044, 0x10c8aa40370044, 0x26184aa41950023, 0x68eaac0360044, 0xaa8aac02d0043, 0xdb4aac0220044, 0x8cab40310085, 0x1b530ab40f60023, 0x6abc00c0106, 0x553eabc0360023, 0x6b64abc0100045, 0x1bebaabc00c0045, 0x4ac400f0105, 0x676ac40520044, 0xb1aac40060087, 0xdd8ac40540044, 0x56bcac400a0044, 0x8acc0180106, 0xbfd2acc0630022, 0x5eead400f0044, 0x85ead40180044]
private def atRowPart42 : Array ℕ := #[0x4662ad40240024, 0x17514ad40d20023, 0x1522adc0150023, 0x159faadc0af0024, 0x5cae40130085, 0x45eae400f0044, 0x3518ae40340023, 0x15506ae40c00023, 0x1b500ae40bb0024, 0xcaec0130106, 0x90aec02a0084, 0xaeaec01b0086, 0x3d8aec0310044, 0xcdeaec0400043, 0x1416aec04b0044, 0xc9aaf402d0045, 0x7504af40720023, 0x134f8af40ae0023, 0x27f8eaf40090024, 0x114eab0409c0023, 0x234d8b041630023, 0x1c0b0c0090044, 0x73cb0c0180044, 0xa48b0c0280044, 0x327ab0c0220023, 0x13ab140100044, 0xa40b1405a0043, 0x7f8eb140420022, 0x2b952b141170023, 0x137ab1c02d0045, 0xb4d8b1c0720023, 0x2aae0b1c1fb0023]
private def atRowPart43 : Array ℕ := #[0x2eb2400c0085, 0x508b2400c0045, 0x724b240310044, 0xa30b240340043, 0x106cb240370044, 0xd4ceb240780023, 0x134c8b2412c0023, 0x884b2c0460044, 0x6a22b2c0370022, 0x94cab2c0400024, 0x154beb2c14b0023, 0x66b340150085, 0x390b340160044, 0x408b3400f0043, 0x2fdcb340240023, 0x82f4b3c00a0044, 0xab8b4400c0085, 0xe54b440460044, 0x94b2b440540023, 0x30b4c00a0085, 0x486b4c0180044, 0x3e88b4c02a0023, 0x3f5ab4c00c0044, 0xa00b540390043, 0x74a4b540420023, 0x1f48cb541e60023, 0x245c2b541b00023, 0x3147ab541510024, 0x1037c2b5400f0024, 0x20b5c00f0084, 0xa70b5c0310044, 0xb7eb5c0330044]
private def atRowPart44 : Array ℕ := #[0x4dbab5c0060046, 0xf494b5c09a0023, 0x1c34cb5c12c0023, 0x21482b5c2050023, 0x25f28b5c00a0023, 0x2b6eeb5c15f0024, 0xc69aab5c00f0024, 0x6cb640100085, 0xccb640160085, 0x504b640220043, 0x9f0b6402a0043, 0x285aeb641ad0023, 0x29472b6419f0023, 0x2d6e4b6418f0023, 0x88b6c01f0085, 0x6dcb6c0150045, 0x9e8b6c0570043, 0x2a5a4b6c1740023, 0x2c9bcb6c16f0022, 0xb30b7402a0044, 0x29deb740160022, 0x3488b7401e0023, 0x11472b7c0ae0023, 0x147ab8400c0023, 0x2aa0b840160024, 0x25456b840ff0024, 0x56b8c00c0085, 0x5741cb8c0100024, 0x222b9400f0044, 0x402b940100043, 0x96cb940040107, 0xdbcb940310045]
private def atRowPart45 : Array ℕ := #[0x251d0b9412c0024, 0x94b9c0240084, 0x17e24b9c0d20023, 0xaba40070207, 0xb36ba40220045, 0x7efeba400f0044, 0x84bac0150084, 0x786bac0250044, 0x11ba4bac09c0023, 0xabb40130106, 0xea64bb40810023, 0x67abbc0160044, 0x998bbc0310043, 0xb1ebbc04c0044, 0x26f6bbc0090045, 0x24f32bbc1b70023, 0xb68e2bbc00f0023, 0x300bc40090045, 0x990bc40540043, 0x10f2bc40420043, 0x87e4bc404b0023, 0x17b86bc411a0023, 0x56ebcc0450044, 0xe74bcc0610043, 0x13420bcc0840024, 0xebd40160106, 0x980bd40250044, 0x2564bd40150023, 0x11906bd40bb0023, 0xbdc00c0206, 0x978bdc0360043, 0x1a88bdc04b0044]
private def atRowPart46 : Array ℕ := #[0x1740cbdc0ea0023, 0x1db68bdc13c0023, 0x6fabe40150044, 0x880be40280044, 0xd40ebe405b0024, 0x141bebe40810023, 0x62bec0360085, 0x80bec0180084, 0x6f2bec02a0043, 0xaeebec0240044, 0x3410bec0330023, 0x3cbf400f0084, 0x2d0bf40240044, 0x5406bf40520023, 0x1ea14bf416c0023, 0x7f878bf40100024, 0xca0bfc0390044, 0xd72bfc0280044, 0x3f40bfc0090046, 0x24934bfc12d0022, 0x8bac040220044, 0xc50c0c040160024, 0xbac0c01f0084, 0x876c0c0390043, 0x62b2c0c0420023, 0xb3e8c0c0af0023, 0x29b2cc0c1510024, 0x353bec0c16c0024, 0x64c140090106, 0x13eac140090024, 0x12514c140c30023, 0x19fac1c0400044]
private def atRowPart47 : Array ℕ := #[0x1b3c8c1c1120023, 0x1e776c1c1440023, 0x84c2401b0085, 0xa0c2c0220085, 0x50ec2c01f0044, 0x61cc2c02a0044, 0x184f6c2c1210023, 0x21e5cc2c1170022, 0x77cc340220044, 0xb14ac340840023, 0x153b6c3414a0023, 0xc3c00f0207, 0x288c3c0130044, 0x12276c3c0930024, 0x1d3a6c3c1260023, 0x2939ac3c11a0024, 0x4f6c440090045, 0xc58c440450045, 0x1234c4402d0044, 0x2360ec4411e0024, 0xa8ec4c02a0044, 0x85f4c4c0360023, 0xa8c2c4c0100045, 0x12cc5401f0085, 0x9d2c540370045, 0x1d38ec541c60023, 0x70c5c0180085, 0xa7cd4c5c0100025, 0x81ec640310043, 0x8f0c640330043, 0x182cc6404f0044, 0x2137ac642040023]
private def atRowPart48 : Array ℕ := #[0x9a784c6400f0023, 0xdec6c0240085, 0x690c6c01f0044, 0x4c2cc6c0390023, 0x23370c6c2230023, 0x36114c6c15a0023, 0x58c740130085, 0x4c6c7401b0045, 0xbd58c740600024, 0x1de18c740f60022, 0x18c7c00f0106, 0xee8c840420044, 0x153cc840520044, 0x17364c8409f0024, 0x58c8c00f0084, 0x76c8c01b0085, 0x7acec8c0520023, 0xc9400c0206, 0x3f2c940150044, 0x13d30c940d30023, 0x642c9c00f0044, 0x696c9c0130044, 0x8b8c9c0220044, 0xbabac9c08b0023, 0x2a1fec9c1720023, 0x496ca40220044, 0xbf8ca40150045, 0x2c1f4ca41d50023, 0x3ed04ca40090024, 0x74cac0220084, 0x129ecac0570044, 0x583acac02d0024]
private def atRowPart49 : Array ℕ := #[0x23f7ecac13c0023, 0x96cb40160085, 0x38acb40090086, 0x16bd2cb40b80024, 0x20e3ecb41210023, 0x47ecbc0160044, 0x80f2cbc0340023, 0x1dcfecbc1060023, 0x98cc401f0085, 0x6eccc40390044, 0xa16cc40450044, 0xe4ecc40040046, 0x888ccc04b0043, 0x152accc04f0044, 0x532eccc0240024, 0x86dcccc05a0023, 0x46cd40070106, 0x172cd40150086, 0x880cd40240043, 0x1000cd40390045, 0x14a4cd40450044, 0x559ccd40400023, 0x2a54acd410f0023, 0x44cdc01f0084, 0xd28cdc0330044, 0x117fecdc09a0023, 0x272fccdc18a0023, 0xd8d5ecdc0130024, 0x2ce02ce41dd0023, 0x14af5ace40130024, 0x2cec00c0207, 0x1312cec0130023]
private def atRowPart50 : Array ℕ := #[0xb57ecec0640023, 0x2ccf400c0084, 0x4a0cf40160044, 0x5eacf40280043, 0xca4cf40240044, 0x1bd4cf40090045, 0x26b82cf41cc0023, 0x2d2decf41350024, 0xd62cfc0460044, 0x292dacfc19e0023, 0x32de4cfc19b0024, 0x21bed040130023, 0x6a84d0400c0045, 0x72f4d040700023, 0x8a28d0400f0045, 0x15d90d040b40022, 0x6a4d0c0310044, 0x7e626d0c00f0024, 0xd140100207, 0xb2e0d140ae0023, 0x4d1c0180105, 0xd2d6d1c0cd0023, 0x14824d1c0a90022, 0x74d2400f0085, 0xa4d240180085, 0x68cd240280044, 0x1550d240250045, 0x4e92d2400a0044, 0xa196d240520024, 0x8ad2c0070086, 0xa12d2c00a0085, 0x20664d2c1810023]
private def atRowPart51 : Array ℕ := #[0xdcd340220086, 0x9c4d3400f0085, 0x15d6d3404f0043, 0x2c8c6d341680024, 0x2d296d3c1c60023, 0x6d440130106, 0x72d440220085, 0x172a4d441680023, 0x9ef8d4c06a0023, 0x11d4cd4c0930022, 0x35710d4c1560023, 0x5ad5c01b0085, 0x168d5c00c0044, 0xe10d5c0600044, 0x3c78d5c01f0024, 0x223bcd5c16c0023, 0x4e4d640160044, 0x7f0d6401f0044, 0x19fcd6402d0045, 0x107e0d640880022, 0x1a146d641360023, 0x1f27cd641e40023, 0xab2d6c0240044, 0x263a8d6c1350024, 0x7e0d7402d0043, 0x8b2d740400044, 0x1122d740060046, 0x23268d742220023, 0x76d7c01f0084, 0x2b0d7c00a0045, 0x7d8d7c0450043, 0x2525ed7c2410023]
private def atRowPart52 : Array ℕ := #[0x38002d7c00c0024, 0xb4d840130084, 0x7d0d840280043, 0xcbcd8401e0044, 0x1c52d840310045, 0x66d8c01e0084, 0xab06d8c0720023, 0x5ed940130085, 0x4b4d940130044, 0xdd08d940720022, 0x98d9c0100085, 0x3260d9c0160024, 0x22fcad9c1740023, 0x18c0da40460044, 0x12db6da40790023, 0x1252dac00c0023, 0x16c0dac04c0044, 0xb6db40250085, 0x5fcdb404c0044, 0x2d21edb41960023, 0x282dbc0160086, 0x576dbc01b0044, 0xebedbc0450044, 0x28bc6dbc0030047, 0x4cdc401b0085, 0x20fedc40390045, 0x27e62dc41da0023, 0xba2dcc0460043, 0xd46dcc0400044, 0x164cdcc0420044, 0x48dd400a0084, 0x780dd40420043]
private def atRowPart53 : Array ℕ := #[0x29202dd41720023, 0xd4094dd400f0023, 0x5cddc00a0084, 0xac0ddc04f0044, 0x18c8de404b0044, 0x2ad04de415a0024, 0x520edec0340023, 0x904df402d0043, 0x8758df40460022, 0x758dfc02a0043, 0x8dedfc01b0045, 0x3200dfc0310023, 0x21944dfc18f0023, 0x148e44dfc0100025, 0xeeee040250044, 0x231d8e0413c0023, 0x4e0c0130106, 0x3ae0c00f0085, 0x7ce0c0100085, 0x658e0c00f0045, 0x982e0c0250044, 0x444e2e0c00a0024, 0x91e2e1408e0023, 0x1344ee1409c0024, 0xe4e1c0030107, 0x738e1c0250043, 0x80ae1c0310044, 0x1df7ce1c0c00023, 0x10f73ae1c00f0024, 0x76e240100084, 0x118e2401e0085, 0x10cce240330044]
private def atRowPart54 : Array ℕ := #[0xce2c00f0105, 0x74e2c0100085, 0x44aee2c00a0045, 0xd38e340280045, 0x1b426e341440023, 0x1d1aee341060023, 0xb2e3c01f0084, 0x184e3c0160086, 0x26dae3c00a0045, 0x4714e3c0250022, 0xd1b6e3c05a0024, 0x131b0e3c1290023, 0x3fa8ae3c00c0023, 0x710e4401e0043, 0xccee4400a0023, 0x1b1a0e440f40023, 0xb1a8e4c0700023, 0xd584e4c00f0045, 0xf2616e4c0100024, 0xcae5400a0086, 0x71a4e540310024, 0x1e2c8e540f40024, 0xd3e8ee540100024, 0xb3ce5c0370044, 0x1346e5c04b0043, 0xd8e640220084, 0x8d0e6401b0044, 0x222b4e641960023, 0x2bc1ae641680022, 0x2cee6c0150044, 0xa30e6c0810044, 0x1336e6c02d0044]
private def atRowPart55 : Array ℕ := #[0x1c3ce6c00f0022, 0xd186e6c0840023, 0xae7400f0105, 0xa4e740160084, 0xcee7401e0085, 0xad90e740090046, 0x15176e740be0023, 0x48e7c0280085, 0x1ece7c00c0043, 0xdc8e7c00c0086, 0xf0ce7c0540045, 0x166ee7c0400045, 0x2f154e7c1420024, 0x5ee840100084, 0x9ae840180086, 0x4d2e8400f0044, 0x6a12e840360024, 0x123b2e840750023, 0x25156e842400023, 0x122e8c01e0085, 0x84ee8c0250044, 0xc86e8c0460045, 0x770ce8c00c0045, 0x1da7ae8c0be0023, 0x30e9401b0085, 0x5ae940100084, 0x49ee9400f0044, 0x792e940600044, 0xcd8e940330044, 0x1115ae9409a0023, 0x1bd96e9c14b0023, 0x9bde8e9c0100023]
private def atRowPart56 : Array ℕ := #[0x98ea40250084, 0x15ecea40420045, 0xe9eaea40ae0023, 0xf14cea40880023, 0x16736ea400f0045, 0x54eac0100084, 0x77aeac02a0045, 0x23130eac0f00024, 0x27bd6eac1470022, 0x6a0eb40220043, 0x1366eb40450045, 0x86ebc0160085, 0xadcebc01f0044, 0xdfaebc0540043, 0x46eec40160044, 0xb130ec40640023, 0x1188cec408e0024, 0x1d11eec40c70024, 0x2666aec413c0022, 0x52ecc0130085, 0x3e8ecc00f0044, 0xadeecc0330044, 0xe74cecc09a0023, 0x13120ecc0c00023, 0x4dced40240044, 0x806ed40370044, 0x9122ed40520023, 0x33fbced41a40024, 0x6edc0160105, 0x678edc0390043, 0x84ccedc0630023, 0x26c10edc19c0023]
private def atRowPart57 : Array ℕ := #[0x81732edc00c0024, 0xa7e6eedc00f0024, 0xaee40150105, 0x256ee401e0044, 0xdf0ee40360044, 0x7114ee40400023, 0x50eec0090085, 0xaaceec0220044, 0x67e8eec02a0023, 0x2fd32eec1a40023, 0xef400f0206, 0x318ef40130043, 0x110faef40750024, 0x11eb0ef40730023, 0x23b92ef41260022, 0x40efc0100084, 0x34cefc00f0044, 0x658efc01b0043, 0x7fcefc0130044, 0x153aefc0310045, 0xb36eefc05b0024, 0x3ef040100085, 0x6c8f040100045, 0x26972f041530023, 0x28c40f041050023, 0x648f0c0240043, 0x50eef0c04f0023, 0xb0e8f0c04c0024, 0x170dcf0c0e80023, 0x100f140220084, 0x1faef140180023, 0x206f2f1411d0023]
private def atRowPart58 : Array ℕ := #[0x494f1c0150044, 0x113cf1c05a0044, 0x90daf1c08d0023, 0x11738f1c0100045, 0x2781ef1c1a40023, 0x72f2401e0084, 0x2caf2400f0044, 0x55ef2401b0043, 0x606cf240090045, 0x1a472f240e70023, 0xa42f2c0450043, 0x190baf2c0fc0023, 0x493b4f2c00c0024, 0x7d2ccf2c00a0025, 0x8f340180105, 0x620f340360043, 0xf26f3405b0043, 0x1340f340370045, 0x4e50f340280024, 0xf0bcf340ea0023, 0x141f2f340b10023, 0x23594f341a40023, 0x546f3c0100044, 0x6eaf3c0330044, 0x1fb4ef3c1050022, 0x304f440150044, 0xfe8f4404f0043, 0x8e3cf4406a0023, 0x2cf4c0100085, 0x4af4c0160084, 0x464f4c01b0044, 0x608f4c01f0043]
private def atRowPart59 : Array ℕ := #[0x1238f4c0420043, 0xae32f4c0600023, 0x1509ef4c1470023, 0x6f5400a0106, 0xeaf540220085, 0x264f540150086, 0x8eef5402a0044, 0x90cf5400c0085, 0x7cf2f540450023, 0x1e5e2f540fa0022, 0x3af5c00c0085, 0x2ecf5c00c0044, 0x616f5c0160045, 0x940f5c04c0044, 0x4bb2f5c02a0023, 0x62e6f5c0280023, 0x590f640090086, 0x16e4f6400a0086, 0x1a72f6400f0023, 0x3098f6401f0023, 0x1b080f641a40023, 0x66f6c0240085, 0xc00f6c0520044, 0x1236f6c0360044, 0x1237ef6c0100045, 0x22f740100084, 0x1c6f7400f0044, 0x10af7c0030087, 0x291ef7c01f0023, 0x2d056f7c1950023, 0x13ef840220085, 0xabcf8402a0043]
private def atRowPart60 : Array ℕ := #[0x4914f840310023, 0x5076f840330023, 0x23058f842200023, 0x323faf841960024, 0x5c8f8c0330043, 0xc3af8c0400044, 0x2b048f8c1830023, 0x2f9400f0105, 0x1cdd8f941330023, 0x1a59ef9c0d90022, 0x23f04f9c1ab0023, 0x8f8fa40420044, 0xfd8dcfa400f0024, 0x2702cfac15f0023, 0x5a0fb40180043, 0xbb8fb40340044, 0x1ab44fb40d80024, 0x598fbc0160044, 0x2bedcfbc1630024, 0xf8fc40240085, 0x5522fc40390023, 0x9032fc405b0023, 0x6fcc01b0106, 0x17ac6fcc0c30022, 0x8efd400f0085, 0x1348fd40090086, 0xfdc00f0206, 0x8fdc0100106, 0x1063afdc0c30023, 0x1cb74fdc0b80023, 0x21002fdc1290023, 0x29c48fdc1bc0023]
private def atRowPart61 : Array ℕ := #[0x6fe40100105, 0x5afe400f0085, 0xe76fe40220044, 0x1655afe40b80022, 0x4fec0100105, 0x40fec00f0085, 0x3e2fec00a0044, 0x1eff4fec1170023, 0x24feefec1740023, 0x33904fec14a0023, 0x3bcff401f0044, 0x1106ff40390044, 0x3008ff40150024, 0x259beff41300024, 0xffc0100206, 0x62affc01e0044, 0x1cfe6ffc1050023, 0xbf00401e0084, 0xffb0040100023, 0x3f00c00c0084, 0x7b70140340043, 0xa4b0140280044, 0xa11d0140780023, 0x53901c01e0043, 0x18fcb01c0e10023, 0x2afb901c1260024, 0x6b702401e0044, 0xde30240340044, 0xe1090240720024, 0x30702c00a0044, 0x83502c01e0043, 0x28fab02c19c0023]
private def atRowPart62 : Array ℕ := #[0x2970d02c16c0023, 0x350340180084, 0x265cd0341510023, 0x2b7030342040023, 0xf03c0150106, 0x51903c02d0043, 0x69f03c0160044, 0xad703c0310044, 0x58e303c0240023, 0x1da5103c0070024, 0x2348d03c1360023, 0x5e30440240044, 0x5c8cf04400a0024, 0x3bff04c02d0023, 0x2af8904c1b00023, 0x6f05401b0084, 0x1b905400c0043, 0x1a0cd0540e50023, 0x1f20305414b0023, 0x27d3b0540ff0023, 0x69d05c0280043, 0x88705c0090085, 0xdf2d05c0130044, 0xfa3f05c0810022, 0x2b46505c1cc0023, 0xad06401e0084, 0x50f0640180044, 0x10a90640570044, 0x13e4d0640af0023, 0x23706c00c0044, 0x4e906c0150043, 0x92d06c02d0044]
private def atRowPart63 : Array ℕ := #[0xef8506c0870023, 0x251e506c1b90023, 0xaf907404b0044, 0xd150740600044, 0xdbcd0740790023, 0xcf7707c0750023, 0x308400c0106, 0x4d10840130044, 0xa8f0840330044, 0x14f670840d30023, 0x71508c0180044, 0x480d08c0280023, 0xaf6908c0630023, 0x13baf08c0d20023, 0x4c109402a0043, 0x16cd09400c0024, 0x1fe110941530023, 0x33309c00c0043, 0x85b09c01e0045, 0x171f09c0460044, 0x14b0a40100086, 0x4b10a401b0043, 0x5830a40460044, 0xce50a40250045, 0xb9fb0a40600022, 0x16f450a40e70023, 0x4fd0ac0130044, 0x53e10ac0220023, 0x456f0b40340023, 0x70bc0130105, 0x550bc00f0084, 0xb290bc04b0043]
private def atRowPart64 : Array ℕ := #[0x4f3f0bc02d0023, 0x1c1710bc0b40023, 0x950c40130085, 0x1030c401b0084, 0x8ab0c40220043, 0xc90cc01f0086, 0x2e50cc0250044, 0x13230cc0400044, 0x14f10cc0310044, 0x2f310cc01b0023, 0xe50d40250085, 0x25f0d400c0044, 0xc5470d40640024, 0x2eefd0d41410024, 0xb0dc0060106, 0x5f0dc0340085, 0xf230dc00a0023, 0x2d0e40070106, 0xb10e40280085, 0xa2f0e40390045, 0x1af010e410f0023, 0x31f0ec00f0044, 0xeb90ec0390044, 0x161b0ec0330045, 0x48f9d0ec00a0024, 0xb250fc0220044, 0x2f010fc01e0023, 0xd1040070106, 0xc8510404c0044, 0x644b1040340022, 0x91691040610023, 0x510c00a0105]
private def atRowPart65 : Array ℕ := #[0x1a910c0180086, 0xe2110c02a0044, 0xef310c00f0023, 0x602910c0310024, 0xb34ef10c0100024, 0x8111402d0085, 0x29d11400f0045, 0x4411140160043, 0xe6d1140360044, 0x19951140090044, 0x1228b1140d80023, 0x2162d1141630023, 0x72711c0160044, 0xa5111c0220044, 0x2875911c1470024, 0x2d88f11c1e40023, 0xe8dfb11c0160024, 0x42912c0180043, 0x8ecb12c08b0023, 0x397313401e0022, 0x16eb513409d0024, 0x76113c02d0044, 0x97d13c0220045, 0x52d913c00c0044, 0x6b7513c00f0044, 0x6ebd13c0460023, 0xceb713c0c90023, 0x329ff13c1440023, 0x4111440240043, 0xeead1440e80023, 0x20e9b14414b0023, 0x2c3e514416c0022]
private def atRowPart66 : Array ℕ := #[0xb83591440100023, 0x40914c0100044, 0x8f514c0360043, 0xa2114c02d0044, 0x240714c0130022, 0xbd6d14c08d0023, 0x15fd914c0ea0023, 0x111540090106, 0x92f15400a0086, 0x12e991541260023, 0x102915c0280044, 0x133515c04c0044, 0x8e9b15c05a0023, 0x93116401f0044, 0xae9116404b0024, 0x22e7916415f0023, 0x1c4916c0070046, 0x18e7b16c1830023, 0x531740090084, 0x8251740280044, 0x99f17404f0044, 0x2990d1741560022, 0x1317c00a0106, 0x4b17c0070106, 0x4e7f17c0220024, 0x231840060107, 0xa718401f0084, 0x71918405a0044, 0x8631840150044, 0x584f1840420023, 0x49dd18c01e0023, 0x1bd1d18c0e10024]
private def atRowPart67 : Array ℕ := #[0x20e5318c1ff0023, 0x283a118c14b0022, 0xbf51940360044, 0x2d0b519416c0024, 0x58719c0150044, 0x70119c0220044, 0x23b719c00a0044, 0x691a40150085, 0x5371a40150044, 0x18331a40450045, 0x2ce2f1a41330024, 0x3a91ac0130043, 0x47b1ac0390044, 0x10151ac0540044, 0x324fd1ac1420023, 0x591b40280084, 0x3a11b40150043, 0x12651b40540044, 0x1b6b1b40400044, 0xb1bc0070106, 0x258c91bc1350022, 0x686791bc00f0024, 0xb5931c40790023, 0x157ff1c40ae0024, 0x28e131c419b0023, 0x171cc00c0106, 0x7d1cc0250085, 0x18b1cc0130086, 0x6d11cc01f0044, 0x177f51cc0fa0023, 0x1dd1d40180044, 0x20e0b1d40e10024]
private def atRowPart68 : Array ℕ := #[0x23a571d417b0023, 0x3791dc00f0043, 0x209171dc1830023, 0x651e401e0085, 0x168b1e40340045, 0x4b1ec0130085, 0x4ef1ec0220044, 0x8191ec0130045, 0x1adf91ec0b80024, 0x311f400c0107, 0xcd1f40220084, 0x3611f401e0043, 0xb91fc01e0085, 0x114b1fc04f0044, 0x12df11fc0be0023, 0x294891fc00a0024, 0x9f2040240085, 0x128d2040520044, 0xc1a12040810023, 0x206792041060024, 0x41b20c0220044, 0x5ba520c0070046, 0x1b26b20c0ae0023, 0x277a520c1d50023, 0x352140100085, 0x6892140130045, 0x246652141830023, 0x8721c0150086, 0x77d21c0180044, 0xd1121c0330043, 0x2de121c02d0023, 0x14dcf21c0d20023]
private def atRowPart69 : Array ℕ := #[0xde0b721c00c0025, 0xbb2240250085, 0x9492240250044, 0xb652240370044, 0x4dd722404c0023, 0x8df2340360044, 0x138923404c0043, 0x4d4f2340090045, 0xadb923c0a90023, 0x1a15b23c0d30024, 0x1d24400f0106, 0x9b24402d0084, 0x3112440100043, 0x2128724418a0023, 0x724c00a0105, 0x30924c01b0043, 0x74d24c0150044, 0xeda524c0e70023, 0x10d9b2541060023, 0x18d8b25c0fa0023, 0x69c7725c00c0023, 0x47726400f0044, 0x14d872641440023, 0x1c2d52640e80022, 0x1f26c0100106, 0xc726c02a0085, 0x28a526c0150024, 0x16d7d26c1630023, 0x8b6127400c0044, 0xf6a12740630023, 0xbc127c02a0045, 0x175b27c0100023]
private def atRowPart70 : Array ℕ := #[0x2f24127c19e0023, 0xaf2840250085, 0x2292840130086, 0x2c1012841830023, 0xf1728c0450044, 0x19c1f28c1120023, 0x24d4f28c0fc0024, 0x28fc128c1680023, 0x6bb1928c00c0025, 0xa52940150085, 0x197fd2940d20022, 0x20d4b2941fe0023, 0x6129c0220085, 0x150129c04c0043, 0x2b12a40180043, 0x8b52a40060086, 0x1ed3d2a40d30024, 0x1fc012a41170023, 0xa0b2ac01e0044, 0xfc92ac04c0044, 0x182912ac0c70022, 0x1cac12ac0fc0023, 0x7f2b401b0085, 0xc792b404b0043, 0x12372b40520044, 0x4d472b40310023, 0x1484b2b40f40023, 0x199812b40e10023, 0x23692bc0180023, 0x749f2bc0570023, 0x1ed252bc1360023, 0x2fe4f2bc1830024]
private def atRowPart71 : Array ℕ := #[0x2912c400f0043, 0x7372c40090085, 0x10832c40310044, 0x672cc0160085, 0x35b2cc00a0045, 0x1c6f2cc0460044, 0x1a82d2cc11a0023, 0x4f72d400c0044, 0xdfd2d40400044, 0x6d252d40450023, 0xd4812d40750023, 0x12d192d40810024, 0x26a8f2d419b0023, 0x32dc0100105, 0x2792dc00a0044, 0x3ad72dc0180023, 0xa3412dc05a0023, 0x157b92dc0b10022, 0x20d032dc14a0023, 0x912e401b0084, 0xf19f2e40610023, 0x40c12ec0240023, 0xe32d2ec0a90023, 0x30ce32ec1b70023, 0x1cb2f40160086, 0x3e72f401b0044, 0xf812f400c0023, 0x14a92f40330044, 0x1424d2f40a60022, 0x372fc00c0085, 0x2592fc0150043, 0x13692fc0370044]
private def atRowPart72 : Array ℕ := #[0x315f72fc13c0023, 0x530400c0105, 0xc330c0150085, 0x80730c0420044, 0xd6931402d0044, 0x11d73140330045, 0x70731c0090086, 0xce331c0070024, 0x24cbf31c1720023, 0x2acb931c1810023, 0x7ef3240240044, 0x116d3240450044, 0x9ca532400c0046, 0xda532c0520043, 0x4ccf32c04b0023, 0x2341332c11d0024, 0x28cab32c16f0023, 0x12709932c0150024, 0x5693340280044, 0x9833340400043, 0x6cc533406a0023, 0xb6993340130045, 0xccbf3340810023, 0x3b8533c0280023, 0x7d89533c0130024, 0x8b3440160084, 0x82934401b0044, 0xfde73440a90023, 0x28c933441170024, 0x20934c00c0043, 0x55134c01e0045, 0x35d534c0160023]
private def atRowPart73 : Array ℕ := #[0xcca734c0c70023, 0x24c8f34c14b0023, 0x161c8d34c0130024, 0x5d3540330085, 0x3873540100044, 0x113d3540340045, 0x282ab3541ab0023, 0x2cb35c0100045, 0x45135c00a0085, 0x18f135c0130023, 0x10c9335c1050023, 0xa7f3640370044, 0xbc93640360044, 0x1cef53640ea0024, 0x6f36c00f0084, 0xb136c0180085, 0x7a736c0610044, 0x107b0536c0100025, 0x27d3740070086, 0x3853740180043, 0x10c7b3740a90023, 0xad37c0160085, 0x86937c02a0043, 0xafd37c0280043, 0x18c6b37c1810023, 0x22ed737c19f0023, 0x2ac5937c1ae0023, 0x61538401e0044, 0xc1c53840640022, 0x109f53840b10023, 0x7e138c0360044, 0x9fd38c0520044]
private def atRowPart74 : Array ℕ := #[0x16c5d38c09c0024, 0x5093940400044, 0x77739c0370044, 0x10f539c04b0044, 0x2833a40150044, 0x10c4b3a40730024, 0x27d6f3a41420024, 0x1a93ac00f0043, 0x3773ac00c0044, 0xaaf3ac0310044, 0x2ee9b3ac19c0023, 0x5e53b40130044, 0x2bd5b3b41810023, 0x9d3bc0150084, 0x26b3bc01f0044, 0xb713bc01b0044, 0x15673bc0460044, 0x16c2d3bc0cd0023, 0x25adb3c414b0023, 0xea93cc02a0045, 0x14c1f3cc0bb0023, 0x19e633cc0a60023, 0x2299b3cc1300023, 0x57b193cc00a0024, 0x176b3d40360045, 0x104b93d40840024, 0x16c153d40e50023, 0x533dc0150085, 0x3ef3dc0180043, 0x8f93dc0150045, 0xcf53dc0570043, 0x12c113dc0a90023]
private def atRowPart75 : Array ℕ := #[0x1c71b3dc0fa0023, 0x218513dc10f0024, 0x1bac53e40090025, 0x973ec01e0085, 0x5fb3ec0160043, 0x7813ec01e0044, 0xf853ec0340044, 0x1133f40250085, 0x5dcd3f40090044, 0x1335b3f40a90023, 0x93fc0150105, 0x56a93fc02d0022, 0x5faf3fc0400023, 0x1021b3fc08e0023, 0x7f4040250084, 0x15140400c0043, 0x9854040460044, 0xd0db4040730023, 0x12aed40400f0045, 0xcb40c01b0084, 0x135540c0570044, 0xcbe740c0730023, 0x1e47340c1420023, 0x2e11b40c17b0022, 0x5854140100044, 0x118b4140520044, 0x413d4140220022, 0x1b3334140dc0024, 0x6741c01b0084, 0xffd41c0600043, 0x3d1b41c0220023, 0xabd941c0610023]
private def atRowPart76 : Array ℕ := #[0x4794240250044, 0xbdb42400c0023, 0xff7d4240be0023, 0x8bcb42c04f0023, 0x1a45742c00a0024, 0xe29943405b0023, 0x1cbaf4341210023, 0xe314440400044, 0x166544400c0022, 0x3a7d44401e0024, 0x8bb34440880023, 0x12e1f4440c90023, 0x6144c0100085, 0x93d44c0750044, 0x14e1544c0a90024, 0x1f08144c14a0023, 0x241b744c1ad0023, 0x306f144c1360023, 0x4494540150044, 0x51b45401f0043, 0x1eb8d4541350023, 0x2a0d745415a0022, 0x6b745c00c0045, 0xf2745c0360045, 0x9a5f45c0730023, 0xeb9545c0e50023, 0x14b8f45c08e0024, 0xc6d4640250044, 0x12014640390044, 0x7146c0130084, 0x72546c01b0044, 0xe14740070085]
private def atRowPart77 : Array ℕ := #[0x69f4740540044, 0x11e1d47400a0046, 0x14b774741420023, 0x3c747c00f0044, 0x6f147c01f0044, 0x90d47c0100045, 0x5934840130044, 0x7614840220044, 0x275ff4841440022, 0x1ab5948c19f0023, 0x19349400c0044, 0x195d49404b0044, 0x35414940280023, 0x40149c0330044, 0x26cf49c0100023, 0x1eb4549c1dd0023, 0x11eb4a402a0044, 0x2b594a40130024, 0x4c34ac0180043, 0x9eb4ac0340044, 0xb55494ac0130023, 0x60b4b400a0085, 0x1b4bc0060106, 0xdb94bc0180045, 0x180f4bc04c0044, 0x1777b4bc1170023, 0xa694c40460043, 0x1463b4c40d90023, 0x2eb0d4c41a40023, 0x14cc0060408, 0xb334cc0780044, 0xf4d4cc04c0043]
private def atRowPart78 : Array ℕ := #[0x17db4cc0370045, 0x2089d4cc15a0023, 0x574d40160085, 0x814d40310084, 0x9694d40160045, 0xda14d40640044, 0x8ad4dc02a0044, 0x99d4dc0180044, 0x694ec0280084, 0x614f40250084, 0x1ebb4f40100024, 0xe4974f400f0045, 0x594fc0220084, 0x3a14fc01b0044, 0x8fe74fc0600023, 0x1eae54fc0d20024, 0x5150401f0084, 0x1d75040070045, 0x46b50401e0043, 0xf8d5040330044, 0x152495040e10023, 0x245eb5041260024, 0x2bf50c00a0085, 0x415140070085, 0x52d5140180044, 0xaeb5140750044, 0xd8955140570023, 0x18ad35140a90024, 0x24ac751414a0023, 0x2aac15141ad0023, 0x3951c0160084, 0x75551c0070086]
private def atRowPart79 : Array ℕ := #[0x14bb51c0240045, 0x315240130084, 0x8655240450044, 0xc6152402d0043, 0xdab5240400044, 0xb4635240090045, 0x180eb52411e0023, 0x2952c0100084, 0xad3f52c0810023, 0x10553401b0085, 0x6b15340100044, 0x2ac953402a0023, 0x20aab5341260023, 0x63153c0130045, 0x84d53c0180045, 0x171153c0280045, 0x1df54401b0086, 0x4715440060086, 0x77354402d0043, 0xabb5440730044, 0xcaaf5440570024, 0xbd54c0180085, 0x8aab54c0870023, 0xf975540570045, 0xaaa15540a60023, 0x41355c0130044, 0xaa355c0720044, 0x11bcd55c0d30023, 0x1b53355c0e10022, 0x695640180085, 0x5af56402a0044, 0x48215640360023]
private def atRowPart80 : Array ℕ := #[0x1aa815640f00023, 0x34a5f56c1680024, 0x17baf5740c00024, 0x18a735740de0023, 0x157c0060207, 0x1ccb57c00c0023, 0xa80357c0700023, 0x14a6f57c1410023, 0x28f4757c14b0024, 0x6d58400f0085, 0x80558402d0045, 0xe5958404b0044, 0x31158c0130044, 0xa7358c0700044, 0x186558c0390044, 0x22cc758c1720023, 0x57f59401f0045, 0x75f59401b0043, 0xb6af5940880023, 0x1aa5159419e0023, 0x241235940e70023, 0x5d159c0280044, 0xf4f59c0450044, 0x13bd59c0420044, 0x1e1359c0340045, 0x2f7eb59c1300023, 0x55a400f0106, 0xb5a40100106, 0x655a40130084, 0x174ef5a40c00022, 0xbbb5ac0370044, 0xee55ac02d0045]
private def atRowPart81 : Array ℕ := #[0x116915ac08d0024, 0x20a335ac1fb0023, 0x2e15bc0180044, 0x89f5bc0340043, 0xb4115bc0780023, 0x111f5c40400044, 0x2a395c401b0023, 0xea2d5c40840023, 0x7bd5cc0390044, 0x37855d40060046, 0xca1f5d40720023, 0x6db5dc01b0043, 0x435e40250085, 0xd95e40240084, 0xaa115e40600023, 0xb1735e405a0024, 0x1dd09d5e40130024, 0x1df5ec0090044, 0x11755ec0540044, 0x17c95ec00a0023, 0x134ab5ec09f0022, 0x1c50b5ec0e50024, 0x51f5f400f0045, 0x9575f40310044, 0xd535f40340043, 0x193cb5f412c0023, 0x2b5fc0180085, 0x10695fc0340044, 0x25155fc0400045, 0x109f35fc0720024, 0x185595fc09c0023, 0x1816040150085]
private def atRowPart82 : Array ℕ := #[0x23c216040e50023, 0x47bfd60400a0025, 0x7c560c00a0086, 0x5596140180044, 0xed761405a0044, 0x49e761402a0023, 0x2b60f61417d0023, 0x49d536140100024, 0x12361c0100085, 0x9e361c06a0044, 0xd2b61c01f0044, 0xed1fd61c0130023, 0x29d96240180023, 0x89d36240570023, 0x2538f6241470023, 0xca362c0310044, 0x12ead62c0e10023, 0x2224f62c12c0023, 0x9cb63400a0023, 0xf46763407e0022, 0x4d763c0280044, 0x128d63c0420045, 0xcc2d63c0880023, 0xea5763c00c0045, 0x1908f63c00a0046, 0x1bfcf63c0f60023, 0x3299163c15a0024, 0x41b64400f0045, 0x28336440090044, 0x2c32964400a0024, 0xad64c02d0084, 0x83964c01f0044]
private def atRowPart83 : Array ℕ := #[0xbcf64c0240044, 0x15e364c0360044, 0xdefb64c0730022, 0x15d4f64c0c00023, 0x250f164c18a0023, 0x876540280085, 0xb4f65404c0043, 0x1014f96540180024, 0x72d65c05b0044, 0x19d3b65c1330023, 0xbf66401f0085, 0x7d166c0180044, 0x984f66c0540023, 0x1805766c09a0023, 0x321ff66c1950024, 0x3ba1b66c00a0023, 0x15d967400f0023, 0x670f6740390023, 0x567c0150106, 0x7167c00c0085, 0x35cf67c01e0023, 0x1297167c1210023, 0x2ede767c12c0023, 0x721af67c0100024, 0xe96d6840930023, 0x6d68c0310084, 0x3d368c00c0044, 0xfd968c02d0044, 0x1695d68c15f0023, 0x5516940240043, 0x95b169404c0024, 0x9eb76940520022]
private def atRowPart84 : Array ℕ := #[0x1381d6940e80023, 0xf0e396940100023, 0x3f69c0130085, 0x2fd69c00f0044, 0x65769c0100044, 0xbd969c0570044, 0x647169c04b0023, 0xf6a40150105, 0x556a40090085, 0xf196a404b0043, 0x2deb6a400a0045, 0x1c93f6a41bc0023, 0x4b3bb6a400c0023, 0x1f16ac0060045, 0x9536ac0640044, 0xaf76ac0420043, 0xddd6b40370044, 0x11a96b40420044, 0x149376b408d0024, 0x7db6bc0250044, 0x18bb6bc0390045, 0x27a576bc1d70023, 0x313bd6bc1950022, 0x5f6c40180085, 0x93b6c40630044, 0xa496c40180045, 0x16f16c404b0044, 0x129296c40bb0023, 0x841b6cc00a0045, 0xd2ff6cc09d0023, 0xe9256cc0640024, 0x1e76d40060086]
private def atRowPart85 : Array ℕ := #[0xf916d404c0044, 0x57eb6d400f0045, 0xc48d6d404f0023, 0x2fe516d418a0022, 0x1090576d40130023, 0x9b6dc01b0084, 0x13af6dc0460045, 0x5e736dc0310022, 0x53d6e40130045, 0x2321d6e40e10023, 0x9a60b6e40100024, 0x56f401b0105, 0x90b6f40610044, 0x2df56f401f0023, 0x137a1d6f40100025, 0xec16fc0630043, 0x4f70400f0084, 0x11117040420044, 0x6de17040520023, 0x1b2b97041210023, 0x2d3797041740022, 0x8f370c0600044, 0xbe770c0280044, 0x339b70c01b0022, 0x1f2a57140fc0024, 0x4c971c0130043, 0x13857240520043, 0x1e2f7240100022, 0x80172c0280043, 0xb4972c0330044, 0x1b01b72c1410023, 0x4373400c0084]
private def atRowPart86 : Array ℕ := #[0x8c373c0090023, 0x541173c00a0045, 0x2489f73c0fa0024, 0x2e3a973c1960023, 0x9b8eb73c00c0024, 0x136574404b0044, 0x28b97440280023, 0x1bec77441290023, 0x2b26974417b0023, 0x1cf74c0100086, 0x11b974c0450043, 0xeb1b74c0060025, 0x18d8774c0c90024, 0x2933574c1530022, 0x7e7db74c00c0024, 0xa410774c00f0024, 0xc2a6774c0100024, 0x3b7540150085, 0x14afd7640f60023, 0x1ed6976410f0023, 0xb76c0160105, 0x5f76c00a0085, 0xc88776c0c30023, 0x1bc2976c0f40023, 0x757740060086, 0x18ae97740d90023, 0x4f77c0100085, 0x2c577c0130043, 0x3f177c0100044, 0x60d77c0250044, 0x159a977c0be0023, 0x477840150084]
private def atRowPart87 : Array ℕ := #[0x87b78405b0044, 0x11f97840540044, 0x1e85d7841330023, 0x9378c0180085, 0x38778c02d0044, 0xf72978c0880023, 0x23c0178c1210024, 0xaf7940060086, 0x3d979400c0045, 0xc579c01f0084, 0x14779c0220084, 0x86379c05a0044, 0x685d79c0420023, 0x94a979c0520023, 0x1884b79c17d0023, 0x457a40100085, 0x1f57a400a0044, 0x63697a40370023, 0x1a8417a419c0023, 0x2083b7a41470023, 0x521f7b40370023, 0x68457b402d0024, 0xba897b404b0023, 0x1e82d7b41da0023, 0x637bc0060086, 0xa57bc0280084, 0xc34b7bc0630024, 0x114817bc0b80023, 0x208237bc1f90023, 0x3fb7cc0130044, 0x299457cc1ba0023, 0x2dee17cc1260023]
private def atRowPart88 : Array ℕ := #[0x26d7d400f0043, 0x33f7d401b0044, 0xb737d40390043, 0xcbd7d40570044, 0x11317d40330044, 0x80c17d40600023, 0xdf7dc0250084, 0x12cd7dc04f0043, 0x2f057dc0060046, 0xa8197dc06a0023, 0x177e40060107, 0x2d7e40060106, 0x81b7e40570044, 0xc357e40520043, 0x247f77e416f0023, 0x107fb17e40150024, 0x14df7ec0420044, 0x17a97ec0460044, 0x1a1f7ec0060045, 0x123ab7ec00f0044, 0x137f40060106, 0x6d7f400c0085, 0x112f7f404c0044, 0x1fd417f41060022, 0x296a77f41ec0023, 0x5397fc0060086, 0xc7f77fc07e0023, 0x1208f7fc0c00023, 0x171c57fc0bb0024, 0xd580401b0085, 0x1958040070086, 0x1e2f18041410023]
private def atRowPart89 : Array ℕ := #[0x267d58041830023, 0x100980c04b0044, 0x1ba380c0150023, 0x4d8140130084, 0x7eb8140070045, 0xd318140450044, 0xe7b8140570043, 0xa34781c00f0045, 0x3d82400a0084, 0x8b8240130085, 0x63782402a0043, 0x78182401b0045, 0x1c7bf8240c30024, 0x1d2698240f00022, 0x582c00a0106, 0x7d382c0540044, 0xad783401b0044, 0xd6b8340340044, 0x10ca78340880024, 0x10e783c0330045, 0x107b383c0a60023, 0x167ad83c09a0024, 0x1bcfd83c0e50022, 0x37ce183c00a0024, 0x598440310085, 0x2a7918441ab0023, 0x9784c0100084, 0x39984c0160043, 0x118b84c04f0044, 0x15a584c0090044, 0xe118540280044, 0x359b85400c0044]
private def atRowPart90 : Array ℕ := #[0x47a78540460023, 0x585c00f0105, 0x4185c0240085, 0x7d85c0150084, 0x45b85c0160043, 0x7a385c0520044, 0x2a01785c1f30023, 0xc2d8640360044, 0x87938640840023, 0x1cc6b8641560023, 0x5b5d86c0090045, 0xbcaf186c0100023, 0x92f8740240043, 0xf298740370043, 0x15418740400045, 0x764987404f0023, 0xb787c0220084, 0xe77587c0e10023, 0x477788401f0024, 0x1fb0d8841510023, 0x2875388416c0023, 0x55788c0150044, 0x1fa8788c0090024, 0xe198940420044, 0x121589404c0043, 0x12bd8940460044, 0x2674589415a0023, 0xb589c0090086, 0x106989c04b0044, 0xf1ff89c0070024, 0x75b8a404f0044, 0x426b8a40220024]
private def atRowPart91 : Array ℕ := #[0x21e158a40d90023, 0x818ac0090107, 0x2678ac00f0044, 0x141f8ac0390044, 0x188d8ac0460045, 0x1a7398ac19b0023, 0x2c7278ac1300024, 0x2b98b40130044, 0x82578b40570023, 0x151e18b40ae0022, 0x1c72f8b41ba0023, 0x227298b41360023, 0xe5f8bc0070086, 0x101f8bc0360044, 0x17158bc0520045, 0x144b98bc0d80023, 0x1872b8bc0f60023, 0x338c400c0085, 0x8a38c401f0045, 0x12218c40370044, 0x4d9d8c40070046, 0x59a938c40090025, 0xd8cc0130106, 0x184a58cc0060025, 0x227118cc2170023, 0x2c97d8cc1da0023, 0x11d58d40450044, 0x1022f8d40c00023, 0x1e70d8d41120023, 0x7f4638d400c0025, 0x78dc0090105, 0xbd8dc0280085]
private def atRowPart92 : Array ℕ := #[0x207038dc0de0024, 0x1b18e400f0086, 0xa278e40250043, 0xd818e40420044, 0xf4f8e40460044, 0x91818e400c0044, 0x7138ec04c0044, 0x2047d8ec1050024, 0x21f8f40100044, 0x11b58f405a0043, 0x558fc01e0085, 0x738fc00c0085, 0x10278fc0400044, 0x1119d8fc08d0022, 0x1c6e78fc11e0023, 0x6fb90404b0044, 0xa2590401f0044, 0xab839040450023, 0x170bd9041120023, 0x186e39040dc0023, 0x8d90c01e0085, 0x3ab90c0090044, 0x11d990c0450044, 0x9d1190c0750023, 0x1624b90c08e0023, 0x1f91d90c00a0024, 0x79140150106, 0x5b9140180084, 0x46e791402d0023, 0x9d791c0250044, 0xc2991c0390044, 0x4b9240220084]
private def atRowPart93 : Array ℕ := #[0x759240070086, 0x6279240130044, 0xe6cd9240630024, 0x146c79240b80023, 0x19f5f9240d20024, 0x792c0180105, 0xd3992c02a0044, 0x126b99340a60023, 0xab93c01b0084, 0x5f193c0240043, 0x10b9f93c0c70023, 0x15cd593c0e80023, 0x22994400a0044, 0x37f394402a0023, 0x804d9440070046, 0x5f94c00f0086, 0x3a794c0090085, 0x404994c00a0045, 0x3667d94c1740024, 0x4595400f0085, 0x939540100085, 0x5259540130043, 0x62d9540150044, 0x92195404b0044, 0xb3d9540250044, 0x42d95c01f0044, 0xc9d95c0420044, 0x469f95c0450023, 0xbbed95c0610022, 0x13a4195c09f0024, 0x2268195c15a0023, 0x19640070207]
private def atRowPart94 : Array ℕ := #[0x66959640640023, 0xc68f9640700023, 0xeea396400f0045, 0x3066b96414b0024, 0x7b96c01e0084, 0x90996c0370044, 0x4159740340044, 0x21597c01e0086, 0x4df97c00c0085, 0x68397c0460044, 0x168e397c0f00023, 0x867398404c0023, 0xf9798c0450044, 0x111d98c0570043, 0x911598c04b0022, 0x1066398c0ff0023, 0x2cad998c11e0023, 0x66b9940450044, 0x1265999411e0023, 0x30d9d9941ad0023, 0x17799c0130044, 0x110d99c0420044, 0x1176399c00f0044, 0x3e59a40180044, 0x12a99a40540044, 0x171d9a40390044, 0x46579a40280023, 0x7ba99a40400022, 0x945c79a40130024, 0x6b9ac01b0085, 0xb999ac01b0045, 0x41639ac0310023]
private def atRowPart95 : Array ℕ := #[0x1863b9ac17b0023, 0x1067c39ac0130024, 0x26499b40160023, 0xe63d9b40090024, 0x2489d9b41410023, 0xa39bc0250085, 0x1b19bc00c0044, 0xb2f9bc0360044, 0xc019bc0370044, 0x1c6279bc1b90023, 0x2175d9bc1260023, 0x2861b9bc1960023, 0x7d9c40040086, 0xf59c400c0086, 0x399cc00c0085, 0x1ef9cc0070085, 0x79b9cc0280044, 0x70059cc0390024, 0x1b4dd9cc0f00023, 0x2f0af9cc1830022, 0xb179d405b0044, 0x50d19d402a0022, 0x1f9dc0130106, 0x3b9dc00a0085, 0xa19dc01e0084, 0x6239dc0420044, 0x126119dc07e0024, 0x245ff9dc2350023, 0xad7bf9dc00f0024, 0x39e400a0105, 0x5d9e402a0084, 0x2f1f9e40040086]
private def atRowPart96 : Array ℕ := #[0x1211d9e409f0023, 0x2db439e41780022, 0x39d9ec01e0044, 0x3b659ec01f0022, 0xefdd9ec0840023, 0x7919f40130044, 0xa259f40180044, 0xd6d9f404b0045, 0xc5ff9f40070025, 0x20f0f9f40d30023, 0xdefd79f40100023, 0x10a5a040460043, 0x5c1da040330023, 0x1f22ba041720023, 0x24361a041810023, 0x3a5c1a0418f0024, 0x5f3a0c0400044, 0x2adda0c0180023, 0x145d7a140cd0023, 0x1231a1c0340045, 0x1085a240540043, 0x9b1fa2c0100044, 0x2c5a7a2c18f0023, 0x355a340130045, 0x427a340150043, 0xeefa340310044, 0xcaaba340870023, 0x165b5a340e10023, 0x47a3c00a0085, 0xe33a3c0370044, 0x2a599a3c17d0023, 0xf93a4404b0044]
private def atRowPart97 : Array ℕ := #[0x121a4c0070086, 0x33da4c0100044, 0x9cda4c02d0044, 0x118909a4c0100024, 0x83a540160084, 0x317a540090085, 0x3665a5400a0045, 0x2e091a541740024, 0x5dd37a5400a0025, 0xa35a5c01f0045, 0x25a1a5c0250023, 0x15345a5c0880023, 0x27027a5c1410022, 0xa87a640400044, 0x4da6c0100085, 0x658da6c0630023, 0x2456fa6c1470023, 0x2c0d5a6c11a0023, 0x62fdba6c00c0024, 0x13a7400c0106, 0x1257a740340044, 0x127efa740dc0023, 0x25abba741360022, 0x3779da741630023, 0xba7c0100105, 0xea7a7c0640044, 0x22561a7c1350023, 0x35a840130085, 0xc56fa840c00023, 0xb8ba8c02a0043, 0x2571a8c0180023, 0x27b73a8c1410024]
private def atRowPart98 : Array ℕ := #[0x61fa940180044, 0x8b3a940280044, 0xa57a9404c0044, 0x1c54fa9411d0023, 0xe9239a940130024, 0xf5a9c0060086, 0x491a9c01f0043, 0x12551a9c11d0023, 0x975aa40390043, 0x1005aa405b0043, 0x14547aa413c0023, 0x8c5aac00c0086, 0x2065aac0160023, 0xc2d1aac0090024, 0x10543aac0700024, 0x139ffaac00f0046, 0x1c537aac0ff0023, 0x5ab40160106, 0x54bab40390044, 0x659ab401e0044, 0x1301ab40540044, 0x895fdab400f0025, 0xedabc01e0085, 0x7209abc00c0045, 0xff1fbabc00f0025, 0xba1ac40250044, 0xe5fac40390044, 0xa6abac400c0045, 0x309f7ac41ab0023, 0x12e9acc0390045, 0x1865acc0450044, 0x652dacc0400023]
private def atRowPart99 : Array ℕ := #[0x1e515acc1d70023, 0x7a1ad40250044, 0xf297fad40100024, 0x451fadc01e0024, 0xb99badc00f0044, 0x1650dadc0c90023, 0x27637adc15a0023, 0x51bae40370044, 0x5db3ae40460023, 0x27aec0160085, 0x5daec00a0085, 0x135aec00f0086, 0x9a5aec0420044, 0x2c73aec01e0023, 0x850baec0540023, 0x1add5aec00c0046, 0x1ef9faec0ff0022, 0x79af40240085, 0xeed5af409f0023, 0x1e277af400c0024, 0x503afc0360044, 0x689afc0180043, 0xc65afc05b0044, 0x1223afc05a0043, 0x1743b040460045, 0x17ff7b040d30023, 0x1da33b040f40022, 0xb83b0c02d0043, 0x104e3b0c0930023, 0x14eb7b0c0b80023, 0x19fedb0c1350023, 0x707b140250044]
private def atRowPart100 : Array ℕ := #[0x905b1401b0044, 0x11d77b1409d0023, 0xaa1b1c0400043, 0xe4d5b1c0810023, 0x264bdb1c1060024, 0x2e9a1b1c00c0024, 0x3c71db1c00f0024, 0x49b240160085, 0x67fb2401e0044, 0x11fbb240460043, 0x65b2c00f0085, 0x4d3b2c0340044, 0x89b7b2c04c0023, 0x9b340160105, 0xbe7b3400a0085, 0xea3b340420044, 0x5877b340310023, 0x1af5bb340de0022, 0x264a5b341810023, 0x31b3c00f0085, 0x469b3c0150044, 0x2737b3c0160023, 0x14941b3c0840023, 0x25fb1b3c1330024, 0xa1b4402a0084, 0x4bbb440330044, 0x803b440360043, 0x1673b4404b0044, 0x13acfb440ea0023, 0x20009b440cd0023, 0x3b4c00c0105, 0x10bb4c0240085]
private def atRowPart101 : Array ℕ := #[0x84abb4c04b0023, 0x199efb4c0d30022, 0x1a499b4c0b40024, 0x13086fb4c0160024, 0x91b5400f0085, 0x28483b541950023, 0x36d99b5415f0023, 0x6bb5c0160085, 0x89b5c0280084, 0x287b5c0090086, 0x649db5c0390023, 0x13d7b640310044, 0x145bb6404c0044, 0x2499b640240023, 0x14487b6408b0024, 0xe6fbb6c0750024, 0x48bb740310044, 0xf35b740400043, 0x17bdb7404b0044, 0x106f1b740af0023, 0x1a95db7413c0023, 0x915b7c01e0044, 0x2481b7c0150023, 0x847bb7c0810023, 0xd5b1b7c09f0023, 0x1c953b7c1300023, 0x37b8400a0084, 0xb0bb840370043, 0x5b8c0100106, 0xe5b8c0180084, 0xbd5b8c0220045, 0xc11b8c01e0044]
private def atRowPart102 : Array ℕ := #[0x12461b8c0b80023, 0x8db940160086, 0x6e1b9402a0044, 0x8fdb940280044, 0x1137b940540044, 0x8463b940390024, 0xe45db940de0023, 0xf5ba401f0085, 0x89fba40070086, 0x81ddba40420024, 0x8d77ba40390023, 0x66863ba400c0024, 0x75bac0180085, 0x2451bac0100024, 0x381fbac00a0044, 0x509dbac0360023, 0x19575bac0cd0024, 0x7bb400f0105, 0x7093bb40540023, 0x16435bb415a0023, 0x2e41dbb41d10023, 0x29bbc0130084, 0x30413bbc14a0024, 0x279bc400c0044, 0x1719bc40360044, 0x12ed3bc409c0022, 0x297c3bc41b90023, 0x1c417bcc1b70023, 0x33649bcc0090025, 0x42bbd402d0044, 0x1a51bd404b0045, 0x18413bd40070025]
private def atRowPart103 : Array ℕ := #[0x2a401bd41210024, 0xe7bdc0180085, 0xc81bdc02a0044, 0xcabbdc00c0085, 0x1cbfbdc00f0024, 0x11967bdc0090023, 0x8dbe400f0084, 0xa81be401e0044, 0xe4dbe40330045, 0x1069be404f0044, 0xdf21be40a60023, 0x13057be409a0024, 0x223f9be42140023, 0x2f383be400a0024, 0xebdbec04b0043, 0x183fbbec0f40023, 0xfbf40160106, 0x99bf40090086, 0xeb5bf40390044, 0x876b7bf400c0024, 0x331bfc00f0044, 0xa69bfc0330044, 0x81c0c0130085, 0xabc0c0220085, 0x885c0c0220044, 0x2215bc0c1950023, 0xdfc140180085, 0x8d7c140700044, 0x8875c140370023, 0x9bc1c0100085, 0x3e3c1c02a0044, 0x7a03c1c05b0023]
private def atRowPart104 : Array ℕ := #[0x183cbc1c0a60024, 0xd923c240700022, 0x104f7c2400f0044, 0x1f605c240c90023, 0x577c2c0250043, 0x1021c2c05a0045, 0x68b9c2c0460023, 0x2accdc2c1120023, 0x2f269c2c17d0024, 0xcd831c2c00f0024, 0x2f9c3400c0043, 0x3cbc340070045, 0x12b1bc340c70023, 0x1bc3c0070107, 0x7bc3c0240084, 0x639c3c04f0044, 0xd9bc3c04c0045, 0xe6dc3c0520043, 0x217c4400a0044, 0x1bc3dc4414a0023, 0x2b8e5c4400c0023, 0x3b3c4c0280044, 0x971c4c0250043, 0xb333c4c00c0045, 0xc3a7c4c0540024, 0x1e395c4c1300023, 0xd83c540520044, 0x14e5c540100023, 0x661bc540340024, 0xae4bc5405a0022, 0x15c5c0070106, 0x1b9c5c0180085]
private def atRowPart105 : Array ℕ := #[0x673c5c0220044, 0xcc7c5c02a0044, 0xdc640100105, 0x53c640160084, 0x1f7c640090085, 0x28d4bc6414a0024, 0x609c6c0220045, 0x98dfc6c04f0022, 0x20373c6c1440023, 0x7c7401e0106, 0x7fc7401f0084, 0x15bc740130085, 0x28fc7400a0044, 0x877c7400f0045, 0x4387c740420023, 0x22acbc7419c0023, 0x3bc7c01b0084, 0x77c7c0130084, 0x8fc7c0150085, 0x637dc7c0610023, 0x1571fc7c0ff0023, 0x9c8401b0106, 0x5f1c840310044, 0xf6fc840370045, 0x2bbedc841d10023, 0x85fc8c0330044, 0x1723c8c0420045, 0xa369c8c09f0023, 0x13a3bc8c07e0023, 0x2e345c8c13c0024, 0x77c9401e0085, 0x36bc940250044]
private def atRowPart106 : Array ℕ := #[0xacdc940130045, 0xce9c9401e0045, 0x169dc940400044, 0xc35fc940be0023, 0x1f103c940c70023, 0x75c9c0160084, 0x93c9c01e0085, 0x6e7c9c01b0044, 0x102fc9c04f0044, 0x6e07c9c0390022, 0x2282dc9c1170024, 0x9fca40090085, 0x1034bca40fc0023, 0x353cac0240044, 0x1d93cac0450044, 0x1c5adcac1510023, 0x2432fcac16c0023, 0x3cb40130105, 0x4efcb400f0044, 0x765cb40250043, 0x7ddcb40180045, 0xe9dcb40310044, 0x1017cb40330044, 0xf201cb40b40023, 0xc67cbc0370044, 0xdedcbc0360044, 0x22321cbc0ea0024, 0xde5cc404f0043, 0x18323cc41780023, 0x27ccc00a0084, 0xb67ccc0220044, 0x11eb39ccc0100024]
private def atRowPart107 : Array ℕ := #[0xf79cd401b0045, 0x323cdc0220044, 0xbffcdc02d0044, 0x1e305cdc1d50023, 0x2d6a7cdc16f0024, 0x4bce400c0086, 0x2dc3ce40180022, 0x1608fce41060023, 0x7cec0150105, 0xc37cec0250045, 0x222f1cec2130023, 0xa4d19cec0100023, 0x11cfcf401f0045, 0x7e71cf40330023, 0x242e7cf42320023, 0x579cfc0100045, 0x795cfc0340044, 0x51dd040090085, 0x10a9d0c0420044, 0x1625d0c0460044, 0x15df1d0c0b10024, 0xc771d140100045, 0x27189d1413c0024, 0x7cfd1c0630044, 0xd8dd1c0450043, 0x1369d1c04b0044, 0x79d5d1c00c0045, 0xa2d9d1c0460024, 0xfb71d1c0bb0023, 0x60ba7d1c00c0024, 0x1fd2400a0106, 0x2dbd2401f0044]
private def atRowPart108 : Array ℕ := #[0x27c5d2401e0023, 0x3d2c00f0106, 0x2c2a7d2c1bc0023, 0x96ce7d2c00f0023, 0x46fd3401b0043, 0xae1d340390044, 0x15b53d340e70023, 0x5d3c0090106, 0xa7d3c0220085, 0x1b5d3c0150086, 0x2c3d3c01e0044, 0x1079d3c0360044, 0x21db5d3c1680023, 0x26eebd3c1560023, 0x531d440420044, 0x13f5d440390045, 0xf8d3d4407e0024, 0x92cb5d4400f0024, 0x3dd4c0220085, 0x4abd4c0100044, 0x8cbd4c0160044, 0xd5dd4c04c0043, 0xf01d4c05b0044, 0x130183d4c0180024, 0x89d540180084, 0x9653d540700023, 0x1db2bd541050023, 0xcd175d540100024, 0xabd5c00a0086, 0xad7d5c0360043, 0x1a9ebd5c0ea0023, 0x25d640150085]
private def atRowPart109 : Array ℕ := #[0xc7d6401b0085, 0x319d6400c0044, 0x796fd640310023, 0x1355d6c0460043, 0x18b9d6c00a0045, 0x1476bd6c0b40023, 0x9cfd7400a0086, 0x2289d740220023, 0x1e6ffd740c30023, 0x26265d741050024, 0x93b5d7c04b0024, 0xe4ebd7c07e0023, 0x1d88dd7c15f0023, 0x27bd8401b0044, 0xd25d840330044, 0x1bcbd840400045, 0x6275d840600023, 0xb3abd840630023, 0x13d387d840150024, 0x7bd8c01f0085, 0xb1d8c0240085, 0x4e9d8c0180044, 0xd59d8c01f0045, 0x14bbd8c0520044, 0x3135d8c0250023, 0x20253d8c0dc0024, 0xe5d940240084, 0xb8fd9404f0044, 0x1945d9404c0045, 0x1d7dd940330045, 0x512bd9402d0023, 0x38f53d9400c0023]
private def atRowPart110 : Array ℕ := #[0xd0dd9c0370043, 0x5dfda401f0044, 0xdd7da40360043, 0xe24dda40dc0023, 0x31dac0090084, 0x157dac00c0086, 0x59bdac0220043, 0x2e225dac19f0023, 0x24bdb40070045, 0xcf5db40420043, 0x1fd3db40370045, 0x2e97db40180024, 0x12239db411a0023, 0x144fdbc04f0043, 0x2241dbc0160023, 0x235d1dbc1780023, 0xaddcc02a0084, 0xb9dcc01b0085, 0x233dcc0180044, 0x341dcc00c0045, 0x2a209dcc17b0023, 0x9dd40130105, 0x69dd40250085, 0x87dd401b0085, 0x6bddd401b0044, 0xe21ddd40610024, 0x1a211dd41960023, 0xe53ddc0340043, 0x421fddc02a0023, 0x12b35ddc0780023, 0x3bfde40130043, 0xcc5de40700043]
private def atRowPart111 : Array ℕ := #[0xfd1de40460044, 0x10dfde404c0044, 0x29dec0040107, 0xbd1bdec07e0023, 0x10e51dec0c90023, 0x201f3dec1f30023, 0x871df401b0044, 0x16c9df40450044, 0xdd11df40700024, 0x17f7ddf40ff0023, 0x34f8ddf41530023, 0x203dfc0160044, 0x361cddfc1720024, 0x68de0402d0044, 0xbd3e040610044, 0xec7e0402a0044, 0x21f9e0400f0024, 0xec43e040100045, 0x4fe0c0150084, 0x221d1e0c1330023, 0x1ebe140150044, 0x94de1402d0044, 0x12cbe140390044, 0x5de1c00f0084, 0x459e1c0240044, 0x142be1c0420044, 0x81dbe1c0520023, 0x201c3e1c1210023, 0x7e2400c0106, 0x55e240150084, 0xa933e2407e0023, 0xc5e2c0280085]
private def atRowPart112 : Array ℕ := #[0x77f3e2c0060025, 0x1e1b5e2c10f0023, 0xecde3402d0044, 0x15f9e340520044, 0x5be3c0150085, 0x29f23e3c1530024, 0xbe440150106, 0x8fe440180084, 0x1bbe440130044, 0x6f6be4402d0023, 0xfb081e440100024, 0x8de4c0130084, 0x951e4c0220043, 0x697e5401e0044, 0xc55e540340043, 0x28183e540070025, 0x10de5c0220085, 0xc4de5c0460043, 0x4415e5c0330023, 0x1818be5c0d90023, 0x2cdc5e5c18a0023, 0x3e640060207, 0x1f5e640180086, 0x9cfe640420043, 0x12d5e6400a0024, 0x29c85e6416f0023, 0x34a8be641510023, 0x463e6c0100045, 0x751e6c0160044, 0xd537e6c08e0023, 0x1617de6c0c70023, 0x5e740100105]
private def atRowPart113 : Array ℕ := #[0xb9e740130085, 0x6d1e740150044, 0x104fe7405b0045, 0x19799e7410f0023, 0xcfe7c02a0085, 0xa4de7c0360044, 0xb5be7c0450044, 0xe175e7c08e0023, 0x1416fe7c00a0024, 0x208c5e7c11e0023, 0x4177e840400023, 0x173e8c0100044, 0x731e8c0240043, 0x1a645e8c0e80023, 0xde940130105, 0x99e940280084, 0xc15e9406a0043, 0x8163e9407e0023, 0x17505e940cd0023, 0x10d40fe9400f0025, 0x64fe9c0340044, 0xdb1e9c0420044, 0x6505e9c00a0045, 0xa159e9c09d0023, 0x15bea400f0044, 0x7afea401e0044, 0x8bdea40310045, 0x1ee3ea40150023, 0x104cfea40100045, 0xd5eac01f0085, 0xe1feac0450044, 0x33eb40100106]
private def atRowPart114 : Array ℕ := #[0xb005eb40610023, 0x1013beb40fa0023, 0x1a3a7eb41170023, 0x1f4ddeb41740023, 0x2e87feb41780024, 0x71ebc0330084, 0x44febc0100043, 0xd13ebc0310044, 0x1511ebc0340044, 0x613debc02a0024, 0x7ec5ebc0460023, 0x3b1ec40150045, 0xa7ecc0090106, 0x54decc0150043, 0x1c45ecc0100023, 0xa129ecc05b0023, 0x28ec1ecc1060023, 0x39edc0070107, 0x51edc0180084, 0x1a109edc1950023, 0x7f8dee400a0045, 0x2636bee41c60023, 0xe9eec01f0084, 0x113eec00c0044, 0x10e5eec04f0044, 0x610deec0370023, 0x18fbfeec1290023, 0x10a1ef404c0044, 0x7efc0160106, 0x3defc00f0107, 0x80befc0030087, 0x8e3efc01e0044]
private def atRowPart115 : Array ℕ := #[0x40ffefc0250023, 0x160edefc0de0023, 0x280dbefc1120024, 0x85df0406a0044, 0x9f0c00f0106, 0xb9df0c0310043, 0x20f1f0c0130023, 0x751f140240044, 0x91ff140370043, 0xb95f1402d0044, 0x14b9f1404b0043, 0x14b939f140100024, 0x10aabf1c0870024, 0x1fe4df1c17b0023, 0x1215f240570044, 0x36fff240250023, 0x12aa1f240de0023, 0x21e43f241120024, 0x79f2c0130086, 0x3847f2c0090044, 0xf961f2c0a60023, 0x11c2ff2c0720023, 0x1c0b7f2c0c00024, 0xe81f340630044, 0xe243f3400c0045, 0x1d2f7f340bb0023, 0x14f1f3c0460044, 0x1a0a9f3c1060023, 0x42df440100044, 0x9dff4401e0045, 0xb65f440640043, 0x743f4c0310043]
private def atRowPart116 : Array ℕ := #[0x321f540280044, 0x12f3f5404b0044, 0x15fff540070045, 0x20a9f540150023, 0xa58df540540024, 0x1992ff541300023, 0xc583f5c0930023, 0x1c087f5c11a0023, 0x5f640130105, 0x430df6402d0023, 0x3006bf641b00023, 0xa6bf6c01e0045, 0xb3df6c0400043, 0x1056ff6c0ae0023, 0x21d29f6c0090024, 0xc7f740250084, 0xef5f740460044, 0x1cabf740420045, 0xa081f740450024, 0x2e05df7419e0023, 0x315aff741960022, 0x47f7c0090106, 0x4f1f7c00a0086, 0xb2df7c0390043, 0x28a33f7c1b00023, 0x2f1f840160044, 0xe6df840420044, 0xfb7f840390043, 0x11b5f840090045, 0xb643f8400c0044, 0x235f8c01b0086, 0x6d9f8c0160044]
private def atRowPart117 : Array ℕ := #[0x13411f8c0e50023, 0x26a25f8c00a0025, 0x39cbff9400a0024, 0xa3bf9c0540044, 0xb0df9c0610043, 0x1172df9c0700023, 0x20043f9c1420023, 0x32031f9c1560024, 0x1519fa404b0045, 0xa051fa409c0023, 0x13723fa40070025, 0x28033fa41680023, 0x6a7fac0180045, 0xd9dfac0330044, 0xc047fac0bb0023, 0xa23fb40310044, 0xd17fb40400044, 0x26025fb41560023, 0x2c01ffb412d0024, 0x33b85fb414b0023, 0x22021fbc1560023, 0x103003fbc0100023, 0x9b9fc40330044, 0xcef3fc409a0023, 0x201bffc400a0023, 0x24017fc41440023, 0x4c5fcc0100044, 0xcfffcc0250044, 0xd53fcc0060045, 0xeee9fcc0790024, 0x409fd40100044, 0xafffd40250044]
private def atRowPart118 : Array ℕ := #[0x16015fd41560023, 0xacdfdc02a0044, 0xe15fdc0460043, 0x31619fdc18f0024, 0x891e3fdc0100024, 0x291fe40100044, 0x9f3fe407e0044, 0x6aa5bfe40100023, 0x4fffec0250044, 0x16edfec0450045, 0x11d8bfec0be0023, 0x2aa93fec15f0022, 0x66bfff400a0044, 0xbfffff40790023, 0xffffc0250085, 0x69d5ffc04f0023, 0xf3c3ffc0100044]
def atRow (i : ℕ) : ℕ :=
  let j := i/32
  (if j<59 then (if j<29 then (if j<14 then (if j<7 then (if j<3 then (if j<1 then atRowPart0 else (if j<2 then atRowPart1 else atRowPart2)) else (if j<5 then (if j<4 then atRowPart3 else atRowPart4) else (if j<6 then atRowPart5 else atRowPart6))) else (if j<10 then (if j<8 then atRowPart7 else (if j<9 then atRowPart8 else atRowPart9)) else (if j<12 then (if j<11 then atRowPart10 else atRowPart11) else (if j<13 then atRowPart12 else atRowPart13)))) else (if j<21 then (if j<17 then (if j<15 then atRowPart14 else (if j<16 then atRowPart15 else atRowPart16)) else (if j<19 then (if j<18 then atRowPart17 else atRowPart18) else (if j<20 then atRowPart19 else atRowPart20))) else (if j<25 then (if j<23 then (if j<22 then atRowPart21 else atRowPart22) else (if j<24 then atRowPart23 else atRowPart24)) else (if j<27 then (if j<26 then atRowPart25 else atRowPart26) else (if j<28 then atRowPart27 else atRowPart28))))) else (if j<44 then (if j<36 then (if j<32 then (if j<30 then atRowPart29 else (if j<31 then atRowPart30 else atRowPart31)) else (if j<34 then (if j<33 then atRowPart32 else atRowPart33) else (if j<35 then atRowPart34 else atRowPart35))) else (if j<40 then (if j<38 then (if j<37 then atRowPart36 else atRowPart37) else (if j<39 then atRowPart38 else atRowPart39)) else (if j<42 then (if j<41 then atRowPart40 else atRowPart41) else (if j<43 then atRowPart42 else atRowPart43)))) else (if j<51 then (if j<47 then (if j<45 then atRowPart44 else (if j<46 then atRowPart45 else atRowPart46)) else (if j<49 then (if j<48 then atRowPart47 else atRowPart48) else (if j<50 then atRowPart49 else atRowPart50))) else (if j<55 then (if j<53 then (if j<52 then atRowPart51 else atRowPart52) else (if j<54 then atRowPart53 else atRowPart54)) else (if j<57 then (if j<56 then atRowPart55 else atRowPart56) else (if j<58 then atRowPart57 else atRowPart58)))))) else (if j<89 then (if j<74 then (if j<66 then (if j<62 then (if j<60 then atRowPart59 else (if j<61 then atRowPart60 else atRowPart61)) else (if j<64 then (if j<63 then atRowPart62 else atRowPart63) else (if j<65 then atRowPart64 else atRowPart65))) else (if j<70 then (if j<68 then (if j<67 then atRowPart66 else atRowPart67) else (if j<69 then atRowPart68 else atRowPart69)) else (if j<72 then (if j<71 then atRowPart70 else atRowPart71) else (if j<73 then atRowPart72 else atRowPart73)))) else (if j<81 then (if j<77 then (if j<75 then atRowPart74 else (if j<76 then atRowPart75 else atRowPart76)) else (if j<79 then (if j<78 then atRowPart77 else atRowPart78) else (if j<80 then atRowPart79 else atRowPart80))) else (if j<85 then (if j<83 then (if j<82 then atRowPart81 else atRowPart82) else (if j<84 then atRowPart83 else atRowPart84)) else (if j<87 then (if j<86 then atRowPart85 else atRowPart86) else (if j<88 then atRowPart87 else atRowPart88))))) else (if j<104 then (if j<96 then (if j<92 then (if j<90 then atRowPart89 else (if j<91 then atRowPart90 else atRowPart91)) else (if j<94 then (if j<93 then atRowPart92 else atRowPart93) else (if j<95 then atRowPart94 else atRowPart95))) else (if j<100 then (if j<98 then (if j<97 then atRowPart96 else atRowPart97) else (if j<99 then atRowPart98 else atRowPart99)) else (if j<102 then (if j<101 then atRowPart100 else atRowPart101) else (if j<103 then atRowPart102 else atRowPart103)))) else (if j<111 then (if j<107 then (if j<105 then atRowPart104 else (if j<106 then atRowPart105 else atRowPart106)) else (if j<109 then (if j<108 then atRowPart107 else atRowPart108) else (if j<110 then atRowPart109 else atRowPart110))) else (if j<115 then (if j<113 then (if j<112 then atRowPart111 else atRowPart112) else (if j<114 then atRowPart113 else atRowPart114)) else (if j<117 then (if j<116 then atRowPart115 else atRowPart116) else (if j<118 then atRowPart117 else atRowPart118)))))))[i%32]?.getD 0
private def offsetWordPart0 : Array ℕ := #[0x240021001c00160010000b00070000, 0x3d0038003700360032002e002a0027, 0x52004f004d004d004900450042003f, 0x7700750071006b00630060005b0057, 0x9900930091008e008b00880084007f, 0xb500b400ae00a800a5009d009b009a, 0xd700d000cc00c900c800c400be00bb, 0xf000ec00e800e400df00da00da00d7, 0x1060105010000fe00fc00f800f500f2, 0x12e01280123011c01160111010d0109, 0x1450142013c01390138013501340130, 0x1650161015d015901570152014e0149, 0x18501820180017c0178017201710169, 0x1a401a1019c019801930191018f0188, 0x1c601c201bb01b601b001ae01ac01a8, 0x1e101dd01d801d601d401d101ce01c8, 0x1fb01f301ef01ed01ec01e901e601e4, 0x2140212020f020902050204020101fe, 0x231022d022702250222021c021b0217, 0x24e024902440240023f023d02390234, 0x274026f026d0267025f025e02560251, 0x2990295028d02870282027e027b0278, 0x2b802b602af02ad02a902a502a0029d, 0x2da02d502d302d002ce02c902c502c0, 0x2fd02f902f402f002eb02e702e302df, 0x3150313030f030e030d030803070301, 0x3350330032d032a03250321031d031a, 0x34e034b03470343033f033c033a0336, 0x3650364035f035c035a035903570351, 0x382037c037a037603750372036e0368, 0x39c0399039503940390038c03850384, 0x3c903c203be03ba03b403ae03a603a2]
private def offsetWordPart1 : Array ℕ := #[0x3ef03e903e303df03da03d703d303ce, 0x40c040904070402040003fc03f903f4, 0x42d042b04270422041c041a04130410, 0x4560452044d04480443043c04380433, 0x47a04750471046e046a0466045f045b, 0x4920490048d048c048804860483047e, 0x4b404af04a804a4049e049c04990493, 0x4d004cd04c904c304c104bf04bb04b7, 0x4f204ee04ea04e704e304de04da04d6, 0x510050e05090504050004fa04f904f6, 0x5330531052e052a0524051f051b0512, 0x553054f054905440542053e053c0537, 0x56f056b05670560055d055905550553, 0x5960593058e0587057d057705730570, 0x5ab05a905a605a305a1059c059a0597, 0x5d005cb05c605c205bd05b905b605b1, 0x5eb05e805e305e205df05dc05d605d4, 0x60a0606060105fc05fa05f705f405f0, 0x6250621061d061906140611060e060b, 0x6480641063e063c06370630062c0628, 0x6640660065d0657065406520650064b, 0x67c067806760670066b066b06680665, 0x6940691068f068d068a068706850681, 0x6a906a706a606a406a2069e069b0698, 0x6c606c306c006bd06b806b606b006ae, 0x6e706e206dd06d906d706d306d006cd, 0x70b07090705070006fe06f806f306ed, 0x72f072a07260722071c07180713070e, 0x756074e074a07450740073d07390735, 0x77b077907750770076a0763075c0759, 0x791078e078d078b078907870784077e, 0x7ae07aa07a407a0079a079807960793]
private def offsetWordPart2 : Array ℕ := #[0x7c407c107bd07ba07b707b407b307b1, 0x7e507e207dd07d907d407cf07cd07cb, 0x7fd07fc07fa07f407f107ee07ea07e6, 0x819081908150811080e080a08050802, 0x835083308310831082c0825081f081b, 0x85608520850084d084a08470841083c, 0x873086f086b086708640862085e0859, 0x88c0889088508830881087e08790876, 0x8a808a508a508a1089b089808940890, 0x8be08bc08b808b508b308b208ae08aa, 0x8dc08d608d208ce08cc08c908c408c1, 0x8fd08f808f508f308ed08e708e308e0, 0x9170912090d090a0906090409020901, 0x9350932092e092b09270923091d0919, 0x94d094b0947094409420941093e093b, 0x96a096709630962095b095809530952, 0x987098509830980097c09780973096e, 0x9a3099f099d099b09960992098c0987, 0x9b609b509b209b009ad09aa09a909a6, 0x9cc09c909c809c809c609c209bd09ba, 0x9ed09e909e709e109de09d709d609d0, 0xa040a020a0109fd09f909f709f509f0, 0xa220a220a1e0a1a0a150a100a0c0a09, 0xa3a0a360a310a2c0a2b0a290a280a25, 0xa540a520a4f0a4c0a480a430a420a3f, 0xa720a700a6b0a6a0a680a650a5e0a5b, 0xa930a900a8d0a870a820a7d0a790a78, 0xaaf0aab0aab0aa80aa50a9f0a9c0a97, 0xac00abf0abc0aba0ab90ab80ab50ab0, 0xada0ad80ad40ad20ad20ad10ac90ac5, 0xaf80af40af40aef0ae90ae70ae30adf, 0xb190b140b100b0a0b060b000afd0afd]
private def offsetWordPart3 : Array ℕ := #[0xb330b300b2e0b280b270b230b210b1d, 0xb500b4c0b4a0b470b410b3e0b3a0b38, 0xb6c0b670b610b5e0b5b0b570b550b52, 0xb8a0b880b860b810b7e0b7a0b760b71, 0xba80ba70ba50b9f0b9d0b9a0b940b8f, 0xbc70bc60bc40bbf0bb90bb30baf0bac, 0xbe50be20bdd0bd70bd40bd10bcc0bcb, 0xc0b0c050c020bfd0bf60bf40bee0bec, 0xc1c0c170c150c140c130c120c100c0b, 0xc380c330c2e0c2d0c290c240c200c1f, 0xc560c510c4b0c480c450c400c3d0c3b, 0xc740c710c690c670c630c610c5d0c59, 0xc930c8d0c8a0c870c820c7f0c7b0c78, 0xcb50cb00caf0cab0ca70ca40c9e0c98, 0xcd50cd10ccc0cc70cc70cc10cbc0cba, 0xcf40cf00cee0ce60ce10cdd0cdb0cd7, 0xd0d0d0a0d040d010cfd0cfa0cf60cf6, 0xd300d290d260d220d1e0d1a0d150d12, 0xd580d510d4d0d4b0d450d3e0d390d35, 0xd6f0d6c0d680d650d610d600d5d0d5b, 0xd870d840d810d7e0d770d750d720d71, 0xdaa0da60da30d9f0d9c0d980d920d8e, 0xdcd0dc80dc40dc10dc00dba0db30dad, 0xdeb0de60de20dde0ddb0dd50dd00dd0, 0xe040e020dff0dfc0df70df40df20ded, 0xe240e1f0e1b0e150e100e0d0e0b0e06, 0xe450e3f0e3d0e380e340e2e0e2b0e2a, 0xe5c0e5b0e560e540e510e510e4c0e4b, 0xe7a0e770e720e6e0e6c0e670e640e63, 0xe950e8f0e8b0e880e860e800e7f0e7c, 0xeb40eaf0eac0ea80ea30ea20e9e0e99, 0xece0ecc0ec80ec50ec10ebe0eba0eb6]
private def offsetWordPart4 : Array ℕ := #[0xed1]
def offsetWord (i : ℕ) : ℕ :=
  let j := i/32
  (if j<2 then (if j<1 then offsetWordPart0 else offsetWordPart1) else (if j<3 then offsetWordPart2 else (if j<4 then offsetWordPart3 else offsetWordPart4)))[i%32]?.getD 0
private def offset (k : ℕ) := (offsetWord (k/8) >>> (16*(k%8)))%65536
private def seek (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 3793
  | fuel+1, i => if atRow i/1073741824=b then i else seek b fuel (i+1)
def index (b : ℕ) : ℕ :=
  let k := b/2%1024
  seek b (offset (k+1)-offset k) (offset k)
def rowOK (i : ℕ) := FourFront.packedCheck (atRow i)
def known := FourFront.hit atRow index 3793

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b000 : RowCertificate rowOK 0 16 :=
  ⟨rowBlock_sound rowOK 16 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b001 : RowCertificate rowOK 16 17 :=
  ⟨rowBlock_sound rowOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b002 : RowCertificate rowOK 17 29 :=
  ⟨rowBlock_sound rowOK 12 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b003 : RowCertificate rowOK 29 50 :=
  ⟨rowBlock_sound rowOK 21 29 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b004 : RowCertificate rowOK 50 51 :=
  ⟨rowBlock_sound rowOK 1 50 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b005 : RowCertificate rowOK 51 67 :=
  ⟨rowBlock_sound rowOK 16 51 (by decide +kernel)⟩
theorem group000 : RowSpan rowOK 0 67 := (RowSpan.join (RowSpan.join b000.checked (RowSpan.join b001.checked b002.checked)) (RowSpan.join b003.checked (RowSpan.join b004.checked b005.checked)))

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b006 : RowCertificate rowOK 67 74 :=
  ⟨rowBlock_sound rowOK 7 67 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b007 : RowCertificate rowOK 74 79 :=
  ⟨rowBlock_sound rowOK 5 74 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b008 : RowCertificate rowOK 79 82 :=
  ⟨rowBlock_sound rowOK 3 79 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b009 : RowCertificate rowOK 82 83 :=
  ⟨rowBlock_sound rowOK 1 82 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b010 : RowCertificate rowOK 83 99 :=
  ⟨rowBlock_sound rowOK 16 83 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b011 : RowCertificate rowOK 99 100 :=
  ⟨rowBlock_sound rowOK 1 99 (by decide +kernel)⟩
theorem group001 : RowSpan rowOK 67 100 := (RowSpan.join (RowSpan.join b006.checked (RowSpan.join b007.checked b008.checked)) (RowSpan.join b009.checked (RowSpan.join b010.checked b011.checked)))

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate

open PrimePower

def prefixKnown := FourFront.hit atRow index 100
theorem prefix_sound : ∀ d t l b, prefixKnown d t l b=true → FourFast.tree FourFast.empty d t l b=true :=
  FourFront.hit_sound atRow index 100 (RowSpan.join group000 group001)

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private def rowsAtPart0 : Array ℕ := #[0xe0dc0150106, 0x11c0dc00a0086, 0x4100dc00c0045, 0xb720dc0400045, 0x2017a0dc11a0023, 0x128ac80dc0100024, 0x2a0e400f0085, 0x17f040e41740023, 0x1d03a0e40ff0023, 0x30ca20e400a0024, 0xd240ec0280044, 0x108280ec06a0023, 0x14dc40ec0de0023, 0x2929c0ec1e90023, 0x16dba0f40c90023, 0x210260f415f0023, 0x6660fc0240045, 0xbef80fc0520024, 0xeb440fc0af0023, 0x13c7a0fc0ae0023, 0x1dee60fc1d10023, 0x275b80fc0fc0023, 0x8d41040280044, 0x10b3a1040930023, 0x1fedc1041f00023, 0x3e010c0160045, 0x3ef010c0280023, 0xd9fa10c0780023, 0x1dece11412d0023, 0x37611c0180044, 0x777a11c0420023, 0xb2a1240520044]
private def rowsAtPart1 : Array ℕ := #[0x22d7e12419e0023, 0x33ea81241630024, 0x52812c0100044, 0x86261340640023, 0x1cafe1340e80024, 0x1feac1341410023, 0x52a13c00f0044, 0xc721440070045, 0x12a14c00a0044, 0x4c5e15401f0023, 0x29c0c1541f00023, 0xc9de21540150024, 0x11d615c0570044, 0x1c86015c1530023, 0x41640100106, 0x32e16400a0045, 0xfd61640600044, 0x524816402a0024, 0x1b9ee1640b10023, 0x9e8a16c0640023, 0x21e7216c0e80024, 0x270b616c0fa0023, 0x2284217416f0023, 0x42417c0160044, 0xb5017c0240044, 0x741840130085, 0x7a01840220044, 0xf381840330044, 0xa0e18c0240045, 0xc2a18c0280044, 0xd3818c0610044, 0xeb218c0370044]
private def rowsAtPart2 : Array ℕ := #[0xbe6818c0780023, 0x401940090085, 0x7361940220044, 0x1e6a19401e0023, 0x25e4619417d0023, 0x153e19c0540044, 0xaf8c1a40750023, 0x171ee1ac0f60023, 0x4bb921ac00a0025, 0x3381b40180044, 0x7701b40330044, 0xa9a1b40570044, 0x9e421b409a0023, 0xb081c40360044, 0xde2e1c40d80023, 0x1d1d01c415a0023, 0x58e1d40220044, 0xbe21d40240045, 0x115e1d40370044, 0x13441d405a0044, 0x1b4ec1d40af0023, 0x4d21dc0130044, 0x9ba41dc04f0024, 0x13e101dc1350023, 0x3e181e401b0024, 0x2f4141e419f0023, 0x3227c1e41410023, 0x11461ec0310044, 0x11e021ec0b40023, 0x29e1f400c0044, 0x7e41f40640044, 0x2bde01f41b90023]
private def rowsAtPart3 : Array ℕ := #[0x16cb21fc10f0023, 0x99062040720023, 0x22f142041330023, 0x103c20c0310045, 0x2bdc820c12c0024, 0x5cc2140160044, 0x21dca21420e0023, 0xa221c0160085, 0x5222402d0085, 0x16a142240c70023, 0x43a22c0150044, 0xb3022c0280045, 0x15dbe22c0dc0023, 0x18a0a22c1060023, 0x425a23401b0023, 0xf92223c0640023, 0x2a82440220044, 0x17542440420044, 0xa51424405b0023, 0x51624c02a0044, 0x73d424c0400023, 0x17d9c24c0f00023, 0x266b224c0f60023, 0x222540130085, 0x89225402d0044, 0x42942540250023, 0x19d922540b10024, 0x9f225c02d0044, 0x115425c00c0023, 0x1dfc25c0450045, 0x1f89825c0ff0024, 0x902640240085]
private def rowsAtPart4 : Array ℕ := #[0xb5226402d0044, 0xf8a2640240045, 0x10ce2640520044, 0xd3b626408d0023, 0x30c3026418a0024, 0x76c26c0240044, 0xfdc26c0340044, 0xa27626c0790023, 0x13d8026c0880024, 0xfe2740090086, 0x2587a27418f0023, 0xf3c27c0390044, 0x18f027c04b0045, 0xca2840150085, 0x7542840360044, 0x1d7a2840130023, 0x4428c0180085, 0x962940220085, 0x4ce2940160044, 0x1e4b02941680023, 0x7d5c29c0360024, 0x3562a40100044, 0x482ac00c0085, 0xb0a2ac0310044, 0x5d4e2ac05b0023, 0x1dd362ac12c0023, 0x9402b40240044, 0x3aa2bc00c0044, 0x261b02bc0f40023, 0x662c40100086, 0x3902c40130044, 0xbd302c40b80023]
private def rowsAtPart5 : Array ℕ := #[0x2533e2c41ba0023, 0x2fd0c2c41470024, 0xa002cc0310044, 0x17f922cc11d0023, 0x6502d40150044, 0x97a2d40780044, 0xfd1c2d40f60023, 0x29cfa2dc11e0024, 0x7d142e404f0023, 0xebd22e409d0023, 0x9622ec0450044, 0x15cfe2ec1530023, 0x1ae342ec11e0023, 0xbd02f40390044, 0x17cf42f41720023, 0x270962f419f0023, 0x2fcdc2f41ae0023, 0x6dc2fc0570044, 0x1ee202fc16f0023, 0x6563040180044, 0x9cf23040630023, 0x11a743040d20023, 0x1bce03041b00023, 0x2dcce30419c0023, 0x23cd030c1680023, 0x9b831401f0044, 0xe2631404f0045, 0x2bcc031418a0023, 0x60831c01b0044, 0x357e31c0240023, 0xef1e31c0600023, 0x21cc231c20d0023]
private def rowsAtPart6 : Array ℕ := #[0x63240180106, 0x43e3240360044, 0x1a5e63240a90023, 0x29cb23241780023, 0x16632c00a0044, 0x1ba4232c1260023, 0x3323340100044, 0x91a3340330045, 0x15c23340540044, 0x642033c0330024, 0xb55633c0870023, 0x6943440250045, 0xdcae34408b0023, 0x177b83440be0024, 0x1a034c0150044, 0x138e34c0400044, 0xb703540540044, 0x23c883541420023, 0x9435c0250085, 0x97035c01b0044, 0xffa35c0250045, 0x1883640090045, 0xfc8c36409f0023, 0x21c7a3641300023, 0x5c8e36c0280024, 0x123e436c0d90023, 0x29c6a36c1a40023, 0x1fc6c37411e0023, 0x1129a37c08b0024, 0x3de3840130044, 0x33543840150023, 0x14e1838c00f0045]
private def rowsAtPart7 : Array ℕ := #[0x1bc503940fa0023, 0x2661e3941c80023, 0xd239c0220085, 0x7fe39c02a0044, 0x125439c0070087, 0x4d9a39c0340023, 0x257ac39c0f00023, 0xbec63a408e0023, 0x10ffc3a400a0024, 0x13c483a40c70023, 0x19c423a40e80023, 0x5783ac0160044, 0x20e43ac0090045, 0x1d25e3ac1360023, 0x2dc263ac1cc0023, 0x843b401e0085, 0x5c463b405a0023, 0x294c03b41b70023, 0xd7e3bc0630044, 0x7c3c3bc0790023, 0x5603c40250044, 0x88a3c40340044, 0x15d43c40450044, 0x21c1a3c40e70024, 0xaf83cc05a0044, 0x201003cc17d0023, 0xe743d40400044, 0x2b7c83d40090025, 0x1bc083dc0be0024, 0x3cb603dc00a0025, 0x59a3e40160044, 0x43ec00c0106]
private def rowsAtPart8 : Array ℕ := #[0x5ec3ec01b0044, 0x485e3ec0250024, 0x13c003ec1330023, 0x5303f40100045, 0xb843f40360044, 0x2e523f40130023, 0xfbfc3f408e0023, 0x3663fc0150044, 0x8e40402a0085, 0x116e40405b0044, 0x2fc40c0100044, 0x84240c0280044, 0xe9640c0340045, 0xbbe041406a0023, 0x5d6a241400f0024, 0x1bbc04241170023, 0x33642c0060045, 0x174042c04c0044, 0x23bb042c22b0023, 0x38843400a0086, 0x7bc44340460023, 0x25ba643424a0023, 0xf2e0c43400f0024, 0x136c443c0e70023, 0x97244402a0044, 0x5bb64440340023, 0x2ecc844419b0023, 0x4644c0150085, 0x58c44c00a0045, 0xcee44c06a0044, 0x3ba84540220023, 0x95a45c0400044]
private def rowsAtPart9 : Array ℕ := #[0x71c445c04c0023, 0x2590845c14a0023, 0x10646400f0086, 0x57446402d0044, 0xde446402a0045, 0x121c4640460044, 0x1b9a4640100023, 0x134264640cd0023, 0xe01846c05a0023, 0xd1a647409c0023, 0x99447c02d0044, 0x1940847c0de0023, 0x162c84840c30023, 0x21b5a4841530023, 0x304704841350023, 0xdb449402d0044, 0x1004849408d0023, 0x1fb4c4940d90024, 0x123e49c0370045, 0x7dd249c0540023, 0xcf0849c0720023, 0x9dc84a40570023, 0xc8e4ac0160045, 0xd9c4ac0360044, 0x1b524ac01b0023, 0x202964ac1560023, 0x253cc4ac12d0024, 0x384b401f0085, 0x2c4f84b41d70023, 0x2fb144bc1ad0023, 0xa64c401b0085, 0x7b344c40780023]
private def rowsAtPart10 : Array ℕ := #[0x13b284c40870024, 0x25b164c417b0023, 0x4584cc01e0044, 0x2826e4cc1dd0023, 0x2db064cc19b0023, 0x244e4d400f0023, 0x17a84e404f0044, 0xfb0c4e40f40023, 0x1eeae4e40fa0024, 0x27af44e418f0023, 0x244ec0090107, 0x113a4ec01e0045, 0x248a64ec0ea0023, 0x4e44f401e0044, 0xd544f405b0044, 0x11eea4f40090046, 0x2ff6e4f41330023, 0x11de4fc04f0044, 0x15aee4fc1510023, 0x7a45040240044, 0xe2e50402d0044, 0x11225040310045, 0x35ac650416f0024, 0x4cc50c0060045, 0xc2e50c0370044, 0x139050c0220045, 0x1af250c00c0024, 0x19ada50c18f0023, 0x25ace50c1530023, 0x1bad05141ae0023, 0x110a51c0520044, 0x95ee51c0640023]
private def rowsAtPart11 : Array ℕ := #[0x1899051c0c70024, 0x23ac051c1410023, 0x7a85240160044, 0x2e0c5240090045, 0x158505240e50023, 0x1fabc5241ec0023, 0x2bab05241b70023, 0x11ae52c0460044, 0x28bde5341e40023, 0x29aa253411d0024, 0x1b83253c1470023, 0x1faa453c11d0023, 0x10da54c0090024, 0x183c54c02a0045, 0x23a9054c0f40024, 0x2685540090045, 0x18cdc55409f0023, 0x143c55c0400044, 0x2bdc55c00c0045, 0x243a455c0e80023, 0x8525640390044, 0x607e56400c0045, 0xa66f856400c0025, 0xd7dfc56400f0025, 0xbce56c0420045, 0xcdc56c0390044, 0x952056c00c0045, 0xc16c56c00f0045, 0x19a7a56c0e70023, 0x14d9fa56c00f0025, 0x3b057400f0044, 0x11665740390044]
private def rowsAtPart12 : Array ℕ := #[0x153145740fc0023, 0x1e657c0100044, 0x94857c0340045, 0x286a25841630023, 0x5b458c01b0044, 0xbf5458c0610024, 0x15a5e58c0c30023, 0x11a5a5940790024, 0x2242259412d0023, 0x43c59c0180045, 0x13a5059c0b10023, 0x1f2e259c1120023, 0xc25a40070086, 0x14a5ac0220085, 0x1b65ac00a0045, 0x1f3e5ac0360045, 0xedf65ac0b10023, 0x11a425ac09f0023, 0x190625ac0dc0023, 0x23a305ac00c0024, 0xb865b40460044, 0x3e5bc0160085, 0xaa5bc0240085, 0xdf45bc0280045, 0x3a405bc0390023, 0xd1125bc0540023, 0xfa345bc08d0023, 0x12de25bc0a60023, 0x9005c40720044, 0xfca25c408b0023, 0x187da5c409d0023, 0x1185cc0100086]
private def rowsAtPart13 : Array ℕ := #[0xcb625cc0700023, 0x925d401f0085, 0x7f45d401e0044, 0x3a285d40250023, 0x281665d41440024, 0x3415a5d400c0024, 0x785dc02a0085, 0x6e85e40220044, 0x37a25e401f0023, 0x11fc5ec0400045, 0x9a0a5ec0570023, 0x605f40160085, 0x7c25f401f0044, 0x5a065f40390023, 0x119fa5f41120023, 0xc4c5fc0540044, 0x15ca5fc0420044, 0x79fc5fc0450023, 0x448845fc00c0025, 0x626040150085, 0x279d460410f0024, 0x59ee60c0330023, 0x179dc60c16f0023, 0xaacfa60c0150024, 0xf7666140b80023, 0x32fe061419c0024, 0x4e66a61400c0024, 0x4a61c0100085, 0x11cc61c0360044, 0x23ba61c01b0023, 0xc62661c0840023, 0x1b9c861c1ad0023]
private def rowsAtPart14 : Array ℕ := #[0x188886241050023, 0x1d9be6241cc0023, 0x6d662c0240044, 0x19d262c00f0023, 0xcc1062c0520023, 0x135b6e62c0100024, 0x99c26340610023, 0xbff726340100024, 0x12663c00f0044, 0xdce63c02a0044, 0xa06440280085, 0x6886440150044, 0x114a6440280045, 0x1b72a6440de0024, 0x2f06864412d0023, 0x2d864c0090045, 0x15186540450044, 0xb9a06540750023, 0x9d065c01e0044, 0x7296066c00c0024, 0xac667401f0045, 0xc202c6740130024, 0x997a67c0420024, 0x792a467c00c0024, 0x9d28067c00f0024, 0x7326840160045, 0x2d2a6840220023, 0x265a46841360024, 0x869400f0106, 0x1be06940130023, 0xf95c69409d0023, 0x1d469c00a0044]
private def rowsAtPart15 : Array ℕ := #[0x82869c0250044, 0xc9669c0280044, 0x8652c69c00c0025, 0x243106a41ae0023, 0x3192a6a41530024, 0xd046ac04f0044, 0x263066ac1960023, 0xecee6b40780024, 0x1193a6b40b10023, 0xf2506bc00a0046, 0x58a6c401b0044, 0xad06c402a0044, 0x592e6cc0570023, 0x27ee6d401b0023, 0x2486dc0100044, 0xea506dc09c0023, 0x1ddf26dc1630023, 0xb9106e40b40023, 0x1acb26e411d0023, 0x87d06ec0450024, 0xd9066ec0d30023, 0x1f8f46ec0d80024, 0x26f146ec19e0023, 0xb66f40130085, 0x158f66f40d90023, 0x7c86fc0400044, 0x138e87041300023, 0x198e27040af0024, 0xe5b0a70400f0024, 0x127472405a0044, 0x2e6647241290023, 0x72c0090207]
private def rowsAtPart16 : Array ℕ := #[0x3672c01e0085, 0x79872c0160045, 0x1364a72c09d0024, 0x5ce7340150045, 0xa473c0060086, 0xbee7440220044, 0x238987442280023, 0x18b274c0100023, 0x78ac74c0340024, 0x113b674c0cd0023, 0xc275401e0086, 0xde75c01e0085, 0x5876401f0085, 0xd12c76406a0024, 0x1c4ce76412d0023, 0x389076c0240023, 0x2873076c1ae0023, 0x13f877404f0044, 0x3c0c77400a0045, 0x1d86e7741290023, 0x255f07741bc0023, 0xbd0a77c04c0023, 0xc78c0160106, 0xba678c0390044, 0x22a9a78c0de0023, 0x2447940130044, 0x4c187940330023, 0x11fc79c0330044, 0x6c0e79c0370024, 0x10e7a79c0b40023, 0x1d0dc7a41350023, 0x98e7ac0790044]
private def rowsAtPart17 : Array ℕ := #[0x784c7ac04c0023, 0x9087b40220044, 0x2182a7b41510023, 0x5fa7bc0180044, 0x13b07bc0570044, 0x497a7bc0370023, 0x7fc7c401b0044, 0x183a7c40180023, 0x15627cc04c0045, 0x38307cc0370023, 0x982a7cc0600023, 0x313167cc1b00023, 0xe527d40450044, 0x2e1d67d41950023, 0x1fc7dc00f0044, 0x4f07dc0100044, 0x95e7dc0390044, 0xfb27dc0520044, 0x781c7dc0750023, 0x46a7e40040046, 0x18bb47e41260023, 0x22e207e411a0024, 0x27f567e415f0023, 0x118027ec0780024, 0x24e167ec1440023, 0x4d87f40180044, 0x9467f402a0044, 0xd7fe7f40d20023, 0x16ed07f40930023, 0x21cd67f41290023, 0x4527fc0370044, 0xbb47fc0600044]
private def rowsAtPart18 : Array ℕ := #[0x225987fc0dc0023, 0x80400a0207, 0x5b28040130044, 0xb7f080404f0024, 0xa3c80c0460044, 0xd7e680c0880023, 0x1891680c0d80023, 0x485c8140090045, 0x1fa428141780023, 0x127881c0450044, 0xccf081c0090046, 0x1c90281c0e70024, 0x1b48240160044, 0xf5568240870023, 0x2dc9a8241720024, 0x42282c0130044, 0x116c82c0070045, 0x12e682c0360045, 0xf7c482c09c0023, 0x1b7b882c1ab0023, 0x2ab5a82c1c60023, 0x683400a0106, 0xa883402a0085, 0x122a83402a0045, 0x54d28340040087, 0xa0c83c0280044, 0x619683c0360023, 0x1f7a483c1e90023, 0x40a84401e0044, 0x305684401b0023, 0x2179a8442080023, 0x363d48440090025]
private def rowsAtPart19 : Array ℕ := #[0x1952484c12d0023, 0x2f78484c1ab0023, 0x704285404b0023, 0x163e48540b40024, 0x257868542460023, 0x12b685c05a0044, 0x66086401f0044, 0x169ce8640090024, 0x44ec86c00c0045, 0x13ac87404c0044, 0x2176a8740e50024, 0x53a87c0240044, 0x38e2687c16c0023, 0xecd7287c0100024, 0x9888c02d0085, 0x110c88c0360044, 0x5c5a88c0450023, 0xfec688c0810024, 0x1575e88c0d80023, 0x2774c88c1630023, 0x6308940330044, 0xa9e8940340044, 0xa1889c0220044, 0x100089c0610044, 0x2573e89c1510023, 0x9928a40240044, 0xe368a40610044, 0x157468a40930024, 0x6188ac02d0044, 0x272408ac1d10023, 0x4188b400c0044, 0x688bc01f0085]
private def rowsAtPart20 : Array ℕ := #[0x5ae8bc01e0044, 0xf7348bc06a0024, 0x217228bc12d0023, 0x476f48c400f0024, 0xb988cc02d0044, 0xae048cc0460023, 0x1ad408cc0d90024, 0x508d40180085, 0xadc8d40420044, 0x10228d40310044, 0x37288d40360023, 0x885e8d405b0023, 0x4da8dc00f0045, 0x5e88dc04b0044, 0x571e8dc0070024, 0x14ac08dc0dc0023, 0x21b948dc0d80023, 0x9648e401f0044, 0xfb88e402d0045, 0x171a8e400f0023, 0x2d25c8e41210023, 0xac48ec0340044, 0x37108ec0180024, 0x970a8ec0930023, 0x2dc8f40040087, 0xc248f40250044, 0x65ca8f404c0023, 0x3d08fc0130044, 0x348a8fc01b0024, 0x196ea8fc0e50023, 0x30f708fc1ae0023, 0x34a90402a0044]
private def rowsAtPart21 : Array ℕ := #[0xf6ec9040f00023, 0x148229040a60024, 0x1a81c9040040046, 0x7290c0280085, 0x4aa90c0150044, 0x116e290c10f0023, 0x176dc90c0d30023, 0x2acf090c1780023, 0xf889140460044, 0x584e91400a0046, 0x946c9140630023, 0x2b6c09141290024, 0x24a7091c1420023, 0xf1e92404f0044, 0x56d69240370023, 0x176c492416c0023, 0x136c092c0af0023, 0x1f6b492c13c0023, 0x42893400a0045, 0x568be93400c0024, 0x7041293400f0024, 0xe30493c0730024, 0x116b293c09d0023, 0x2894400a0107, 0x76b494404b0023, 0x154309440bb0023, 0x15fca94408d0023, 0xf6a494c08b0023, 0x142e69540f00023, 0xc07095c06a0023, 0xd69695c0790023, 0x1968a95c0ae0024]
private def rowsAtPart22 : Array ℕ := #[0x3842295c1680023, 0x8f3096404f0023, 0x5df096c0340023, 0x9a9740150085, 0x7de69740400024, 0xa3497c04b0044, 0x5409840180044, 0x11e89840360045, 0xb6709840730023, 0x1b1749841420023, 0x2a5169841560024, 0x4c98c02a0085, 0x2564e98c1780023, 0xac889940730023, 0xf099c0250086, 0xc8a99c0240045, 0x565e99c0310023, 0x16eea99c0f40023, 0x76549a40330024, 0xd64e9a40870023, 0xc86749a40100024, 0x2a29ac0160044, 0xd2e9ac05a0044, 0x36509ac01f0023, 0x36bc9ac0020108, 0xa4009ac0420023, 0x9b400c0207, 0xa569b40250045, 0x15ac89b408b0023, 0x16429bc00a0024, 0x10409c404c0044, 0x78aa9c405a0023]
private def rowsAtPart23 : Array ℕ := #[0x2c8589c411d0023, 0x9669cc01e0044, 0xc5a9cc04b0044, 0x2f6049cc1440024, 0x162a9d40160023, 0x11369dc0600045, 0x17af89dc0fc0023, 0xc429e405a0044, 0x56169e40540023, 0x1160a9e40af0023, 0x23d5a9e417d0023, 0x28e909e41e60023, 0xeb09ec0520045, 0x760c9ec0730023, 0x3e9f400a0086, 0x51749f400c0045, 0x1dada9f40f00024, 0xfc9fc0220085, 0x7f29fc01f0044, 0x138c9fc00f0023, 0xb5f89fc0b10023, 0x2ee729fc17b0024, 0xaa040100106, 0x14ea040130086, 0x51aa0401b0044, 0x135e8a040c30023, 0x9a4a0c0360045, 0x2d5c6a0c1c80023, 0xc12a140630044, 0x1d5cea140c90024, 0xc1e4ea1400f0024, 0x71ea1c0280045]
private def rowsAtPart24 : Array ℕ := #[0x9efea1c0400023, 0x135d0a1c12d0023, 0x22972a1c19b0023, 0xf74a240310044, 0x130dfca240130024, 0x821aa2c0610023, 0x20c8ea2c0d20023, 0x814a340240044, 0x195b2a3418a0023, 0x212a3c00c0045, 0xf5ca3c04b0044, 0x48a4400f0085, 0x1d59ea441c80023, 0x29592a441740023, 0x80a540150085, 0x95ca5401b0045, 0xd0b2a5408b0023, 0x23580a5c2250023, 0x1cfca640160023, 0x19582a640ff0023, 0xe8aa6c04c0044, 0x10a6a6c04b0044, 0x5586a740250024, 0x1474a7c04f0044, 0x50a8400c0085, 0xaa6a840280044, 0xc56a840310044, 0x2155aa8412c0023, 0x33548a8415f0024, 0xeab6ca8400f0024, 0x2bea8c0180086, 0x32aa8c0160044]
private def rowsAtPart25 : Array ℕ := #[0x15f36a8c1050023, 0xdcc0a940930023, 0x150c4a940870023, 0x1f54ca9411a0023, 0x19c01ea940160024, 0x914a9c0730044, 0x3560a9c0220023, 0xab80a9c0570024, 0x2d536a9c1360024, 0x88eaa402a0044, 0xb82aa40340044, 0x10c8aa40370044, 0x26184aa41950023, 0x68eaac0360044, 0x8cab40310085, 0x1b530ab40f60023, 0x6abc00c0106, 0x553eabc0360023, 0x6b64abc0100045, 0x676ac40520044, 0xb1aac40060087, 0xdd8ac40540044, 0x8acc0180106, 0x85ead40180044, 0x4662ad40240024, 0x17514ad40d20023, 0x1522adc0150023, 0x159faadc0af0024, 0x5cae40130085, 0x45eae400f0044, 0x3518ae40340023, 0x15506ae40c00023]
private def rowsAtPart26 : Array ℕ := #[0x1b500ae40bb0024, 0xcaec0130106, 0xaeaec01b0086, 0x3d8aec0310044, 0x1416aec04b0044, 0xc9aaf402d0045, 0x7504af40720023, 0x134f8af40ae0023, 0x114eab0409c0023, 0x234d8b041630023, 0x1c0b0c0090044, 0x73cb0c0180044, 0x327ab0c0220023, 0x13ab140100044, 0x2b952b141170023, 0x137ab1c02d0045, 0xb4d8b1c0720023, 0x2aae0b1c1fb0023, 0x2eb2400c0085, 0x508b2400c0045, 0x724b240310044, 0x106cb240370044, 0xd4ceb240780023, 0x134c8b2412c0023, 0x884b2c0460044, 0x94cab2c0400024, 0x154beb2c14b0023, 0x66b340150085, 0x390b340160044, 0x2fdcb340240023, 0xe54b440460044, 0x94b2b440540023]
private def rowsAtPart27 : Array ℕ := #[0x486b4c0180044, 0x3e88b4c02a0023, 0x74a4b540420023, 0x1f48cb541e60023, 0x245c2b541b00023, 0x3147ab541510024, 0xa70b5c0310044, 0xb7eb5c0330044, 0x4dbab5c0060046, 0xf494b5c09a0023, 0x1c34cb5c12c0023, 0x21482b5c2050023, 0x2b6eeb5c15f0024, 0xc69aab5c00f0024, 0x6cb640100085, 0x285aeb641ad0023, 0x29472b6419f0023, 0x2d6e4b6418f0023, 0x88b6c01f0085, 0x6dcb6c0150045, 0x2a5a4b6c1740023, 0xb30b7402a0044, 0x3488b7401e0023, 0x11472b7c0ae0023, 0x147ab8400c0023, 0x2aa0b840160024, 0x25456b840ff0024, 0x56b8c00c0085, 0x5741cb8c0100024, 0x222b9400f0044, 0xdbcb940310045, 0x251d0b9412c0024]
private def rowsAtPart28 : Array ℕ := #[0x17e24b9c0d20023, 0xb36ba40220045, 0x786bac0250044, 0x11ba4bac09c0023, 0xabb40130106, 0xea64bb40810023, 0x67abbc0160044, 0xb1ebbc04c0044, 0x26f6bbc0090045, 0x24f32bbc1b70023, 0x300bc40090045, 0x87e4bc404b0023, 0x17b86bc411a0023, 0x56ebcc0450044, 0x13420bcc0840024, 0xebd40160106, 0x2564bd40150023, 0x11906bd40bb0023, 0x1a88bdc04b0044, 0x1740cbdc0ea0023, 0x1db68bdc13c0023, 0x880be40280044, 0xd40ebe405b0024, 0x141bebe40810023, 0x62bec0360085, 0xaeebec0240044, 0x3410bec0330023, 0x2d0bf40240044, 0x5406bf40520023, 0x1ea14bf416c0023, 0x7f878bf40100024, 0xca0bfc0390044]
private def rowsAtPart29 : Array ℕ := #[0x3f40bfc0090046, 0x8bac040220044, 0xc50c0c040160024, 0x62b2c0c0420023, 0xb3e8c0c0af0023, 0x29b2cc0c1510024, 0x353bec0c16c0024, 0x13eac140090024, 0x12514c140c30023, 0x1b3c8c1c1120023, 0x1e776c1c1440023, 0x84c2401b0085, 0xa0c2c0220085, 0x50ec2c01f0044, 0x61cc2c02a0044, 0x184f6c2c1210023, 0x77cc340220044, 0xb14ac340840023, 0x153b6c3414a0023, 0xc3c00f0207, 0x288c3c0130044, 0x12276c3c0930024, 0x1d3a6c3c1260023, 0x2939ac3c11a0024, 0x4f6c440090045, 0xc58c440450045, 0x2360ec4411e0024, 0xa8ec4c02a0044, 0x85f4c4c0360023, 0xa8c2c4c0100045, 0x12cc5401f0085, 0x9d2c540370045]
private def rowsAtPart30 : Array ℕ := #[0x1d38ec541c60023, 0x70c5c0180085, 0xa7cd4c5c0100025, 0x182cc6404f0044, 0x2137ac642040023, 0xdec6c0240085, 0x690c6c01f0044, 0x4c2cc6c0390023, 0x23370c6c2230023, 0x36114c6c15a0023, 0x58c740130085, 0x4c6c7401b0045, 0xbd58c740600024, 0xee8c840420044, 0x153cc840520044, 0x17364c8409f0024, 0x76c8c01b0085, 0x7acec8c0520023, 0x3f2c940150044, 0x13d30c940d30023, 0x696c9c0130044, 0xbabac9c08b0023, 0x2a1fec9c1720023, 0x496ca40220044, 0xbf8ca40150045, 0x2c1f4ca41d50023, 0x129ecac0570044, 0x583acac02d0024, 0x23f7ecac13c0023, 0x96cb40160085, 0x38acb40090086, 0x16bd2cb40b80024]
private def rowsAtPart31 : Array ℕ := #[0x20e3ecb41210023, 0x47ecbc0160044, 0x80f2cbc0340023, 0x1dcfecbc1060023, 0x98cc401f0085, 0x6eccc40390044, 0xa16cc40450044, 0xe4ecc40040046, 0x152accc04f0044, 0x532eccc0240024, 0x86dcccc05a0023, 0x172cd40150086, 0x1000cd40390045, 0x14a4cd40450044, 0x559ccd40400023, 0x2a54acd410f0023, 0xd28cdc0330044, 0x117fecdc09a0023, 0x272fccdc18a0023, 0xd8d5ecdc0130024, 0x2ce02ce41dd0023, 0x14af5ace40130024, 0x1312cec0130023, 0xb57ecec0640023, 0x4a0cf40160044, 0xca4cf40240044, 0x1bd4cf40090045, 0x26b82cf41cc0023, 0x2d2decf41350024, 0xd62cfc0460044, 0x292dacfc19e0023, 0x32de4cfc19b0024]
private def rowsAtPart32 : Array ℕ := #[0x21bed040130023, 0x6a84d0400c0045, 0x72f4d040700023, 0x8a28d0400f0045, 0x6a4d0c0310044, 0x7e626d0c00f0024, 0xd140100207, 0xb2e0d140ae0023, 0xd2d6d1c0cd0023, 0xa4d240180085, 0x68cd240280044, 0x1550d240250045, 0xa196d240520024, 0x8ad2c0070086, 0x20664d2c1810023, 0xdcd340220086, 0x2c8c6d341680024, 0x2d296d3c1c60023, 0x6d440130106, 0x72d440220085, 0x172a4d441680023, 0x9ef8d4c06a0023, 0x35710d4c1560023, 0x5ad5c01b0085, 0x168d5c00c0044, 0xe10d5c0600044, 0x3c78d5c01f0024, 0x223bcd5c16c0023, 0x4e4d640160044, 0x19fcd6402d0045, 0x1a146d641360023, 0x1f27cd641e40023]
private def rowsAtPart33 : Array ℕ := #[0xab2d6c0240044, 0x263a8d6c1350024, 0x8b2d740400044, 0x1122d740060046, 0x23268d742220023, 0x2b0d7c00a0045, 0x2525ed7c2410023, 0x38002d7c00c0024, 0x1c52d840310045, 0xab06d8c0720023, 0x4b4d940130044, 0x98d9c0100085, 0x3260d9c0160024, 0x22fcad9c1740023, 0x18c0da40460044, 0x12db6da40790023, 0x1252dac00c0023, 0x16c0dac04c0044, 0xb6db40250085, 0x5fcdb404c0044, 0x2d21edb41960023, 0x282dbc0160086, 0x576dbc01b0044, 0xebedbc0450044, 0x28bc6dbc0030047, 0x4cdc401b0085, 0x20fedc40390045, 0x27e62dc41da0023, 0xd46dcc0400044, 0x29202dd41720023, 0xac0ddc04f0044, 0x18c8de404b0044]
private def rowsAtPart34 : Array ℕ := #[0x2ad04de415a0024, 0x520edec0340023, 0x8dedfc01b0045, 0x3200dfc0310023, 0x21944dfc18f0023, 0x148e44dfc0100025, 0x231d8e0413c0023, 0x4e0c0130106, 0x3ae0c00f0085, 0x658e0c00f0045, 0x982e0c0250044, 0x444e2e0c00a0024, 0x91e2e1408e0023, 0x1344ee1409c0024, 0x80ae1c0310044, 0x1df7ce1c0c00023, 0x10f73ae1c00f0024, 0x10cce240330044, 0x74e2c0100085, 0xd38e340280045, 0x1b426e341440023, 0x1d1aee341060023, 0x184e3c0160086, 0x26dae3c00a0045, 0xd1b6e3c05a0024, 0x131b0e3c1290023, 0xccee4400a0023, 0x1b1a0e440f40023, 0xb1a8e4c0700023, 0xd584e4c00f0045, 0xcae5400a0086, 0x71a4e540310024]
private def rowsAtPart35 : Array ℕ := #[0x1e2c8e540f40024, 0xd3e8ee540100024, 0xb3ce5c0370044, 0x8d0e6401b0044, 0x222b4e641960023, 0x2cee6c0150044, 0xa30e6c0810044, 0xd186e6c0840023, 0xcee7401e0085, 0xad90e740090046, 0x15176e740be0023, 0x48e7c0280085, 0xdc8e7c00c0086, 0xf0ce7c0540045, 0x166ee7c0400045, 0x2f154e7c1420024, 0x9ae840180086, 0x4d2e8400f0044, 0x6a12e840360024, 0x123b2e840750023, 0x25156e842400023, 0x122e8c01e0085, 0x84ee8c0250044, 0xc86e8c0460045, 0x770ce8c00c0045, 0x1da7ae8c0be0023, 0x30e9401b0085, 0x49ee9400f0044, 0x792e940600044, 0xcd8e940330044, 0x1115ae9409a0023, 0x1bd96e9c14b0023]
private def rowsAtPart36 : Array ℕ := #[0x15ecea40420045, 0xe9eaea40ae0023, 0xf14cea40880023, 0x16736ea400f0045, 0x77aeac02a0045, 0x23130eac0f00024, 0x1366eb40450045, 0x86ebc0160085, 0xadcebc01f0044, 0x46eec40160044, 0xb130ec40640023, 0x1188cec408e0024, 0x1d11eec40c70024, 0x52ecc0130085, 0x3e8ecc00f0044, 0xadeecc0330044, 0xe74cecc09a0023, 0x13120ecc0c00023, 0x4dced40240044, 0x806ed40370044, 0x9122ed40520023, 0x33fbced41a40024, 0x84ccedc0630023, 0x26c10edc19c0023, 0x256ee401e0044, 0xdf0ee40360044, 0x7114ee40400023, 0xaaceec0220044, 0x67e8eec02a0023, 0x2fd32eec1a40023, 0x110faef40750024, 0x11eb0ef40730023]
private def rowsAtPart37 : Array ℕ := #[0x34cefc00f0044, 0x153aefc0310045, 0xb36eefc05b0024, 0x3ef040100085, 0x6c8f040100045, 0x26972f041530023, 0x28c40f041050023, 0x50eef0c04f0023, 0xb0e8f0c04c0024, 0x170dcf0c0e80023, 0x1faef140180023, 0x206f2f1411d0023, 0x494f1c0150044, 0x113cf1c05a0044, 0x90daf1c08d0023, 0x11738f1c0100045, 0x2781ef1c1a40023, 0x2caf2400f0044, 0x1a472f240e70023, 0x190baf2c0fc0023, 0x493b4f2c00c0024, 0x7d2ccf2c00a0025, 0x1340f340370045, 0x4e50f340280024, 0xf0bcf340ea0023, 0x141f2f340b10023, 0x23594f341a40023, 0x6eaf3c0330044, 0x304f440150044, 0x8e3cf4406a0023, 0x2cf4c0100085, 0x464f4c01b0044]
private def rowsAtPart38 : Array ℕ := #[0xae32f4c0600023, 0x1509ef4c1470023, 0xeaf540220085, 0x264f540150086, 0x8eef5402a0044, 0x7cf2f540450023, 0x2ecf5c00c0044, 0x616f5c0160045, 0x940f5c04c0044, 0x4bb2f5c02a0023, 0x62e6f5c0280023, 0x590f640090086, 0x1a72f6400f0023, 0x3098f6401f0023, 0x1b080f641a40023, 0x66f6c0240085, 0xc00f6c0520044, 0x1237ef6c0100045, 0x1c6f7400f0044, 0x10af7c0030087, 0x291ef7c01f0023, 0x2d056f7c1950023, 0x4914f840310023, 0x5076f840330023, 0x23058f842200023, 0x323faf841960024, 0xc3af8c0400044, 0x2b048f8c1830023, 0x1cdd8f941330023, 0x23f04f9c1ab0023, 0x8f8fa40420044, 0xfd8dcfa400f0024]
private def rowsAtPart39 : Array ℕ := #[0x2702cfac15f0023, 0xbb8fb40340044, 0x1ab44fb40d80024, 0x2bedcfbc1630024, 0xf8fc40240085, 0x5522fc40390023, 0x9032fc405b0023, 0x6fcc01b0106, 0x8efd400f0085, 0x8fdc0100106, 0x1063afdc0c30023, 0x1cb74fdc0b80023, 0x21002fdc1290023, 0x29c48fdc1bc0023, 0x5afe400f0085, 0x40fec00f0085, 0x1eff4fec1170023, 0x24feefec1740023, 0x33904fec14a0023, 0x3bcff401f0044, 0x1106ff40390044, 0x3008ff40150024, 0x259beff41300024, 0x62affc01e0044, 0x1cfe6ffc1050023, 0xffb0040100023, 0xa4b0140280044, 0xa11d0140780023, 0x18fcb01c0e10023, 0x2afb901c1260024, 0x6b702401e0044, 0xde30240340044]
private def rowsAtPart40 : Array ℕ := #[0xe1090240720024, 0x30702c00a0044, 0x28fab02c19c0023, 0x2970d02c16c0023, 0x265cd0341510023, 0x2b7030342040023, 0x69f03c0160044, 0xad703c0310044, 0x58e303c0240023, 0x2348d03c1360023, 0x5e30440240044, 0x3bff04c02d0023, 0x2af8904c1b00023, 0x1a0cd0540e50023, 0x1f20305414b0023, 0x27d3b0540ff0023, 0x2b46505c1cc0023, 0x50f0640180044, 0x10a90640570044, 0x13e4d0640af0023, 0x23706c00c0044, 0x92d06c02d0044, 0xef8506c0870023, 0x251e506c1b90023, 0xaf907404b0044, 0xd150740600044, 0xdbcd0740790023, 0xcf7707c0750023, 0x308400c0106, 0xa8f0840330044, 0x14f670840d30023, 0x71508c0180044]
private def rowsAtPart41 : Array ℕ := #[0x480d08c0280023, 0xaf6908c0630023, 0x13baf08c0d20023, 0x16cd09400c0024, 0x1fe110941530023, 0x85b09c01e0045, 0x171f09c0460044, 0x14b0a40100086, 0x5830a40460044, 0xce50a40250045, 0x16f450a40e70023, 0x4fd0ac0130044, 0x53e10ac0220023, 0x456f0b40340023, 0x4f3f0bc02d0023, 0x1c1710bc0b40023, 0xc90cc01f0086, 0x2e50cc0250044, 0x13230cc0400044, 0x2f310cc01b0023, 0xe50d40250085, 0x25f0d400c0044, 0xc5470d40640024, 0x2eefd0d41410024, 0x5f0dc0340085, 0xf230dc00a0023, 0xb10e40280085, 0xa2f0e40390045, 0x1af010e410f0023, 0x31f0ec00f0044, 0xeb90ec0390044, 0x161b0ec0330045]
private def rowsAtPart42 : Array ℕ := #[0xb250fc0220044, 0x2f010fc01e0023, 0xc8510404c0044, 0x91691040610023, 0x1a910c0180086, 0xef310c00f0023, 0x602910c0310024, 0xb34ef10c0100024, 0x8111402d0085, 0x29d11400f0045, 0xe6d1140360044, 0x1228b1140d80023, 0x2162d1141630023, 0x72711c0160044, 0xa5111c0220044, 0x2875911c1470024, 0x2d88f11c1e40023, 0xe8dfb11c0160024, 0x8ecb12c08b0023, 0x16eb513409d0024, 0x76113c02d0044, 0x97d13c0220045, 0x6ebd13c0460023, 0xceb713c0c90023, 0x329ff13c1440023, 0xeead1440e80023, 0x20e9b14414b0023, 0xa2114c02d0044, 0xbd6d14c08d0023, 0x15fd914c0ea0023, 0x92f15400a0086, 0x12e991541260023]
private def rowsAtPart43 : Array ℕ := #[0x133515c04c0044, 0x8e9b15c05a0023, 0x93116401f0044, 0xae9116404b0024, 0x22e7916415f0023, 0x1c4916c0070046, 0x18e7b16c1830023, 0x8251740280044, 0x99f17404f0044, 0x4e7f17c0220024, 0x231840060107, 0x71918405a0044, 0x584f1840420023, 0x49dd18c01e0023, 0x1bd1d18c0e10024, 0x20e5318c1ff0023, 0xbf51940360044, 0x2d0b519416c0024, 0x58719c0150044, 0x70119c0220044, 0x5371a40150044, 0x18331a40450045, 0x2ce2f1a41330024, 0x47b1ac0390044, 0x10151ac0540044, 0x324fd1ac1420023, 0x686791bc00f0024, 0xb5931c40790023, 0x157ff1c40ae0024, 0x28e131c419b0023, 0x7d1cc0250085, 0x18b1cc0130086]
private def rowsAtPart44 : Array ℕ := #[0x6d11cc01f0044, 0x177f51cc0fa0023, 0x1dd1d40180044, 0x20e0b1d40e10024, 0x23a571d417b0023, 0x209171dc1830023, 0x651e401e0085, 0x168b1e40340045, 0x4b1ec0130085, 0x4ef1ec0220044, 0x8191ec0130045, 0x1adf91ec0b80024, 0x311f400c0107, 0xb91fc01e0085, 0x12df11fc0be0023, 0x294891fc00a0024, 0x9f2040240085, 0x128d2040520044, 0xc1a12040810023, 0x206792041060024, 0x41b20c0220044, 0x5ba520c0070046, 0x1b26b20c0ae0023, 0x277a520c1d50023, 0x352140100085, 0x6892140130045, 0x246652141830023, 0x8721c0150086, 0x77d21c0180044, 0x2de121c02d0023, 0x14dcf21c0d20023, 0xde0b721c00c0025]
private def rowsAtPart45 : Array ℕ := #[0x9492240250044, 0xb652240370044, 0x4dd722404c0023, 0x8df2340360044, 0xadb923c0a90023, 0x1a15b23c0d30024, 0x2128724418a0023, 0x74d24c0150044, 0xeda524c0e70023, 0x10d9b2541060023, 0x18d8b25c0fa0023, 0x47726400f0044, 0x14d872641440023, 0xc726c02a0085, 0x28a526c0150024, 0x16d7d26c1630023, 0xf6a12740630023, 0xbc127c02a0045, 0x175b27c0100023, 0x2f24127c19e0023, 0xaf2840250085, 0x2292840130086, 0x2c1012841830023, 0x19c1f28c1120023, 0x24d4f28c0fc0024, 0x28fc128c1680023, 0x6bb1928c00c0025, 0x20d4b2941fe0023, 0x6129c0220085, 0x1ed3d2a40d30024, 0x1fc012a41170023, 0xfc92ac04c0044]
private def rowsAtPart46 : Array ℕ := #[0x1cac12ac0fc0023, 0x7f2b401b0085, 0x12372b40520044, 0x4d472b40310023, 0x1484b2b40f40023, 0x199812b40e10023, 0x23692bc0180023, 0x749f2bc0570023, 0x1ed252bc1360023, 0x2fe4f2bc1830024, 0x672cc0160085, 0x35b2cc00a0045, 0x1a82d2cc11a0023, 0x6d252d40450023, 0xd4812d40750023, 0x12d192d40810024, 0x26a8f2d419b0023, 0x3ad72dc0180023, 0xa3412dc05a0023, 0x20d032dc14a0023, 0xf19f2e40610023, 0x40c12ec0240023, 0xe32d2ec0a90023, 0x30ce32ec1b70023, 0x1cb2f40160086, 0x3e72f401b0044, 0xf812f400c0023, 0x372fc00c0085, 0x13692fc0370044, 0x315f72fc13c0023, 0x80730c0420044, 0xd6931402d0044]
private def rowsAtPart47 : Array ℕ := #[0x11d73140330045, 0xce331c0070024, 0x24cbf31c1720023, 0x2acb931c1810023, 0x7ef3240240044, 0x116d3240450044, 0x9ca532400c0046, 0x4ccf32c04b0023, 0x2341332c11d0024, 0x28cab32c16f0023, 0x12709932c0150024, 0x5693340280044, 0x6cc533406a0023, 0xb6993340130045, 0xccbf3340810023, 0x3b8533c0280023, 0x7d89533c0130024, 0x82934401b0044, 0xfde73440a90023, 0x28c933441170024, 0x55134c01e0045, 0x35d534c0160023, 0xcca734c0c70023, 0x24c8f34c14b0023, 0x161c8d34c0130024, 0x5d3540330085, 0x3873540100044, 0x113d3540340045, 0x282ab3541ab0023, 0x2cb35c0100045, 0x18f135c0130023, 0x10c9335c1050023]
private def rowsAtPart48 : Array ℕ := #[0xa7f3640370044, 0x1cef53640ea0024, 0xb136c0180085, 0x7a736c0610044, 0x107b0536c0100025, 0x27d3740070086, 0x10c7b3740a90023, 0x18c6b37c1810023, 0x22ed737c19f0023, 0x2ac5937c1ae0023, 0x61538401e0044, 0x109f53840b10023, 0x7e138c0360044, 0x9fd38c0520044, 0x16c5d38c09c0024, 0x5093940400044, 0x77739c0370044, 0x10f539c04b0044, 0x2833a40150044, 0x10c4b3a40730024, 0x27d6f3a41420024, 0x3773ac00c0044, 0x2ee9b3ac19c0023, 0x5e53b40130044, 0x2bd5b3b41810023, 0x26b3bc01f0044, 0x15673bc0460044, 0x16c2d3bc0cd0023, 0x25adb3c414b0023, 0xea93cc02a0045, 0x14c1f3cc0bb0023, 0x19e633cc0a60023]
private def rowsAtPart49 : Array ℕ := #[0x2299b3cc1300023, 0x176b3d40360045, 0x104b93d40840024, 0x16c153d40e50023, 0x533dc0150085, 0x8f93dc0150045, 0x12c113dc0a90023, 0x1c71b3dc0fa0023, 0x218513dc10f0024, 0x1bac53e40090025, 0x7813ec01e0044, 0xf853ec0340044, 0x1133f40250085, 0x1335b3f40a90023, 0x5faf3fc0400023, 0x1021b3fc08e0023, 0x9854040460044, 0xd0db4040730023, 0x12aed40400f0045, 0x135540c0570044, 0xcbe740c0730023, 0x1e47340c1420023, 0x5854140100044, 0x118b4140520044, 0x1b3334140dc0024, 0x3d1b41c0220023, 0xabd941c0610023, 0x4794240250044, 0xbdb42400c0023, 0xff7d4240be0023, 0x8bcb42c04f0023, 0x1a45742c00a0024]
private def rowsAtPart50 : Array ℕ := #[0xe29943405b0023, 0x1cbaf4341210023, 0xe314440400044, 0x3a7d44401e0024, 0x8bb34440880023, 0x12e1f4440c90023, 0x6144c0100085, 0x93d44c0750044, 0x14e1544c0a90024, 0x1f08144c14a0023, 0x241b744c1ad0023, 0x306f144c1360023, 0x4494540150044, 0x1eb8d4541350023, 0x6b745c00c0045, 0xf2745c0360045, 0x9a5f45c0730023, 0xeb9545c0e50023, 0x14b8f45c08e0024, 0x12014640390044, 0x72546c01b0044, 0x69f4740540044, 0x11e1d47400a0046, 0x14b774741420023, 0x3c747c00f0044, 0x6f147c01f0044, 0x90d47c0100045, 0x5934840130044, 0x1ab5948c19f0023, 0x19349400c0044, 0x35414940280023, 0x40149c0330044]
private def rowsAtPart51 : Array ℕ := #[0x26cf49c0100023, 0x1eb4549c1dd0023, 0x2b594a40130024, 0x9eb4ac0340044, 0xdb94bc0180045, 0x180f4bc04c0044, 0x1777b4bc1170023, 0x1463b4c40d90023, 0x2eb0d4c41a40023, 0xb334cc0780044, 0x17db4cc0370045, 0x2089d4cc15a0023, 0x574d40160085, 0x9694d40160045, 0xda14d40640044, 0x8ad4dc02a0044, 0x1ebb4f40100024, 0xe4974f400f0045, 0x3a14fc01b0044, 0x8fe74fc0600023, 0x1eae54fc0d20024, 0x1d75040070045, 0xf8d5040330044, 0x152495040e10023, 0x245eb5041260024, 0xaeb5140750044, 0xd8955140570023, 0x18ad35140a90024, 0x24ac751414a0023, 0x2aac15141ad0023, 0x14bb51c0240045, 0x8655240450044]
private def rowsAtPart52 : Array ℕ := #[0xdab5240400044, 0x180eb52411e0023, 0xad3f52c0810023, 0x10553401b0085, 0x2ac953402a0023, 0x20aab5341260023, 0x63153c0130045, 0x84d53c0180045, 0x171153c0280045, 0x1df54401b0086, 0xabb5440730044, 0xcaaf5440570024, 0x8aab54c0870023, 0xf975540570045, 0xaaa15540a60023, 0xaa355c0720044, 0x11bcd55c0d30023, 0x695640180085, 0x5af56402a0044, 0x48215640360023, 0x1aa815640f00023, 0x34a5f56c1680024, 0x17baf5740c00024, 0x18a735740de0023, 0x1ccb57c00c0023, 0xa80357c0700023, 0x14a6f57c1410023, 0x28f4757c14b0024, 0x6d58400f0085, 0x80558402d0045, 0xe5958404b0044, 0x31158c0130044]
private def rowsAtPart53 : Array ℕ := #[0xa7358c0700044, 0x22cc758c1720023, 0x57f59401f0045, 0xb6af5940880023, 0x1aa5159419e0023, 0x241235940e70023, 0x5d159c0280044, 0xf4f59c0450044, 0x13bd59c0420044, 0x1e1359c0340045, 0x2f7eb59c1300023, 0x55a400f0106, 0xbbb5ac0370044, 0xee55ac02d0045, 0x116915ac08d0024, 0x20a335ac1fb0023, 0x2e15bc0180044, 0xb4115bc0780023, 0x111f5c40400044, 0x2a395c401b0023, 0xea2d5c40840023, 0x7bd5cc0390044, 0x37855d40060046, 0xca1f5d40720023, 0x435e40250085, 0xaa115e40600023, 0xb1735e405a0024, 0x1dd09d5e40130024, 0x11755ec0540044, 0x17c95ec00a0023, 0x1c50b5ec0e50024, 0x51f5f400f0045]
private def rowsAtPart54 : Array ℕ := #[0x9575f40310044, 0x193cb5f412c0023, 0x2b5fc0180085, 0x10695fc0340044, 0x25155fc0400045, 0x109f35fc0720024, 0x185595fc09c0023, 0x23c216040e50023, 0x47bfd60400a0025, 0x7c560c00a0086, 0x5596140180044, 0xed761405a0044, 0x49e761402a0023, 0x2b60f61417d0023, 0x49d536140100024, 0x9e361c06a0044, 0x29d96240180023, 0x89d36240570023, 0x2538f6241470023, 0xca362c0310044, 0x12ead62c0e10023, 0x2224f62c12c0023, 0x9cb63400a0023, 0x4d763c0280044, 0x128d63c0420045, 0xcc2d63c0880023, 0xea5763c00c0045, 0x1908f63c00a0046, 0x1bfcf63c0f60023, 0x3299163c15a0024, 0x41b64400f0045, 0x2c32964400a0024]
private def rowsAtPart55 : Array ℕ := #[0x83964c01f0044, 0xbcf64c0240044, 0x15d4f64c0c00023, 0x250f164c18a0023, 0x876540280085, 0x1014f96540180024, 0x72d65c05b0044, 0x19d3b65c1330023, 0xbf66401f0085, 0x7d166c0180044, 0x984f66c0540023, 0x1805766c09a0023, 0x321ff66c1950024, 0x15d967400f0023, 0x670f6740390023, 0x567c0150106, 0x7167c00c0085, 0x35cf67c01e0023, 0x1297167c1210023, 0x2ede767c12c0023, 0x721af67c0100024, 0xe96d6840930023, 0x3d368c00c0044, 0xfd968c02d0044, 0x1695d68c15f0023, 0x95b169404c0024, 0x1381d6940e80023, 0x3f69c0130085, 0x2fd69c00f0044, 0xbd969c0570044, 0x647169c04b0023, 0x2deb6a400a0045]
private def rowsAtPart56 : Array ℕ := #[0x1c93f6a41bc0023, 0x1f16ac0060045, 0x9536ac0640044, 0xddd6b40370044, 0x11a96b40420044, 0x149376b408d0024, 0x7db6bc0250044, 0x18bb6bc0390045, 0x27a576bc1d70023, 0x5f6c40180085, 0x93b6c40630044, 0xa496c40180045, 0x16f16c404b0044, 0x129296c40bb0023, 0x841b6cc00a0045, 0xd2ff6cc09d0023, 0xe9256cc0640024, 0xf916d404c0044, 0x57eb6d400f0045, 0xc48d6d404f0023, 0x13af6dc0460045, 0x53d6e40130045, 0x2321d6e40e10023, 0x9a60b6e40100024, 0x90b6f40610044, 0x2df56f401f0023, 0x137a1d6f40100025, 0x11117040420044, 0x6de17040520023, 0x1b2b97041210023, 0x8f370c0600044, 0xbe770c0280044]
private def rowsAtPart57 : Array ℕ := #[0x1f2a57140fc0024, 0xb4972c0330044, 0x1b01b72c1410023, 0x8c373c0090023, 0x541173c00a0045, 0x2489f73c0fa0024, 0x2e3a973c1960023, 0x28b97440280023, 0x1bec77441290023, 0x2b26974417b0023, 0x1cf74c0100086, 0xeb1b74c0060025, 0x18d8774c0c90024, 0x7e7db74c00c0024, 0xa410774c00f0024, 0xc2a6774c0100024, 0x3b7540150085, 0x14afd7640f60023, 0x1ed6976410f0023, 0xc88776c0c30023, 0x1bc2976c0f40023, 0x757740060086, 0x18ae97740d90023, 0x3f177c0100044, 0x60d77c0250044, 0x159a977c0be0023, 0x87b78405b0044, 0x11f97840540044, 0x1e85d7841330023, 0x9378c0180085, 0x38778c02d0044, 0xf72978c0880023]
private def rowsAtPart58 : Array ℕ := #[0x23c0178c1210024, 0xaf7940060086, 0x3d979400c0045, 0x86379c05a0044, 0x685d79c0420023, 0x94a979c0520023, 0x1884b79c17d0023, 0x457a40100085, 0x1f57a400a0044, 0x63697a40370023, 0x1a8417a419c0023, 0x2083b7a41470023, 0x521f7b40370023, 0x68457b402d0024, 0xba897b404b0023, 0x1e82d7b41da0023, 0x637bc0060086, 0xc34b7bc0630024, 0x114817bc0b80023, 0x208237bc1f90023, 0x3fb7cc0130044, 0x299457cc1ba0023, 0x2dee17cc1260023, 0x33f7d401b0044, 0xcbd7d40570044, 0x80c17d40600023, 0x2f057dc0060046, 0xa8197dc06a0023, 0x177e40060107, 0x81b7e40570044, 0x247f77e416f0023, 0x107fb17e40150024]
private def rowsAtPart59 : Array ℕ := #[0x14df7ec0420044, 0x112f7f404c0044, 0x296a77f41ec0023, 0xc7f77fc07e0023, 0x1208f7fc0c00023, 0x171c57fc0bb0024, 0x1958040070086, 0x1e2f18041410023, 0x267d58041830023, 0x100980c04b0044, 0x1ba380c0150023, 0x7eb8140070045, 0xd318140450044, 0xa34781c00f0045, 0x8b8240130085, 0x78182401b0045, 0x1c7bf8240c30024, 0x582c00a0106, 0x7d382c0540044, 0xd6b8340340044, 0x10ca78340880024, 0x10e783c0330045, 0x107b383c0a60023, 0x167ad83c09a0024, 0x598440310085, 0x2a7918441ab0023, 0x118b84c04f0044, 0xe118540280044, 0x47a78540460023, 0x4185c0240085, 0x7a385c0520044, 0x2a01785c1f30023]
private def rowsAtPart60 : Array ℕ := #[0xc2d8640360044, 0x87938640840023, 0x1cc6b8641560023, 0x15418740400045, 0x764987404f0023, 0xe77587c0e10023, 0x477788401f0024, 0x1fb0d8841510023, 0x2875388416c0023, 0x55788c0150044, 0x1fa8788c0090024, 0xe198940420044, 0x12bd8940460044, 0x2674589415a0023, 0xb589c0090086, 0x75b8a404f0044, 0x426b8a40220024, 0x21e158a40d90023, 0x818ac0090107, 0x2678ac00f0044, 0x141f8ac0390044, 0x188d8ac0460045, 0x1a7398ac19b0023, 0x2c7278ac1300024, 0x2b98b40130044, 0x82578b40570023, 0x1c72f8b41ba0023, 0x227298b41360023, 0x101f8bc0360044, 0x17158bc0520045, 0x144b98bc0d80023, 0x1872b8bc0f60023]
private def rowsAtPart61 : Array ℕ := #[0x338c400c0085, 0x8a38c401f0045, 0x12218c40370044, 0x4d9d8c40070046, 0x59a938c40090025, 0x184a58cc0060025, 0x227118cc2170023, 0x2c97d8cc1da0023, 0x1022f8d40c00023, 0x1e70d8d41120023, 0x7f4638d400c0025, 0xbd8dc0280085, 0x207038dc0de0024, 0x1b18e400f0086, 0xd818e40420044, 0x7138ec04c0044, 0x2047d8ec1050024, 0x21f8f40100044, 0x558fc01e0085, 0x10278fc0400044, 0x1c6e78fc11e0023, 0x6fb90404b0044, 0xa2590401f0044, 0xab839040450023, 0x170bd9041120023, 0x186e39040dc0023, 0x8d90c01e0085, 0x11d990c0450044, 0x9d1190c0750023, 0x1624b90c08e0023, 0x1f91d90c00a0024, 0x79140150106]
private def rowsAtPart62 : Array ℕ := #[0x46e791402d0023, 0x9d791c0250044, 0xc2991c0390044, 0x759240070086, 0x6279240130044, 0xe6cd9240630024, 0x146c79240b80023, 0x19f5f9240d20024, 0xd3992c02a0044, 0x126b99340a60023, 0x10b9f93c0c70023, 0x15cd593c0e80023, 0x22994400a0044, 0x37f394402a0023, 0x804d9440070046, 0x5f94c00f0086, 0x404994c00a0045, 0x3667d94c1740024, 0x4595400f0085, 0x62d9540150044, 0x92195404b0044, 0xb3d9540250044, 0x42d95c01f0044, 0xc9d95c0420044, 0x469f95c0450023, 0x13a4195c09f0024, 0x2268195c15a0023, 0x66959640640023, 0xc68f9640700023, 0xeea396400f0045, 0x3066b96414b0024, 0x90996c0370044]
private def rowsAtPart63 : Array ℕ := #[0x4159740340044, 0x21597c01e0086, 0x68397c0460044, 0x168e397c0f00023, 0x867398404c0023, 0xf9798c0450044, 0x1066398c0ff0023, 0x2cad998c11e0023, 0x66b9940450044, 0x1265999411e0023, 0x30d9d9941ad0023, 0x17799c0130044, 0x3e59a40180044, 0x12a99a40540044, 0x46579a40280023, 0x945c79a40130024, 0x6b9ac01b0085, 0xb999ac01b0045, 0x41639ac0310023, 0x1863b9ac17b0023, 0x1067c39ac0130024, 0x26499b40160023, 0xe63d9b40090024, 0x2489d9b41410023, 0xa39bc0250085, 0x1b19bc00c0044, 0xb2f9bc0360044, 0x1c6279bc1b90023, 0x2175d9bc1260023, 0x2861b9bc1960023, 0xf59c400c0086, 0x399cc00c0085]
private def rowsAtPart64 : Array ℕ := #[0x79b9cc0280044, 0x70059cc0390024, 0x1b4dd9cc0f00023, 0xb179d405b0044, 0x3b9dc00a0085, 0x6239dc0420044, 0x126119dc07e0024, 0x245ff9dc2350023, 0xad7bf9dc00f0024, 0x1211d9e409f0023, 0x39d9ec01e0044, 0xefdd9ec0840023, 0xd6d9f404b0045, 0xc5ff9f40070025, 0x20f0f9f40d30023, 0x5c1da040330023, 0x1f22ba041720023, 0x24361a041810023, 0x3a5c1a0418f0024, 0x5f3a0c0400044, 0x2adda0c0180023, 0x145d7a140cd0023, 0x1231a1c0340045, 0x2c5a7a2c18f0023, 0x355a340130045, 0xeefa340310044, 0xcaaba340870023, 0x165b5a340e10023, 0x47a3c00a0085, 0xe33a3c0370044, 0x2a599a3c17d0023, 0xf93a4404b0044]
private def rowsAtPart65 : Array ℕ := #[0x121a4c0070086, 0x33da4c0100044, 0x118909a4c0100024, 0x3665a5400a0045, 0x2e091a541740024, 0x5dd37a5400a0025, 0xa35a5c01f0045, 0x25a1a5c0250023, 0x15345a5c0880023, 0xa87a640400044, 0x4da6c0100085, 0x658da6c0630023, 0x2456fa6c1470023, 0x2c0d5a6c11a0023, 0x1257a740340044, 0x127efa740dc0023, 0x3779da741630023, 0xea7a7c0640044, 0x22561a7c1350023, 0x35a840130085, 0xc56fa840c00023, 0x2571a8c0180023, 0x27b73a8c1410024, 0x61fa940180044, 0xa57a9404c0044, 0x1c54fa9411d0023, 0xe9239a940130024, 0xf5a9c0060086, 0x12551a9c11d0023, 0x14547aa413c0023, 0x8c5aac00c0086, 0x2065aac0160023]
private def rowsAtPart66 : Array ℕ := #[0xc2d1aac0090024, 0x10543aac0700024, 0x139ffaac00f0046, 0x1c537aac0ff0023, 0x5ab40160106, 0x54bab40390044, 0x659ab401e0044, 0x1301ab40540044, 0x895fdab400f0025, 0x7209abc00c0045, 0xff1fbabc00f0025, 0xba1ac40250044, 0xe5fac40390044, 0xa6abac400c0045, 0x309f7ac41ab0023, 0x12e9acc0390045, 0x1865acc0450044, 0x652dacc0400023, 0x1e515acc1d70023, 0x7a1ad40250044, 0xf297fad40100024, 0x451fadc01e0024, 0x1650dadc0c90023, 0x27637adc15a0023, 0x51bae40370044, 0x5db3ae40460023, 0x27aec0160085, 0x5daec00a0085, 0x135aec00f0086, 0x9a5aec0420044, 0x2c73aec01e0023, 0x850baec0540023]
private def rowsAtPart67 : Array ℕ := #[0x1add5aec00c0046, 0x79af40240085, 0xeed5af409f0023, 0x1e277af400c0024, 0x503afc0360044, 0xc65afc05b0044, 0x1743b040460045, 0x17ff7b040d30023, 0x104e3b0c0930023, 0x14eb7b0c0b80023, 0x19fedb0c1350023, 0x707b140250044, 0x11d77b1409d0023, 0xe4d5b1c0810023, 0x264bdb1c1060024, 0x2e9a1b1c00c0024, 0x3c71db1c00f0024, 0x49b240160085, 0x65b2c00f0085, 0x4d3b2c0340044, 0x89b7b2c04c0023, 0xea3b340420044, 0x5877b340310023, 0x264a5b341810023, 0x31b3c00f0085, 0x469b3c0150044, 0x2737b3c0160023, 0x14941b3c0840023, 0x25fb1b3c1330024, 0x4bbb440330044, 0x1673b4404b0044, 0x13acfb440ea0023]
private def rowsAtPart68 : Array ℕ := #[0x20009b440cd0023, 0x10bb4c0240085, 0x84abb4c04b0023, 0x1a499b4c0b40024, 0x13086fb4c0160024, 0x28483b541950023, 0x36d99b5415f0023, 0x6bb5c0160085, 0x287b5c0090086, 0x649db5c0390023, 0x145bb6404c0044, 0x2499b640240023, 0x14487b6408b0024, 0xe6fbb6c0750024, 0x48bb740310044, 0x17bdb7404b0044, 0x106f1b740af0023, 0x1a95db7413c0023, 0x915b7c01e0044, 0x2481b7c0150023, 0x847bb7c0810023, 0xd5b1b7c09f0023, 0x1c953b7c1300023, 0x5b8c0100106, 0xbd5b8c0220045, 0x12461b8c0b80023, 0x8db940160086, 0x6e1b9402a0044, 0x8fdb940280044, 0x1137b940540044, 0x8463b940390024, 0xe45db940de0023]
private def rowsAtPart69 : Array ℕ := #[0x81ddba40420024, 0x8d77ba40390023, 0x66863ba400c0024, 0x75bac0180085, 0x2451bac0100024, 0x509dbac0360023, 0x19575bac0cd0024, 0x7093bb40540023, 0x16435bb415a0023, 0x2e41dbb41d10023, 0x30413bbc14a0024, 0x279bc400c0044, 0x297c3bc41b90023, 0x1c417bcc1b70023, 0x33649bcc0090025, 0x42bbd402d0044, 0x1a51bd404b0045, 0x18413bd40070025, 0x2a401bd41210024, 0xe7bdc0180085, 0xc81bdc02a0044, 0x1cbfbdc00f0024, 0xa81be401e0044, 0xe4dbe40330045, 0x1069be404f0044, 0xdf21be40a60023, 0x13057be409a0024, 0x223f9be42140023, 0x183fbbec0f40023, 0x99bf40090086, 0x876b7bf400c0024, 0xa69bfc0330044]
private def rowsAtPart70 : Array ℕ := #[0x81c0c0130085, 0x885c0c0220044, 0x2215bc0c1950023, 0x8d7c140700044, 0x8875c140370023, 0x3e3c1c02a0044, 0x7a03c1c05b0023, 0x183cbc1c0a60024, 0x1f605c240c90023, 0x1021c2c05a0045, 0x68b9c2c0460023, 0x2accdc2c1120023, 0x2f269c2c17d0024, 0xcd831c2c00f0024, 0x3cbc340070045, 0x12b1bc340c70023, 0x1bc3c0070107, 0x639c3c04f0044, 0xd9bc3c04c0045, 0x1bc3dc4414a0023, 0x3b3c4c0280044, 0xb333c4c00c0045, 0xc3a7c4c0540024, 0x1e395c4c1300023, 0xd83c540520044, 0x14e5c540100023, 0x661bc540340024, 0x673c5c0220044, 0xcc7c5c02a0044, 0x28d4bc6414a0024, 0x609c6c0220045, 0x20373c6c1440023]
private def rowsAtPart71 : Array ℕ := #[0x7c7401e0106, 0x28fc7400a0044, 0x877c7400f0045, 0x4387c740420023, 0x22acbc7419c0023, 0x8fc7c0150085, 0x637dc7c0610023, 0x1571fc7c0ff0023, 0x9c8401b0106, 0x5f1c840310044, 0xf6fc840370045, 0x2bbedc841d10023, 0x85fc8c0330044, 0x1723c8c0420045, 0xa369c8c09f0023, 0x13a3bc8c07e0023, 0x2e345c8c13c0024, 0x77c9401e0085, 0x36bc940250044, 0xacdc940130045, 0xce9c9401e0045, 0x169dc940400044, 0xc35fc940be0023, 0x1f103c940c70023, 0x93c9c01e0085, 0x6e7c9c01b0044, 0x102fc9c04f0044, 0x2282dc9c1170024, 0x1034bca40fc0023, 0x353cac0240044, 0x1c5adcac1510023, 0x2432fcac16c0023]
private def rowsAtPart72 : Array ℕ := #[0x7ddcb40180045, 0xe9dcb40310044, 0x1017cb40330044, 0xf201cb40b40023, 0xc67cbc0370044, 0x22321cbc0ea0024, 0x18323cc41780023, 0x11eb39ccc0100024, 0xf79cd401b0045, 0x323cdc0220044, 0xbffcdc02d0044, 0x1e305cdc1d50023, 0x2d6a7cdc16f0024, 0x4bce400c0086, 0x1608fce41060023, 0xc37cec0250045, 0x222f1cec2130023, 0x11cfcf401f0045, 0x7e71cf40330023, 0x242e7cf42320023, 0x579cfc0100045, 0x795cfc0340044, 0x10a9d0c0420044, 0x1625d0c0460044, 0x15df1d0c0b10024, 0xc771d140100045, 0x27189d1413c0024, 0x7cfd1c0630044, 0x1369d1c04b0044, 0xa2d9d1c0460024, 0xfb71d1c0bb0023, 0x60ba7d1c00c0024]
private def rowsAtPart73 : Array ℕ := #[0x2dbd2401f0044, 0x27c5d2401e0023, 0x3d2c00f0106, 0x2c2a7d2c1bc0023, 0xae1d340390044, 0x15b53d340e70023, 0x5d3c0090106, 0xa7d3c0220085, 0x1b5d3c0150086, 0x2c3d3c01e0044, 0x1079d3c0360044, 0x21db5d3c1680023, 0x26eebd3c1560023, 0x531d440420044, 0x13f5d440390045, 0xf8d3d4407e0024, 0x92cb5d4400f0024, 0x3dd4c0220085, 0x4abd4c0100044, 0xf01d4c05b0044, 0x130183d4c0180024, 0x9653d540700023, 0x1db2bd541050023, 0xabd5c00a0086, 0x1a9ebd5c0ea0023, 0x25d640150085, 0xc7d6401b0085, 0x319d6400c0044, 0x796fd640310023, 0x18b9d6c00a0045, 0x1476bd6c0b40023, 0x2289d740220023]
private def rowsAtPart74 : Array ℕ := #[0x1e6ffd740c30023, 0x26265d741050024, 0x93b5d7c04b0024, 0xe4ebd7c07e0023, 0x1d88dd7c15f0023, 0x27bd8401b0044, 0x1bcbd840400045, 0x6275d840600023, 0xb3abd840630023, 0x13d387d840150024, 0x7bd8c01f0085, 0xb1d8c0240085, 0x4e9d8c0180044, 0xd59d8c01f0045, 0x14bbd8c0520044, 0x3135d8c0250023, 0x20253d8c0dc0024, 0xb8fd9404f0044, 0x1945d9404c0045, 0x1d7dd940330045, 0x512bd9402d0023, 0x5dfda401f0044, 0xe24dda40dc0023, 0x157dac00c0086, 0x2e225dac19f0023, 0x24bdb40070045, 0x1fd3db40370045, 0x2e97db40180024, 0x12239db411a0023, 0x2241dbc0160023, 0x235d1dbc1780023, 0xb9dcc01b0085]
private def rowsAtPart75 : Array ℕ := #[0x233dcc0180044, 0x341dcc00c0045, 0x2a209dcc17b0023, 0x69dd40250085, 0x6bddd401b0044, 0xe21ddd40610024, 0x1a211dd41960023, 0x421fddc02a0023, 0x12b35ddc0780023, 0xfd1de40460044, 0x10dfde404c0044, 0xbd1bdec07e0023, 0x10e51dec0c90023, 0x201f3dec1f30023, 0x871df401b0044, 0x16c9df40450044, 0xdd11df40700024, 0x17f7ddf40ff0023, 0x34f8ddf41530023, 0x203dfc0160044, 0x361cddfc1720024, 0x68de0402d0044, 0xbd3e040610044, 0xec7e0402a0044, 0x21f9e0400f0024, 0xec43e040100045, 0x221d1e0c1330023, 0x1ebe140150044, 0x94de1402d0044, 0x12cbe140390044, 0x459e1c0240044, 0x142be1c0420044]
private def rowsAtPart76 : Array ℕ := #[0x81dbe1c0520023, 0x201c3e1c1210023, 0x7e2400c0106, 0xa933e2407e0023, 0xc5e2c0280085, 0x77f3e2c0060025, 0x1e1b5e2c10f0023, 0xecde3402d0044, 0x15f9e340520044, 0x5be3c0150085, 0x29f23e3c1530024, 0xbe440150106, 0x1bbe440130044, 0x6f6be4402d0023, 0xfb081e440100024, 0x697e5401e0044, 0x28183e540070025, 0x4415e5c0330023, 0x1818be5c0d90023, 0x2cdc5e5c18a0023, 0x1f5e640180086, 0x12d5e6400a0024, 0x29c85e6416f0023, 0x34a8be641510023, 0x463e6c0100045, 0xd537e6c08e0023, 0x1617de6c0c70023, 0x6d1e740150044, 0x104fe7405b0045, 0x19799e7410f0023, 0xcfe7c02a0085, 0xa4de7c0360044]
private def rowsAtPart77 : Array ℕ := #[0xb5be7c0450044, 0xe175e7c08e0023, 0x1416fe7c00a0024, 0x208c5e7c11e0023, 0x4177e840400023, 0x173e8c0100044, 0x1a645e8c0e80023, 0x8163e9407e0023, 0x17505e940cd0023, 0x10d40fe9400f0025, 0x64fe9c0340044, 0xdb1e9c0420044, 0x6505e9c00a0045, 0xa159e9c09d0023, 0x15bea400f0044, 0x7afea401e0044, 0x8bdea40310045, 0x1ee3ea40150023, 0x104cfea40100045, 0xd5eac01f0085, 0xe1feac0450044, 0xb005eb40610023, 0x1013beb40fa0023, 0x1a3a7eb41170023, 0x1f4ddeb41740023, 0x2e87feb41780024, 0xd13ebc0310044, 0x613debc02a0024, 0x7ec5ebc0460023, 0x3b1ec40150045, 0x1c45ecc0100023, 0xa129ecc05b0023]
private def rowsAtPart78 : Array ℕ := #[0x28ec1ecc1060023, 0x39edc0070107, 0x1a109edc1950023, 0x2636bee41c60023, 0x113eec00c0044, 0x10e5eec04f0044, 0x610deec0370023, 0x18fbfeec1290023, 0x7efc0160106, 0x3defc00f0107, 0x80befc0030087, 0x8e3efc01e0044, 0x40ffefc0250023, 0x160edefc0de0023, 0x280dbefc1120024, 0x85df0406a0044, 0x9f0c00f0106, 0x20f1f0c0130023, 0x751f140240044, 0x14b939f140100024, 0x10aabf1c0870024, 0x1fe4df1c17b0023, 0x1215f240570044, 0x36fff240250023, 0x12aa1f240de0023, 0x21e43f241120024, 0x79f2c0130086, 0xf961f2c0a60023, 0x11c2ff2c0720023, 0x1c0b7f2c0c00024, 0xe81f340630044, 0x1d2f7f340bb0023]
private def rowsAtPart79 : Array ℕ := #[0x14f1f3c0460044, 0x1a0a9f3c1060023, 0x42df440100044, 0x9dff4401e0045, 0x321f540280044, 0x12f3f5404b0044, 0x20a9f540150023, 0xa58df540540024, 0x1992ff541300023, 0xc583f5c0930023, 0x1c087f5c11a0023, 0x430df6402d0023, 0x3006bf641b00023, 0xa6bf6c01e0045, 0x1056ff6c0ae0023, 0xef5f740460044, 0x1cabf740420045, 0xa081f740450024, 0x2e05df7419e0023, 0x4f1f7c00a0086, 0x28a33f7c1b00023, 0x2f1f840160044, 0x11b5f840090045, 0x235f8c01b0086, 0x6d9f8c0160044, 0x13411f8c0e50023, 0x26a25f8c00a0025, 0x39cbff9400a0024, 0xa3bf9c0540044, 0x1172df9c0700023, 0x20043f9c1420023, 0x32031f9c1560024]
private def rowsAtPart80 : Array ℕ := #[0x1519fa404b0045, 0xa051fa409c0023, 0x13723fa40070025, 0x28033fa41680023, 0x6a7fac0180045, 0xd9dfac0330044, 0xc047fac0bb0023, 0xa23fb40310044, 0xd17fb40400044, 0x26025fb41560023, 0x2c01ffb412d0024, 0x33b85fb414b0023, 0x22021fbc1560023, 0x9b9fc40330044, 0xcef3fc409a0023, 0x24017fc41440023, 0x4c5fcc0100044, 0xcfffcc0250044, 0xeee9fcc0790024, 0x409fd40100044, 0xafffd40250044, 0x16015fd41560023, 0x31619fdc18f0024, 0x891e3fdc0100024, 0x291fe40100044, 0x9f3fe407e0044, 0x4fffec0250044, 0x16edfec0450045, 0x11d8bfec0be0023, 0xbfffff40790023, 0xffffc0250085, 0x69d5ffc04f0023]
def rowsAt (i : ℕ) : ℕ :=
  let j := i/32
  (if j<40 then (if j<20 then (if j<10 then (if j<5 then (if j<2 then (if j<1 then rowsAtPart0 else rowsAtPart1) else (if j<3 then rowsAtPart2 else (if j<4 then rowsAtPart3 else rowsAtPart4))) else (if j<7 then (if j<6 then rowsAtPart5 else rowsAtPart6) else (if j<8 then rowsAtPart7 else (if j<9 then rowsAtPart8 else rowsAtPart9)))) else (if j<15 then (if j<12 then (if j<11 then rowsAtPart10 else rowsAtPart11) else (if j<13 then rowsAtPart12 else (if j<14 then rowsAtPart13 else rowsAtPart14))) else (if j<17 then (if j<16 then rowsAtPart15 else rowsAtPart16) else (if j<18 then rowsAtPart17 else (if j<19 then rowsAtPart18 else rowsAtPart19))))) else (if j<30 then (if j<25 then (if j<22 then (if j<21 then rowsAtPart20 else rowsAtPart21) else (if j<23 then rowsAtPart22 else (if j<24 then rowsAtPart23 else rowsAtPart24))) else (if j<27 then (if j<26 then rowsAtPart25 else rowsAtPart26) else (if j<28 then rowsAtPart27 else (if j<29 then rowsAtPart28 else rowsAtPart29)))) else (if j<35 then (if j<32 then (if j<31 then rowsAtPart30 else rowsAtPart31) else (if j<33 then rowsAtPart32 else (if j<34 then rowsAtPart33 else rowsAtPart34))) else (if j<37 then (if j<36 then rowsAtPart35 else rowsAtPart36) else (if j<38 then rowsAtPart37 else (if j<39 then rowsAtPart38 else rowsAtPart39)))))) else (if j<60 then (if j<50 then (if j<45 then (if j<42 then (if j<41 then rowsAtPart40 else rowsAtPart41) else (if j<43 then rowsAtPart42 else (if j<44 then rowsAtPart43 else rowsAtPart44))) else (if j<47 then (if j<46 then rowsAtPart45 else rowsAtPart46) else (if j<48 then rowsAtPart47 else (if j<49 then rowsAtPart48 else rowsAtPart49)))) else (if j<55 then (if j<52 then (if j<51 then rowsAtPart50 else rowsAtPart51) else (if j<53 then rowsAtPart52 else (if j<54 then rowsAtPart53 else rowsAtPart54))) else (if j<57 then (if j<56 then rowsAtPart55 else rowsAtPart56) else (if j<58 then rowsAtPart57 else (if j<59 then rowsAtPart58 else rowsAtPart59))))) else (if j<70 then (if j<65 then (if j<62 then (if j<61 then rowsAtPart60 else rowsAtPart61) else (if j<63 then rowsAtPart62 else (if j<64 then rowsAtPart63 else rowsAtPart64))) else (if j<67 then (if j<66 then rowsAtPart65 else rowsAtPart66) else (if j<68 then rowsAtPart67 else (if j<69 then rowsAtPart68 else rowsAtPart69)))) else (if j<75 then (if j<72 then (if j<71 then rowsAtPart70 else rowsAtPart71) else (if j<73 then rowsAtPart72 else (if j<74 then rowsAtPart73 else rowsAtPart74))) else (if j<78 then (if j<76 then rowsAtPart75 else (if j<77 then rowsAtPart76 else rowsAtPart77)) else (if j<79 then rowsAtPart78 else (if j<80 then rowsAtPart79 else rowsAtPart80)))))))[i%32]?.getD 0
private def rowsOffsetWordPart0 : Array ℕ := #[0x0, 0x0, 0x0, 0x10000e000a00060000000000000000, 0x2600230022001f001d001c00190016, 0x3700360033002e002c002900280027, 0x4d00490047004600450041003c0039, 0x60005d005b0058005500500050004d, 0x6f006e006a00680067006500630061, 0x8b00890085007f007b007700730070, 0x9b009a00960095009400910090008d, 0xb100ad00aa00a800a700a400a2009d, 0xc900c600c400c000bc00b900b800b3, 0xdc00db00d800d500d200d000ce00cb, 0xf200ef00eb00e700e200e000df00dd, 0x107010300ff00fe00fc00fa00f800f4, 0x11701130110010f010f010d010a0108, 0x12a012901280122011f011e011b0118, 0x13d013b013601350132012f012f012c, 0x151014d014a0146014601450142013e, 0x16a016801670162015e015d01570153, 0x181017e017801740171016f016c016c, 0x1950194018d018c0189018701840183, 0x1af01ab01a901a701a601a1019f019c, 0x1c801c601c201c001bb01b801b501b3, 0x1d601d401d301d301d201d001cf01ca, 0x1e901e701e501e301df01dc01dc01d9, 0x1f901f701f301f101ee01ed01ec01ea, 0x204020301ff01fd01fd01fd01fd01fa, 0x2150211020f020c020b020a02070205, 0x2230221021f021e021b021902160216, 0x23e023902370233022e022c02280226]
private def rowsOffsetWordPart1 : Array ℕ := #[0x2590255024f024c0249024702440241, 0x26b026902680266026502620260025c, 0x27f027e027c027902760274026e026e, 0x29b029802950291028c028702840283, 0x2b502b202b002ad02ac02a802a3029f, 0x2c502c302c202c102bd02bc02bb02b7, 0x2dd02da02d502d202ce02cd02cb02c6, 0x2f102ee02ec02e702e502e402e102de, 0x30903070305030302ff02fc02fa02f6, 0x3170316031403120311030e030e030b, 0x330032e032d032903250321031e0318, 0x34803450341033c033a033703360333, 0x35e035b03580352034f034d034a0348, 0x37703750372036e036603620360035e, 0x3860384038203810380037d037b0378, 0x39f039b039803950392038f038d038a, 0x3b303b003ac03ab03a903a703a303a1, 0x3cd03ca03c503c303c103be03bb03b8, 0x3e103dd03da03d703d403d203d003cd, 0x3fd03f803f603f403f003eb03e803e4, 0x411040f040d04090408040604040400, 0x42504220420041c0417041704150412, 0x43504320430042e042b042a04290428, 0x44204420441043f043e043d043c0439, 0x456045304520451044e044c04470446, 0x46b0468046504630462045e045c045a, 0x487048604840480047f047a04750470, 0x4a0049e049b049804960492048d0489, 0x4bb04b604b304b104ac04aa04a704a3, 0x4d304d204cf04cb04c604c204be04bc, 0x4e304e104e004de04dd04dc04da04d6, 0x4f704f304ef04ee04e904e804e704e4]
private def rowsOffsetWordPart2 : Array ℕ := #[0x5060504050104fe04fc04fa04fa04f9, 0x51b0518051405110510050d050b050a, 0x52e052d052b052705250523051f051c, 0x5400540053d053a0538053405300530, 0x554055305520552054d054805440542, 0x5690567056505620560055e055b0559, 0x57a057a0577057405720570056d056a, 0x58d058c0588058605850582057e057b, 0x5a405a305a305a0059b059805940590, 0x5b105b005ad05ab05aa05a905a705a6, 0x5c605c105bf05bd05bc05bb05b705b4, 0x5db05d805d505d405d105cd05ca05ca, 0x5ef05eb05e705e405e105df05de05de, 0x60706050602060005fd05f905f405f1, 0x6190617061506120610060f060c060a, 0x62e062c062a062906240621061d061c, 0x6420640063e063b0639063606330630, 0x658065506540653064e064c06460642, 0x664066406630662065f065d065c065b, 0x672067006700670066f066c06690667, 0x68606830682067f067e067906790675, 0x698069606950691068f068d068c0689, 0x6b006b006ac06ab06a606a2069f069c, 0x6c206bf06bc06b806b806b606b506b2, 0x6d706d606d306d006cf06ca06c906c7, 0x6ef06ed06e906e806e606e406e006de, 0x7060703070106ff06fb06f906f606f5, 0x71b07180718071507140711070e0709, 0x72307230721072107210720071e071b, 0x73707350733073107310730072a0727, 0x750074c074c074707430741073d073a, 0x76307610760075c075a075707540754]
private def rowsOffsetWordPart3 : Array ℕ := #[0x77507730771076e076d076b07690766, 0x785078307830780077d077b077a0778, 0x79c07980792078f078e078b07890786, 0x7b207b107af07ad07ab07a807a507a0, 0x7ca07c907c807c307c107bf07ba07b5, 0x7e107e007df07db07d607d207cf07cc, 0x7f807f507f007ec07eb07e807e507e4, 0x80f080c080a08090804080307ff07fe, 0x81c081808170817081608150813080f, 0x831082e082a0829082608230820081f, 0x8490844083e083d083b083708350833, 0x8640861085a085808550853084f084b, 0x878087508720871086d086b08680866, 0x892088e088d088a088708850881087d, 0x8aa08a708a308a008a0089a08970897, 0x8bf08bd08bc08b608b308af08ad08ab, 0x8d008ce08c908c808c508c308c008c0, 0x8e508e008de08dd08db08d808d408d3, 0x904090008fd08fc08f808f108ec08e8, 0x9140911090f090d0909090809070906, 0x926092409220920091b091909160916, 0x942093f093d0939093709350931092d, 0x95d09590957095509550951094a0945, 0x973096e096b096909670963095f095f, 0x989098709840982097e097b097a0975, 0x99e099b099809940991098f098f098b, 0x9ba09b509b309ae09aa09a709a509a4, 0x9c809c809c409c309c109c109be09bd, 0x9e009de09da09d609d409d209d009cf, 0x9f309ef09ed09eb09e909e409e409e2, 0xa0c0a070a040a0009fc09fb09f709f5, 0xa1e0a1d0a1a0a180a160a130a100a0d]
private def rowsOffsetWordPart4 : Array ℕ := #[0xa20]
def rowsOffsetWord (i : ℕ) : ℕ :=
  let j := i/32
  (if j<2 then (if j<1 then rowsOffsetWordPart0 else rowsOffsetWordPart1) else (if j<3 then rowsOffsetWordPart2 else (if j<4 then rowsOffsetWordPart3 else rowsOffsetWordPart4)))[i%32]?.getD 0
private def rowsOff (k : ℕ) := (rowsOffsetWord (k/8) >>> (16*(k%8)))%65536
private def rowsSeek (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2592
  | fuel+1, i => if rowsAt i/1073741824=b then i else rowsSeek b fuel (i+1)
def rowsIx (b : ℕ) : ℕ :=
  let k := b/2%1024
  rowsSeek b (rowsOff (k+1)-rowsOff k) (rowsOff k)
def rowsOK (i : ℕ) := FourFront.packedCheck (rowsAt i)
def rowsKnown := FourFront.hit rowsAt rowsIx 2592
def baseKnown (d t lo b : ℕ) := rowsKnown d t lo b || prefixKnown d t lo b

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB000 : RowCertificate rowsOK 0 6 :=
  FourFront.compactCert rowsAt 0 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB001 : RowCertificate rowsOK 6 7 :=
  FourFront.compactCert rowsAt 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB002 : RowCertificate rowsOK 7 29 :=
  FourFront.compactCert rowsAt 7 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB003 : RowCertificate rowsOK 29 38 :=
  FourFront.compactCert rowsAt 29 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB004 : RowCertificate rowsOK 38 40 :=
  FourFront.compactCert rowsAt 38 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB005 : RowCertificate rowsOK 40 41 :=
  FourFront.compactCert rowsAt 40 1 (by decide +kernel)
theorem rowsSpan000 : RowSpan rowsOK 0 41 := (RowSpan.join (RowSpan.join rowsB000.checked (RowSpan.join rowsB001.checked rowsB002.checked)) (RowSpan.join rowsB003.checked (RowSpan.join rowsB004.checked rowsB005.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB006 : RowCertificate rowsOK 41 47 :=
  FourFront.compactCert rowsAt 41 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB007 : RowCertificate rowsOK 47 55 :=
  FourFront.compactCert rowsAt 47 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB008 : RowCertificate rowsOK 55 61 :=
  FourFront.compactCert rowsAt 55 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB009 : RowCertificate rowsOK 61 65 :=
  FourFront.compactCert rowsAt 61 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB010 : RowCertificate rowsOK 65 66 :=
  FourFront.compactCert rowsAt 65 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB011 : RowCertificate rowsOK 66 77 :=
  FourFront.compactCert rowsAt 66 11 (by decide +kernel)
theorem rowsSpan001 : RowSpan rowsOK 41 77 := (RowSpan.join (RowSpan.join rowsB006.checked (RowSpan.join rowsB007.checked rowsB008.checked)) (RowSpan.join rowsB009.checked (RowSpan.join rowsB010.checked rowsB011.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB012 : RowCertificate rowsOK 77 93 :=
  FourFront.compactCert rowsAt 77 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB013 : RowCertificate rowsOK 93 101 :=
  FourFront.compactCert rowsAt 93 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB014 : RowCertificate rowsOK 101 112 :=
  FourFront.compactCert rowsAt 101 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB015 : RowCertificate rowsOK 112 119 :=
  FourFront.compactCert rowsAt 112 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB016 : RowCertificate rowsOK 119 120 :=
  FourFront.compactCert rowsAt 119 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB017 : RowCertificate rowsOK 120 124 :=
  FourFront.compactCert rowsAt 120 4 (by decide +kernel)
theorem rowsSpan002 : RowSpan rowsOK 77 124 := (RowSpan.join (RowSpan.join rowsB012.checked (RowSpan.join rowsB013.checked rowsB014.checked)) (RowSpan.join rowsB015.checked (RowSpan.join rowsB016.checked rowsB017.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB018 : RowCertificate rowsOK 124 133 :=
  FourFront.compactCert rowsAt 124 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB019 : RowCertificate rowsOK 133 143 :=
  FourFront.compactCert rowsAt 133 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB020 : RowCertificate rowsOK 143 148 :=
  FourFront.compactCert rowsAt 143 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB021 : RowCertificate rowsOK 148 150 :=
  FourFront.compactCert rowsAt 148 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB022 : RowCertificate rowsOK 150 151 :=
  FourFront.compactCert rowsAt 150 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB023 : RowCertificate rowsOK 151 157 :=
  FourFront.compactCert rowsAt 151 6 (by decide +kernel)
theorem rowsSpan003 : RowSpan rowsOK 124 157 := (RowSpan.join (RowSpan.join rowsB018.checked (RowSpan.join rowsB019.checked rowsB020.checked)) (RowSpan.join rowsB021.checked (RowSpan.join rowsB022.checked rowsB023.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB024 : RowCertificate rowsOK 157 162 :=
  FourFront.compactCert rowsAt 157 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB025 : RowCertificate rowsOK 162 188 :=
  FourFront.compactCert rowsAt 162 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB026 : RowCertificate rowsOK 188 196 :=
  FourFront.compactCert rowsAt 188 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB027 : RowCertificate rowsOK 196 197 :=
  FourFront.compactCert rowsAt 196 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB028 : RowCertificate rowsOK 197 206 :=
  FourFront.compactCert rowsAt 197 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB029 : RowCertificate rowsOK 206 207 :=
  FourFront.compactCert rowsAt 206 1 (by decide +kernel)
theorem rowsSpan004 : RowSpan rowsOK 157 207 := (RowSpan.join (RowSpan.join rowsB024.checked (RowSpan.join rowsB025.checked rowsB026.checked)) (RowSpan.join rowsB027.checked (RowSpan.join rowsB028.checked rowsB029.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB030 : RowCertificate rowsOK 207 213 :=
  FourFront.compactCert rowsAt 207 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB031 : RowCertificate rowsOK 213 214 :=
  FourFront.compactCert rowsAt 213 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB032 : RowCertificate rowsOK 214 235 :=
  FourFront.compactCert rowsAt 214 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB033 : RowCertificate rowsOK 235 255 :=
  FourFront.compactCert rowsAt 235 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB034 : RowCertificate rowsOK 255 256 :=
  FourFront.compactCert rowsAt 255 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB035 : RowCertificate rowsOK 256 263 :=
  FourFront.compactCert rowsAt 256 7 (by decide +kernel)
theorem rowsSpan005 : RowSpan rowsOK 207 263 := (RowSpan.join (RowSpan.join rowsB030.checked (RowSpan.join rowsB031.checked rowsB032.checked)) (RowSpan.join rowsB033.checked (RowSpan.join rowsB034.checked rowsB035.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB036 : RowCertificate rowsOK 263 266 :=
  FourFront.compactCert rowsAt 263 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB037 : RowCertificate rowsOK 266 272 :=
  FourFront.compactCert rowsAt 266 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB038 : RowCertificate rowsOK 272 281 :=
  FourFront.compactCert rowsAt 272 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB039 : RowCertificate rowsOK 281 287 :=
  FourFront.compactCert rowsAt 281 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB040 : RowCertificate rowsOK 287 308 :=
  FourFront.compactCert rowsAt 287 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB041 : RowCertificate rowsOK 308 322 :=
  FourFront.compactCert rowsAt 308 14 (by decide +kernel)
theorem rowsSpan006 : RowSpan rowsOK 263 322 := (RowSpan.join (RowSpan.join rowsB036.checked (RowSpan.join rowsB037.checked rowsB038.checked)) (RowSpan.join rowsB039.checked (RowSpan.join rowsB040.checked rowsB041.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB042 : RowCertificate rowsOK 322 340 :=
  FourFront.compactCert rowsAt 322 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB043 : RowCertificate rowsOK 340 346 :=
  FourFront.compactCert rowsAt 340 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB044 : RowCertificate rowsOK 346 364 :=
  FourFront.compactCert rowsAt 346 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB045 : RowCertificate rowsOK 364 367 :=
  FourFront.compactCert rowsAt 364 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB046 : RowCertificate rowsOK 367 370 :=
  FourFront.compactCert rowsAt 367 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB047 : RowCertificate rowsOK 370 385 :=
  FourFront.compactCert rowsAt 370 15 (by decide +kernel)
theorem rowsSpan007 : RowSpan rowsOK 322 385 := (RowSpan.join (RowSpan.join rowsB042.checked (RowSpan.join rowsB043.checked rowsB044.checked)) (RowSpan.join rowsB045.checked (RowSpan.join rowsB046.checked rowsB047.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB048 : RowCertificate rowsOK 385 388 :=
  FourFront.compactCert rowsAt 385 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB049 : RowCertificate rowsOK 388 396 :=
  FourFront.compactCert rowsAt 388 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB050 : RowCertificate rowsOK 396 398 :=
  FourFront.compactCert rowsAt 396 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB051 : RowCertificate rowsOK 398 399 :=
  FourFront.compactCert rowsAt 398 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB052 : RowCertificate rowsOK 399 418 :=
  FourFront.compactCert rowsAt 399 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB053 : RowCertificate rowsOK 418 435 :=
  FourFront.compactCert rowsAt 418 17 (by decide +kernel)
theorem rowsSpan008 : RowSpan rowsOK 385 435 := (RowSpan.join (RowSpan.join rowsB048.checked (RowSpan.join rowsB049.checked rowsB050.checked)) (RowSpan.join rowsB051.checked (RowSpan.join rowsB052.checked rowsB053.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB054 : RowCertificate rowsOK 435 443 :=
  FourFront.compactCert rowsAt 435 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB055 : RowCertificate rowsOK 443 450 :=
  FourFront.compactCert rowsAt 443 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB056 : RowCertificate rowsOK 450 456 :=
  FourFront.compactCert rowsAt 450 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB057 : RowCertificate rowsOK 456 457 :=
  FourFront.compactCert rowsAt 456 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB058 : RowCertificate rowsOK 457 463 :=
  FourFront.compactCert rowsAt 457 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB059 : RowCertificate rowsOK 463 468 :=
  FourFront.compactCert rowsAt 463 5 (by decide +kernel)
theorem rowsSpan009 : RowSpan rowsOK 435 468 := (RowSpan.join (RowSpan.join rowsB054.checked (RowSpan.join rowsB055.checked rowsB056.checked)) (RowSpan.join rowsB057.checked (RowSpan.join rowsB058.checked rowsB059.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB060 : RowCertificate rowsOK 468 479 :=
  FourFront.compactCert rowsAt 468 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB061 : RowCertificate rowsOK 479 480 :=
  FourFront.compactCert rowsAt 479 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB062 : RowCertificate rowsOK 480 494 :=
  FourFront.compactCert rowsAt 480 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB063 : RowCertificate rowsOK 494 503 :=
  FourFront.compactCert rowsAt 494 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB064 : RowCertificate rowsOK 503 511 :=
  FourFront.compactCert rowsAt 503 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB065 : RowCertificate rowsOK 511 512 :=
  FourFront.compactCert rowsAt 511 1 (by decide +kernel)
theorem rowsSpan010 : RowSpan rowsOK 468 512 := (RowSpan.join (RowSpan.join rowsB060.checked (RowSpan.join rowsB061.checked rowsB062.checked)) (RowSpan.join rowsB063.checked (RowSpan.join rowsB064.checked rowsB065.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB066 : RowCertificate rowsOK 512 516 :=
  FourFront.compactCert rowsAt 512 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB067 : RowCertificate rowsOK 516 517 :=
  FourFront.compactCert rowsAt 516 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB068 : RowCertificate rowsOK 517 537 :=
  FourFront.compactCert rowsAt 517 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB069 : RowCertificate rowsOK 537 547 :=
  FourFront.compactCert rowsAt 537 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB070 : RowCertificate rowsOK 547 558 :=
  FourFront.compactCert rowsAt 547 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB071 : RowCertificate rowsOK 558 559 :=
  FourFront.compactCert rowsAt 558 1 (by decide +kernel)
theorem rowsSpan011 : RowSpan rowsOK 512 559 := (RowSpan.join (RowSpan.join rowsB066.checked (RowSpan.join rowsB067.checked rowsB068.checked)) (RowSpan.join rowsB069.checked (RowSpan.join rowsB070.checked rowsB071.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB072 : RowCertificate rowsOK 559 563 :=
  FourFront.compactCert rowsAt 559 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB073 : RowCertificate rowsOK 563 570 :=
  FourFront.compactCert rowsAt 563 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB074 : RowCertificate rowsOK 570 585 :=
  FourFront.compactCert rowsAt 570 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB075 : RowCertificate rowsOK 585 591 :=
  FourFront.compactCert rowsAt 585 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB076 : RowCertificate rowsOK 591 597 :=
  FourFront.compactCert rowsAt 591 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB077 : RowCertificate rowsOK 597 598 :=
  FourFront.compactCert rowsAt 597 1 (by decide +kernel)
theorem rowsSpan012 : RowSpan rowsOK 559 598 := (RowSpan.join (RowSpan.join rowsB072.checked (RowSpan.join rowsB073.checked rowsB074.checked)) (RowSpan.join rowsB075.checked (RowSpan.join rowsB076.checked rowsB077.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB078 : RowCertificate rowsOK 598 624 :=
  FourFront.compactCert rowsAt 598 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB079 : RowCertificate rowsOK 624 638 :=
  FourFront.compactCert rowsAt 624 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB080 : RowCertificate rowsOK 638 647 :=
  FourFront.compactCert rowsAt 638 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB081 : RowCertificate rowsOK 647 658 :=
  FourFront.compactCert rowsAt 647 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB082 : RowCertificate rowsOK 658 666 :=
  FourFront.compactCert rowsAt 658 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB083 : RowCertificate rowsOK 666 676 :=
  FourFront.compactCert rowsAt 666 10 (by decide +kernel)
theorem rowsSpan013 : RowSpan rowsOK 598 676 := (RowSpan.join (RowSpan.join rowsB078.checked (RowSpan.join rowsB079.checked rowsB080.checked)) (RowSpan.join rowsB081.checked (RowSpan.join rowsB082.checked rowsB083.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB084 : RowCertificate rowsOK 676 695 :=
  FourFront.compactCert rowsAt 676 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB085 : RowCertificate rowsOK 695 725 :=
  FourFront.compactCert rowsAt 695 30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB086 : RowCertificate rowsOK 725 733 :=
  FourFront.compactCert rowsAt 725 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB087 : RowCertificate rowsOK 733 740 :=
  FourFront.compactCert rowsAt 733 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB088 : RowCertificate rowsOK 740 750 :=
  FourFront.compactCert rowsAt 740 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB089 : RowCertificate rowsOK 750 751 :=
  FourFront.compactCert rowsAt 750 1 (by decide +kernel)
theorem rowsSpan014 : RowSpan rowsOK 676 751 := (RowSpan.join (RowSpan.join rowsB084.checked (RowSpan.join rowsB085.checked rowsB086.checked)) (RowSpan.join rowsB087.checked (RowSpan.join rowsB088.checked rowsB089.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB090 : RowCertificate rowsOK 751 759 :=
  FourFront.compactCert rowsAt 751 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB091 : RowCertificate rowsOK 759 777 :=
  FourFront.compactCert rowsAt 759 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB092 : RowCertificate rowsOK 777 779 :=
  FourFront.compactCert rowsAt 777 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB093 : RowCertificate rowsOK 779 782 :=
  FourFront.compactCert rowsAt 779 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB094 : RowCertificate rowsOK 782 792 :=
  FourFront.compactCert rowsAt 782 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB095 : RowCertificate rowsOK 792 793 :=
  FourFront.compactCert rowsAt 792 1 (by decide +kernel)
theorem rowsSpan015 : RowSpan rowsOK 751 793 := (RowSpan.join (RowSpan.join rowsB090.checked (RowSpan.join rowsB091.checked rowsB092.checked)) (RowSpan.join rowsB093.checked (RowSpan.join rowsB094.checked rowsB095.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB096 : RowCertificate rowsOK 793 816 :=
  FourFront.compactCert rowsAt 793 23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB097 : RowCertificate rowsOK 816 826 :=
  FourFront.compactCert rowsAt 816 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB098 : RowCertificate rowsOK 826 828 :=
  FourFront.compactCert rowsAt 826 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB099 : RowCertificate rowsOK 828 834 :=
  FourFront.compactCert rowsAt 828 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB100 : RowCertificate rowsOK 834 842 :=
  FourFront.compactCert rowsAt 834 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB101 : RowCertificate rowsOK 842 843 :=
  FourFront.compactCert rowsAt 842 1 (by decide +kernel)
theorem rowsSpan016 : RowSpan rowsOK 793 843 := (RowSpan.join (RowSpan.join rowsB096.checked (RowSpan.join rowsB097.checked rowsB098.checked)) (RowSpan.join rowsB099.checked (RowSpan.join rowsB100.checked rowsB101.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB102 : RowCertificate rowsOK 843 845 :=
  FourFront.compactCert rowsAt 843 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB103 : RowCertificate rowsOK 845 846 :=
  FourFront.compactCert rowsAt 845 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB104 : RowCertificate rowsOK 846 850 :=
  FourFront.compactCert rowsAt 846 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB105 : RowCertificate rowsOK 850 851 :=
  FourFront.compactCert rowsAt 850 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB106 : RowCertificate rowsOK 851 860 :=
  FourFront.compactCert rowsAt 851 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB107 : RowCertificate rowsOK 860 872 :=
  FourFront.compactCert rowsAt 860 12 (by decide +kernel)
theorem rowsSpan017 : RowSpan rowsOK 843 872 := (RowSpan.join (RowSpan.join rowsB102.checked (RowSpan.join rowsB103.checked rowsB104.checked)) (RowSpan.join rowsB105.checked (RowSpan.join rowsB106.checked rowsB107.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB108 : RowCertificate rowsOK 872 888 :=
  FourFront.compactCert rowsAt 872 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB109 : RowCertificate rowsOK 888 891 :=
  FourFront.compactCert rowsAt 888 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB110 : RowCertificate rowsOK 891 893 :=
  FourFront.compactCert rowsAt 891 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB111 : RowCertificate rowsOK 893 897 :=
  FourFront.compactCert rowsAt 893 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB112 : RowCertificate rowsOK 897 906 :=
  FourFront.compactCert rowsAt 897 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB113 : RowCertificate rowsOK 906 912 :=
  FourFront.compactCert rowsAt 906 6 (by decide +kernel)
theorem rowsSpan018 : RowSpan rowsOK 872 912 := (RowSpan.join (RowSpan.join rowsB108.checked (RowSpan.join rowsB109.checked rowsB110.checked)) (RowSpan.join rowsB111.checked (RowSpan.join rowsB112.checked rowsB113.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB114 : RowCertificate rowsOK 912 931 :=
  FourFront.compactCert rowsAt 912 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB115 : RowCertificate rowsOK 931 941 :=
  FourFront.compactCert rowsAt 931 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB116 : RowCertificate rowsOK 941 948 :=
  FourFront.compactCert rowsAt 941 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB117 : RowCertificate rowsOK 948 952 :=
  FourFront.compactCert rowsAt 948 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB118 : RowCertificate rowsOK 952 970 :=
  FourFront.compactCert rowsAt 952 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB119 : RowCertificate rowsOK 970 978 :=
  FourFront.compactCert rowsAt 970 8 (by decide +kernel)
theorem rowsSpan019 : RowSpan rowsOK 912 978 := (RowSpan.join (RowSpan.join rowsB114.checked (RowSpan.join rowsB115.checked rowsB116.checked)) (RowSpan.join rowsB117.checked (RowSpan.join rowsB118.checked rowsB119.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB120 : RowCertificate rowsOK 978 987 :=
  FourFront.compactCert rowsAt 978 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB121 : RowCertificate rowsOK 987 1003 :=
  FourFront.compactCert rowsAt 987 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB122 : RowCertificate rowsOK 1003 1016 :=
  FourFront.compactCert rowsAt 1003 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB123 : RowCertificate rowsOK 1016 1034 :=
  FourFront.compactCert rowsAt 1016 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB124 : RowCertificate rowsOK 1034 1037 :=
  FourFront.compactCert rowsAt 1034 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB125 : RowCertificate rowsOK 1037 1038 :=
  FourFront.compactCert rowsAt 1037 1 (by decide +kernel)
theorem rowsSpan020 : RowSpan rowsOK 978 1038 := (RowSpan.join (RowSpan.join rowsB120.checked (RowSpan.join rowsB121.checked rowsB122.checked)) (RowSpan.join rowsB123.checked (RowSpan.join rowsB124.checked rowsB125.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB126 : RowCertificate rowsOK 1038 1048 :=
  FourFront.compactCert rowsAt 1038 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB127 : RowCertificate rowsOK 1048 1049 :=
  FourFront.compactCert rowsAt 1048 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB128 : RowCertificate rowsOK 1049 1061 :=
  FourFront.compactCert rowsAt 1049 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB129 : RowCertificate rowsOK 1061 1066 :=
  FourFront.compactCert rowsAt 1061 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB130 : RowCertificate rowsOK 1066 1072 :=
  FourFront.compactCert rowsAt 1066 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB131 : RowCertificate rowsOK 1072 1078 :=
  FourFront.compactCert rowsAt 1072 6 (by decide +kernel)
theorem rowsSpan021 : RowSpan rowsOK 1038 1078 := (RowSpan.join (RowSpan.join rowsB126.checked (RowSpan.join rowsB127.checked rowsB128.checked)) (RowSpan.join rowsB129.checked (RowSpan.join rowsB130.checked rowsB131.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB132 : RowCertificate rowsOK 1078 1095 :=
  FourFront.compactCert rowsAt 1078 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB133 : RowCertificate rowsOK 1095 1096 :=
  FourFront.compactCert rowsAt 1095 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB134 : RowCertificate rowsOK 1096 1097 :=
  FourFront.compactCert rowsAt 1096 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB135 : RowCertificate rowsOK 1097 1111 :=
  FourFront.compactCert rowsAt 1097 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB136 : RowCertificate rowsOK 1111 1114 :=
  FourFront.compactCert rowsAt 1111 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB137 : RowCertificate rowsOK 1114 1115 :=
  FourFront.compactCert rowsAt 1114 1 (by decide +kernel)
theorem rowsSpan022 : RowSpan rowsOK 1078 1115 := (RowSpan.join (RowSpan.join rowsB132.checked (RowSpan.join rowsB133.checked rowsB134.checked)) (RowSpan.join rowsB135.checked (RowSpan.join rowsB136.checked rowsB137.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB138 : RowCertificate rowsOK 1115 1125 :=
  FourFront.compactCert rowsAt 1115 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB139 : RowCertificate rowsOK 1125 1137 :=
  FourFront.compactCert rowsAt 1125 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB140 : RowCertificate rowsOK 1137 1146 :=
  FourFront.compactCert rowsAt 1137 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB141 : RowCertificate rowsOK 1146 1153 :=
  FourFront.compactCert rowsAt 1146 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB142 : RowCertificate rowsOK 1153 1165 :=
  FourFront.compactCert rowsAt 1153 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB143 : RowCertificate rowsOK 1165 1167 :=
  FourFront.compactCert rowsAt 1165 2 (by decide +kernel)
theorem rowsSpan023 : RowSpan rowsOK 1115 1167 := (RowSpan.join (RowSpan.join rowsB138.checked (RowSpan.join rowsB139.checked rowsB140.checked)) (RowSpan.join rowsB141.checked (RowSpan.join rowsB142.checked rowsB143.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB144 : RowCertificate rowsOK 1167 1179 :=
  FourFront.compactCert rowsAt 1167 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB145 : RowCertificate rowsOK 1179 1187 :=
  FourFront.compactCert rowsAt 1179 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB146 : RowCertificate rowsOK 1187 1188 :=
  FourFront.compactCert rowsAt 1187 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB147 : RowCertificate rowsOK 1188 1201 :=
  FourFront.compactCert rowsAt 1188 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB148 : RowCertificate rowsOK 1201 1212 :=
  FourFront.compactCert rowsAt 1201 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB149 : RowCertificate rowsOK 1212 1214 :=
  FourFront.compactCert rowsAt 1212 2 (by decide +kernel)
theorem rowsSpan024 : RowSpan rowsOK 1167 1214 := (RowSpan.join (RowSpan.join rowsB144.checked (RowSpan.join rowsB145.checked rowsB146.checked)) (RowSpan.join rowsB147.checked (RowSpan.join rowsB148.checked rowsB149.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB150 : RowCertificate rowsOK 1214 1215 :=
  FourFront.compactCert rowsAt 1214 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB151 : RowCertificate rowsOK 1215 1222 :=
  FourFront.compactCert rowsAt 1215 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB152 : RowCertificate rowsOK 1222 1226 :=
  FourFront.compactCert rowsAt 1222 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB153 : RowCertificate rowsOK 1226 1234 :=
  FourFront.compactCert rowsAt 1226 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB154 : RowCertificate rowsOK 1234 1235 :=
  FourFront.compactCert rowsAt 1234 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB155 : RowCertificate rowsOK 1235 1236 :=
  FourFront.compactCert rowsAt 1235 1 (by decide +kernel)
theorem rowsSpan025 : RowSpan rowsOK 1214 1236 := (RowSpan.join (RowSpan.join rowsB150.checked (RowSpan.join rowsB151.checked rowsB152.checked)) (RowSpan.join rowsB153.checked (RowSpan.join rowsB154.checked rowsB155.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB156 : RowCertificate rowsOK 1236 1262 :=
  FourFront.compactCert rowsAt 1236 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB157 : RowCertificate rowsOK 1262 1263 :=
  FourFront.compactCert rowsAt 1262 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB158 : RowCertificate rowsOK 1263 1264 :=
  FourFront.compactCert rowsAt 1263 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB159 : RowCertificate rowsOK 1264 1273 :=
  FourFront.compactCert rowsAt 1264 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB160 : RowCertificate rowsOK 1273 1274 :=
  FourFront.compactCert rowsAt 1273 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB161 : RowCertificate rowsOK 1274 1281 :=
  FourFront.compactCert rowsAt 1274 7 (by decide +kernel)
theorem rowsSpan026 : RowSpan rowsOK 1236 1281 := (RowSpan.join (RowSpan.join rowsB156.checked (RowSpan.join rowsB157.checked rowsB158.checked)) (RowSpan.join rowsB159.checked (RowSpan.join rowsB160.checked rowsB161.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB162 : RowCertificate rowsOK 1281 1288 :=
  FourFront.compactCert rowsAt 1281 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB163 : RowCertificate rowsOK 1288 1300 :=
  FourFront.compactCert rowsAt 1288 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB164 : RowCertificate rowsOK 1300 1304 :=
  FourFront.compactCert rowsAt 1300 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB165 : RowCertificate rowsOK 1304 1308 :=
  FourFront.compactCert rowsAt 1304 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB166 : RowCertificate rowsOK 1308 1309 :=
  FourFront.compactCert rowsAt 1308 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB167 : RowCertificate rowsOK 1309 1319 :=
  FourFront.compactCert rowsAt 1309 10 (by decide +kernel)
theorem rowsSpan027 : RowSpan rowsOK 1281 1319 := (RowSpan.join (RowSpan.join rowsB162.checked (RowSpan.join rowsB163.checked rowsB164.checked)) (RowSpan.join rowsB165.checked (RowSpan.join rowsB166.checked rowsB167.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB168 : RowCertificate rowsOK 1319 1329 :=
  FourFront.compactCert rowsAt 1319 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB169 : RowCertificate rowsOK 1329 1333 :=
  FourFront.compactCert rowsAt 1329 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB170 : RowCertificate rowsOK 1333 1337 :=
  FourFront.compactCert rowsAt 1333 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB171 : RowCertificate rowsOK 1337 1338 :=
  FourFront.compactCert rowsAt 1337 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB172 : RowCertificate rowsOK 1338 1349 :=
  FourFront.compactCert rowsAt 1338 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB173 : RowCertificate rowsOK 1349 1350 :=
  FourFront.compactCert rowsAt 1349 1 (by decide +kernel)
theorem rowsSpan028 : RowSpan rowsOK 1319 1350 := (RowSpan.join (RowSpan.join rowsB168.checked (RowSpan.join rowsB169.checked rowsB170.checked)) (RowSpan.join rowsB171.checked (RowSpan.join rowsB172.checked rowsB173.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB174 : RowCertificate rowsOK 1350 1358 :=
  FourFront.compactCert rowsAt 1350 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB175 : RowCertificate rowsOK 1358 1386 :=
  FourFront.compactCert rowsAt 1358 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB176 : RowCertificate rowsOK 1386 1395 :=
  FourFront.compactCert rowsAt 1386 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB177 : RowCertificate rowsOK 1395 1410 :=
  FourFront.compactCert rowsAt 1395 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB178 : RowCertificate rowsOK 1410 1416 :=
  FourFront.compactCert rowsAt 1410 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB179 : RowCertificate rowsOK 1416 1419 :=
  FourFront.compactCert rowsAt 1416 3 (by decide +kernel)
theorem rowsSpan029 : RowSpan rowsOK 1350 1419 := (RowSpan.join (RowSpan.join rowsB174.checked (RowSpan.join rowsB175.checked rowsB176.checked)) (RowSpan.join rowsB177.checked (RowSpan.join rowsB178.checked rowsB179.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB180 : RowCertificate rowsOK 1419 1432 :=
  FourFront.compactCert rowsAt 1419 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB181 : RowCertificate rowsOK 1432 1433 :=
  FourFront.compactCert rowsAt 1432 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB182 : RowCertificate rowsOK 1433 1447 :=
  FourFront.compactCert rowsAt 1433 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB183 : RowCertificate rowsOK 1447 1458 :=
  FourFront.compactCert rowsAt 1447 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB184 : RowCertificate rowsOK 1458 1482 :=
  FourFront.compactCert rowsAt 1458 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB185 : RowCertificate rowsOK 1482 1491 :=
  FourFront.compactCert rowsAt 1482 9 (by decide +kernel)
theorem rowsSpan030 : RowSpan rowsOK 1419 1491 := (RowSpan.join (RowSpan.join rowsB180.checked (RowSpan.join rowsB181.checked rowsB182.checked)) (RowSpan.join rowsB183.checked (RowSpan.join rowsB184.checked rowsB185.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB186 : RowCertificate rowsOK 1491 1498 :=
  FourFront.compactCert rowsAt 1491 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB187 : RowCertificate rowsOK 1498 1499 :=
  FourFront.compactCert rowsAt 1498 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB188 : RowCertificate rowsOK 1499 1500 :=
  FourFront.compactCert rowsAt 1499 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB189 : RowCertificate rowsOK 1500 1505 :=
  FourFront.compactCert rowsAt 1500 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB190 : RowCertificate rowsOK 1505 1506 :=
  FourFront.compactCert rowsAt 1505 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB191 : RowCertificate rowsOK 1506 1530 :=
  FourFront.compactCert rowsAt 1506 24 (by decide +kernel)
theorem rowsSpan031 : RowSpan rowsOK 1491 1530 := (RowSpan.join (RowSpan.join rowsB186.checked (RowSpan.join rowsB187.checked rowsB188.checked)) (RowSpan.join rowsB189.checked (RowSpan.join rowsB190.checked rowsB191.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB192 : RowCertificate rowsOK 1530 1533 :=
  FourFront.compactCert rowsAt 1530 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB193 : RowCertificate rowsOK 1533 1534 :=
  FourFront.compactCert rowsAt 1533 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB194 : RowCertificate rowsOK 1534 1548 :=
  FourFront.compactCert rowsAt 1534 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB195 : RowCertificate rowsOK 1548 1557 :=
  FourFront.compactCert rowsAt 1548 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB196 : RowCertificate rowsOK 1557 1561 :=
  FourFront.compactCert rowsAt 1557 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB197 : RowCertificate rowsOK 1561 1572 :=
  FourFront.compactCert rowsAt 1561 11 (by decide +kernel)
theorem rowsSpan032 : RowSpan rowsOK 1530 1572 := (RowSpan.join (RowSpan.join rowsB192.checked (RowSpan.join rowsB193.checked rowsB194.checked)) (RowSpan.join rowsB195.checked (RowSpan.join rowsB196.checked rowsB197.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB198 : RowCertificate rowsOK 1572 1590 :=
  FourFront.compactCert rowsAt 1572 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB199 : RowCertificate rowsOK 1590 1596 :=
  FourFront.compactCert rowsAt 1590 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB200 : RowCertificate rowsOK 1596 1597 :=
  FourFront.compactCert rowsAt 1596 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB201 : RowCertificate rowsOK 1597 1612 :=
  FourFront.compactCert rowsAt 1597 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB202 : RowCertificate rowsOK 1612 1624 :=
  FourFront.compactCert rowsAt 1612 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB203 : RowCertificate rowsOK 1624 1627 :=
  FourFront.compactCert rowsAt 1624 3 (by decide +kernel)
theorem rowsSpan033 : RowSpan rowsOK 1572 1627 := (RowSpan.join (RowSpan.join rowsB198.checked (RowSpan.join rowsB199.checked rowsB200.checked)) (RowSpan.join rowsB201.checked (RowSpan.join rowsB202.checked rowsB203.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB204 : RowCertificate rowsOK 1627 1629 :=
  FourFront.compactCert rowsAt 1627 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB205 : RowCertificate rowsOK 1629 1630 :=
  FourFront.compactCert rowsAt 1629 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB206 : RowCertificate rowsOK 1630 1645 :=
  FourFront.compactCert rowsAt 1630 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB207 : RowCertificate rowsOK 1645 1653 :=
  FourFront.compactCert rowsAt 1645 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB208 : RowCertificate rowsOK 1653 1654 :=
  FourFront.compactCert rowsAt 1653 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB209 : RowCertificate rowsOK 1654 1682 :=
  FourFront.compactCert rowsAt 1654 28 (by decide +kernel)
theorem rowsSpan034 : RowSpan rowsOK 1627 1682 := (RowSpan.join (RowSpan.join rowsB204.checked (RowSpan.join rowsB205.checked rowsB206.checked)) (RowSpan.join rowsB207.checked (RowSpan.join rowsB208.checked rowsB209.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB210 : RowCertificate rowsOK 1682 1692 :=
  FourFront.compactCert rowsAt 1682 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB211 : RowCertificate rowsOK 1692 1695 :=
  FourFront.compactCert rowsAt 1692 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB212 : RowCertificate rowsOK 1695 1707 :=
  FourFront.compactCert rowsAt 1695 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB213 : RowCertificate rowsOK 1707 1712 :=
  FourFront.compactCert rowsAt 1707 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB214 : RowCertificate rowsOK 1712 1725 :=
  FourFront.compactCert rowsAt 1712 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB215 : RowCertificate rowsOK 1725 1730 :=
  FourFront.compactCert rowsAt 1725 5 (by decide +kernel)
theorem rowsSpan035 : RowSpan rowsOK 1682 1730 := (RowSpan.join (RowSpan.join rowsB210.checked (RowSpan.join rowsB211.checked rowsB212.checked)) (RowSpan.join rowsB213.checked (RowSpan.join rowsB214.checked rowsB215.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB216 : RowCertificate rowsOK 1730 1738 :=
  FourFront.compactCert rowsAt 1730 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB217 : RowCertificate rowsOK 1738 1750 :=
  FourFront.compactCert rowsAt 1738 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB218 : RowCertificate rowsOK 1750 1751 :=
  FourFront.compactCert rowsAt 1750 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB219 : RowCertificate rowsOK 1751 1769 :=
  FourFront.compactCert rowsAt 1751 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB220 : RowCertificate rowsOK 1769 1776 :=
  FourFront.compactCert rowsAt 1769 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB221 : RowCertificate rowsOK 1776 1782 :=
  FourFront.compactCert rowsAt 1776 6 (by decide +kernel)
theorem rowsSpan036 : RowSpan rowsOK 1730 1782 := (RowSpan.join (RowSpan.join rowsB216.checked (RowSpan.join rowsB217.checked rowsB218.checked)) (RowSpan.join rowsB219.checked (RowSpan.join rowsB220.checked rowsB221.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB222 : RowCertificate rowsOK 1782 1787 :=
  FourFront.compactCert rowsAt 1782 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB223 : RowCertificate rowsOK 1787 1788 :=
  FourFront.compactCert rowsAt 1787 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB224 : RowCertificate rowsOK 1788 1793 :=
  FourFront.compactCert rowsAt 1788 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB225 : RowCertificate rowsOK 1793 1794 :=
  FourFront.compactCert rowsAt 1793 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB226 : RowCertificate rowsOK 1794 1820 :=
  FourFront.compactCert rowsAt 1794 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB227 : RowCertificate rowsOK 1820 1827 :=
  FourFront.compactCert rowsAt 1820 7 (by decide +kernel)
theorem rowsSpan037 : RowSpan rowsOK 1782 1827 := (RowSpan.join (RowSpan.join rowsB222.checked (RowSpan.join rowsB223.checked rowsB224.checked)) (RowSpan.join rowsB225.checked (RowSpan.join rowsB226.checked rowsB227.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB228 : RowCertificate rowsOK 1827 1828 :=
  FourFront.compactCert rowsAt 1827 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB229 : RowCertificate rowsOK 1828 1845 :=
  FourFront.compactCert rowsAt 1828 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB230 : RowCertificate rowsOK 1845 1846 :=
  FourFront.compactCert rowsAt 1845 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB231 : RowCertificate rowsOK 1846 1857 :=
  FourFront.compactCert rowsAt 1846 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB232 : RowCertificate rowsOK 1857 1858 :=
  FourFront.compactCert rowsAt 1857 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB233 : RowCertificate rowsOK 1858 1863 :=
  FourFront.compactCert rowsAt 1858 5 (by decide +kernel)
theorem rowsSpan038 : RowSpan rowsOK 1827 1863 := (RowSpan.join (RowSpan.join rowsB228.checked (RowSpan.join rowsB229.checked rowsB230.checked)) (RowSpan.join rowsB231.checked (RowSpan.join rowsB232.checked rowsB233.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB234 : RowCertificate rowsOK 1863 1864 :=
  FourFront.compactCert rowsAt 1863 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB235 : RowCertificate rowsOK 1864 1865 :=
  FourFront.compactCert rowsAt 1864 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB236 : RowCertificate rowsOK 1865 1872 :=
  FourFront.compactCert rowsAt 1865 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB237 : RowCertificate rowsOK 1872 1873 :=
  FourFront.compactCert rowsAt 1872 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB238 : RowCertificate rowsOK 1873 1884 :=
  FourFront.compactCert rowsAt 1873 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB239 : RowCertificate rowsOK 1884 1894 :=
  FourFront.compactCert rowsAt 1884 10 (by decide +kernel)
theorem rowsSpan039 : RowSpan rowsOK 1863 1894 := (RowSpan.join (RowSpan.join rowsB234.checked (RowSpan.join rowsB235.checked rowsB236.checked)) (RowSpan.join rowsB237.checked (RowSpan.join rowsB238.checked rowsB239.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB240 : RowCertificate rowsOK 1894 1902 :=
  FourFront.compactCert rowsAt 1894 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB241 : RowCertificate rowsOK 1902 1905 :=
  FourFront.compactCert rowsAt 1902 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB242 : RowCertificate rowsOK 1905 1906 :=
  FourFront.compactCert rowsAt 1905 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB243 : RowCertificate rowsOK 1906 1934 :=
  FourFront.compactCert rowsAt 1906 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB244 : RowCertificate rowsOK 1934 1939 :=
  FourFront.compactCert rowsAt 1934 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB245 : RowCertificate rowsOK 1939 1944 :=
  FourFront.compactCert rowsAt 1939 5 (by decide +kernel)
theorem rowsSpan040 : RowSpan rowsOK 1894 1944 := (RowSpan.join (RowSpan.join rowsB240.checked (RowSpan.join rowsB241.checked rowsB242.checked)) (RowSpan.join rowsB243.checked (RowSpan.join rowsB244.checked rowsB245.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB246 : RowCertificate rowsOK 1944 1952 :=
  FourFront.compactCert rowsAt 1944 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB247 : RowCertificate rowsOK 1952 1953 :=
  FourFront.compactCert rowsAt 1952 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB248 : RowCertificate rowsOK 1953 1969 :=
  FourFront.compactCert rowsAt 1953 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB249 : RowCertificate rowsOK 1969 1971 :=
  FourFront.compactCert rowsAt 1969 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB250 : RowCertificate rowsOK 1971 1987 :=
  FourFront.compactCert rowsAt 1971 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB251 : RowCertificate rowsOK 1987 1988 :=
  FourFront.compactCert rowsAt 1987 1 (by decide +kernel)
theorem rowsSpan041 : RowSpan rowsOK 1944 1988 := (RowSpan.join (RowSpan.join rowsB246.checked (RowSpan.join rowsB247.checked rowsB248.checked)) (RowSpan.join rowsB249.checked (RowSpan.join rowsB250.checked rowsB251.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB252 : RowCertificate rowsOK 1988 1996 :=
  FourFront.compactCert rowsAt 1988 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB253 : RowCertificate rowsOK 1996 1997 :=
  FourFront.compactCert rowsAt 1996 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB254 : RowCertificate rowsOK 1997 2002 :=
  FourFront.compactCert rowsAt 1997 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB255 : RowCertificate rowsOK 2002 2003 :=
  FourFront.compactCert rowsAt 2002 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB256 : RowCertificate rowsOK 2003 2018 :=
  FourFront.compactCert rowsAt 2003 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB257 : RowCertificate rowsOK 2018 2027 :=
  FourFront.compactCert rowsAt 2018 9 (by decide +kernel)
theorem rowsSpan042 : RowSpan rowsOK 1988 2027 := (RowSpan.join (RowSpan.join rowsB252.checked (RowSpan.join rowsB253.checked rowsB254.checked)) (RowSpan.join rowsB255.checked (RowSpan.join rowsB256.checked rowsB257.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB258 : RowCertificate rowsOK 2027 2028 :=
  FourFront.compactCert rowsAt 2027 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB259 : RowCertificate rowsOK 2028 2041 :=
  FourFront.compactCert rowsAt 2028 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB260 : RowCertificate rowsOK 2041 2042 :=
  FourFront.compactCert rowsAt 2041 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB261 : RowCertificate rowsOK 2042 2047 :=
  FourFront.compactCert rowsAt 2042 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB262 : RowCertificate rowsOK 2047 2048 :=
  FourFront.compactCert rowsAt 2047 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB263 : RowCertificate rowsOK 2048 2052 :=
  FourFront.compactCert rowsAt 2048 4 (by decide +kernel)
theorem rowsSpan043 : RowSpan rowsOK 2027 2052 := (RowSpan.join (RowSpan.join rowsB258.checked (RowSpan.join rowsB259.checked rowsB260.checked)) (RowSpan.join rowsB261.checked (RowSpan.join rowsB262.checked rowsB263.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB264 : RowCertificate rowsOK 2052 2053 :=
  FourFront.compactCert rowsAt 2052 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB265 : RowCertificate rowsOK 2053 2072 :=
  FourFront.compactCert rowsAt 2053 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB266 : RowCertificate rowsOK 2072 2076 :=
  FourFront.compactCert rowsAt 2072 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB267 : RowCertificate rowsOK 2076 2077 :=
  FourFront.compactCert rowsAt 2076 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB268 : RowCertificate rowsOK 2077 2083 :=
  FourFront.compactCert rowsAt 2077 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB269 : RowCertificate rowsOK 2083 2091 :=
  FourFront.compactCert rowsAt 2083 8 (by decide +kernel)
theorem rowsSpan044 : RowSpan rowsOK 2052 2091 := (RowSpan.join (RowSpan.join rowsB264.checked (RowSpan.join rowsB265.checked rowsB266.checked)) (RowSpan.join rowsB267.checked (RowSpan.join rowsB268.checked rowsB269.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB270 : RowCertificate rowsOK 2091 2099 :=
  FourFront.compactCert rowsAt 2091 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB271 : RowCertificate rowsOK 2099 2101 :=
  FourFront.compactCert rowsAt 2099 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB272 : RowCertificate rowsOK 2101 2107 :=
  FourFront.compactCert rowsAt 2101 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB273 : RowCertificate rowsOK 2107 2116 :=
  FourFront.compactCert rowsAt 2107 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB274 : RowCertificate rowsOK 2116 2138 :=
  FourFront.compactCert rowsAt 2116 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB275 : RowCertificate rowsOK 2138 2139 :=
  FourFront.compactCert rowsAt 2138 1 (by decide +kernel)
theorem rowsSpan045 : RowSpan rowsOK 2091 2139 := (RowSpan.join (RowSpan.join rowsB270.checked (RowSpan.join rowsB271.checked rowsB272.checked)) (RowSpan.join rowsB273.checked (RowSpan.join rowsB274.checked rowsB275.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB276 : RowCertificate rowsOK 2139 2140 :=
  FourFront.compactCert rowsAt 2139 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB277 : RowCertificate rowsOK 2140 2161 :=
  FourFront.compactCert rowsAt 2140 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB278 : RowCertificate rowsOK 2161 2162 :=
  FourFront.compactCert rowsAt 2161 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB279 : RowCertificate rowsOK 2162 2168 :=
  FourFront.compactCert rowsAt 2162 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB280 : RowCertificate rowsOK 2168 2169 :=
  FourFront.compactCert rowsAt 2168 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB281 : RowCertificate rowsOK 2169 2185 :=
  FourFront.compactCert rowsAt 2169 16 (by decide +kernel)
theorem rowsSpan046 : RowSpan rowsOK 2139 2185 := (RowSpan.join (RowSpan.join rowsB276.checked (RowSpan.join rowsB277.checked rowsB278.checked)) (RowSpan.join rowsB279.checked (RowSpan.join rowsB280.checked rowsB281.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB282 : RowCertificate rowsOK 2185 2200 :=
  FourFront.compactCert rowsAt 2185 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB283 : RowCertificate rowsOK 2200 2219 :=
  FourFront.compactCert rowsAt 2200 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB284 : RowCertificate rowsOK 2219 2223 :=
  FourFront.compactCert rowsAt 2219 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB285 : RowCertificate rowsOK 2223 2237 :=
  FourFront.compactCert rowsAt 2223 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB286 : RowCertificate rowsOK 2237 2240 :=
  FourFront.compactCert rowsAt 2237 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB287 : RowCertificate rowsOK 2240 2254 :=
  FourFront.compactCert rowsAt 2240 14 (by decide +kernel)
theorem rowsSpan047 : RowSpan rowsOK 2185 2254 := (RowSpan.join (RowSpan.join rowsB282.checked (RowSpan.join rowsB283.checked rowsB284.checked)) (RowSpan.join rowsB285.checked (RowSpan.join rowsB286.checked rowsB287.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB288 : RowCertificate rowsOK 2254 2256 :=
  FourFront.compactCert rowsAt 2254 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB289 : RowCertificate rowsOK 2256 2265 :=
  FourFront.compactCert rowsAt 2256 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB290 : RowCertificate rowsOK 2265 2270 :=
  FourFront.compactCert rowsAt 2265 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB291 : RowCertificate rowsOK 2270 2273 :=
  FourFront.compactCert rowsAt 2270 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB292 : RowCertificate rowsOK 2273 2274 :=
  FourFront.compactCert rowsAt 2273 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB293 : RowCertificate rowsOK 2274 2290 :=
  FourFront.compactCert rowsAt 2274 16 (by decide +kernel)
theorem rowsSpan048 : RowSpan rowsOK 2254 2290 := (RowSpan.join (RowSpan.join rowsB288.checked (RowSpan.join rowsB289.checked rowsB290.checked)) (RowSpan.join rowsB291.checked (RowSpan.join rowsB292.checked rowsB293.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB294 : RowCertificate rowsOK 2290 2301 :=
  FourFront.compactCert rowsAt 2290 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB295 : RowCertificate rowsOK 2301 2313 :=
  FourFront.compactCert rowsAt 2301 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB296 : RowCertificate rowsOK 2313 2317 :=
  FourFront.compactCert rowsAt 2313 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB297 : RowCertificate rowsOK 2317 2318 :=
  FourFront.compactCert rowsAt 2317 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB298 : RowCertificate rowsOK 2318 2336 :=
  FourFront.compactCert rowsAt 2318 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB299 : RowCertificate rowsOK 2336 2338 :=
  FourFront.compactCert rowsAt 2336 2 (by decide +kernel)
theorem rowsSpan049 : RowSpan rowsOK 2290 2338 := (RowSpan.join (RowSpan.join rowsB294.checked (RowSpan.join rowsB295.checked rowsB296.checked)) (RowSpan.join rowsB297.checked (RowSpan.join rowsB298.checked rowsB299.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB300 : RowCertificate rowsOK 2338 2339 :=
  FourFront.compactCert rowsAt 2338 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB301 : RowCertificate rowsOK 2339 2342 :=
  FourFront.compactCert rowsAt 2339 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB302 : RowCertificate rowsOK 2342 2343 :=
  FourFront.compactCert rowsAt 2342 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB303 : RowCertificate rowsOK 2343 2354 :=
  FourFront.compactCert rowsAt 2343 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB304 : RowCertificate rowsOK 2354 2361 :=
  FourFront.compactCert rowsAt 2354 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB305 : RowCertificate rowsOK 2361 2362 :=
  FourFront.compactCert rowsAt 2361 1 (by decide +kernel)
theorem rowsSpan050 : RowSpan rowsOK 2338 2362 := (RowSpan.join (RowSpan.join rowsB300.checked (RowSpan.join rowsB301.checked rowsB302.checked)) (RowSpan.join rowsB303.checked (RowSpan.join rowsB304.checked rowsB305.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB306 : RowCertificate rowsOK 2362 2371 :=
  FourFront.compactCert rowsAt 2362 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB307 : RowCertificate rowsOK 2371 2381 :=
  FourFront.compactCert rowsAt 2371 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB308 : RowCertificate rowsOK 2381 2393 :=
  FourFront.compactCert rowsAt 2381 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB309 : RowCertificate rowsOK 2393 2394 :=
  FourFront.compactCert rowsAt 2393 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB310 : RowCertificate rowsOK 2394 2401 :=
  FourFront.compactCert rowsAt 2394 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB311 : RowCertificate rowsOK 2401 2414 :=
  FourFront.compactCert rowsAt 2401 13 (by decide +kernel)
theorem rowsSpan051 : RowSpan rowsOK 2362 2414 := (RowSpan.join (RowSpan.join rowsB306.checked (RowSpan.join rowsB307.checked rowsB308.checked)) (RowSpan.join rowsB309.checked (RowSpan.join rowsB310.checked rowsB311.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB312 : RowCertificate rowsOK 2414 2421 :=
  FourFront.compactCert rowsAt 2414 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB313 : RowCertificate rowsOK 2421 2427 :=
  FourFront.compactCert rowsAt 2421 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB314 : RowCertificate rowsOK 2427 2430 :=
  FourFront.compactCert rowsAt 2427 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB315 : RowCertificate rowsOK 2430 2441 :=
  FourFront.compactCert rowsAt 2430 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB316 : RowCertificate rowsOK 2441 2444 :=
  FourFront.compactCert rowsAt 2441 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB317 : RowCertificate rowsOK 2444 2445 :=
  FourFront.compactCert rowsAt 2444 1 (by decide +kernel)
theorem rowsSpan052 : RowSpan rowsOK 2414 2445 := (RowSpan.join (RowSpan.join rowsB312.checked (RowSpan.join rowsB313.checked rowsB314.checked)) (RowSpan.join rowsB315.checked (RowSpan.join rowsB316.checked rowsB317.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB318 : RowCertificate rowsOK 2445 2453 :=
  FourFront.compactCert rowsAt 2445 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB319 : RowCertificate rowsOK 2453 2456 :=
  FourFront.compactCert rowsAt 2453 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB320 : RowCertificate rowsOK 2456 2469 :=
  FourFront.compactCert rowsAt 2456 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB321 : RowCertificate rowsOK 2469 2470 :=
  FourFront.compactCert rowsAt 2469 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB322 : RowCertificate rowsOK 2470 2478 :=
  FourFront.compactCert rowsAt 2470 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB323 : RowCertificate rowsOK 2478 2479 :=
  FourFront.compactCert rowsAt 2478 1 (by decide +kernel)
theorem rowsSpan053 : RowSpan rowsOK 2445 2479 := (RowSpan.join (RowSpan.join rowsB318.checked (RowSpan.join rowsB319.checked rowsB320.checked)) (RowSpan.join rowsB321.checked (RowSpan.join rowsB322.checked rowsB323.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB324 : RowCertificate rowsOK 2479 2493 :=
  FourFront.compactCert rowsAt 2479 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB325 : RowCertificate rowsOK 2493 2500 :=
  FourFront.compactCert rowsAt 2493 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB326 : RowCertificate rowsOK 2500 2501 :=
  FourFront.compactCert rowsAt 2500 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB327 : RowCertificate rowsOK 2501 2522 :=
  FourFront.compactCert rowsAt 2501 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB328 : RowCertificate rowsOK 2522 2532 :=
  FourFront.compactCert rowsAt 2522 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB329 : RowCertificate rowsOK 2532 2549 :=
  FourFront.compactCert rowsAt 2532 17 (by decide +kernel)
theorem rowsSpan054 : RowSpan rowsOK 2479 2549 := (RowSpan.join (RowSpan.join rowsB324.checked (RowSpan.join rowsB325.checked rowsB326.checked)) (RowSpan.join rowsB327.checked (RowSpan.join rowsB328.checked rowsB329.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB330 : RowCertificate rowsOK 2549 2564 :=
  FourFront.compactCert rowsAt 2549 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB331 : RowCertificate rowsOK 2564 2579 :=
  FourFront.compactCert rowsAt 2564 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB332 : RowCertificate rowsOK 2579 2584 :=
  FourFront.compactCert rowsAt 2579 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB333 : RowCertificate rowsOK 2584 2592 :=
  FourFront.compactCert rowsAt 2584 8 (by decide +kernel)
theorem rowsSpan055 : RowSpan rowsOK 2549 2592 := (RowSpan.join (RowSpan.join rowsB330.checked rowsB331.checked) (RowSpan.join rowsB332.checked rowsB333.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private theorem rowsAll : RowSpan rowsOK 0 2592 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan000 (RowSpan.join rowsSpan001 rowsSpan002)) (RowSpan.join (RowSpan.join rowsSpan003 rowsSpan004) (RowSpan.join rowsSpan005 rowsSpan006))) (RowSpan.join (RowSpan.join rowsSpan007 (RowSpan.join rowsSpan008 rowsSpan009)) (RowSpan.join (RowSpan.join rowsSpan010 rowsSpan011) (RowSpan.join rowsSpan012 rowsSpan013)))) (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan014 (RowSpan.join rowsSpan015 rowsSpan016)) (RowSpan.join (RowSpan.join rowsSpan017 rowsSpan018) (RowSpan.join rowsSpan019 rowsSpan020))) (RowSpan.join (RowSpan.join rowsSpan021 (RowSpan.join rowsSpan022 rowsSpan023)) (RowSpan.join (RowSpan.join rowsSpan024 rowsSpan025) (RowSpan.join rowsSpan026 rowsSpan027))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan028 (RowSpan.join rowsSpan029 rowsSpan030)) (RowSpan.join (RowSpan.join rowsSpan031 rowsSpan032) (RowSpan.join rowsSpan033 rowsSpan034))) (RowSpan.join (RowSpan.join rowsSpan035 (RowSpan.join rowsSpan036 rowsSpan037)) (RowSpan.join (RowSpan.join rowsSpan038 rowsSpan039) (RowSpan.join rowsSpan040 rowsSpan041)))) (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan042 (RowSpan.join rowsSpan043 rowsSpan044)) (RowSpan.join (RowSpan.join rowsSpan045 rowsSpan046) (RowSpan.join rowsSpan047 rowsSpan048))) (RowSpan.join (RowSpan.join rowsSpan049 (RowSpan.join rowsSpan050 rowsSpan051)) (RowSpan.join (RowSpan.join rowsSpan052 rowsSpan053) (RowSpan.join rowsSpan054 rowsSpan055))))))
theorem rowsKnown_sound : ∀ d t lo b, rowsKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound rowsAt rowsIx 2592 rowsAll
theorem baseKnown_sound (d t lo b : ℕ) (h : baseKnown d t lo b=true) : FourFast.tree FourFast.empty d t lo b=true := by
  rw [baseKnown,Bool.or_eq_true] at h
  exact h.elim (rowsKnown_sound d t lo b) (prefix_sound d t lo b)

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private def midAtPart0 : Array ℕ := #[0x4a40060207, 0x57c0070207, 0x1b6c0070106, 0x207c0060106, 0x23dc0090106, 0x26640070106, 0x281400a0106, 0x32340090106, 0x381c00a0106, 0x90b40040107, 0xfb040090085, 0x1188c00a0085, 0x12da40070085, 0x1539c00c0085, 0x18a740090085, 0x1ac3400f0085, 0x1b8dc00a0085, 0x1c9bc0100085, 0x215ac00c0085, 0x244140060086, 0x2ad8c0070086, 0x2d3840040086, 0x3807c0090086, 0x83f7c0070044, 0xac92c0090044, 0xc0e0400a0044, 0xcbf340090044, 0xe3f1c00a0044, 0xe97b400c0044, 0xfdc8c0060045, 0x12bed40070045]
def midAt (i : ℕ) : ℕ :=
  let j := i/32
  midAtPart0[i%32]?.getD 0
def midIx (b : ℕ) : ℕ :=
  (if b<27405 then (if b<3213 then (if b<2079 then (if b<351 then 0 else (if b<1755 then 1 else 2)) else (if b<2457 then (if b<2295 then 3 else 4) else (if b<2565 then 5 else 6))) else (if b<17955 then (if b<9261 then (if b<3591 then 7 else 8) else (if b<16065 then 9 else 10)) else (if b<21735 then (if b<19305 then 11 else 12) else (if b<25245 then 13 else 14)))) else (if b<135135 then (if b<37125 then (if b<29295 then (if b<28215 then 15 else 16) else (if b<34155 then 17 else 18)) else (if b<46305 then (if b<43875 then 19 else 20) else (if b<57375 then 21 else 22))) else (if b<233415 then (if b<197505 then (if b<176715 then 23 else 24) else (if b<208845 then 25 else 26)) else (if b<259875 then (if b<239085 then 27 else 28) else (if b<307125 then 29 else 30)))))
def midOK (i : ℕ) := FourFast.tree baseKnown ((midAt i)%16) ((midAt i)/16%2048) ((midAt i)/32768%32768) ((midAt i)/1073741824)
def midKnown := FourFront.hit midAt midIx 31
def stackKnown (d t lo b : ℕ) := midKnown d t lo b || baseKnown d t lo b

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB000 : RowCertificate midOK 0 1 :=
  ⟨rowBlock_sound midOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB001 : RowCertificate midOK 1 2 :=
  ⟨rowBlock_sound midOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB002 : RowCertificate midOK 2 3 :=
  ⟨rowBlock_sound midOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB003 : RowCertificate midOK 3 4 :=
  ⟨rowBlock_sound midOK 1 3 (by decide +kernel)⟩
theorem midSpan000 : RowSpan midOK 0 4 := (RowSpan.join (RowSpan.join midB000.checked midB001.checked) (RowSpan.join midB002.checked midB003.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB004 : RowCertificate midOK 4 5 :=
  ⟨rowBlock_sound midOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB005 : RowCertificate midOK 5 6 :=
  ⟨rowBlock_sound midOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB006 : RowCertificate midOK 6 7 :=
  ⟨rowBlock_sound midOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB007 : RowCertificate midOK 7 8 :=
  ⟨rowBlock_sound midOK 1 7 (by decide +kernel)⟩
theorem midSpan001 : RowSpan midOK 4 8 := (RowSpan.join (RowSpan.join midB004.checked midB005.checked) (RowSpan.join midB006.checked midB007.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB008 : RowCertificate midOK 8 9 :=
  ⟨rowBlock_sound midOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB009 : RowCertificate midOK 9 10 :=
  ⟨rowBlock_sound midOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB010 : RowCertificate midOK 10 11 :=
  ⟨rowBlock_sound midOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB011 : RowCertificate midOK 11 12 :=
  ⟨rowBlock_sound midOK 1 11 (by decide +kernel)⟩
theorem midSpan002 : RowSpan midOK 8 12 := (RowSpan.join (RowSpan.join midB008.checked midB009.checked) (RowSpan.join midB010.checked midB011.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB012 : RowCertificate midOK 12 13 :=
  ⟨rowBlock_sound midOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB013 : RowCertificate midOK 13 14 :=
  ⟨rowBlock_sound midOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB014 : RowCertificate midOK 14 15 :=
  ⟨rowBlock_sound midOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB015 : RowCertificate midOK 15 16 :=
  ⟨rowBlock_sound midOK 1 15 (by decide +kernel)⟩
theorem midSpan003 : RowSpan midOK 12 16 := (RowSpan.join (RowSpan.join midB012.checked midB013.checked) (RowSpan.join midB014.checked midB015.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB016 : RowCertificate midOK 16 17 :=
  ⟨rowBlock_sound midOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB017 : RowCertificate midOK 17 18 :=
  ⟨rowBlock_sound midOK 1 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB018 : RowCertificate midOK 18 19 :=
  ⟨rowBlock_sound midOK 1 18 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB019 : RowCertificate midOK 19 20 :=
  ⟨rowBlock_sound midOK 1 19 (by decide +kernel)⟩
theorem midSpan004 : RowSpan midOK 16 20 := (RowSpan.join (RowSpan.join midB016.checked midB017.checked) (RowSpan.join midB018.checked midB019.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB020 : RowCertificate midOK 20 21 :=
  ⟨rowBlock_sound midOK 1 20 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB021 : RowCertificate midOK 21 22 :=
  ⟨rowBlock_sound midOK 1 21 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB022 : RowCertificate midOK 22 23 :=
  ⟨rowBlock_sound midOK 1 22 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB023 : RowCertificate midOK 23 24 :=
  ⟨rowBlock_sound midOK 1 23 (by decide +kernel)⟩
theorem midSpan005 : RowSpan midOK 20 24 := (RowSpan.join (RowSpan.join midB020.checked midB021.checked) (RowSpan.join midB022.checked midB023.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB024 : RowCertificate midOK 24 25 :=
  ⟨rowBlock_sound midOK 1 24 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB025 : RowCertificate midOK 25 26 :=
  ⟨rowBlock_sound midOK 1 25 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB026 : RowCertificate midOK 26 27 :=
  ⟨rowBlock_sound midOK 1 26 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB027 : RowCertificate midOK 27 28 :=
  ⟨rowBlock_sound midOK 1 27 (by decide +kernel)⟩
theorem midSpan006 : RowSpan midOK 24 28 := (RowSpan.join (RowSpan.join midB024.checked midB025.checked) (RowSpan.join midB026.checked midB027.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB028 : RowCertificate midOK 28 29 :=
  ⟨rowBlock_sound midOK 1 28 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB029 : RowCertificate midOK 29 30 :=
  ⟨rowBlock_sound midOK 1 29 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB030 : RowCertificate midOK 30 31 :=
  ⟨rowBlock_sound midOK 1 30 (by decide +kernel)⟩
theorem midSpan007 : RowSpan midOK 28 31 := (RowSpan.join midB028.checked (RowSpan.join midB029.checked midB030.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private theorem midAll : RowSpan midOK 0 31 := (RowSpan.join (RowSpan.join (RowSpan.join midSpan000 midSpan001) (RowSpan.join midSpan002 midSpan003)) (RowSpan.join (RowSpan.join midSpan004 midSpan005) (RowSpan.join midSpan006 midSpan007)))
theorem midKnown_sound : ∀ d t lo b, midKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound midAt midIx 31 (fun i a h => FourFast.expand baseKnown baseKnown_sound _ _ _ _ (midAll i a h))
theorem stackKnown_sound (d t lo b : ℕ) (h : stackKnown d t lo b=true) : FourFast.tree FourFast.empty d t lo b=true := by
  rw [stackKnown,Bool.or_eq_true] at h
  exact h.elim (midKnown_sound d t lo b) (baseKnown_sound d t lo b)

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private def headAtPart0 : Array ℕ := #[0x6c0020408, 0x222c0020208, 0x36bc9ac0020108]
def headAt (i : ℕ) : ℕ :=
  let j := i/32
  headAtPart0[i%32]?.getD 0
def headIx (b : ℕ) : ℕ :=
  (if b<2187 then 0 else (if b<14348907 then 1 else 2))
def headOK (i : ℕ) := FourFast.tree stackKnown ((headAt i)%16) ((headAt i)/16%2048) ((headAt i)/32768%32768) ((headAt i)/1073741824)
def headKnown := FourFront.hit headAt headIx 3

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB000 : RowCertificate headOK 0 1 :=
  ⟨rowBlock_sound headOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB001 : RowCertificate headOK 1 2 :=
  ⟨rowBlock_sound headOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB002 : RowCertificate headOK 2 3 :=
  ⟨rowBlock_sound headOK 1 2 (by decide +kernel)⟩
theorem headSpan000 : RowSpan headOK 0 3 := (RowSpan.join headB000.checked (RowSpan.join headB001.checked headB002.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private theorem headAll : RowSpan headOK 0 3 := headSpan000
theorem headKnown_sound : ∀ d t lo b, headKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound headAt headIx 3 (fun i a h => FourFast.expand stackKnown stackKnown_sound _ _ _ _ (headAll i a h))
theorem head27 : FourFast.tree FourFast.empty 8 64 4 27=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head2187 : FourFast.tree FourFast.empty 8 32 4 2187=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head14348907 : FourFast.tree FourFast.empty 8 16 4 14348907=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)

end A340230.FourCertificate.C2
end


namespace A340230.FourPackaging

open OMA.S_oeis_a340230

private theorem common {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) :
    (m + 6).divisors.card = 256 ∧ FourTree.admitted (m + 6) = true ∧
      FourTree.reject (m + 6) = false ∧ m + 6 ≤ FourTree.bound := by
  have h : ∀ i < 7, (m + i).divisors.card = 2^i * 4 := by
    intro i hi
    simpa only [k] using g i hi
  refine ⟨by simpa using h 6 (by decide), ?_, FourTree.reject_false (by omega) r h, ?_⟩
  · simp [FourTree.admitted, FourTriple.wheel_accepts h, show (m+6)%8 = 3 by omega]
  · change m+6 ≤ 213536830506
    omega

theorem high_three_exponents {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (high : 1 < (m+6).factorization 3) :
    (m+6).factorization 3 ∈ [3,7,15] := by
  let n := m+6
  let e := n.factorization 3
  let u := n / 3^e
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hp : Nat.Prime 3 := by decide
  have hm : 3^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hc := (common small r k g).1
  change n.divisors.card = 256 at hc
  have cp : Nat.Coprime 3 u := Nat.coprime_ordCompl hp hn
  have mult := (cp.pow_left e).card_divisors_mul
  rw [hm, hc, Nat.divisors_prime_pow hp] at mult
  simp at mult
  have hd : e+1 ∣ 256 := ⟨_,mult⟩
  have hu : 0<u := Nat.ordCompl_pos 3 hn
  have bound := (Nat.le_mul_of_pos_right (3^e) hu).trans hm.le
  have he : e < 24 := by
    by_contra! h
    have absurd := (Nat.pow_le_pow_right (by decide : 0<3) h).trans bound
    change 3^24 ≤ m+6 at absurd
    norm_num at absurd
    omega
  have check : ∀ a : Fin 24, 1<a.val → a.val+1 ∣ 256 → a.val ∈ [3,7,15] := by decide
  exact check ⟨e,he⟩ high hd

theorem prime_to_three {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (hd : ¬3 ∣ m+6)
    (checked : FourFast.tree FourFast.empty 9 256 5 1 = true) : False := by
  obtain ⟨hCount, allowed, fail, upper⟩ := common small r k g
  have chain := divisorChain_of_pos (m+6) 5 (by omega) (by
    intro p hp hpn
    have lo := hp.two_le
    by_contra! tooSmall
    interval_cases p <;> norm_num at *
    all_goals omega)
  rw [hCount] at chain
  have no := FourFast.tree_sound 9 256 5 (m+6) 1 (by decide) chain
    (by simpa using upper) (by simpa using allowed) checked
  simp [fail] at no

private theorem peel {m e t : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (he : (m+6).factorization 3 = e)
    (hprod : (e+1)*t = 256)
    (checked : FourFast.tree FourFast.empty 8 t 4 (3^e) = true) : False := by
  obtain ⟨hCount, allowed, fail, upper⟩ := common small r k g
  let n := m+6
  let u := n / 3^e
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hp : Nat.Prime 3 := by decide
  have hm : 3^e*u=n := by simpa [u,n,he] using Nat.ordProj_mul_ordCompl_eq_self n 3
  have hnot : ¬3 ∣ u := by
    have h := Nat.not_dvd_ordCompl hp hn
    change ¬3 ∣ n / 3 ^ n.factorization 3 at h
    simpa only [u,n,he] using h
  have hcop : Nat.Coprime 3 u := hp.coprime_iff_not_dvd.mpr hnot
  have mult := (hcop.pow_left e).card_divisors_mul
  rw [hm, Nat.divisors_prime_pow hp] at mult
  have cnt : u.divisors.card=t := by
    have h := hCount
    change n.divisors.card=256 at h
    simp at mult
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<e+1) (mult.symm.trans (h.trans hprod.symm))
  have chain := divisorChain_of_pos u 4 (by intro hu; simp [hu] at hm) (by
    intro p hp' hd
    have lo := hp'.two_le
    by_contra! low
    have hu : p ∣ n := hm ▸ dvd_mul_of_dvd_right hd _
    change p ∣ m+6 at hu
    interval_cases p <;> omega)
  rw [cnt] at chain
  have no := FourFast.tree_sound 8 t 4 u (3^e) (by positivity) chain
    (by simpa only [hm,n] using upper) (by simpa only [hm,n] using allowed) checked
  rw [hm] at no
  change FourTree.reject (m+6) = true at no
  simp [fail] at no

theorem three_once {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (he : (m+6).factorization 3 = 1)
    (ch : FourFast.tree FourFast.empty 8 128 4 3 = true) : False :=
  peel (t := 128) small r k g he (by decide) (by simpa using ch)

theorem three_high {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m)
    (he : (m+6).factorization 3 ∈ [3,7,15])
    (c3 : FourFast.tree FourFast.empty 8 64 4 27 = true)
    (c7 : FourFast.tree FourFast.empty 8 32 4 2187 = true)
    (c15 : FourFast.tree FourFast.empty 8 16 4 14348907 = true) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h
  · exact peel (t := 64) small r k g h (by decide) c3
  · exact peel (t := 32) small r k g h (by decide) c7
  · exact peel (t := 16) small r k g h (by decide) c15

end A340230.FourPackaging

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro m he hm r k g
  by_contra! small
  exact A340230.FourPackaging.three_high small r k g
    (A340230.FourPackaging.high_three_exponents small r k g he)
    A340230.FourCertificate.C2.head27 A340230.FourCertificate.C2.head2187
    A340230.FourCertificate.C2.head14348907
