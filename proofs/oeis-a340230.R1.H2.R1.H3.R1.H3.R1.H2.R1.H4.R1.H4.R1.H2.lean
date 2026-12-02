import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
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

namespace A340230

/-- A run of seven divisor counts, starting at `m`. -/
def Run (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 7 → (m + i).divisors.card = 2 ^ i * m.divisors.card

theorem tau_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

def Covers (b mask : ℕ) : Prop :=
  ∀ p : Fin b, p.val.Prime → p.val ∣ mask

instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))

theorem rough_tau {q b mask h : ℕ} (hq : q ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (hg : q.Coprime mask) (hu : q < b ^ (h + 1)) : q.divisors.card ≤ 2 ^ h := by
  have hmin (p : ℕ) (hp : p ∈ q.primeFactorsList) : b ≤ p := by
    by_contra! hh
    have hd := hc ⟨p, hh⟩ (Nat.prime_of_mem_primeFactorsList hp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩) hg
  have hprod := q.primeFactorsList.pow_card_le_prod b hmin
  rw [Nat.prod_primeFactorsList hq] at hprod
  have hlength : q.primeFactorsList.length ≤ h := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hb hh).trans hprod)) hu
  exact (tau_le_two_pow_length hq).trans (Nat.pow_le_pow_right (by decide) hlength)

/-- Counts divisors from the list of prime factors. Used only for small smooth parts. -/
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]

/-- A rule selects one offset and bounds the divisor count there. -/
structure Rule where
  offset : ℕ
  smooth : ℕ
  cap : ℕ
  mask : ℕ
  offset_lt : offset < 7
  excludes : ∀ q : ℕ, q ≠ 0 → q.Coprime mask → q < cap →
    (smooth * q).divisors.card < 3 * 2 ^ offset

def mkRule (i d b mask h td : ℕ)
    (hi : i < 7) (hd : d ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (ht : smallTau d = td) (hu : td * 2 ^ h < 3 * 2 ^ i) : Rule where
  offset := i
  smooth := d
  cap := b ^ (h + 1)
  mask := d * mask
  offset_lt := hi
  excludes := by
    intro q hq hg hcap
    obtain ⟨hqd, hqm⟩ := Nat.coprime_mul_iff_right.mp hg
    rw [hqd.symm.card_divisors_mul, ← smallTau_eq hd, ht]
    exact (Nat.mul_le_mul_left td (rough_tau hq hb hc hqm hcap)).trans_lt hu

theorem square_three_divisors {r : ℕ} (hr : 2 ≤ r) : 3 ≤ (r*r).divisors.card := by
  have h1 : 1 < r := by omega
  have hr2 : r < r*r := by nlinarith
  have hn : r*r ≠ 0 := by positivity
  have hs : ({1,r,r*r} : Finset ℕ) ⊆ (r*r).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h <;> subst d <;> simp [Nat.mem_divisors, hn]
  have hz := Finset.card_le_card hs
  simpa [ne_of_lt h1, ne_of_lt hr2, ne_of_lt (h1.trans hr2)] using hz

def Rule.accepts (w : Rule) (r : ℕ) : Bool :=
  let n := r*r + w.offset
  let q := n / w.smooth
  w.smooth * q == n && q < w.cap && q.gcd w.mask == 1

theorem Rule.sound (w : Rule) {r : ℕ} (hr : 2 ≤ r) (hw : w.accepts r = true) :
    ¬Run (r*r) := by
  let q := (r*r + w.offset) / w.smooth
  change (w.smooth*q == r*r+w.offset && q < w.cap && q.gcd w.mask == 1) = true at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨heq,hcap⟩,hg⟩ := hw
  have hq : q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at heq
    have : 0 < r*r := by positivity
    omega
  have ht := w.excludes q hq hg hcap
  rw [heq] at ht
  intro hrun
  rw [hrun w.offset w.offset_lt] at ht
  have hs := Nat.mul_le_mul_left (2 ^ w.offset) (square_three_divisors hr)
  omega

/-- The interval is half-open so adjacent checked blocks compose directly. -/
def NoSquares (start stop : ℕ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop → ¬Run (r*r)

theorem NoSquares.join {a b c : ℕ} (hl : NoSquares a b) (hr : NoSquares b c) :
    NoSquares a c := by
  intro r ha hc
  by_cases h : r < b
  · exact hl r ha h
  · exact hr r (by omega) hc

structure Cutoff where
  base : ℕ
  mask : ℕ
  pos : 0 < base
  cover : Covers base mask

structure Family where
  offset : ℕ
  smooth : ℕ
  height : ℕ
  count : ℕ
  offset_lt : offset < 7
  smooth_ne : smooth ≠ 0
  count_eq : smallTau smooth = count
  limit : count * 2 ^ height < 3 * 2 ^ offset

def Family.rule (f : Family) (c : Cutoff) : Rule :=
  mkRule f.offset f.smooth c.base c.mask f.height f.count
    f.offset_lt f.smooth_ne c.pos c.cover f.count_eq f.limit

/-- Read a unary index from the low bits. The fuel bounds work even on invalid data. -/
def popChoice : ℕ → ℕ → ℕ × ℕ
  | 0, bits => (0, bits)
  | fuel+1, bits =>
    if bits % 2 = 0 then (0, bits / 2)
    else
      match popChoice fuel (bits/2) with
      | (n, rest) => (n+1, rest)

def pickRule (families : ℕ → ℕ → Family) (cut : ℕ → ℕ → Cutoff)
    (r bits : ℕ) : Rule × ℕ :=
  match popChoice 64 bits with
  | (n, rest) =>
    let f := families (r % 210) n
    let q := (r*r + f.offset) / f.smooth
    (f.rule (cut f.height q), rest)

def checkEncoded (choose : ℕ → ℕ → Rule × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, bits =>
    match choose r bits with
    | (w, rest) => w.accepts r && checkEncoded choose len (r+1) rest

theorem checkEncoded_sound (choose : ℕ → ℕ → Rule × ℕ) (len start bits : ℕ)
    (hstart : 2 ≤ start) (hc : checkEncoded choose len start bits = true) :
    NoSquares start (start + len) := by
  induction len generalizing start bits with
  | zero => intro r h₁ h₂; omega
  | succ len ih =>
    obtain ⟨w,z,hchoose⟩ : ∃ w z, choose start bits = (w,z) := ⟨_,_,rfl⟩
    simp only [checkEncoded, hchoose, Bool.and_eq_true] at hc
    obtain ⟨hw,hrest⟩ := hc
    intro r hlo hhi
    by_cases heq : r = start
    · subst r
      exact w.sound hstart hw
    · exact ih (start+1) z (by omega) hrest r (by omega) (by omega)

end A340230
end

section

namespace A340230.RoughSquareBound

open ExactEnumeration (needed needed_bound)

/-- A factor of three in the divisor count forces a square prime factor, with
room left for all other prime factors required by that divisor count. -/
theorem exists_prime_square {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q)
    (three : 3 ∣ n.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n ∧ p^2 * r^(needed n.divisors.card - 2) ≤ n := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, ps⟩ := DivisorChain.forced_power Nat.prime_three chain three
  change p^2 ∣ n at ps
  refine ⟨p, hp, ps, ?_⟩
  obtain ⟨u, hu⟩ := ps
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  have ud : u ∣ n := hu ▸ dvd_mul_left u _
  have lower (q : ℕ) (hq : q ∈ u.primeFactorsList) : r ≤ q :=
    rough q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans ud)
  have prod := u.primeFactorsList.pow_card_le_prod r lower
  rw [Nat.prod_primeFactorsList un] at prod
  have len : n.primeFactorsList.length = 2 + u.primeFactorsList.length := by
    change ArithmeticFunction.cardFactors n = 2 + ArithmeticFunction.cardFactors u
    rw [hu, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) un,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have enough : needed n.divisors.card ≤ n.primeFactorsList.length := by
    rcases needed_bound n.divisors.card with zero | low
    · omega
    · by_contra! bad
      have upper := tau_le_two_pow_length hn
      have lowerpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.primeFactorsList.length ≤ needed n.divisors.card - 1 by omega)
      omega
  exact (Nat.mul_le_mul_left (p^2)
    ((Nat.pow_le_pow_right hr (show needed n.divisors.card-2 ≤ u.primeFactorsList.length by omega)).trans prod)).trans_eq hu.symm

/-- A squarefree mask covers every candidate for the forced square when the
numerical bound is small. Divisibility of the gcd by the mask remainder then
rules out a factor of three in the divisor count. -/
theorem mask_excludes_three {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (covered : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (covered p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))

end A340230.RoughSquareBound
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



namespace A340230.SmallSquarefreeMasks

/-- Inclusive cutoffs for the six squarefree masks. -/
def cut (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521

/-- Products of all primes up to the corresponding inclusive cutoff. -/
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

end A340230.SmallSquarefreeMasks

/-! Squarefree masks for the bounded divisor-chain search. A periodic binary word
marks all proper multiples of each eligible divisor. The word is proved correct for
the entire search interval. Numerical checks multiply disjoint slices of this word
in a balanced tree and identify each of the six constants with its primorial. -/


namespace A340230.SmallSquarefreeMasks.PeriodicBits

/-- A finite periodic mask, evaluated by a single geometric quotient. -/
def repeatBits (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)

private def bitSum (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)

private theorem bitSum_succ (d k : ℕ) :
    bitSum d (k + 1) = bitSum d k + 2 ^ (d * k) := by
  simp [bitSum, Finset.sum_range_succ]

private theorem bitSum_lt {d : ℕ} (hd : 0 < d) (k : ℕ) :
    bitSum d k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    have hexp : d * k + 1 ≤ d * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [bitSum_succ]
    calc
      bitSum d k + 2 ^ (d * k) < 2 ^ (d * k) + 2 ^ (d * k) := by omega
      _ = 2 ^ (d * k + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (d * (k + 1)) := Nat.pow_le_pow_right (by decide) hexp

/-- The fast quotient is exactly the sum of separated one-bits. -/
theorem repeatBits_eq_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    repeatBits d k = ∑ i ∈ Finset.range k, 2 ^ (d * i) := by
  have hpow : 2 ≤ 2 ^ d := by
    have h := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    omega
  simpa only [repeatBits, ← pow_mul] using (Nat.geomSum_eq (m := 2 ^ d) hpow k).symm

private theorem bitSum_testBit {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (bitSum d k).testBit n = true ↔ ∃ j < k, d * j = n := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    rw [bitSum_succ, ← Nat.or_two_pow_eq_add_of_lt (bitSum_lt hd k), Nat.testBit_or]
    simp only [Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨k, Nat.lt_succ_self k, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, he⟩
      · have heq : j = k := by omega
        exact Or.inr (heq ▸ he)

/-- Bit n of the finite periodic mask is set exactly at the first k multiples
of d, including zero. No assertion is made for the degenerate period d=0. -/
theorem testBit_repeatBits {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (repeatBits d k).testBit n = true ↔ n < k * d ∧ d ∣ n := by
  rw [repeatBits_eq_sum hd]
  change (bitSum d k).testBit n = true ↔ _
  rw [bitSum_testBit hd]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hj hd, ⟨j, rfl⟩⟩
  · rintro ⟨hn, ⟨j, rfl⟩⟩
    refine ⟨j, (Nat.mul_lt_mul_left hd).mp ?_, rfl⟩
    simpa [Nat.mul_comm] using hn

end A340230.SmallSquarefreeMasks.PeriodicBits

namespace A340230.SmallSquarefreeMasks

/-- The inclusive primorial after adjoining one more possible prime. -/
private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]

/-- Product of the next n integers whose corresponding bitmap bit is zero. -/
def intervalProduct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, flags =>
    (if flags.testBit 0 then 1 else a+1) * intervalProduct k (a+1) (flags >>> 1)

theorem intervalProduct_correct (n a flags : ℕ)
    (h : ∀ j < n, flags.testBit j = false ↔ (a + (j + 1)).Prime) :
    primorial (a+n) = primorial a * intervalProduct n a flags := by
  induction n generalizing a flags with
  | zero => simp [intervalProduct]
  | succ k ih =>
    have hs (j : ℕ) (hj : j < k) :
        (flags >>> 1).testBit j = false ↔ (a+1+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h (1+j) (by omega)
    have h0 := h 0 (by omega)
    simp only [Nat.zero_add] at h0
    rw [show a+(k+1)=a+1+k by omega, ih (a+1) (flags >>> 1) hs, primorial_step a, intervalProduct]
    cases hb : flags.testBit 0 <;> simp_all [mul_assoc]

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Setting every second and later multiple of d leaves the divisor itself unmarked. -/
def multiples (d : ℕ) : ℕ :=
  A340230.SmallSquarefreeMasks.PeriodicBits.repeatBits d (65521 / d + 1) <<< (2*d)

private theorem multiples_spec {d n : ℕ} (hd : 0 < d) (hn : n ≤ 65521) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  rw [multiples, Nat.testBit_shiftLeft]
  by_cases hdn : 2*d ≤ n
  · simp only [hdn, decide_true, Bool.true_and, true_and]
    rw [A340230.SmallSquarefreeMasks.PeriodicBits.testBit_repeatBits hd]
    have lower : 65521 < (65521 / d + 1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ 65521 hd
    have hdiv : d ∣ 2*d := by simp
    simpa only [show n-2*d < (65521/d+1)*d by omega, true_and] using
      (Nat.dvd_sub_iff_left hdn hdiv)
  · simp [hdn]

/-- The wheel visits all primes as well as some harmless composite divisors. -/
def qualified (d : ℕ) : Bool := (2 ≤ d) && (d == 2 || d % 2 != 0) &&
    (d == 3 || d % 3 != 0) && (d == 5 || d % 5 != 0) && (d == 7 || d % 7 != 0)

private theorem qualified_two_le {d : ℕ} (h : qualified d = true) : 2 ≤ d := by
  simp only [qualified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

private theorem qualified_prime {d : ℕ} (hd : d.Prime) : qualified d = true := by
  have keep (q : ℕ) (hq : 2 ≤ q) : (d == q || d % q != 0) = true := by
    by_cases h : d % q = 0
    · rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero h) with hq' | rfl
      · omega
      · simp
    · simp [h]
  simp only [qualified, hd.two_le, decide_true, keep 2 (by decide), keep 3 (by decide),
    keep 5 (by decide), keep 7 (by decide), Bool.and_self]

/-- The bitmap begins with the two nonprimes 0 and 1. -/
def flags : ℕ → ℕ
  | 0 => 3
  | k+1 => if qualified (k+1) then flags k ||| multiples (k+1) else flags k

private theorem flags_spec {n : ℕ} (hn : n ≤ 65521) (k : ℕ) :
    (flags k).testBit n = true ↔ n < 2 ∨
        ∃ d : ℕ, qualified d = true ∧ d ≤ k ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k with
  | zero =>
    have tiny : (3:ℕ).testBit n = true ↔ n < 2 := by
      change ((2:ℕ)^2-1).testBit n = true ↔ _
      rw [Nat.testBit_two_pow_sub_one]
      simp
    simpa [flags,qualified] using tiny
  | succ k ih =>
    rw [flags]
    by_cases p : qualified (k+1) = true
    · simp only [p, if_true, Nat.testBit_or, Bool.or_eq_true, ih, multiples_spec (by have := qualified_two_le p; omega : 0 < k+1) hn]
      constructor
      · rintro ((h|⟨d,hd,hdk,hs,hv⟩)|⟨hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
        · exact Or.inr ⟨k+1,p,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le hdk with h|rfl
          · exact Or.inl (Or.inr ⟨d,hd,by omega,hs,hv⟩)
          · exact Or.inr ⟨hs,hv⟩
    · rw [if_neg p, ih]
      constructor
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · have hne : d ≠ k+1 := by rintro rfl; exact p hd
          exact Or.inr ⟨d,hd,by omega,hs,hv⟩

theorem flags_prime {n : ℕ} (hn : n ≤ 65521) :
    (flags 255).testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff]
  change (¬ (flags 255).testBit n = true) ↔ _
  rw [flags_spec hn]
  constructor
  · intro h
    by_contra nh
    have hn2 : 2 ≤ n := by by_contra! small; exact h (Or.inl small)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) nh
    have bound : n.minFac ≤ 255 := by
      by_contra! hx
      have := Nat.pow_le_pow_left (by omega : 256 ≤ n.minFac) 2
      omega
    exact h (Or.inr ⟨n.minFac,qualified_prime hp,bound,(Nat.mul_le_mul_right _ hd).trans
      (by simpa [pow_two] using hsq),Nat.minFac_dvd _⟩)
  · rintro hp (h|⟨d,hd,_,hs,hv⟩)
    · have := hp.two_le; omega
    · exact (Nat.prime_def_lt'.mp hp).2 d (qualified_two_le hd) (by have := qualified_two_le hd; omega) hv

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Split the bitmap before multiplying so both the extracted words and the product
    tree stay bounded by the size of their own interval. -/
def balancedProduct : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, n, bits => intervalProduct n a bits
  | h+1, a, n, bits =>
    let k := n / 2
    balancedProduct h a k (bits % 2^k) *
      balancedProduct h (a+k) (n-k) (bits >>> k)

theorem balancedProduct_correct (h a n bits : ℕ)
    (good : ∀ j < n, bits.testBit j = false ↔ (a+(j+1)).Prime) :
    primorial (a+n) = primorial a * balancedProduct h a n bits := by
  induction h generalizing a n bits with
  | zero => exact intervalProduct_correct n a bits good
  | succ h ih =>
    let k := n / 2
    have hk : k ≤ n := Nat.div_le_self _ _
    have left (j : ℕ) (hj : j < k) :
        (bits % 2^k).testBit j = false ↔ (a+(j+1)).Prime := by
      simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using good j (by omega)
    have right (j : ℕ) (hj : j < n-k) :
        (bits >>> k).testBit j = false ↔ (a+k+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using good (k+j) (by omega)
    rw [show a+n = a+k+(n-k) by omega, ih (a+k) (n-k) _ right, ih a k _ left]
    exact Nat.mul_assoc _ _ _

/-- Evaluate a checked slice of a given global nonprime bitmap. -/
def piece (bits depth start len : ℕ) : ℕ :=
  balancedProduct depth start len ((bits >>> (start+1)) % 2^len)

theorem primorial_piece (bits depth start len : ℕ)
    (hb : ∀ n ≤ 65521, bits.testBit n = false ↔ n.Prime)
    (hr : start+len ≤ 65521) :
    primorial (start+len) = primorial start * piece bits depth start len := by
  apply balancedProduct_correct
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]
  have := hb (start+1+j) (by omega)
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this

end A340230.SmallSquarefreeMasks


namespace A340230.SmallSquarefreeMasks


private def window (a len : ℕ) := piece (flags 255) 9 a len

private theorem window_correct (a len : ℕ) (hr : a + len ≤ 65521) :
    primorial (a + len) = primorial a * window a len :=
  primorial_piece _ _ _ _ (fun _ hn => flags_prime hn) hr

private theorem advance (a len x y : ℕ) (hr : a + len ≤ 65521)
    (prior : primorial a = x) (step : x * window a len = y) :
    primorial (a + len) = y := by
  rw [window_correct a len hr, prior, step]

private theorem tier0 : primorial 53 = value 0 :=
  advance 0 53 1 (value 0) (by decide) primorial_zero (by decide +kernel)

private theorem tier1 : primorial 251 = value 1 :=
  advance 53 198 (value 0) (value 1) (by decide) tier0 (by decide +kernel)

private theorem tier2 : primorial 997 = value 2 :=
  advance 251 746 (value 1) (value 2) (by decide) tier1 (by decide +kernel)

private theorem tier3 : primorial 4093 = value 3 :=
  advance 997 3096 (value 2) (value 3) (by decide) tier2 (by decide +kernel)

private theorem tier4 : primorial 16381 = value 4 :=
  advance 4093 12288 (value 3) (value 4) (by decide) tier3 (by decide +kernel)

private theorem tier5 : primorial 65521 = value 5 :=
  advance 16381 49140 (value 4) (value 5) (by decide) tier4 (by decide +kernel)


theorem value_eq_primorial (i : Fin 6) : value i = primorial (cut i) := by
  fin_cases i
  · exact tier0.symm
  · exact tier1.symm
  · exact tier2.symm
  · exact tier3.symm
  · exact tier4.symm
  · exact tier5.symm

theorem value_squarefree (i : Fin 6) : Squarefree (value i) := by
  rw [value_eq_primorial]
  exact squarefree_primorial _

theorem prime_dvd (i : Fin 6) {p : ℕ} (hp : p.Prime) (h : p ≤ cut i) :
    p ∣ value i := by
  rw [value_eq_primorial]
  exact hp.dvd_primorial_iff.mpr h

end A340230.SmallSquarefreeMasks
end

section

namespace A340230.SquarefulExceptions

/-- Starting value, initial divisor count, failing offset, and a factor that
contains complete prime powers of that neighbor. -/
private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (166746132844, 6, 4, 16), (170987977924, 6, 0, 268),
  (96821685724, 6, 0, 76), (137320744324, 6, 0, 76),
  (162304981924, 6, 5, 81), (143923896124, 6, 4, 64),
  (207599207524, 6, 0, 236), (98058948124, 6, 1, 625),
  (94718041324, 6, 4, 16), (202166259124, 6, 1, 17125),
  (135024109324, 6, 4, 16), (91046716924, 6, 4, 512),
  (99515376724, 6, 0, 14044), (201461821324, 6, 4, 16),
  (163100813324, 6, 4, 16), (99924284524, 6, 4, 16),
  (115744953724, 6, 0, 4916), (142986267124, 6, 1, 1625),
  (156605990524, 6, 2, 10602), (124554938524, 6, 5, 124554938529),
  (95207182324, 6, 2, 673542), (193804836219, 6, 0, 81),
  (140254818219, 6, 5, 16), (197555538759, 6, 1, 40),
  (204110183650, 12, 0, 1850), (62316197050, 12, 6, 64),
  (85148666950, 12, 1, 85148666951), (83563051450, 12, 6, 64),
  (188566884724, 6, 0, 1348), (171733314747, 6, 5, 64),
  (36583258630, 12, 0, 2890), (89251809250, 12, 0, 250),
  (99503447350, 12, 0, 2050), (197273879644, 12, 0, 306532),
  (206930977324, 6, 4, 16), (190029325450, 12, 6, 16),
  (201505107370, 12, 6, 16), (138793512580, 12, 2, 138793512582),
  (111222752020, 12, 3, 111222752023), (131206950520, 12, 0, 40),
  (172075334920, 12, 0, 40), (140254818220, 12, 4, 16),
  (126890919150, 12, 2, 16), (73248773319, 6, 1, 40),
  (99941522, 6, 4, 99941526), (1832424722, 6, 2, 640484),
  (2938224482, 6, 3, 35400295), (4237705922, 6, 1, 6171),
  (9228154658, 6, 5, 2401), (27527495522, 6, 1, 1539483),
  (32218895858, 6, 1, 252339), (59153552882, 6, 1, 1809),
  (64175830322, 6, 0, 146882), (72375666722, 6, 5, 8281),
  (167482726322, 6, 6, 167482726328), (193590064322, 6, 0, 354482),
  (182924541339, 6, 0, 123), (126814717023, 6, 2, 88126975),
  (174894357471, 6, 1, 10144), (165370584219, 6, 1, 860),
  (114832113819, 6, 0, 237), (124683605469, 6, 1, 1370),
  (124683605470, 12, 0, 1370), (213057829671, 6, 0, 123),
  (115348492869, 6, 1, 130), (115348492870, 12, 0, 130),
  (100072142619, 6, 1, 86980), (116833393671, 6, 1, 776),
  (204110183649, 6, 1, 1850), (85148666949, 6, 0, 573),
  (83563051449, 6, 1, 1150), (154227533223, 6, 1, 632),
  (115752327321, 6, 0, 16257), (115752327322, 12, 3, 115752327325),
  (100893821673, 6, 0, 46239), (208217540721, 6, 1, 25978),
  (151077000369, 6, 0, 489), (70274865369, 6, 1, 170),
  (70274865370, 12, 0, 170), (208837990929, 6, 1, 1030),
  (197273879643, 6, 0, 237), (185782352673, 6, 5, 185782352678),
  (131440234647, 6, 1, 56872), (128043923547, 6, 3, 6252450),
  (139513532889, 6, 1, 260830), (139513532890, 12, 0, 260830),
  (117209468084, 6, 0, 116)]

def knownBad (m K : ℕ) : Bool := witnesses.any (fun w => w.1 == m && w.2.1 == K)

private def valid (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := w.2.2.1
  let d := w.2.2.2
  let n := w.1+j
  let u := n/d
  let t := smallTau d
  let target := 2^j*w.2.1
  decide (j<7 ∧ d≠0 ∧ d*u=n ∧ d.gcd u=1 ∧
    ((u=1 ∧ t≠target) ∨ (1<u ∧ (target%t≠0 ∨ target<2*t))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : witnesses.all valid = true := by decide +kernel

private theorem two_le_tau {u : ℕ} (h : 1<u) : 2 ≤ u.divisors.card := by
  have subs : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have c := Finset.card_le_card subs
  simpa [ne_of_lt h] using c

theorem knownBad_sound (m K : ℕ) (hk : knownBad m K = true) :
    ¬ (∀ i : ℕ, i<7 → (m+i).divisors.card=2^i*K) := by
  intro run
  obtain ⟨⟨a,k,j,d⟩,mem,h⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  let u := (a+j)/d
  have hv := List.all_eq_true.mp checked (a,k,j,d) mem
  change decide (j<7 ∧ d≠0 ∧ d*u=a+j ∧ d.gcd u=1 ∧
    ((u=1 ∧ smallTau d≠2^j*k) ∨ (1<u ∧ (2^j*k%smallTau d≠0 ∨ 2^j*k<2*smallTau d)))) = true at hv
  obtain ⟨hj,hd,hm,co,bad⟩ := of_decide_eq_true hv
  have cop : d.Coprime u := co
  rw [smallTau_eq hd] at bad
  have val : d.divisors.card*u.divisors.card=2^j*k :=
    (cop.card_divisors_mul.symm.trans (congrArg (fun x : ℕ => x.divisors.card) hm)).trans (run j hj)
  rcases bad with ⟨hu,wrong⟩|⟨hu,rem|below⟩
  · exact wrong (by simpa [hu] using val)
  · exact rem (Nat.mod_eq_zero_of_dvd ⟨_,val.symm⟩)
  · have greater := Nat.mul_le_mul_left d.divisors.card (two_le_tau hu)
    rw [val] at greater
    omega

end A340230.SquarefulExceptions
end

section

namespace A340230.ReducedCheck
open ExactEnumeration

/-- The largest selected cutoff is 65,521. -/
def rows : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (SmallSquarefreeMasks.cut i, SmallSquarefreeMasks.value i)

private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p≤z.1 → p∣z.2

private theorem rows_valid (z : ℕ×ℕ) (h : z∈rows) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallSquarefreeMasks.value_squarefree i, fun _ hp h => SmallSquarefreeMasks.prime_dvd i hp h⟩

/-- Once the size inequality holds, exactly one gcd tests all squares up to the cutoff. -/
def testMask (n weight : ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,p)::rest => if n < (c+1)^2 * weight then
      let a := p%n
      a % (n.gcd ((a*a)%n)) == 0
    else testMask n weight rest

private theorem testMask_false {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_three hn (by decide : 0<11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])

def term (n t : ℕ) : Bool := match StripCounts.strip n t with
  | none => true
  | some (u,v) => if v==1 then u != 1 else
      decide (u<11^needed v) || ((v%3 == 0) && testMask u (11^(needed v-2)) rows)

theorem term_false {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0<11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,testMask_false (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]

def runOffsets (m K : ℕ) (is : List ℕ) : Bool := is.any fun i => term (m+i) (2^i*K)

private theorem offsets_false {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : runOffsets m K is=false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_false (by omega : m+i≠0) (h i (hi i hmem))] at yes

private theorem except_false {m K : ℕ} (h : ∀ i<7, (m+i).divisors.card=2^i*K) :
    SquarefulExceptions.knownBad m K=false := by
  by_contra! hn
  exact SquarefulExceptions.knownBad_sound m K (by simpa using hn) h

def alone (m K skip : ℕ) : Bool := runOffsets m K ([6,5,4,3,2,1,0].filter (·!=skip)) ||
  SquarefulExceptions.knownBad m K

def paired (l K : ℕ) : Bool := runOffsets l K [5,4,3,2,1] ||
  ((term l K || SquarefulExceptions.knownBad l K) &&
    (term (l+7) (128*K) || SquarefulExceptions.knownBad (l+1) (2*K)))

theorem alone_false {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : alone m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [alone,offsets_false hm h _ hi,except_false h]

theorem paired_left_false {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : paired l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [paired,offsets_false hl h _ hi,term_false (by omega : l≠0) start,except_false h]

theorem paired_right_false {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : paired l K=false := by
  have common : runOffsets l K [5,4,3,2,1]=false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [term_false (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_false (by omega : l+7≠0) last,except_false h]

end A340230.ReducedCheck
end

section

namespace A340230.SquarefulTrees

inductive Family where
  | left | right | paired | half
  deriving DecidableEq

def bound (f : Family) : ℕ := if f=.half then 106768415253 else 213536830506

def divisorCount (f : Family) (K : ℕ) : ℕ := match f with
  | .left | .paired => 64*K
  | .right | .half => 32*K

def lower (f : Family) : ℕ := if f=.half then 5 else 3

def allowed (f : Family) (q : ℕ) : Bool := if f=.half then q%4 == 1 else true

end A340230.SquarefulTrees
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

namespace A340230.ReducedRuns
open SquarefulTrees

def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6

def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScan.tree (bound f) (allowed f) (reject f K) hint

def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScan.empty 12 (divisorCount f K) (lower f) 1

theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=divisorCount f K) (hlo : ∀ p, p.Prime → p∣q → lower f≤p)
    (hres : allowed f q=true) (checked : search f K=true) : reject f K q=true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScan.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked

end A340230.ReducedRuns
end

section

namespace A340230.ReducedRuns
open PrimePower

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b

theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScan.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b=true) : subtree f K PrimeScan.empty d t l b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.ReducedRuns
end


namespace A340230.PairedParts
open ReducedRuns OMA.S_oeis_a340230

abbrev B := 213536830506
def primes : List ℕ := [3,5,7,11,13,17,19,23]
def key (ps : List ℕ) (n : ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod

private theorem strip_key {n p : ℕ} (pn : 0 < n) (hp : p.Prime) {ps : List ℕ} (sep : p ∉ ps) :
    let e := n.factorization p
    let u := n / p^e
    key (p::ps) n = p^e * key ps u := by
  let e := n.factorization p
  let u := n / p^e
  have hu : 0 < u := Nat.ordCompl_pos p pn.ne'
  have hm : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^e * key ps n = p^e * key ps u
  congr 1
  unfold key
  congr 1
  apply List.map_congr_left
  intro s hs
  have ne : s ≠ p := by intro eq; exact sep (eq ▸ hs)
  have zero : p.factorization s=0 := by
    rw [hp.factorization]
    simp [ne]
  have heq : n.factorization s = u.factorization s := by
    rw [←hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,zero,smul_zero,zero_add]
  rw [heq]

def sweep (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(ExactEnumeration.needed t) ≤ B
    then root d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then sweep L U root ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true

private theorem key_pos (ps : List ℕ) (n : ℕ) (prime : ∀ p∈ps, Nat.Prime p) :
    0 < key ps n := by
  induction ps with
  | nil => simp [key]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have htail := ih (fun q hq => prime q (by simp [hq]))
    change 0 < p^_ * key ps n
    exact Nat.mul_pos (pow_pos hp.pos _) htail

theorem sweep_sound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b = true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (cnt : n.divisors.card=t)
    (rough : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : sweep L U root ps d t b=true) :
    ReducedCheck.paired (b*n-6) 6=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := divisorChain_of_pos n 29 pn.ne' (by
      intro p hp hd
      simpa using (rough p hp hd))
    rw [cnt] at c
    have pow_le := c.rough_power (by decide) (ExactEnumeration.needed_bound t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have thr : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have atRoot : root d t b = true := by simpa [sweep,l,u,thr,small] using ok
    exact PrimeScan.tree_sound (SquarefulTrees.bound .paired) (SquarefulTrees.allowed .paired)
      (reject .paired 6) d t 29 n b pb c (by simpa [SquarefulTrees.bound] using size)
      (by rfl) (root_ok d t b atRoot)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have tailprime : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,cnt,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have keyeq : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [strip_key pn hp dp.1, Nat.mul_assoc]
    have live : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (key_pos (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have bpow : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt bpow
      simp [List.mem_range]; omega
    simp only [sweep,if_neg live,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 tailprime pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v primev hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases rough v primev hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (keyeq ▸ lower) (keyeq ▸ upper) (keyeq ▸ three) next
    simpa only [eq] using a

private theorem root_checks (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key primes q) (hi : key primes q < U)
    (root : ℕ → ℕ → ℕ → Bool) (root_ok : ∀ d t b, root d t b=true →
       subtree .paired 6 PrimeScan.empty d t 29 b = true)
    (checked : sweep L U root primes 12 384 1=true) :
    ReducedCheck.paired (q-6) 6=true := by
  have pp : ∀ p∈primes, Nat.Prime p := by decide
  have rough : ∀ p, p.Prime → p∣q → p∈primes ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈primes := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key primes q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using sweep_sound L U root root_ok primes 12 384 1 q (by decide) pp pos (by decide)
    ht rough (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked

theorem lower_bound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b=true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (checked : sweep L U root primes 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key primes (m+6) ∧ key primes (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key primes (m+5) ∧ key primes (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := root_checks (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ root_ok checked
    simp [ReducedCheck.paired_left_false pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := root_checks (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ root_ok checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [ReducedCheck.paired_right_false h'] at r
    exact Bool.noConfusion r
end A340230.PairedParts

namespace A340230.PairedLeaf
open ReducedRuns PrimePower PairedParts

private def rw0 : Array ℕ := #[0x22571fa6c00e8016, 0x225f0453c00e8027, 0x22614137400e8027, 0x2275c913400e8027, 0x22848395400e8016, 0x228bdbcf400e8027, 0x228cd065c00e8026, 0x229203e1c00e8016, 0x22b40814400e8026, 0x22c7d6fe400e8026, 0x22d32920c00e8016, 0x22e785c6400e8027, 0x22ee60a8400e8029, 0x23294c27400e8015, 0x23476766400e8016, 0x2362b06fc00e8027, 0x2363aaf7400e8026, 0x23653faac00e8026, 0x2368fecb400e8028, 0x236c8c76400e8028, 0x237bb070400e8017, 0x237e03fc400e8015, 0x2388e6dfc00e8028, 0x239a123b400e8028, 0x239ea9f1c00e8016, 0x23c075b2c00e8026, 0x23c42ae1c00e8027, 0x23c86de5c00e8027, 0x23cde483400e8027, 0x23dc3aaac00e8027, 0x23e478c7c00e8028, 0x23e7c86bc00e8026]

private def rw1 : Array ℕ := #[0x23e91a17400e8027, 0x23fd89e1400e8026, 0x23fdd7c6400e8027, 0x24013a2ec00e8027, 0x240bf31cc00e8016, 0x24133553400e8026, 0x241fce2dc00e8027, 0x2421ca7c400e8028, 0x2448b577c00e8027, 0x24548fb7400e8015, 0x245a4859400e8026, 0x246115ca400e8027, 0x247c2b7b400e8016, 0x2485ee27400e8027, 0x24863fbbc00e8026, 0x248e2666c00e8016, 0x249905fc400e8027, 0x24a2492fc00e8028, 0x24a3d99dc00e8015, 0x24a44caa400e8016, 0x24a55016c00e8027, 0x24a70a8f400e8028, 0x24af774a400e8028, 0x24b22e6f400e8027, 0x24b8a8b9c00e8027, 0x24d669bcc00e8027, 0x24f1e51e400e8026, 0x24f49491c00e8016, 0x24fce5b8400e8016, 0x2505662f400e8015, 0x25215ae9c00e8027, 0x252e1e4e400e8015]

private def rw2 : Array ℕ := #[0x252f28e8400e8028, 0x2539e37d400e8027, 0x253bf681c00e8027, 0x25417e9e400e8027, 0x25476f63c00e8016, 0x255391b5400e8017, 0x25928780400e8026, 0x259fd004c00e8028, 0x25a192e5c00e8016, 0x25aa3936c00e8016, 0x25ad27ad400e8027, 0x25d1e166c00e8027, 0x25da645b400e8016, 0x25f8ef7e400e8027, 0x25ffb3dec00e8016, 0x260570ae400e8028, 0x2624393c400e8027, 0x2639ceddc00e8027, 0x263add81400e8014, 0x263db9d2400e8027, 0x2658be4dc00e8017, 0x26615f9c400e8016, 0x26665314c00e8027, 0x266a3203400e8027, 0x266a909e400e8027, 0x266bf9e6c00e8027, 0x267499e5400e8027, 0x267d4178c00e8028, 0x26801f45400e8027, 0x2681d78cc00e8027, 0x268ca75dc00e8028, 0x268db4d6c00e8027]

private def rw3 : Array ℕ := #[0x26941a97c00e8016, 0x26975597400e8028, 0x26b194a2c00e8027, 0x26c995b9c00e8026, 0x26def346c00e8027, 0x26df59b2c00e8026, 0x26e51254c00e8015, 0x26ec00ca400e8016, 0x26f3df45c00e8015, 0x26f6c160c00e8026, 0x26fa7f05c00e8027, 0x27071180400e8027, 0x271e00bdc00e8028, 0x2722b9ad400e8016, 0x27289a55c00e8026, 0x273a08d5c00e8028, 0x273a7031c00e8016, 0x273f1841400e8027, 0x2743f65e400e8028, 0x274734ef400e8017, 0x27706c34400e8028, 0x277d4e4cc00e8016, 0x2783e067400e8027, 0x27874947c00e8027, 0x2787f980400e8028, 0x278c6ad7400e8027, 0x27a43ab9400e8027, 0x27a85bc8c00e8017, 0x27baca13400e8026, 0x27bc3fb5c00e8027, 0x27bedc7cc00e8027, 0x27d1c9fc400e8028]

private def rw4 : Array ℕ := #[0x27e31114c00e8028, 0x27f61476c00e8017, 0x2849973e400e8016, 0x2851b411c00e8026, 0x285be862400e8028, 0x285fc851400e8027, 0x2862006cc00e8028, 0x286e468cc00e8027, 0x2874024e400e8028, 0x287f33e4400e8016, 0x28952246400e8026, 0x2895827f400e8016, 0x289abebdc00e8015, 0x28d1ec0dc00e8027, 0x28d6ec53c00e8027, 0x28db1bdc400e8016, 0x28ea5273c00e8027, 0x28f19d17400e8028, 0x28f3dd36c00e8016, 0x28ff2d6a400e8026, 0x290a9e75400e8027, 0x2917a8d6400e8027, 0x2920c4fdc00e8027, 0x29281955400e8016, 0x292b2db6400e8028, 0x292ca2e0c00e8026, 0x29315c88c00e8027, 0x29441f94c00e8016, 0x29867f2a400e8026, 0x29aa3133400e8016, 0x29ad34b4400e8016, 0x29b6db13400e8026]

private def rw5 : Array ℕ := #[0x29b7c0f7c00e8017, 0x29bd22a7400e8028, 0x29c1be95c00e8028, 0x29d1b93e400e8027, 0x29e8c251400e8027, 0x29f9de10c00e8028, 0x29fe1ef8c00e8026, 0x29fee24e400e8028, 0x2a025a9f400e8026, 0x2a404015400e8028, 0x2a44ecdc400e8027, 0x2a4e7029c00e8016, 0x2a537aadc00e8027, 0x2a5e3106400e8016, 0x2a60852fc00e8016, 0x2a9822f0c00e8028, 0x2aa0f4acc00e8027, 0x2aa3b19a400e8017, 0x2ab775e7c00e8016, 0x2ab91461400e8027, 0x2ada1282c00e8027, 0x2b0ac742c00e8026, 0x2b16d92c400e8027, 0x2b2f34b0c00e8027, 0x2b31fc9ac00e8027, 0x2b3d4314400e8028, 0x2b4bc81ec00e8027, 0x2b4f018f400e8027, 0x2b50f0d2c00e8027, 0x2b510c7ac00e8028, 0x2b68e8b3c00e8027, 0x2b72e30cc00e8028]

private def rw6 : Array ℕ := #[0x2bb683d9c00e8016, 0x2bb8eaf0400e8015, 0x2bc3f7c9400e8026, 0x2bdd1b1bc00e8027, 0x2be28bd2c00e8028, 0x2bfc309ec00e8027, 0x2bfe987cc00e8027, 0x2c07abe0400e8028, 0x2c19bd6b400e8027, 0x2c1cf204c00e8017, 0x2c22a2ce400e8016, 0x2c29facdc00e8027, 0x2c5a8e2ac00e8015, 0x2c63420dc00e8028, 0x2c6be75e400e8027, 0x2c6de35bc00e8027, 0x2c75ce4f400e8016, 0x2c810eecc00e8028, 0x2c94146ac00e8016, 0x2cb29cc3c00e8027, 0x2cbb0750c00e8026, 0x2cbc480ec00e8016, 0x2cd9c6f9c00e8026, 0x2cdaba17c00e8027, 0x2cdabe27400e8017, 0x2ceb71e8c00e8027, 0x2cf4f3fb400e8026, 0x2cf55548400e8027, 0x2d004158c00e8028, 0x2d102e54400e8027, 0x2d138975c00e8027, 0x2d196361400e8027]

private def rw7 : Array ℕ := #[0x2d1e4ebac00e8027, 0x2d2aee79400e8015, 0x2d3518c4c00e8016, 0x2d42dfa4c00e8016, 0x2d45ee2b400e8027, 0x2d5773b0c00e8027, 0x2d5bce15c00e8016, 0x2d728754c00e8027, 0x2d75e9c9400e8027, 0x2d8024f4c00e8027, 0x2d8b9005c00e8028, 0x2d8db1d2c00e8016, 0x2d937e80400e8027, 0x2d982a4fc00e8016, 0x2da4ea03400e8027, 0x2ded443ac00e8027, 0x2df2bd2ec00e8026, 0x2dffa3d7c00e8016, 0x2e08f098400e8015, 0x2e09fe02400e8027, 0x2e224c23400e8016, 0x2e45fa6ac00e8027, 0x2e61d6d8c00e8027, 0x2e6328d2400e8028, 0x2e6924b6c00e8026, 0x2e69b671400e8015, 0x2e6b6d1ac00e8017, 0x2e716a10400e8015, 0x2e8e669c400e8028, 0x2e946814c00e8016, 0x2eaaf788400e8027, 0x2eb3489cc00e8016]

private def rw8 : Array ℕ := #[0x2eb7f851c00e8028, 0x2ebd3872c00e8027, 0x2ed6f74bc00e8027, 0x2ee4ea41c00e8027, 0x2ef39275c00e8026, 0x2ef40616c00e8026, 0x2ef556c4c00e8028, 0x2f23519bc00e8016, 0x2f2736b2c00e8015, 0x2f2f3fb8400e8028, 0x2f3bc443c00e8027, 0x2f92a657400e8027, 0x2fcd94adc00e8016, 0x2ff6113bc00e8026, 0x3001b279c00e8017, 0x3035e871400e8016, 0x3050043b400e8026, 0x3055ca55c00e8027, 0x30736437c00e8026, 0x308e146cc00e8027, 0x3093f10a400e8026, 0x30ad964b400e8027, 0x30aeb32d400e8027, 0x30b16030c00e8026, 0x30c03152400e8027, 0x30c4df81400e8016, 0x30de2ab9400e8015, 0x30e26c4dc00e8028, 0x310555c2c00e8028, 0x311c0f63400e8015, 0x31271ccac00e8015, 0x31410fbdc00e8016]

private def rw9 : Array ℕ := #[0x314d86f6400e8017, 0x3169e7dac00e8027, 0x316a563a400e8026, 0x316ff5a8c00e8027, 0x31715826c00e8028, 0x31773c5ac00e8016, 0x3183bccdc00e8027, 0x318f22dc400e8017, 0x319262a8400e8015, 0x31b0d785c00e8016, 0x31cc40e2c00e8028, 0x31f6b462c00e8016, 0x31ff9bd4400e8016, 0x3221a2cf400e8027, 0x322547a0c00e8017, 0x32345222400e8027, 0x323c1a04400e8027, 0x32447efd400e8026, 0x3249b58e400e8027, 0x324d744bc00e8015, 0x3258c66e400e8027, 0x325d60f4c00e8027, 0x32612129400e8027, 0x326fb4d2400e8016, 0x3272e7b2c00e8016, 0x32735abf400e8016, 0x32801f7cc00e8017, 0x32997399c00e8027, 0x32aa3929c00e8027, 0x32d54de9c00e8026, 0x32dcc933c00e8015, 0x32e9a8a0400e8016]

private def rw10 : Array ℕ := #[0x32f55c77400e8016, 0x33093e45400e8027, 0x331804c2c00e8027, 0x33255b0c400e8028, 0x3325e1d0400e8027, 0x33282ab9c00e8027, 0x332b03c7400e8027, 0x3340e269400e8016, 0x334c6b54c00e8016, 0x334dd686400e8027, 0x335041fbc00e8028, 0x335fda9bc00e8027, 0x336ead56c00e8026, 0x33bb5d0d400e8026, 0x33d6c2f2400e8027, 0x33d83caec00e8028, 0x33fb7f47400e8027, 0x340890ccc00e8028, 0x340910f1c00e8028, 0x341142b7c00e8016, 0x34287e10c00e8027, 0x342921d7400e8027, 0x343240a7c00e8016, 0x3441cbfdc00e8017, 0x34754e10400e8028, 0x347b9d36400e8028, 0x3499f0e6c00e8026, 0x34b35b40400e8015, 0x34c6f4cf400e8028, 0x34d91918c00e8027, 0x34dd08a5400e8026, 0x34def9cbc00e8027]

private def rw11 : Array ℕ := #[0x34e6792b400e8028, 0x34ed524b400e8015, 0x34f14824400e8028, 0x35027ed6400e8027, 0x350283a2c00e8017, 0x351532f5c00e8028, 0x351fb6bbc00e8028, 0x352b6e9dc00e8027, 0x3541ab1dc00e8027, 0x3563c811c00e8027, 0x358130bec00e8027, 0x35a1f518c00e8027, 0x35c27450400e8027, 0x35c86410c00e8027, 0x35d8f63ac00e8016, 0x35e1e5abc00e8016, 0x35e6922dc00e8027, 0x35f69f73c00e8016, 0x35fb14eac00e8027, 0x364afe56c00e8026, 0x364d6b37400e8026, 0x36571899c00e8015, 0x3668e65fc00e8027, 0x366b5496400e8027, 0x366be3fa400e8026, 0x367c18f4400e8016, 0x36ad3ba0400e8015, 0x36b14e09c00e8026, 0x36c39aa3400e8028, 0x36ca3725c00e8016, 0x36d276a1c00e8017, 0x36d66dc4c00e8017]

private def rw12 : Array ℕ := #[0x36f1eec1c00e8027, 0x370c7b01400e8016, 0x374670d1400e8027, 0x3763bd8cc00e8017, 0x376ba07c400e8027, 0x37775b8fc00e8026, 0x377f8569c00e8027, 0x378e9465400e8027, 0x37987b03c00e8027, 0x379f1ae7c00e8026, 0x37a4ce48400e8027, 0x37b03e19c00e8026, 0x37b9fad3400e8015, 0x37c25e67400e8017, 0x37d2450a400e8027, 0x38344362c00e8027, 0x3836e4ebc00e8016, 0x383872eb400e8015, 0x38451a02c00e8027, 0x38a26480400e8027, 0x38b0785e400e8026, 0x38b2462cc00e8028, 0x38c443fec00e8027, 0x38d8a4a3400e8015, 0x3900df26c00e8027, 0x3918bf2ec00e8026, 0x392d66d8c00e8027, 0x39488493c00e8016, 0x395568e6400e8016, 0x395dd91c400e8016, 0x3964bf62400e8027, 0x39653f94c00e8026]

private def rw13 : Array ℕ := #[0x3982c043400e8027, 0x39832b93c00e8027, 0x39961023c00e8027, 0x39a60499400e8028, 0x39ab818c400e8027, 0x39cd39b0c00e8027, 0x3a10fff4c00e8026, 0x3a12a052c00e8016, 0x3a3168af400e8016, 0x3a4bdde3400e8028, 0x3a67a7c1400e8017, 0x3a6eadff400e8028, 0x3a730802c00e8028, 0x3a82cc82c00e8027, 0x3aa24ab1c00e8027, 0x3aa7e4f8400e8017, 0x3aca2b5c400e8026, 0x3ada1e23400e8028, 0x3ae1b5a9c00e8016, 0x3b003f91c00e8027, 0x3b138585400e8027, 0x3b19938ac00e8027, 0x3b1fb499c00e8028, 0x3b275bf9c00e8015, 0x3b3f063ac00e8027, 0x3b50ab08c00e8016, 0x3b85a121400e8027, 0x3b8de2e6400e8017, 0x3b9f99cac00e8016, 0x3ba40fe9c00e8028, 0x3babc17d400e8027, 0x3baeb0d9400e8017]

private def rw14 : Array ℕ := #[0x3bb1f8a4c00e8017, 0x3bb663cbc00e8016, 0x3bcc9fe4400e8027, 0x3c0ee311c00e8027, 0x3c26e9f2c00e8016, 0x3c2eb8d8400e8016, 0x3c33133d400e8015, 0x3c4a159c400e8027, 0x3c4fdf63400e8016, 0x3c5db54ac00e8028, 0x3c6088b3c00e8027, 0x3c792e72400e8027, 0x3c7b7c0bc00e8016, 0x3c84916d400e8026, 0x3c927ff0c00e8016, 0x3c93e26ec00e8028, 0x3ca1cefbc00e8027, 0x3ca4ab12400e8028, 0x3cb3dd71c00e8017, 0x3cbbb215400e8015, 0x3cc61295400e8027, 0x3cce3435400e8027, 0x3d11155c400e8015, 0x3d11d51bc00e8016, 0x3d17f5f4c00e8028, 0x3d1bf758c00e8015, 0x3d208465400e8026, 0x3d233f6cc00e8026, 0x3d3615b6c00e8015, 0x3d407e76c00e8027, 0x3d60d499c00e8028, 0x3d65e6e8c00e8026]

private def rw15 : Array ℕ := #[0x3d68bf8d400e8027, 0x3d784a4ec00e8028, 0x3dab290fc00e8017, 0x3db3f0dd400e8028, 0x3dc1005ec00e8027, 0x3dc21fa0400e8017, 0x3dd9b4ebc00e8027, 0x3e04b745c00e8026, 0x3e17d307c00e8027, 0x3e30aa50c00e8027, 0x3e3d7295400e8026, 0x3e432f8ec00e8016, 0x3e485491c00e8015, 0x3e51b4cdc00e8017, 0x3e72b07c400e8026, 0x3e74ef1d400e8027, 0x3e84bdbec00e8028, 0x3e9ae963400e8027, 0x3ea8193fc00e8015, 0x3ead8e45400e8028, 0x3ec26467c00e8028, 0x3eca7cf7400e8026, 0x3efce52dc00e8028, 0x3f050549400e8016, 0x3f1d9bc7400e8027, 0x3f238b21c00e8027, 0x3f2413c8c00e8016, 0x3f4c15f8c00e8027, 0x3f5bd1d2c00e8026, 0x3f71f1a4400e8027, 0x3f882a19400e8028, 0x3f965396400e8028]

private def rw16 : Array ℕ := #[0x3fa0e52ec00e8027, 0x3fa3518b400e8016, 0x3fa7ebec400e8027, 0x3fb366f0400e8027, 0x3fc6e472c00e8028, 0x3fd336f5c00e8026, 0x40254e5ec00e8027, 0x403862e4400e8015, 0x4074639cc00e8027, 0x407912f3400e8017, 0x409ebf87400e8026, 0x40a1358ec00e8027, 0x40a7e96dc00e8028, 0x40acba18400e8016, 0x40ca293ec00e8026, 0x40ceded1400e8017, 0x40ef5ffc400e8027, 0x41005e63c00e8027, 0x410b6c23c00e8028, 0x4139e020c00e8016, 0x414cb1ffc00e8015, 0x4161f329400e8016, 0x4188355d400e8027, 0x418d0f1e400e8026, 0x418e7860c00e8017, 0x41a6e18f400e8027, 0x41bc0886400e8026, 0x41c5edca400e8028, 0x41e17a22400e8027, 0x41f489ff400e8016, 0x424ebe53c00e8028, 0x429403e5400e8016]

private def rw17 : Array ℕ := #[0x42a84e05400e8028, 0x42e2c4d5400e8027, 0x42e97b18400e8027, 0x430cf2edc00e8017, 0x43167ee7400e8027, 0x431f096dc00e8028, 0x4348248fc00e8015, 0x43694cc6400e8027, 0x4392bf5d400e8027, 0x4399122b400e8016, 0x43a15a4d400e8027, 0x43a79143400e8016, 0x43b2cb3a400e8016, 0x43d4bf81400e8026, 0x43d8159d400e8017, 0x43f28dfb400e8028, 0x43f79d66c00e8027, 0x43fa1c98400e8027, 0x44025174c00e8026, 0x44095f0bc00e8027, 0x440c8e60c00e8016, 0x4427c7a5c00e8027, 0x44411b5b400e8016, 0x4441b702c00e8016, 0x4447f4c6400e8028, 0x44770f5e400e8029, 0x447fe45ac00e8017, 0x44996615400e8028, 0x44d05b82400e8015, 0x44e4d9bc400e8016, 0x44ea8b05400e8015, 0x44f6496fc00e8028]

private def rw18 : Array ℕ := #[0x45062358c00e8017, 0x450f0aca400e8016, 0x454087b2400e8016, 0x454b6f8c400e8027, 0x45509099400e8026, 0x4557c8e8c00e8016, 0x45600416400e8027, 0x456393a8c00e8028, 0x45719b07400e8016, 0x45ba79ac400e8027, 0x45d140b4c00e8027, 0x45ddb1ea400e8016, 0x45dfa6e4400e8028, 0x45f2fc8a400e8016, 0x45f5c771400e8028, 0x45f86e41c00e8027, 0x461d5eb0c00e8016, 0x463ca29a400e8027, 0x464c713bc00e8016, 0x4651ad7a400e8027, 0x466a7d11c00e8016, 0x4671b49e400e8016, 0x467c4900c00e8027, 0x46b35f48400e8017, 0x46bb9fff400e8027, 0x471ff1b9c00e8016, 0x4726b71ac00e8027, 0x472aa047400e8026, 0x47404815c00e8027, 0x475579a9400e8026, 0x47678772c00e8028, 0x476b742f400e8027]

private def rw19 : Array ℕ := #[0x4770263c400e8027, 0x47836bbc400e8027, 0x4785660cc00e8026, 0x47922b76c00e8028, 0x47977ff7400e8028, 0x4799746a400e8027, 0x479ea237400e8027, 0x47b0c284c00e8017, 0x47c68ca4c00e8015, 0x48433211400e8028, 0x484893c0c00e8016, 0x484bce5d400e8016, 0x48637e2f400e8027, 0x48697964400e8026, 0x4888640ac00e8026, 0x488fb3cd400e8026, 0x489310ecc00e8027, 0x48a56f17400e8028, 0x48b3b48ec00e8027, 0x48b91e9f400e8026, 0x48da3e13400e8016, 0x48df8314400e8015, 0x48ebee1cc00e8028, 0x4984e50c400e8015, 0x49b6f495c00e8016, 0x49c1cdffc00e8016, 0x49c7dd94400e8027, 0x49cb51bf400e8027, 0x49cd5c35c00e8026, 0x49ec4247400e8015, 0x4a0a14c0400e8028, 0x4a190ccfc00e8015]

private def rw20 : Array ℕ := #[0x4a1e9832c00e8028, 0x4a47c739400e8028, 0x4a4ccb76c00e8028, 0x4a7a4c10c00e8016, 0x4ab3e641400e8026, 0x4ac13657c00e8027, 0x4ac8b6c0c00e8027, 0x4ae8ad5ec00e8016, 0x4afb064dc00e8027, 0x4b15f0bc400e8027, 0x4b2a504cc00e8027, 0x4b57920ac00e8027, 0x4b57db8c400e8026, 0x4b5e1b14c00e8026, 0x4b5ecdc7c00e8016, 0x4b70619ac00e8017, 0x4b8e8fb7c00e8028, 0x4b9637bfc00e8027, 0x4b984ee7400e8026, 0x4b9d29e1c00e8016, 0x4bd8f624c00e8015, 0x4c029746400e8026, 0x4c0385f1c00e8027, 0x4c0d4026400e8028, 0x4c0e088a400e8016, 0x4c2c75b9400e8027, 0x4c497230400e8016, 0x4c5e8542c00e8026, 0x4c6735d6400e8027, 0x4c91da95c00e8017, 0x4c9c69ecc00e8015, 0x4cacd7d4c00e8027]

private def rw21 : Array ℕ := #[0x4cdef42a400e8028, 0x4cf5d8a4400e8028, 0x4cffc62cc00e8016, 0x4d2c182e400e8015, 0x4d430ca2c00e8026, 0x4d5adabcc00e8015, 0x4d726d9cc00e8027, 0x4d79cd11c00e8027, 0x4d896dfac00e8027, 0x4d96ad7ac00e8027, 0x4d9d16adc00e8016, 0x4da66c57c00e8027, 0x4da719c9400e8026, 0x4db7bb7ec00e8027, 0x4dcf041ec00e8027, 0x4dd6217a400e8027, 0x4e0bd392400e8017, 0x4e101dc3c00e8017, 0x4e15e4f6c00e8016, 0x4e443f6dc00e8015, 0x4e4b107f400e8028, 0x4e52f4e8c00e8028, 0x4e800106c00e8027, 0x4e83adbfc00e8016, 0x4e91abbb400e8016, 0x4e9785a6c00e8027, 0x4eaeed54c00e8016, 0x4ec7246a400e8027, 0x4ed70891400e8027, 0x4ef7fc31400e8027, 0x4f3000b0c00e8017, 0x4f35baffc00e8016]

private def rw22 : Array ℕ := #[0x4f49bfe6c00e8027, 0x4f5339b0400e8028, 0x4f540ab4400e8027, 0x4f5b9f31c00e8017, 0x4f5d7550c00e8026, 0x4f6dd398400e8028, 0x4f792bfe400e8027, 0x4f94fdce400e8027, 0x4f9dc78ac00e8027, 0x4fce0536400e8027, 0x4fd328d4400e8027, 0x4fe97e87c00e8015, 0x5005dc76c00e8027, 0x5008c989c00e8027, 0x501fe876400e8017, 0x504a509fc00e8027, 0x504d336ec00e8028, 0x506e2777c00e8027, 0x5083d9f7c00e8027, 0x508a885c400e8016, 0x50a4bf8ac00e8017, 0x50aac103400e8016, 0x50b0ca3c400e8028, 0x50bb32f4c00e8027, 0x50f43c6b400e8017, 0x5119dbf8c00e8026, 0x51415154400e8027, 0x51475e75c00e8026, 0x514afff0400e8026, 0x51640bfe400e8026, 0x516b8cf5c00e8016, 0x5180283e400e8028]

private def rw23 : Array ℕ := #[0x519a6a69400e8027, 0x51afc802400e8027, 0x51e51007c00e8027, 0x51ec9ce4400e8017, 0x51f361cd400e8016, 0x52097d4d400e8028, 0x520f8fce400e8027, 0x5231209bc00e8016, 0x52716497400e8016, 0x5291a3b7c00e8016, 0x529ea46dc00e8015, 0x52a7f269400e8028, 0x52c9dcc6400e8016, 0x52d0b3f7400e8015, 0x52dce445400e8016, 0x53123228400e8026, 0x5345d74f400e8016, 0x53500b11400e8027, 0x53603da8c00e8017, 0x5365df27400e8016, 0x537afa94c00e8028, 0x538e2ac9c00e8017, 0x53e84340400e8026, 0x543cc7df400e8016, 0x547109f0400e8027, 0x54840af5c00e8027, 0x5495792f400e8028, 0x54ace0dd400e8016, 0x54e02f41c00e8016, 0x55007b6ec00e8027, 0x5570dc9cc00e8016, 0x557e511ac00e8015]

private def rw24 : Array ℕ := #[0x55841735400e8027, 0x55f20ceac00e8026, 0x5603b5e4c00e8028, 0x56193216c00e8016, 0x563209adc00e8015, 0x56489f1fc00e8016, 0x564c79d6400e8028, 0x56d366fb400e8026, 0x56e2e025c00e8015, 0x572456ed400e8016, 0x573205ddc00e8027, 0x57361acac00e8027, 0x573a64eec00e8017, 0x573f3053400e8017, 0x5770b1df400e8027, 0x5779c358400e8028, 0x57842fb4400e8016, 0x579edb54400e8028, 0x57bfc72dc00e8028, 0x57ea2d05400e8017, 0x57f5844fc00e8016, 0x58273d03400e8027, 0x5848f8d8c00e8026, 0x589db85c400e8027, 0x58b3bf5a400e8026, 0x58d2b8b2c00e8027, 0x58de9b12c00e8027, 0x58e1fd87400e8027, 0x5909d309c00e8016, 0x591a4f57400e8027, 0x59324e65c00e8028, 0x5948ebe4c00e8016]

private def rw25 : Array ℕ := #[0x5956e8e2c00e8026, 0x59ef44b1c00e8016, 0x5a043e0cc00e8016, 0x5a218ac8400e8017, 0x5a284121c00e8016, 0x5a431a87c00e8017, 0x5a4df5a1c00e8028, 0x5a4ebf57400e8016, 0x5aa661dcc00e8017, 0x5aaddf57c00e8016, 0x5ac981b7c00e8027, 0x5affbba9400e8016, 0x5b074086400e8015, 0x5b1e22fdc00e8028, 0x5b48712ac00e8027, 0x5b5f8b79400e8028, 0x5b7ff2a4c00e8027, 0x5b885b1ec00e8016, 0x5b8ffaa4c00e8017, 0x5bb70a22c00e8027, 0x5bc57b90c00e8026, 0x5bd34c3cc00e8028, 0x5bd92367400e8027, 0x5bdc8ddb400e8016, 0x5bf4a7c7400e8027, 0x5c09d306c00e8017, 0x5c100a49400e8028, 0x5c486baf400e8016, 0x5ccf8a1cc00e8028, 0x5d64512cc00e8027, 0x5d95d245400e8017, 0x5d9ebb08400e8028]

private def rw26 : Array ℕ := #[0x5db0d2de400e8016, 0x5db519ab400e8028, 0x5dc069bdc00e8027, 0x5dec4b43c00e8027, 0x5e56a49dc00e8027, 0x5e7109e6400e8015, 0x5e7e23bf400e8016, 0x5e864b0fc00e8016, 0x5ea3196fc00e8016, 0x5eb14ff9400e8026, 0x5eb831f6c00e8017, 0x5edc6607c00e8028, 0x5edc710d400e8016, 0x5ee3768e400e8027, 0x5effb8a8400e8028, 0x5f0089f4400e8027, 0x5f0173eb400e8027, 0x5f06bddfc00e8027, 0x5f0b30a4c00e8016, 0x5f2775f6400e8027, 0x5f4e56bb400e8017, 0x5fc712eac00e8027, 0x600e86e8400e8026, 0x60413ce1400e8015, 0x6082b3a8c00e8026, 0x60aea8b4c00e8016, 0x60ddad53c00e8028, 0x60deac8fc00e8027, 0x60fe3459400e8017, 0x6107f00c400e8029, 0x610a6409c00e8026, 0x61147464c00e8027]

private def rw27 : Array ℕ := #[0x612501ec400e8028, 0x612a58d9c00e8028, 0x61318a04c00e8027, 0x6164d99fc00e8016, 0x619e2432400e8028, 0x61b02d1a400e8026, 0x61ba3035c00e8027, 0x61d74abbc00e8016, 0x620d2fa0c00e8027, 0x622577c0400e8027, 0x62597e05c00e8016, 0x62725944c00e8027, 0x62869541400e8026, 0x628faaa2c00e8016, 0x6297cf75c00e8015, 0x62a89c81400e8028, 0x62ae08bcc00e8017, 0x62c2c8eac00e8027, 0x62e136c4c00e8016, 0x62f19f2dc00e8016, 0x632261d8400e8027, 0x635634d1400e8027, 0x6356ee2dc00e8027, 0x6374d017400e8016, 0x637df3bd400e8017, 0x639c99f2400e8027, 0x63b0b1f9400e8028, 0x63c9f896400e8016, 0x63d6d802c00e8027, 0x63ec3a35400e8028, 0x63fcd5dbc00e8027, 0x6437ba69400e8016]

private def rw28 : Array ℕ := #[0x643d3c94c00e8027, 0x644be8a6c00e8026, 0x644ec37c400e8016, 0x6460a3b8c00e8017, 0x64860437400e8028, 0x64cdcebe400e8016, 0x64da2858400e8027, 0x64eae48b400e8015, 0x64edb82d400e8028, 0x65107884c00e8027, 0x652f9c0ec00e8016, 0x6536edb5c00e8016, 0x654e5d2ec00e8026, 0x6558ea8f400e8016, 0x657ea780c00e8016, 0x658bbf42400e8026, 0x65a910a0400e8027, 0x65cff7abc00e8026, 0x65eef2c3400e8027, 0x65f12487c00e8017, 0x65fd4a2bc00e8028, 0x660a7243400e8027, 0x666c7b57c00e8028, 0x66be7e1c400e8016, 0x66ddcdbc400e8017, 0x66ea6806400e8016, 0x674449ca400e8027, 0x67690e2c400e8028, 0x676dacbdc00e8016, 0x677569f8c00e8028, 0x677df663c00e8015, 0x67e63534c00e8017]

private def rw29 : Array ℕ := #[0x68119aab400e8027, 0x681f7065c00e8028, 0x682cdef1400e8016, 0x68610f6e400e8027, 0x686d7f6a400e8015, 0x6884ffebc00e8027, 0x6887e3eb400e8026, 0x689ff442c00e8016, 0x68a25890c00e8028, 0x68a533fdc00e8027, 0x68a9078cc00e8027, 0x68f908d3400e8027, 0x6945cc8f400e8028, 0x694b149c400e8028, 0x699c09d5c00e8016, 0x699d5572400e8017, 0x69dcec8c400e8017, 0x69e3dd58400e8015, 0x6a39aed6400e8016, 0x6a49a2e8c00e8026, 0x6a81bf93c00e8015, 0x6a84bb49c00e8017, 0x6a93e5db400e8028, 0x6aaa7500c00e8027, 0x6ab63c62400e8027, 0x6aba27f2c00e8016, 0x6ad22cef400e8027, 0x6af21df9400e8027, 0x6b14ed59c00e8028, 0x6b177dd8c00e8027, 0x6b17d9e2c00e8027, 0x6b19f096c00e8027]

private def rw30 : Array ℕ := #[0x6b21b979400e8017, 0x6b738c5bc00e8017, 0x6baf40a0400e8028, 0x6c4bff08400e8015, 0x6c5bef6e400e8016, 0x6c9155ebc00e8028, 0x6ca26ec1c00e8026, 0x6cd31e61400e8016, 0x6cde45aec00e8016, 0x6ce44193400e8027, 0x6cee9f5e400e8027, 0x6ceea93ac00e8017, 0x6cf7a96dc00e8016, 0x6d0498b5400e8027, 0x6d0a312dc00e8028, 0x6d1b2143400e8017, 0x6d2e5086c00e8026, 0x6d43c1ccc00e8017, 0x6d732ac6400e8028, 0x6d9c4a4bc00e8028, 0x6d9f36fbc00e8028, 0x6e2e2715c00e8016, 0x6e313329400e8015, 0x6ed6b625c00e8017, 0x6edaa2d3400e8015, 0x6f33685a400e8016, 0x6fb5fb9e400e8016, 0x70020c93c00e8016, 0x701bcb6cc00e8016, 0x707dc908400e8016, 0x70a9c8f2c00e8016, 0x70c1f21ac00e8016]

private def rw31 : Array ℕ := #[0x70ca4ab9c00e8015, 0x70d51edac00e8016, 0x713be732c00e8017, 0x716a42a1400e8016, 0x71ad960a400e8015, 0x72a9140fc00e8017, 0x72f7272e400e8017, 0x7305fbcac00e8016, 0x731911fbc00e8016, 0x73aae633400e8015, 0x73c4aed8400e8016, 0x73e76848c00e8016, 0x747c311dc00e8016, 0x75b6c74bc00e8016, 0x75e5df04c00e8016, 0x7655c62d400e8017, 0x767067f0c00e8016, 0x76a0c17d400e8017, 0x77097bc3400e8015, 0x779e01a8400e8016, 0x77b24fc5c00e8016, 0x77f2c5f5400e8016, 0x78206abc400e8016, 0x786381e1c00e8015, 0x787e57f0c00e8016, 0x78ac73f3400e8015, 0x78ded599c00e8017, 0x791b7502c00e8016, 0x796cc395c00e8016, 0x79ad20b4400e8016, 0x79bf71d8400e8017, 0x7a1e8d4e400e8017]

private def rw32 : Array ℕ := #[0x7a2e4e2ac00e8016, 0x7a7d0047c00e8016, 0x7a80637f400e8016, 0x7a85dc62c00e8016, 0x7ada15e3c00e8016, 0x7b1dc1a8c00e8016, 0x7c0c93d6400e8016, 0x7c4e469f400e8016, 0x7c85c327400e8017, 0x7c9504a9400e8016, 0x7db9c290c00e8016, 0x7ddf283a400e8015, 0x7e05f078400e8016, 0x7e1b5eb8400e8016, 0x7e699a3d400e8015, 0x7e6e3f13c00e8016, 0x7ea6ae6bc00e8016, 0x7ec20e3bc00e8016, 0x7faf5b35400e8015, 0x7fd7d602c00e8016, 0x7ff226a6c00e8016, 0x807da442c00e8017, 0x809c69b8c00e8016, 0x80bcf68b400e8017, 0x80da8dd6400e8017, 0x80e49535c00e8016, 0x80f18466c00e8017, 0x810af7bbc00e8017, 0x81635a00c00e8016, 0x821adc46400e8017, 0x82220d0e400e8016, 0x82307321400e8016]

private def rw33 : Array ℕ := #[0x8271bf0c400e8015, 0x827e4513400e8016, 0x82db76ea400e8016, 0x83026356c00e8015, 0x832bebf1400e8016, 0x8441bf5fc00e8017, 0x845f833a400e8016, 0x8523b264400e8017, 0x852d53b9400e8017, 0x854f0862c00e8017, 0x8558f5eb400e8016, 0x85604a42c00e8016, 0x85c74a19400e8016, 0x85d26e53400e8017, 0x8643a3d1c00e8016, 0x8658c897c00e8015, 0x876a52fac00e8017, 0x88891716c00e8015, 0x88d12bb9c00e8016, 0x88e60f5f400e8016, 0x88fa356d400e8016, 0x899c3c5d400e8015, 0x89d35640c00e8017, 0x8a26d908400e8017, 0x8a78befd400e8015, 0x8ad5c618c00e8015, 0x8af5bc19400e8017, 0x8b4b1c4cc00e8017, 0x8c23fc13400e8016, 0x8c4e04f9c00e8016, 0x8c8368c6c00e8017, 0x8cae1de6c00e8015]

private def rw34 : Array ℕ := #[0x8d536bf2c00e8016, 0x8d8d1d4b400e8016, 0x8da90dae400e8016, 0x8df7c3f5c00e8016, 0x8e66c505400e8016, 0x8e7ef140c00e8016, 0x8eff949c400e8016, 0x8f39f4bdc00e8017, 0x8fa8bacc400e8015, 0x8fe240b9c00e8017, 0x9003533ac00e8017, 0x900d0d15400e8016, 0x9018f422400e8015, 0x90396f3b400e8017, 0x9065451b400e8016, 0x90ccbea3400e8016, 0x90fd5e43c00e8016, 0x9169508ac00e8017, 0x916a9c27400e8016, 0x91dc4f81c00e8016, 0x92285331c00e8016, 0x9232e594c00e8015, 0x9278d55ec00e8016, 0x93610313400e8017, 0x94687d45400e8015, 0x94a7eb97400e8015, 0x94cd8b24c00e8017, 0x94fdfa50400e8017, 0x950912d9c00e8016, 0x951143f0400e8016, 0x956b04ba400e8016, 0x95938f86c00e8016]

private def rw35 : Array ℕ := #[0x9613a22fc00e8017, 0x96833ee6c00e8016, 0x972a23da400e8016, 0x97ede489c00e8016, 0x9831b5a1c00e8016, 0x98489eddc00e8017, 0x988ded33400e8016, 0x98e9c775400e8016, 0x99cb26b3c00e8016, 0x99ccbbefc00e8015, 0x99e35ec9c00e8016, 0x9a382316c00e8016, 0x9ae1c2ffc00e8016, 0x9b20fd06400e8017, 0x9b2b28b2400e8015, 0x9b352012c00e8017, 0x9b8a9e6bc00e8017, 0x9b9eaf03400e8016, 0x9c93c04ec00e8017, 0x9ccfab35400e8016, 0x9d0b56fc400e8017, 0x9d641d20c00e8017, 0x9d7ce63ec00e8016, 0x9d878911400e8016, 0x9d8bf2a3400e8017, 0x9d98f728400e8016, 0x9e0fb4dcc00e8017, 0x9e67fbbd400e8016, 0x9f0d2c66c00e8016, 0x9f356d7d400e8017, 0x9f42952a400e8016, 0xa019b1c4c00e8017]

private def rw36 : Array ℕ := #[0xa031bd30400e8016, 0xa092523a400e8017, 0xa0ff8717c00e8016, 0xa19691f5400e8016, 0xa286360dc00e8016, 0xa287c64ec00e8016, 0xa28dbed0400e8016, 0xa2a15e9cc00e8015, 0xa336f7ed400e8016, 0xa3a5f8fcc00e8015, 0xa3d9da8b400e8016, 0xa42a99d6c00e8016, 0xa4ccb09d400e8016, 0xa59ee416c00e8016, 0xa5c2b026c00e8016, 0xa5d09184400e8016, 0xa5ee1e50c00e8017, 0xa625165dc00e8015, 0xa72c733c400e8016, 0xa7b6d10fc00e8016, 0xa859912c400e8017, 0xa88b4f6f400e8015, 0xa88d60a8c00e8016, 0xa89e4aadc00e8017, 0xa9111b80400e8018, 0xa926eac0c00e8017, 0xa9e0654fc00e8016, 0xaa3f5b7a400e8016, 0xaa4c093fc00e8015, 0xab0da0a2400e8016, 0xab14245bc00e8016, 0xab3a4712c00e8017]

private def rw37 : Array ℕ := #[0xab7bcd31400e8016, 0xab808b4bc00e8016, 0xabdb15a2c00e8016, 0xac61753c400e8016, 0xacbb4b0c400e8016, 0xad423a62400e8016, 0xad611acac00e8017, 0xad842865400e8015, 0xae2cd516c00e8017, 0xae54de03c00e8017, 0xae965e3a400e8017, 0xaeff7c94400e8017, 0xaf0df23d400e8016, 0xb0041064400e8016, 0xb0063913c00e8017, 0xb014e201c00e8017, 0xb07bc63dc00e8015, 0xb0a8247e400e8017, 0xb0c5a99f400e8016, 0xb0ed722ec00e8016, 0xb0fa3e55c00e8015, 0xb10ace0fc00e8016, 0xb177a8a0c00e8016, 0xb1ac825ec00e8017, 0xb1e0ed3f400e8016, 0xb24b269b400e8016, 0xb2c24c7dc00e8015, 0xb3057690400e8016, 0xb30a6a08c00e8016, 0xb31fcfb6400e8016, 0xb32e9ca7400e8015, 0xb3765be6c00e8017]

private def rw38 : Array ℕ := #[0xb38d8274400e8016, 0xb3f3b166400e8015, 0xb40622e9c00e8016, 0xb4213ca5c00e8017, 0xb45bde2b400e8017, 0xb4a8f46d400e8017, 0xb5c369be400e8015, 0xb69f3eaac00e8015, 0xb76d5473400e8017, 0xb8c1ba0ac00e8015, 0xb9528484c00e8016, 0xb9ed6bd1c00e8017, 0xb9f48090400e8017, 0xba2bd088c00e8016, 0xba4921e6c00e8016, 0xba72a869c00e8017, 0xbaccbe79400e8017, 0xbc61c662400e8016, 0xbc74add1400e8017, 0xbcd332fc400e8016, 0xbd520e21c00e8016, 0xbd8a6f87c00e8017, 0xbd9a18cec00e8016, 0xbddcad77400e8016, 0xbe1b3367400e8017, 0xbf210a54c00e8016, 0xbf34a11b400e8016, 0xbfa87bebc00e8016, 0xbfb658d6c00e8016, 0xc012fa10400e8016, 0xc01be181c00e8016, 0xc05001ad400e8017]

private def rw39 : Array ℕ := #[0xc05deab6400e8016, 0xc08935bfc00e8016, 0xc0b9f054400e8017, 0xc0f4abf4400e8017, 0xc177e72dc00e8016, 0xc24da10e400e8016, 0xc296a243c00e8017, 0xc2e47b1cc00e8016, 0xc2ef3175400e8016, 0xc399944dc00e8016, 0xc41969a5400e8017, 0xc5919f75c00e8016, 0xc5936204400e8016, 0xc5be1634400e8016, 0xc5db30ba400e8016, 0xc6588f4a400e8016, 0xc6ad3e8cc00e8016, 0xc723e370c00e8017, 0xc744eee9c00e8016, 0xc77e84f4400e8016, 0xc8329cdac00e8016, 0xc8a5d878400e8015, 0xc9339aa7c00e8016, 0xc9ea021fc00e8017, 0xca2760bfc00e8016, 0xca5c2573400e8017, 0xca5e3aa7400e8016, 0xcae9ab5f400e8015, 0xcba28247400e8016, 0xcc2b507ec00e8016, 0xcc939c42c00e8016, 0xcc9edadf400e8016]

private def rw40 : Array ℕ := #[0xcd0f911e400e8016, 0xcda3d8f4c00e8016, 0xcddf2e63c00e8015, 0xcde334fec00e8017, 0xce16cd0d400e8016, 0xcea3219cc00e8018, 0xcee1efbcc00e8016, 0xcfa07bd3400e8015, 0xcfd50828c00e8017, 0xd0339e5c400e8016, 0xd0c6b6c3c00e8017, 0xd1189e37400e8016, 0xd1473a6c400e8017, 0xd18bcb96400e8016, 0xd1fa6b87400e8017, 0xd20bc51c400e8015, 0xd24aad5e400e8017, 0xd397f1ad400e8016, 0xd3a16564c00e8016, 0xd3c2b922c00e8015, 0xd3e87614400e8016, 0xd4b19811c00e8017, 0xd500cb1e400e8017, 0xd51264af400e8016, 0xd526c0bec00e8017, 0xd59d65e6400e8016, 0xd5d903c1400e8017, 0xd644452c400e8016, 0xd6c1970fc00e8017, 0xd6f001dfc00e8017, 0xd76666f4c00e8017, 0xd8d5aa99400e8016]

private def rw41 : Array ℕ := #[0xd93e6f3fc00e8017, 0xda59503b400e8015, 0xdbbb7f6c400e8017, 0xdbecf319c00e8016, 0xdc3eb738400e8017, 0xdc58f594400e8017, 0xdc80b318400e8016, 0xdcd1e604c00e8016, 0xddf04a44c00e8017, 0xde2570cac00e8016, 0xde5da9d9400e8017, 0xde9185ba400e8017, 0xdef6d0d4c00e8016, 0xdf8592c7400e8017, 0xdfc61108400e8016, 0xe0133497400e8016, 0xe045a276c00e8016, 0xe099398bc00e8016, 0xe0c8c3e8400e8015, 0xe19789a5c00e8016, 0xe25da6d8400e8016, 0xe291aecf400e8016, 0xe2e84806400e8016, 0xe34747ccc00e8017, 0xe44f9377c00e8016, 0xe5bdb1e9c00e8015, 0xe6087957400e8017, 0xe642b164c00e8017, 0xe655b7ffc00e8016, 0xe6c93e50c00e8015, 0xe75de415c00e8016, 0xe7644a29400e8015]

private def rw42 : Array ℕ := #[0xe7efcc1b400e8017, 0xe80db791c00e8015, 0xe956d5a9400e8016, 0xe9b21a3dc00e8016, 0xea32d47ac00e8016, 0xeac1dc4cc00e8015, 0xeb358d11400e8016, 0xeb8decd8c00e8017, 0xec2278ec400e8018, 0xec2ad552c00e8016, 0xecc311f5c00e8017, 0xed8b5ce9400e8016, 0xee0ff212c00e8017, 0xef0caf32400e8017, 0xef298b22c00e8016, 0xef82994d400e8016, 0xefa6a781400e8017, 0xefce562ac00e8015, 0xf0058ab7400e8017, 0xf0a8c882c00e8016, 0xf1387f86c00e8016, 0xf1acf3acc00e8016, 0xf1d302aac00e8016, 0xf20f9c21400e8016, 0xf376e0f3c00e8015, 0xf38f4f6cc00e8016, 0xf454a86bc00e8016, 0xf46c1d84c00e8017, 0xf60cc07bc00e8017, 0xf713af23400e8015, 0xf792c66e400e8017, 0xf7b2d30e400e8016]

private def rw43 : Array ℕ := #[0xf7def78ec00e8017, 0xfa6fd15dc00e8016, 0xfaa13f96c00e8016, 0xfaa82e0c400e8016, 0xfb059aab400e8016, 0xfb2c8215400e8016, 0xfb567af2400e8015, 0xfb7c50f6400e8017, 0xfb961759c00e8017, 0xfbf0e66bc00e8016, 0xfcbaa758c00e8017, 0xfcff4200c00e8016, 0xfd396905c00e8016, 0xfe045f4e400e8017, 0xff2bc2ef400e8016, 0x10070004e400e8017, 0x1009149eac00e8017, 0x100df450ac00e8016, 0x101165b32c00e8016, 0x1012962b1c00e8015, 0x1029d43d3c00e8015, 0x102a8d142400e8015, 0x103392f69c00e8017, 0x103601dd7400e8016, 0x103e97c64400e8016, 0x104300244c00e8017, 0x1044c63bf400e8017, 0x10495386cc00e8016, 0x104ca7653c00e8016, 0x1064a8651400e8017, 0x106e17f8bc00e8016, 0x10701b481c00e8015]

private def rw44 : Array ℕ := #[0x107286a0bc00e8016, 0x1074444f2400e8017, 0x1085ae0fac00e8016, 0x1090c7a2f400e8016, 0x10969feccc00e8017, 0x109ad2b37400e8018, 0x10af2e858c00e8016, 0x10afd90a5c00e8016, 0x10b85f3b9c00e8016, 0x10b94a810400e8016, 0x10bb014bfc00e8016, 0x10bd860dbc00e8017, 0x10c8fd4a0c00e8016, 0x10ccc4591400e8016, 0x10ce9f453c00e8016, 0x10d2e0380400e8017, 0x10d504898c00e8016, 0x10d6cca4d400e8017, 0x10d80dae4c00e8016, 0x10e89eabbc00e8016, 0x10edb1073400e8016, 0x10ee24a83400e8016, 0x10f831814400e8015, 0x1100647e0c00e8016, 0x11018a6ef400e8016, 0x1101b73e3400e8015, 0x11036c22e400e8016, 0x110bf49a5400e8015, 0x11103db4ec00e8017, 0x111317a81c00e8016, 0x1119c55bb400e8016, 0x112b9a9c8c00e8016]

private def rw45 : Array ℕ := #[0x112ff317b400e8017, 0x114b300f6400e8016, 0x114b31a02c00e8017, 0x114d6ebe2c00e8016, 0x114eaf219c00e8015, 0x1157d9b10c00e8016, 0x1161b8686c00e8015, 0x116380769400e8016, 0x116760c26400e8017, 0x116bc85e5c00e8017, 0x1171b5933400e8016, 0x117357791400e8017, 0x11786071a400e8016, 0x118bbf970c00e8016, 0x11926cd31c00e8016, 0x1199263e2400e8015, 0x11a835aafc00e8017, 0x11b2c1023c00e8017, 0x11de0764a400e8016, 0x11de3023bc00e8016, 0x11e68412a400e8016, 0x11e9b4ba2c00e8017, 0x11efa3de7c00e8015, 0x11f57a6a1400e8017, 0x11fa59ddbc00e8016, 0x120033e5d400e8017, 0x1202e3ffbc00e8017, 0x120387425400e8015, 0x1203e16fe400e8017, 0x1205987bd400e8016, 0x121022073c00e8016, 0x1228d7206400e8017]

private def rw46 : Array ℕ := #[0x122c94092400e8017, 0x1242bf292c00e8017, 0x1244c3618400e8017, 0x1248dfe8dc00e8016, 0x124bc10b3c00e8016, 0x1252b7578c00e8016, 0x1255d5038c00e8016, 0x125f2d8cd400e8015, 0x127013dd8c00e8016, 0x127619b9a400e8016, 0x1277fe1b5c00e8016, 0x127c1c094c00e8017, 0x1283b1f25c00e8016, 0x128b99943400e8016, 0x12980f1a2c00e8016, 0x129d98ab0c00e8017, 0x12a344f90c00e8017, 0x12a5ac772400e8016, 0x12a66b0b9400e8016, 0x12ae8ff78400e8017, 0x12aff1f75400e8016, 0x12b0f8ea8c00e8016, 0x12cd912f8c00e8017, 0x12de2ab82c00e8016, 0x12e4a70d5400e8016, 0x12f37575b400e8017, 0x12fde5cea400e8016, 0x131b03d1fc00e8015, 0x132427851c00e8016, 0x13288dd72c00e8016, 0x132e42700c00e8017, 0x132fd828bc00e8015]

private def rw47 : Array ℕ := #[0x1330bbdc2400e8016, 0x1337e8e51400e8017, 0x133a018cac00e8017, 0x133f62b69400e8016, 0x13427ef28400e8017, 0x13435b321c00e8017, 0x134e421de400e8016, 0x1357f0e95400e8015, 0x136bf18b0400e8017, 0x136f35393c00e8016, 0x13736029bc00e8016, 0x137876879400e8017, 0x1385448b6400e8016, 0x139068ef0400e8016, 0x139cbf606c00e8017, 0x139f470d4400e8015, 0x13a23b3f8400e8017, 0x13ab554f9c00e8016, 0x13b71444dc00e8016, 0x13b88c238400e8016, 0x13bb1b7a8c00e8016, 0x13ce9832ec00e8016, 0x13dfe83fe400e8017, 0x13e8102b1400e8016, 0x13e8f3d00c00e8016, 0x13f826616c00e8016, 0x14131f556400e8017, 0x1417cdd9b400e8016, 0x141c42348c00e8016, 0x141e581efc00e8017, 0x1420bdd13c00e8017, 0x14245f20fc00e8016]

private def rw48 : Array ℕ := #[0x14319bda4400e8015, 0x143260bc9c00e8016, 0x143e9d8eb400e8016, 0x143f2ce39c00e8015, 0x1443bd390c00e8017, 0x144acdfed400e8016, 0x144ff0beec00e8017, 0x145391cb2c00e8017, 0x1472c8b23400e8016, 0x1477e87f0c00e8016, 0x147a90ad2400e8016, 0x147e0c312400e8016, 0x1484267cc400e8016, 0x148ac2a9f400e8015, 0x148b55f61400e8017, 0x148b83d99c00e8016, 0x1494af8b1c00e8016, 0x149cfd0ccc00e8017, 0x14a4abe09c00e8017, 0x14a7dee87c00e8017, 0x14b89b7a2c00e8017, 0x14c45210c400e8016, 0x14c810e10400e8016, 0x14d49861a400e8017, 0x14daf6160400e8016, 0x14e1377e0c00e8017, 0x14eb81a9d400e8017, 0x14ef3c12bc00e8017, 0x14f9b2f24c00e8017, 0x151ddbcd2400e8016, 0x15226c382400e8016, 0x152301d9ec00e8015]

private def rw49 : Array ℕ := #[0x152588858400e8016, 0x15327bd86400e8015, 0x153e28ef9400e8016, 0x1540b9747c00e8015, 0x15457642ec00e8016, 0x15460ec9cc00e8017, 0x154c6e63cc00e8016, 0x155155955400e8018, 0x15541593fc00e8016, 0x156fefe6a400e8017, 0x1571ea2a6400e8015, 0x157255853400e8017, 0x15a0fb79d400e8016, 0x15a19690f400e8017, 0x15a792dbd400e8016, 0x15bd2f3db400e8016, 0x15ca4605d400e8016, 0x15d164387c00e8016, 0x15dda2748c00e8016, 0x15e425746c00e8017, 0x15eaccc66c00e8016, 0x15f323d6fc00e8016, 0x15f3f9d82400e8017, 0x160011845400e8017, 0x1606d6d03c00e8016, 0x1608da6b1400e8016, 0x160a7e820c00e8016, 0x16141e819c00e8017, 0x162322934400e8016, 0x163d52164400e8015, 0x163f8d68b400e8016, 0x16540b3e4c00e8016]

private def rw50 : Array ℕ := #[0x165911aad400e8016, 0x166057d55c00e8017, 0x166092cb1c00e8016, 0x1671287d6c00e8016, 0x16806bd5f400e8015, 0x169d68479c00e8017, 0x169f176ec400e8016, 0x16a0f5ef5400e8015, 0x16ace8302400e8015, 0x16adf549fc00e8016, 0x16c3f769c400e8017, 0x16d55aa04c00e8017, 0x16f3eeea1c00e8017, 0x16f614c7bc00e8017]

private def rAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then rw0 else (if j < 2 then rw1 else rw2)) else (if j < 4 then rw3 else (if j < 5 then rw4 else rw5))) else (if j < 9 then (if j < 7 then rw6 else (if j < 8 then rw7 else rw8)) else (if j < 10 then rw9 else (if j < 11 then rw10 else rw11)))) else (if j < 18 then (if j < 15 then (if j < 13 then rw12 else (if j < 14 then rw13 else rw14)) else (if j < 16 then rw15 else (if j < 17 then rw16 else rw17))) else (if j < 21 then (if j < 19 then rw18 else (if j < 20 then rw19 else rw20)) else (if j < 23 then (if j < 22 then rw21 else rw22) else (if j < 24 then rw23 else rw24))))) else (if j < 38 then (if j < 31 then (if j < 28 then (if j < 26 then rw25 else (if j < 27 then rw26 else rw27)) else (if j < 29 then rw28 else (if j < 30 then rw29 else rw30))) else (if j < 34 then (if j < 32 then rw31 else (if j < 33 then rw32 else rw33)) else (if j < 36 then (if j < 35 then rw34 else rw35) else (if j < 37 then rw36 else rw37)))) else (if j < 44 then (if j < 41 then (if j < 39 then rw38 else (if j < 40 then rw39 else rw40)) else (if j < 42 then rw41 else (if j < 43 then rw42 else rw43))) else (if j < 47 then (if j < 45 then rw44 else (if j < 46 then rw45 else rw46)) else (if j < 49 then (if j < 48 then rw47 else rw48) else (if j < 50 then rw49 else rw50)))))))[i%32]?.getD 0

private def rIx (b : ℕ) : ℕ := (if b < 6060440925 then (if b < 3800666625 then (if b < 2960377875 then (if b < 2608581915 then (if b < 2458871415 then (if b < 2399262411 then (if b < 2344190625 then (if b < 2318614935 then (if b < 2312578125 then (if b < 2306609487 then 0 else (if b < 2307196125 then 1 else 2)) else (if b < 2316439125 then 3 else (if b < 2318364477 then 4 else 5))) else (if b < 2334088185 then (if b < 2319978375 then 6 else (if b < 2328895569 then 7 else 8)) else (if b < 2337055875 then 9 else (if b < 2342393625 then 10 else 11)))) else (if b < 2376334125 then (if b < 2374681023 then (if b < 2359636125 then 12 else (if b < 2367528345 then 13 else 14)) else (if b < 2374937565 then 15 else (if b < 2375351979 then 16 else 17))) else (if b < 2381844465 then (if b < 2377265625 then 18 else (if b < 2381234625 then 19 else 20)) else (if b < 2389199085 then (if b < 2384698239 then 21 else 22) else (if b < 2390403015 then 23 else 24))))) else (if b < 2420954445 then (if b < 2409570735 then (if b < 2402783757 then (if b < 2400234375 then 25 else (if b < 2401351575 then 26 else 27)) else (if b < 2406541995 then 28 else (if b < 2408702751 then 29 else 30))) else (if b < 2415353625 then (if b < 2409916509 then 31 else (if b < 2415273861 then 32 else 33)) else (if b < 2416240827 then 34 else (if b < 2419051635 then 35 else 36)))) else (if b < 2441369385 then (if b < 2434979295 then (if b < 2424256695 then 37 else (if b < 2424777201 then 38 else 39)) else (if b < 2438086365 then 40 else (if b < 2439586149 then 41 else 42))) else (if b < 2451111663 then (if b < 2448469485 then 43 else (if b < 2451028125 then 44 else 45)) else (if b < 2456033265 then (if b < 2453182875 then 46 else 47) else (if b < 2458461375 then 48 else 49)))))) else (if b < 2538046875 then (if b < 2491771815 then (if b < 2464326375 then (if b < 2459707965 then (if b < 2458989225 then 50 else (if b < 2459254875 then 51 else 52)) else (if b < 2461916457 then 53 else (if b < 2462628285 then 54 else 55))) else (if b < 2480034375 then (if b < 2472126195 then 56 else (if b < 2479330425 then 57 else 58)) else (if b < 2482214625 then 59 else (if b < 2484443325 then 60 else 61)))) else (if b < 2501754255 then (if b < 2498203125 then (if b < 2495117625 then 62 else (if b < 2495390625 then 63 else 64)) else (if b < 2498746887 then 65 else (if b < 2500196985 then 66 else 67))) else (if b < 2524921875 then (if b < 2504935125 then 68 else (if b < 2521439745 then 69 else 70)) else (if b < 2527651035 then (if b < 2525383575 then 71 else 72) else (if b < 2528419509 then 73 else 74))))) else (if b < 2577975309 then (if b < 2565290871 then (if b < 2550058875 then (if b < 2540278125 then 75 else (if b < 2548284921 then 76 else 77)) else (if b < 2551562937 then 78 else (if b < 2559632625 then 79 else 80))) else (if b < 2573400375 then (if b < 2565568005 then 81 else (if b < 2566317897 then 82 else 83)) else (if b < 2575662705 then 84 else (if b < 2576960595 then 85 else 86)))) else (if b < 2584174131 then (if b < 2580703125 then (if b < 2578072185 then 87 else (if b < 2578442139 then 88 else 89)) else (if b < 2582971875 then 90 else (if b < 2583723285 then 91 else 92))) else (if b < 2588961375 then (if b < 2587008375 then 93 else (if b < 2587284315 then 94 else 95)) else (if b < 2596688523 then (if b < 2589808221 then 96 else 97) else (if b < 2602981095 then 98 else 99))))))) else (if b < 2760053751 then (if b < 2666594007 then (if b < 2632564935 then (if b < 2615802903 then (if b < 2612003625 then (if b < 2608686795 then 100 else (if b < 2610186579 then 101 else 102)) else (if b < 2614066455 then 103 else (if b < 2614822275 then 104 else 105))) else (if b < 2626348725 then (if b < 2619098625 then 106 else (if b < 2625110775 then 107 else 108)) else (if b < 2627889495 then 109 else (if b < 2632459095 then 110 else 111)))) else (if b < 2651816349 then (if b < 2635912125 then (if b < 2633785605 then 112 else (if b < 2635061625 then 113 else 114)) else (if b < 2646716625 then 115 else (if b < 2650093875 then 116 else 117))) else (if b < 2654055261 then (if b < 2652710175 then 118 else (if b < 2652890625 then 119 else 120)) else (if b < 2661379875 then (if b < 2660297445 then 121 else 122) else (if b < 2666211405 then 123 else 124))))) else (if b < 2717699985 then (if b < 2705772615 then (if b < 2676769875 then (if b < 2667278835 then 125 else (if b < 2672240625 then 126 else 127)) else (if b < 2681754075 then 128 else (if b < 2703645945 then 129 else 130))) else (if b < 2710045107 then (if b < 2708447625 then 131 else (if b < 2709463365 then 132 else 133)) else (if b < 2713262643 then 134 else (if b < 2714765625 then 135 else 136)))) else (if b < 2741792625 then (if b < 2724920055 then (if b < 2723449113 then 137 else (if b < 2723547645 then 138 else 139)) else (if b < 2739384375 then 140 else (if b < 2740695375 then 141 else 142))) else (if b < 2748282075 then (if b < 2745780687 then 143 else (if b < 2747692125 then 144 else 145)) else (if b < 2754247125 then (if b < 2751247785 then 146 else 147) else (if b < 2757665625 then 148 else 149)))))) else (if b < 2858453955 then (if b < 2802252375 then (if b < 2786720937 then (if b < 2763164547 then (if b < 2761975125 then 150 else (if b < 2762782425 then 151 else 152)) else (if b < 2764403235 then 153 else (if b < 2769321555 then 154 else 155))) else (if b < 2799397965 then (if b < 2796078285 then 156 else (if b < 2796868305 then 157 else 158)) else (if b < 2799633375 then 159 else (if b < 2801044125 then 160 else 161)))) else (if b < 2819189373 then (if b < 2816964675 then (if b < 2806441209 then 162 else (if b < 2812479813 then 163 else 164)) else (if b < 2818079715 then 165 else (if b < 2818279737 then 166 else 167))) else (if b < 2839134375 then (if b < 2835415125 then 168 else (if b < 2836640625 then 169 else 170)) else (if b < 2843264025 then (if b < 2840455863 then 171 else 172) else (if b < 2843874495 then 173 else 174))))) else (if b < 2906899275 then (if b < 2888506635 then (if b < 2866665375 then (if b < 2860765875 then 175 else (if b < 2861483625 then 176 else 177)) else (if b < 2867089797 then 178 else (if b < 2875738635 then 179 else 180))) else (if b < 2898784875 then (if b < 2891670705 then 181 else (if b < 2898055875 then 182 else 183)) else (if b < 2905546875 then (if b < 2901740625 then 184 else 185) else (if b < 2906392125 then 186 else 187)))) else (if b < 2937052965 then (if b < 2915798067 then (if b < 2906927595 then 188 else (if b < 2913182415 then 189 else 190)) else (if b < 2933526375 then 191 else (if b < 2934156225 then 192 else 193))) else (if b < 2951791227 then (if b < 2943642735 then 194 else (if b < 2945068875 then 195 else 196)) else (if b < 2954801025 then (if b < 2952421875 then 197 else 198) else (if b < 2959537581 then 199 else 200)))))))) else (if b < 3365215875 then (if b < 3116738625 then (if b < 3033817875 then (if b < 3002146875 then (if b < 2981596527 then (if b < 2976528555 then (if b < 2961869625 then 201 else (if b < 2963794743 then 202 else 203)) else (if b < 2978809911 then 204 else (if b < 2981076345 then 205 else 206))) else (if b < 2991608235 then (if b < 2983672125 then 207 else (if b < 2986621875 then 208 else 209)) else (if b < 2999612175 then 210 else (if b < 3001818435 then 211 else 212)))) else (if b < 3017102625 then (if b < 3010132125 then (if b < 3009879015 then 213 else (if b < 3010127967 then 214 else 215)) else (if b < 3014510499 then 216 else (if b < 3017002989 then 217 else 218))) else (if b < 3025020375 then (if b < 3019965795 then 219 else (if b < 3024140625 then 220 else 221)) else (if b < 3027843819 then (if b < 3026554245 then 222 else 223) else (if b < 3031153125 then 224 else 225))))) else (if b < 3063130125 then (if b < 3050809125 then (if b < 3042823875 then (if b < 3037429395 then 226 else (if b < 3038230701 then 227 else 228)) else (if b < 3043965015 then 229 else (if b < 3049921875 then 230 else 231))) else (if b < 3057043275 then (if b < 3053491155 then 232 else (if b < 3056484375 then 233 else 234)) else (if b < 3058563585 then 235 else (if b < 3059788095 then 236 else 237)))) else (if b < 3095998605 then (if b < 3086913375 then (if b < 3082096875 then 238 else (if b < 3083531451 then 239 else 240)) else (if b < 3089351265 then 241 else (if b < 3089627145 then 242 else 243))) else (if b < 3113001801 then (if b < 3105352107 then 244 else (if b < 3112655715 then 245 else 246)) else (if b < 3114719685 then (if b < 3114570459 then 247 else 248) else (if b < 3115168875 then 249 else 250)))))) else (if b < 3260007465 then (if b < 3163375215 then (if b < 3136610763 then (if b < 3131825697 then (if b < 3124337265 then 251 else (if b < 3125911635 then 252 else 253)) else (if b < 3134005875 then 254 else (if b < 3135234375 then 255 else 256))) else (if b < 3150858711 then (if b < 3143359791 then 257 else (if b < 3147016455 then 258 else 259)) else (if b < 3150977115 then 260 else (if b < 3151321875 then 261 else 262)))) else (if b < 3218621679 then (if b < 3169784079 then (if b < 3164396235 then 263 else (if b < 3166502625 then 264 else 265)) else (if b < 3192559965 then 266 else (if b < 3208008375 then 267 else 268))) else (if b < 3242201325 then (if b < 3221670375 then 269 else (if b < 3235357125 then 270 else 271)) else (if b < 3251474655 then (if b < 3243714903 then 272 else 273) else (if b < 3258470835 then 274 else 275))))) else (if b < 3316096875 then (if b < 3279465189 then (if b < 3267723459 then (if b < 3266730285 then 276 else (if b < 3267022005 then 277 else 278)) else (if b < 3271607625 then 279 else (if b < 3272834565 then 280 else 281))) else (if b < 3295690125 then (if b < 3280580919 then 282 else (if b < 3289732875 then 283 else 284)) else (if b < 3305389815 then (if b < 3298587435 then 285 else 286) else (if b < 3308657625 then 287 else 288)))) else (if b < 3325856625 then (if b < 3318046875 then (if b < 3316209897 then 289 else (if b < 3317683875 then 290 else 291)) else (if b < 3319591275 then 292 else (if b < 3322868535 then 293 else 294))) else (if b < 3341878155 then (if b < 3326708385 then 295 else (if b < 3334692375 then 296 else 297)) else (if b < 3355340625 then (if b < 3353006475 then 298 else 299) else (if b < 3364260669 then 300 else 301))))))) else (if b < 3550078125 then (if b < 3439561125 then (if b < 3389029875 then (if b < 3378715065 then (if b < 3373399029 then (if b < 3369158793 then 302 else (if b < 3371198481 then 303 else 304)) else (if b < 3374765625 then 305 else (if b < 3375747375 then 306 else 307))) else (if b < 3384726345 then (if b < 3379921875 then 308 else (if b < 3380905125 then 309 else 310)) else (if b < 3385564875 then 311 else (if b < 3385682685 then 312 else 313)))) else (if b < 3419763165 then (if b < 3411359655 then (if b < 3395669607 then 314 else (if b < 3400066215 then 315 else 316)) else (if b < 3413320911 then 317 else (if b < 3416695425 then 318 else 319))) else (if b < 3432344625 then (if b < 3424975125 then 320 else (if b < 3428848395 then 321 else 322)) else (if b < 3433081575 then (if b < 3432482625 then 323 else 324) else (if b < 3433828125 then 325 else 326))))) else (if b < 3494185695 then (if b < 3471668277 then (if b < 3443591151 then (if b < 3442584915 then 327 else (if b < 3442956825 then 328 else 329)) else (if b < 3447679599 then 330 else (if b < 3451565403 then 331 else 332))) else (if b < 3488480541 then (if b < 3478850505 then 333 else (if b < 3479237307 then 334 else 335)) else (if b < 3491906355 then 336 else (if b < 3492037575 then 337 else 338)))) else (if b < 3522065625 then (if b < 3502834335 then (if b < 3500275779 then 339 else (if b < 3500443485 then 340 else 341)) else (if b < 3506909175 then 342 else (if b < 3520411713 then 343 else 344))) else (if b < 3541816125 then (if b < 3530015643 then 345 else (if b < 3536678145 then 346 else 347)) else (if b < 3547603605 then (if b < 3546571875 then 348 else 349) else (if b < 3548112687 then 350 else 351)))))) else (if b < 3656410065 then (if b < 3607744833 then (if b < 3565083375 then (if b < 3557423961 then (if b < 3551873325 then 352 else (if b < 3552911505 then 353 else 354)) else (if b < 3557428875 then 355 else (if b < 3562326999 then 356 else 357))) else (if b < 3582926919 then (if b < 3568155255 then 358 else (if b < 3573984375 then 359 else 360)) else (if b < 3590636283 then 361 else (if b < 3599225955 then 362 else 363)))) else (if b < 3622589355 then (if b < 3615987375 then (if b < 3609301059 then 364 else (if b < 3613645035 then 365 else 366)) else (if b < 3617212599 then 367 else (if b < 3621420495 then 368 else 369))) else (if b < 3646710375 then (if b < 3643537755 then 370 else (if b < 3644173533 then 371 else 372)) else (if b < 3652014681 then (if b < 3651377535 then 373 else 374) else (if b < 3652161513 then 375 else 376))))) else (if b < 3724416423 then (if b < 3680089875 then (if b < 3675155085 then (if b < 3669290625 then 377 else (if b < 3670358055 then 378 else 379)) else (if b < 3676888215 then 380 else (if b < 3679050375 then 381 else 382))) else (if b < 3709453125 then (if b < 3687299847 then 383 else (if b < 3694259205 then 384 else 385)) else (if b < 3719201265 then (if b < 3717133875 then 386 else 387) else (if b < 3722276415 then 388 else 389)))) else (if b < 3739741005 then (if b < 3732695967 then (if b < 3728363925 then 390 else (if b < 3730959375 then 391 else 392)) else (if b < 3734190369 then 393 else (if b < 3737188455 then 394 else 395))) else (if b < 3771796875 then (if b < 3741940125 then 396 else (if b < 3746108457 then 397 else 398)) else (if b < 3772894125 then (if b < 3772486575 then 399 else 400) else (if b < 3776210955 then 401 else 402))))))))) else (if b < 4787136165 then (if b < 4235620125 then (if b < 4038779745 then (if b < 3922468875 then (if b < 3851746899 then (if b < 3831692475 then (if b < 3809546235 then (if b < 3804356985 then 403 else (if b < 3804829875 then 404 else 405)) else (if b < 3814888077 then 406 else (if b < 3825433755 then 407 else 408))) else (if b < 3847594905 then (if b < 3837107043 then 409 else (if b < 3844215375 then 410 else 411)) else (if b < 3849806961 then 412 else (if b < 3851615625 then 413 else 414)))) else (if b < 3879003843 then (if b < 3864543375 then (if b < 3859480845 then 415 else (if b < 3859590735 then 416 else 417)) else (if b < 3868725861 then 418 else (if b < 3870164529 then 419 else 420))) else (if b < 3905266365 then (if b < 3896770515 then 421 else (if b < 3897196875 then 422 else 423)) else (if b < 3919486725 then (if b < 3912202125 then 424 else 425) else (if b < 3921328125 then 426 else 427))))) else (if b < 3975944427 then (if b < 3951482535 then (if b < 3936326625 then (if b < 3926602251 then 428 else (if b < 3934857927 then 429 else 430)) else (if b < 3945311601 then 431 else (if b < 3949492365 then 432 else 433))) else (if b < 3966127659 then (if b < 3959488071 then 434 else (if b < 3964540437 then 435 else 436)) else (if b < 3967734375 then 437 else (if b < 3969740775 then 438 else 439)))) else (if b < 4004447733 then (if b < 3996617625 then (if b < 3980569635 then 440 else (if b < 3994453125 then 441 else 442)) else (if b < 4001261355 then 443 else (if b < 4002430887 then 444 else 445))) else (if b < 4007235375 then (if b < 4005217125 then 446 else (if b < 4006077075 then 447 else 448)) else (if b < 4030434375 then (if b < 4013064081 then 449 else 450) else (if b < 4036732875 then 451 else 452)))))) else (if b < 4119024231 then (if b < 4069698633 then (if b < 4058298825 then (if b < 4047469965 then (if b < 4039920885 then 453 else (if b < 4045952625 then 454 else 455)) else (if b < 4051096875 then 456 else (if b < 4051837647 then 457 else 458))) else (if b < 4064935875 then (if b < 4058902575 then 459 else (if b < 4061283765 then 460 else 461)) else (if b < 4065298875 then 462 else (if b < 4068948975 then 463 else 464)))) else (if b < 4098315375 then (if b < 4078455381 then (if b < 4073682375 then 465 else (if b < 4075735125 then 466 else 467)) else (if b < 4080586965 then 468 else (if b < 4098119025 then 469 else 470))) else (if b < 4102164885 then (if b < 4099921875 then 471 else (if b < 4100971875 then 472 else 473)) else (if b < 4107818715 then (if b < 4102880691 then 474 else 475) else (if b < 4110547419 then 476 else 477))))) else (if b < 4178361915 then (if b < 4144234875 then (if b < 4125174075 then (if b < 4120353699 then 478 else (if b < 4121099829 then 479 else 480)) else (if b < 4138509375 then 481 else (if b < 4140811125 then 482 else 483))) else (if b < 4161985815 then (if b < 4144529025 then 484 else (if b < 4150711215 then 485 else 486)) else (if b < 4173506883 then (if b < 4166994975 then 487 else 488) else (if b < 4176857685 then 489 else 490)))) else (if b < 4201358733 then (if b < 4190814705 then (if b < 4179710535 then 491 else (if b < 4182168375 then 492 else 493)) else (if b < 4191403125 then 494 else (if b < 4195546875 then 495 else 496))) else (if b < 4211708319 then (if b < 4204815615 then 497 else (if b < 4206246165 then 498 else 499)) else (if b < 4227044535 then (if b < 4213830621 then 500 else 501) else (if b < 4229174565 then 502 else 503))))))) else (if b < 4538591541 then (if b < 4362172815 then (if b < 4279996875 then (if b < 4263553125 then (if b < 4247803875 then (if b < 4237175943 then 504 else (if b < 4237315875 then 505 else 506)) else (if b < 4251928395 then 507 else (if b < 4257728145 then 508 else 509))) else (if b < 4270671405 then (if b < 4267265625 then 510 else (if b < 4270036155 then 511 else 512)) else (if b < 4271878065 then 513 else (if b < 4274887617 then 514 else 515)))) else (if b < 4336582173 then (if b < 4309748625 then (if b < 4283227095 then 516 else (if b < 4304746875 then 517 else 518)) else (if b < 4325478003 then 519 else (if b < 4326706125 then 520 else 521))) else (if b < 4340246625 then (if b < 4337227323 then 522 else (if b < 4338984375 then 523 else 524)) else (if b < 4349197125 then (if b < 4347962619 then 525 else 526) else (if b < 4357718001 then 527 else 528))))) else (if b < 4426180605 then (if b < 4399053945 then (if b < 4382181375 then (if b < 4365070479 then 529 else (if b < 4377247875 then 530 else 531)) else (if b < 4387753125 then 532 else (if b < 4397782389 then 533 else 534))) else (if b < 4411367961 then (if b < 4399423875 then 535 else (if b < 4405823037 then 536 else 537)) else (if b < 4413962025 then 538 else (if b < 4421183625 then 539 else 540)))) else (if b < 4499688375 then (if b < 4473305109 then (if b < 4449827151 then 541 else (if b < 4467986325 then 542 else 543)) else (if b < 4488631125 then 544 else (if b < 4490390625 then 545 else 546))) else (if b < 4515205695 then (if b < 4502191005 then 547 else (if b < 4504430007 then 548 else 549)) else (if b < 4534762869 then (if b < 4523897625 then 550 else 551) else (if b < 4536420525 then 552 else 553)))))) else (if b < 4650286641 then (if b < 4580470125 then (if b < 4561204635 then (if b < 4552064517 then (if b < 4540220685 then 554 else (if b < 4543163625 then 555 else 556)) else (if b < 4552939125 then 557 else (if b < 4559878125 then 558 else 559))) else (if b < 4565859375 then (if b < 4561859169 then 560 else (if b < 4564010451 then 561 else 562)) else (if b < 4566694275 then 563 else (if b < 4573830807 then 564 else 565)))) else (if b < 4618022409 then (if b < 4594613625 then (if b < 4580629515 then 566 else (if b < 4582265625 then 567 else 568)) else (if b < 4596928875 then 569 else (if b < 4603615317 then 570 else 571))) else (if b < 4627965375 then (if b < 4623394545 then 572 else (if b < 4624886805 then 573 else 574)) else (if b < 4634454825 then (if b < 4632120675 then 575 else 576) else (if b < 4647427785 then 577 else 578))))) else (if b < 4705319619 then (if b < 4679394993 then (if b < 4655681625 then (if b < 4651631205 then 579 else (if b < 4653523875 then 580 else 581)) else (if b < 4656615075 then 582 else (if b < 4660292637 then 583 else 584))) else (if b < 4689140625 then (if b < 4685365971 then 585 else (if b < 4688627625 then 586 else 587)) else (if b < 4694941125 then (if b < 4694209065 then 588 else 589) else (if b < 4695636231 then 590 else 591)))) else (if b < 4730201091 then (if b < 4719031785 then (if b < 4713515625 then 592 else (if b < 4717659375 then 593 else 594)) else (if b < 4725535815 then 595 else (if b < 4727427705 then 596 else 597))) else (if b < 4773103335 then (if b < 4744641825 then 598 else (if b < 4746805245 then 599 else 600)) else (if b < 4775903517 then (if b < 4774878315 then 601 else 602) else (if b < 4781580375 then 603 else 604)))))))) else (if b < 5323631313 then (if b < 5062624875 then (if b < 4893685875 then (if b < 4849453125 then (if b < 4803046875 then (if b < 4794128625 then (if b < 4791868875 then 605 else (if b < 4792897725 then 606 else 607)) else (if b < 4799180529 then 608 else (if b < 4799698995 then 609 else 610))) else (if b < 4806314205 then (if b < 4804444125 then 611 else (if b < 4804956585 then 612 else 613)) else (if b < 4811065875 then 614 else (if b < 4816777875 then 615 else 616)))) else (if b < 4869508917 then (if b < 4857919677 then (if b < 4850863875 then 617 else (if b < 4851710325 then 618 else 619)) else (if b < 4859487633 then 620 else (if b < 4867592235 then 621 else 622))) else (if b < 4878946875 then (if b < 4870390707 then 623 else (if b < 4875205725 then 624 else 625)) else (if b < 4889049165 then (if b < 4880366205 then 626 else 627) else (if b < 4890430545 then 628 else 629))))) else (if b < 4986187227 then (if b < 4952781015 then (if b < 4949751807 then (if b < 4933784625 then 630 else (if b < 4946907735 then 631 else 632)) else (if b < 4951340625 then 633 else (if b < 4952246013 then 634 else 635))) else (if b < 4972622655 then (if b < 4960880925 then 636 else (if b < 4968698625 then 637 else 638)) else (if b < 4974076107 then 639 else (if b < 4984872165 then 640 else 641)))) else (if b < 5031860535 then (if b < 5016705375 then (if b < 4998115395 then 642 else (if b < 5013215493 then 643 else 644)) else (if b < 5018671875 then 645 else (if b < 5027050875 then 646 else 647))) else (if b < 5056120875 then (if b < 5038916337 then 648 else (if b < 5044257075 then 649 else 650)) else (if b < 5057834067 then (if b < 5056196145 then 651 else 652) else (if b < 5058017055 then 653 else 654)))))) else (if b < 5203408875 then (if b < 5125051659 then (if b < 5100952857 then (if b < 5073091485 then (if b < 5070536415 then 655 else (if b < 5072543487 then 656 else 657)) else (if b < 5074364295 then 658 else (if b < 5090039955 then 659 else 660))) else (if b < 5103952425 then (if b < 5101197255 then 661 else (if b < 5103747225 then 662 else 663)) else (if b < 5111928549 then 664 else (if b < 5119527105 then 665 else 666)))) else (if b < 5164720785 then (if b < 5141276595 then (if b < 5127329625 then 667 else (if b < 5138508375 then 668 else 669)) else (if b < 5145583443 then 670 else (if b < 5158719657 then 671 else 672))) else (if b < 5184959115 then (if b < 5167323315 then 673 else (if b < 5178941625 then 674 else 675)) else (if b < 5197379187 then (if b < 5191199475 then 676 else 677) else (if b < 5199311943 then 678 else 679))))) else (if b < 5256237987 then (if b < 5221650555 then (if b < 5211009375 then (if b < 5206881771 then 680 else (if b < 5208562359 then 681 else 682)) else (if b < 5211186981 then 683 else (if b < 5215546875 then 684 else 685))) else (if b < 5238716175 then (if b < 5223515625 then 686 else (if b < 5237591625 then 687 else 688)) else (if b < 5252382135 then (if b < 5240230875 then 689 else 690) else (if b < 5254169085 then 691 else 692)))) else (if b < 5286695337 then (if b < 5272678125 then (if b < 5268046875 then 693 else (if b < 5269010175 then 694 else 695)) else (if b < 5274211995 then 696 else (if b < 5280347475 then 697 else 698))) else (if b < 5314183875 then (if b < 5290861125 then 699 else (if b < 5299499205 then 700 else 701)) else (if b < 5320933275 then (if b < 5315685375 then 702 else 703) else (if b < 5323417281 then 704 else 705))))))) else (if b < 5602273875 then (if b < 5454526935 then (if b < 5377073625 then (if b < 5342961195 then (if b < 5330390625 then (if b < 5325618375 then 706 else (if b < 5326099779 then 707 else 708)) else (if b < 5333364729 then 709 else (if b < 5340657465 then 710 else 711))) else (if b < 5362809375 then (if b < 5355607257 then 712 else (if b < 5356954449 then 713 else 714)) else (if b < 5370245595 then 715 else (if b < 5371012647 then 716 else 717)))) else (if b < 5411896875 then (if b < 5397585375 then (if b < 5388190335 then 718 else (if b < 5388946875 then 719 else 720)) else (if b < 5403273183 then 721 else (if b < 5405024625 then 722 else 723))) else (if b < 5417782227 then (if b < 5413471245 then 724 else (if b < 5415053553 then 725 else 726)) else (if b < 5442596835 then (if b < 5432734125 then 727 else 728) else (if b < 5452940625 then 729 else 730))))) else (if b < 5515805295 then (if b < 5481897993 then (if b < 5464011735 then (if b < 5455478721 then 731 else (if b < 5462044665 then 732 else 733)) else (if b < 5469413625 then 734 else (if b < 5476297125 then 735 else 736))) else (if b < 5499619125 then (if b < 5495865375 then 737 else (if b < 5497844625 then 738 else 739)) else (if b < 5505414453 then 740 else (if b < 5507006265 then 741 else 742)))) else (if b < 5557637085 then (if b < 5544513975 then (if b < 5532652125 then 743 else (if b < 5541105375 then 744 else 745)) else (if b < 5546953125 then 746 else (if b < 5555843865 then 747 else 748))) else (if b < 5588344125 then (if b < 5560832277 then 749 else (if b < 5574805665 then 750 else 751)) else (if b < 5595264675 then (if b < 5591018565 then 752 else 753) else (if b < 5596740765 then 754 else 755)))))) else (if b < 5855035725 then (if b < 5738880213 then (if b < 5676328125 then (if b < 5653077885 then (if b < 5607303975 then 756 else (if b < 5630921985 then 757 else 758)) else (if b < 5666777025 then 759 else (if b < 5671758807 then 760 else 761))) else (if b < 5704379835 then (if b < 5682463605 then 762 else (if b < 5695913223 then 763 else 764)) else (if b < 5733839475 then 765 else (if b < 5737366635 then 766 else 767)))) else (if b < 5791410009 then (if b < 5777967195 then (if b < 5767705515 then 768 else (if b < 5772334995 then 769 else 770)) else (if b < 5784479415 then 771 else (if b < 5790399615 then 772 else 773))) else (if b < 5847997365 then (if b < 5826780141 then 774 else (if b < 5830836375 then 775 else 776)) else (if b < 5852654379 then (if b < 5851584375 then 777 else 778) else (if b < 5853778875 then 779 else 780))))) else (if b < 5963934795 then (if b < 5899858965 then (if b < 5873123025 then (if b < 5868013437 then 781 else (if b < 5870390625 then 782 else 783)) else (if b < 5880114513 then 784 else (if b < 5888744631 then 785 else 786))) else (if b < 5924709219 then (if b < 5902831935 then 787 else (if b < 5915866125 then 788 else 789)) else (if b < 5952699753 then (if b < 5946925425 then 790 else 791) else (if b < 5960819403 then 792 else 793)))) else (if b < 5995471755 then (if b < 5979585885 then (if b < 5964822045 then 794 else (if b < 5975264295 then 795 else 796)) else (if b < 5985876375 then 797 else (if b < 5991804819 then 798 else 799))) else (if b < 6048590625 then (if b < 6035411655 then 800 else (if b < 6040909875 then 801 else 802)) else (if b < 6057388575 then (if b < 6050350215 then 803 else 804) else (if b < 6060234375 then 805 else 806)))))))))) else (if b < 11996312055 then (if b < 7948312515 then (if b < 6792394455 then (if b < 6488236755 then (if b < 6287477625 then (if b < 6154889355 then (if b < 6114806775 then (if b < 6092621535 then (if b < 6083413875 then 807 else (if b < 6085377375 then 808 else 809)) else (if b < 6106836645 then 810 else (if b < 6108807705 then 811 else 812))) else (if b < 6140447379 then (if b < 6125896875 then 813 else (if b < 6131953125 then 814 else 815)) else (if b < 6142651515 then 816 else (if b < 6144649875 then 817 else 818)))) else (if b < 6176590875 then (if b < 6163828125 then (if b < 6158675523 then 819 else (if b < 6162297075 then 820 else 821)) else (if b < 6164723565 then 822 else (if b < 6171041565 then 823 else 824))) else (if b < 6228420723 then (if b < 6178220325 then 825 else (if b < 6193000125 then 826 else 827)) else (if b < 6280399125 then (if b < 6267421875 then 828 else 829) else (if b < 6282734625 then 830 else 831))))) else (if b < 6366020661 then (if b < 6341299965 then (if b < 6303067407 then (if b < 6288598701 then 832 else (if b < 6291564279 then 833 else 834)) else (if b < 6330946167 then 835 else (if b < 6337865625 then 836 else 837))) else (if b < 6354714597 then (if b < 6343437375 then 838 else (if b < 6350988735 then 839 else 840)) else (if b < 6356518875 then 841 else (if b < 6366009375 then 842 else 843)))) else (if b < 6378275475 then (if b < 6375483345 then (if b < 6367861305 then 844 else (if b < 6375269025 then 845 else 846)) else (if b < 6375722925 then 847 else (if b < 6377109375 then 848 else 849))) else (if b < 6427528107 then (if b < 6385686489 then 850 else (if b < 6395878125 then 851 else 852)) else (if b < 6459552645 then (if b < 6446259105 then 853 else 854) else (if b < 6476713635 then 855 else 856)))))) else (if b < 6635707155 then (if b < 6555743337 then (if b < 6514921875 then (if b < 6509089125 then (if b < 6500562255 then 857 else (if b < 6500823615 then 858 else 859)) else (if b < 6511640625 then 860 else (if b < 6512283687 then 861 else 862))) else (if b < 6522546195 then (if b < 6519261105 then 863 else (if b < 6520660839 then 864 else 865)) else (if b < 6535997055 then 866 else (if b < 6551015625 then 867 else 868)))) else (if b < 6606644499 then (if b < 6580125315 then (if b < 6558367959 then 869 else (if b < 6565997295 then 870 else 871)) else (if b < 6586490625 then 872 else (if b < 6600128535 then 873 else 874))) else (if b < 6616464855 then (if b < 6611948805 then 875 else (if b < 6614329995 then 876 else 877)) else (if b < 6622290675 then (if b < 6620869125 then 878 else 879) else (if b < 6627730347 then 880 else 881))))) else (if b < 6710056815 then (if b < 6676795125 then (if b < 6666376005 then (if b < 6640008375 then 882 else (if b < 6652790625 then 883 else 884)) else (if b < 6666565815 then 885 else (if b < 6674399325 then 886 else 887))) else (if b < 6696723033 then (if b < 6684829641 then 888 else (if b < 6690097125 then 889 else 890)) else (if b < 6700097547 then 891 else (if b < 6705703125 then 892 else 893)))) else (if b < 6746018013 then (if b < 6730785435 then (if b < 6725495205 then 894 else (if b < 6726939219 then 895 else 896)) else (if b < 6731533809 then 897 else (if b < 6736219875 then 898 else 899))) else (if b < 6772462125 then (if b < 6764837625 then 900 else (if b < 6768075105 then 901 else 902)) else (if b < 6782312979 then (if b < 6773203125 then 903 else 904) else (if b < 6790475835 then 905 else 906))))))) else (if b < 7186806627 then (if b < 7008026025 then (if b < 6895040625 then (if b < 6832512687 then (if b < 6811196931 then (if b < 6798537915 then 907 else (if b < 6801304125 then 908 else 909)) else (if b < 6814629129 then 910 else (if b < 6822314625 then 911 else 912))) else (if b < 6844393647 then (if b < 6840634125 then 913 else (if b < 6841209375 then 914 else 915)) else (if b < 6847842573 then 916 else (if b < 6873541983 then 917 else 918)))) else (if b < 6942992355 then (if b < 6930114345 then (if b < 6903248625 then 919 else (if b < 6906552345 then 920 else 921)) else (if b < 6939752625 then 922 else (if b < 6940963575 then 923 else 924))) else (if b < 6983936685 then (if b < 6945233295 then 925 else (if b < 6972560595 then 926 else 927)) else (if b < 6991084485 then (if b < 6987563415 then 928 else 929) else (if b < 7004765625 then 930 else 931))))) else (if b < 7104344625 then (if b < 7023631923 then (if b < 7021252875 then (if b < 7014186927 then 932 else (if b < 7014944685 then 933 else 934)) else (if b < 7021879875 then 935 else (if b < 7022628855 then 936 else 937))) else (if b < 7066112625 then (if b < 7044604749 then 938 else (if b < 7064728125 then 939 else 940)) else (if b < 7087335255 then 941 else (if b < 7087674825 then 942 else 943)))) else (if b < 7152310125 then (if b < 7132842915 then (if b < 7106164065 then 944 else (if b < 7128660825 then 945 else 946)) else (if b < 7147552335 then 947 else (if b < 7148334375 then 948 else 949))) else (if b < 7162339275 then (if b < 7158223875 then 950 else (if b < 7161311625 then 951 else 952)) else (if b < 7177009125 then (if b < 7168635837 then 953 else 954) else (if b < 7186134375 then 955 else 956)))))) else (if b < 7394872485 then (if b < 7307593293 then (if b < 7267679265 then (if b < 7189489125 then (if b < 7186900875 then 957 else (if b < 7187448411 then 958 else 959)) else (if b < 7210938735 then 960 else (if b < 7226589825 then 961 else 962))) else (if b < 7290338055 then (if b < 7271857593 then 963 else (if b < 7285856175 then 964 else 965)) else (if b < 7303100805 then 966 else (if b < 7306024635 then 967 else 968)))) else (if b < 7321978125 then (if b < 7312680375 then (if b < 7310310777 then 969 else (if b < 7310320875 then 970 else 971)) else (if b < 7316071125 then 972 else (if b < 7317537975 then 973 else 974))) else (if b < 7345056537 then (if b < 7327007259 then 975 else (if b < 7332628275 then 976 else 977)) else (if b < 7356603375 then (if b < 7355836719 then 978 else 979) else (if b < 7394073687 then 980 else 981))))) else (if b < 7611157125 then (if b < 7523478963 then (if b < 7462560105 then (if b < 7438260375 then 982 else (if b < 7439289165 then 983 else 984)) else (if b < 7496789625 then 985 else (if b < 7516729935 then 986 else 987))) else (if b < 7567034475 then (if b < 7549166625 then 988 else (if b < 7560700875 then 989 else 990)) else (if b < 7572061035 then (if b < 7569222375 then 991 else 992) else (if b < 7599004875 then 993 else 994)))) else (if b < 7762319565 then (if b < 7715200185 then (if b < 7628806185 then 995 else (if b < 7694733375 then 996 else 997)) else (if b < 7719087915 then 998 else (if b < 7724091375 then 999 else 1000))) else (if b < 7817184375 then (if b < 7769078625 then 1001 else (if b < 7778181411 then 1002 else 1003)) else (if b < 7911996435 then (if b < 7899651375 then 1004 else 1005) else (if b < 7941331125 then 1006 else 1007)))))))) else (if b < 9811236435 then (if b < 8781683625 then (if b < 8360563365 then (if b < 8148684375 then (if b < 8061561585 then (if b < 8027375265 then (if b < 7960987125 then 1008 else (if b < 7988440845 then 1009 else 1010)) else (if b < 8032698135 then 1011 else (if b < 8049596373 then 1012 else 1013))) else (if b < 8098271181 then (if b < 8079148935 then 1014 else (if b < 8086183875 then 1015 else 1016)) else (if b < 8111478375 then 1017 else (if b < 8127370251 then 1018 else 1019)))) else (if b < 8220937725 then (if b < 8195290425 then (if b < 8165556945 then 1020 else (if b < 8170358625 then 1021 else 1022)) else (if b < 8199420075 then 1023 else (if b < 8220049695 then 1024 else 1025))) else (if b < 8262190755 then (if b < 8222372235 then 1026 else (if b < 8244451215 then 1027 else 1028)) else (if b < 8342018685 then (if b < 8324796249 then 1029 else 1030) else (if b < 8356564125 then 1031 else 1032))))) else (if b < 8622870795 then (if b < 8484617295 then (if b < 8457273825 then (if b < 8437303875 then 1033 else (if b < 8447107305 then 1034 else 1035)) else (if b < 8462891745 then 1036 else (if b < 8483399925 then 1037 else 1038))) else (if b < 8568794325 then (if b < 8499411375 then 1039 else (if b < 8506587375 then 1040 else 1041)) else (if b < 8579405835 then 1042 else (if b < 8586304155 then 1043 else 1044)))) else (if b < 8659918575 then (if b < 8647227225 then (if b < 8630937315 then 1045 else (if b < 8639470125 then 1046 else 1047)) else (if b < 8649856215 then 1048 else (if b < 8653246875 then 1049 else 1050))) else (if b < 8733078585 then (if b < 8683087875 then 1051 else (if b < 8731193625 then 1052 else 1053)) else (if b < 8753970225 then (if b < 8736853125 then 1054 else 1055) else (if b < 8757253197 then 1056 else 1057)))))) else (if b < 9347821875 then (if b < 9010319175 then (if b < 8937361125 then (if b < 8875605375 then (if b < 8791887195 then 1058 else (if b < 8802774981 then 1059 else 1060)) else (if b < 8883408105 then 1061 else (if b < 8934836625 then 1062 else 1063))) else (if b < 8950720779 then (if b < 8946196875 then 1064 else (if b < 8948799405 then 1065 else 1066)) else (if b < 8977721445 then 1067 else (if b < 8980642125 then 1068 else 1069)))) else (if b < 9192396213 then (if b < 9162742875 then (if b < 9015861855 then 1070 else (if b < 9087568875 then 1071 else 1072)) else (if b < 9181638375 then 1073 else (if b < 9187114365 then 1074 else 1075))) else (if b < 9271206945 then (if b < 9234870645 then 1076 else (if b < 9249315075 then 1077 else 1078)) else (if b < 9317062755 then (if b < 9292676085 then 1079 else 1080) else (if b < 9325441125 then 1081 else 1082))))) else (if b < 9640799025 then (if b < 9499342125 then (if b < 9429689115 then (if b < 9404674125 then 1083 else (if b < 9415693287 then 1084 else 1085)) else (if b < 9440884635 then 1086 else (if b < 9484218315 then 1087 else 1088))) else (if b < 9556399125 then (if b < 9506666169 then 1089 else (if b < 9527300055 then 1090 else 1091)) else (if b < 9596457585 then (if b < 9562735875 then 1092 else 1093) else (if b < 9611760375 then 1094 else 1095)))) else (if b < 9690223725 then (if b < 9667097685 then (if b < 9655878375 then 1096 else (if b < 9664548075 then 1097 else 1098)) else (if b < 9670217865 then 1099 else (if b < 9678732525 then 1100 else 1101))) else (if b < 9758392875 then (if b < 9717349005 then 1102 else (if b < 9730095375 then 1103 else 1104)) else (if b < 9788538375 then (if b < 9758732445 then 1105 else 1106) else (if b < 9808465095 then 1107 else 1108))))))) else (if b < 10913938035 then (if b < 10413187785 then (if b < 10100734875 then (if b < 9998690625 then (if b < 9959503125 then (if b < 9829569915 then 1109 else (if b < 9890434125 then 1110 else 1111)) else (if b < 9976131165 then 1112 else (if b < 9985993875 then 1113 else 1114))) else (if b < 10027274985 then (if b < 10001599335 then 1115 else (if b < 10003746753 then 1116 else 1117)) else (if b < 10037902875 then 1118 else (if b < 10071476415 then 1119 else 1120)))) else (if b < 10261831125 then (if b < 10213578375 then (if b < 10144485225 then 1121 else (if b < 10195800615 then 1122 else 1123)) else (if b < 10219584375 then 1124 else (if b < 10237752525 then 1125 else 1126))) else (if b < 10327259943 then (if b < 10320911055 then 1127 else (if b < 10321326015 then 1128 else 1129)) else (if b < 10393947135 then (if b < 10349481051 then 1130 else 1131) else (if b < 10410521625 then 1132 else 1133))))) else (if b < 10607317875 then (if b < 10539064305 then (if b < 10443471885 then (if b < 10415800395 then 1134 else (if b < 10438212015 then 1135 else 1136)) else (if b < 10507714875 then 1137 else (if b < 10523421909 then 1138 else 1139))) else (if b < 10571621445 then (if b < 10562335875 then 1140 else (if b < 10568833275 then 1141 else 1142)) else (if b < 10572778125 then 1143 else (if b < 10576190625 then 1144 else 1145)))) else (if b < 10750457025 then (if b < 10684315125 then (if b < 10630459125 then 1146 else (if b < 10673762715 then 1147 else 1148)) else (if b < 10687763625 then 1149 else (if b < 10744153875 then 1150 else 1151))) else (if b < 10843998165 then (if b < 10775775465 then 1152 else (if b < 10804403295 then 1153 else 1154)) else (if b < 10907228475 then (if b < 10906818615 then 1155 else 1156) else (if b < 10908793665 then 1157 else 1158)))))) else (if b < 11508069573 then (if b < 11255104575 then (if b < 11114614875 then (if b < 10995853869 then (if b < 10953154485 then 1159 else (if b < 10982253555 then 1160 else 1161)) else (if b < 11017021275 then 1162 else (if b < 11059511925 then 1163 else 1164))) else (if b < 11135383875 then (if b < 11123998875 then 1165 else (if b < 11127637521 then 1166 else 1167)) else (if b < 11149793655 then 1168 else (if b < 11218832625 then 1169 else 1170)))) else (if b < 11351599875 then (if b < 11311350435 then (if b < 11297768625 then 1171 else (if b < 11310808509 then 1172 else 1173)) else (if b < 11315784375 then 1174 else (if b < 11345882625 then 1175 else 1176))) else (if b < 11428439295 then (if b < 11400222015 then 1177 else (if b < 11425115625 then 1178 else 1179)) else (if b < 11480895855 then (if b < 11479188105 then 1180 else 1181) else (if b < 11490892875 then 1182 else 1183))))) else (if b < 11812225425 then (if b < 11635288875 then (if b < 11568272625 then (if b < 11509312815 then 1184 else (if b < 11533047435 then 1185 else 1186)) else (if b < 11591822385 then 1187 else (if b < 11627194761 then 1188 else 1189))) else (if b < 11699189775 then (if b < 11644477845 then 1190 else (if b < 11688694875 then 1191 else 1192)) else (if b < 11743916625 then (if b < 11716360425 then 1193 else 1194) else (if b < 11747707125 then 1195 else 1196)))) else (if b < 11873405115 then (if b < 11843606775 then (if b < 11812791375 then 1197 else (if b < 11816634375 then 1198 else 1199)) else (if b < 11855237625 then 1200 else (if b < 11862976125 then 1201 else 1202))) else (if b < 11909636739 then (if b < 11876759895 then 1203 else (if b < 11881101375 then 1204 else 1205)) else (if b < 11937232125 then (if b < 11923491195 then 1206 else 1207) else (if b < 11965078125 then 1208 else 1209))))))))) else (if b < 17811634995 then (if b < 14551525989 then (if b < 13259081745 then (if b < 12671831025 then (if b < 12197930745 then (if b < 12049582545 then (if b < 12020825817 then (if b < 12013918785 then 1210 else (if b < 12015216675 then 1211 else 1212)) else (if b < 12024705693 then 1213 else (if b < 12043513755 then 1214 else 1215))) else (if b < 12088308375 then (if b < 12076369305 then 1216 else (if b < 12081204135 then 1217 else 1218)) else (if b < 12103678125 then 1219 else (if b < 12123886005 then 1220 else 1221)))) else (if b < 12479234625 then (if b < 12398815275 then (if b < 12255558315 then 1222 else (if b < 12309582285 then 1223 else 1224)) else (if b < 12436771347 then 1225 else (if b < 12477378375 then 1226 else 1227))) else (if b < 12512305575 then (if b < 12493734435 then 1228 else (if b < 12501419931 then 1229 else 1230)) else (if b < 12642097545 then (if b < 12535921125 then 1231 else 1232) else (if b < 12647053125 then 1233 else 1234))))) else (if b < 12905875125 then (if b < 12826454355 then (if b < 12723970875 then (if b < 12705085575 then 1235 else (if b < 12719865375 then 1236 else 1237)) else (if b < 12741424605 then 1238 else (if b < 12757814685 then 1239 else 1240))) else (if b < 12865594203 then (if b < 12831589485 then 1241 else (if b < 12861960111 then 1242 else 1243)) else (if b < 12889876545 then 1244 else (if b < 12892210695 then 1245 else 1246)))) else (if b < 13039469625 then (if b < 12933644625 then (if b < 12909521625 then 1247 else (if b < 12920870655 then 1248 else 1249)) else (if b < 12949041105 then 1250 else (if b < 12983442615 then 1251 else 1252))) else (if b < 13081822677 then (if b < 13058607375 then 1253 else (if b < 13079014515 then 1254 else 1255)) else (if b < 13159999125 then (if b < 13126488375 then 1256 else 1257) else (if b < 13258620375 then 1258 else 1259)))))) else (if b < 13867189875 then (if b < 13566313215 then (if b < 13372734375 then (if b < 13310770473 then (if b < 13270276305 then 1260 else (if b < 13277905641 then 1261 else 1262)) else (if b < 13332970035 then 1263 else (if b < 13364071875 then 1264 else 1265))) else (if b < 13465248225 then (if b < 13387830225 then 1266 else (if b < 13435040619 then 1267 else 1268)) else (if b < 13502409375 then 1269 else (if b < 13550225535 then 1270 else 1271)))) else (if b < 13728903435 then (if b < 13617245565 then (if b < 13580146125 then 1272 else (if b < 13580692125 then 1273 else 1274)) else (if b < 13665700125 then 1275 else (if b < 13701562875 then 1276 else 1277))) else (if b < 13800268755 then (if b < 13731851133 then 1278 else (if b < 13761397881 then 1279 else 1280)) else (if b < 13816878075 then (if b < 13815822735 then 1281 else 1282) else (if b < 13830403125 then 1283 else 1284))))) else (if b < 14202279315 then (if b < 14032206045 then (if b < 13947379875 then (if b < 13883653875 then 1285 else (if b < 13933604685 then 1286 else 1287)) else (if b < 13972175217 then 1288 else (if b < 14010735375 then 1289 else 1290))) else (if b < 14091398685 then (if b < 14044424625 then 1291 else (if b < 14062399065 then 1292 else 1293)) else (if b < 14112437625 then (if b < 14095946865 then 1294 else 1295) else (if b < 14199801525 then 1296 else 1297)))) else (if b < 14304346875 then (if b < 14273634375 then (if b < 14211015819 then 1298 else (if b < 14220908625 then 1299 else 1300)) else (if b < 14294396025 then 1301 else (if b < 14299009725 then 1302 else 1303))) else (if b < 14379193521 then (if b < 14335448985 then 1304 else (if b < 14351077125 then 1305 else 1306)) else (if b < 14424213375 then (if b < 14412045375 then 1307 else 1308) else (if b < 14455249875 then 1309 else 1310))))))) else (if b < 16093108395 then (if b < 15321681375 then (if b < 14936315625 then (if b < 14787270225 then (if b < 14745992625 then (if b < 14578990335 then 1311 else (if b < 14653145325 then 1312 else 1313)) else (if b < 14758956135 then 1314 else (if b < 14780390625 then 1315 else 1316))) else (if b < 14894049555 then (if b < 14797687905 then 1317 else (if b < 14818973715 then 1318 else 1319)) else (if b < 14907982635 then 1320 else (if b < 14922721125 then 1321 else 1322)))) else (if b < 15072552495 then (if b < 15017198625 then (if b < 14962869075 then 1323 else (if b < 15000292125 then 1324 else 1325)) else (if b < 15037420125 then 1326 else (if b < 15050639835 then 1327 else 1328))) else (if b < 15191153505 then (if b < 15085014945 then 1329 else (if b < 15139219095 then 1330 else 1331)) else (if b < 15227494425 then (if b < 15204793149 then 1332 else 1333) else (if b < 15252397875 then 1334 else 1335))))) else (if b < 15716798955 then (if b < 15526760535 then (if b < 15452521875 then (if b < 15417657255 then 1336 else (if b < 15437260125 then 1337 else 1338)) else (if b < 15457509375 then 1339 else (if b < 15487793475 then 1340 else 1341))) else (if b < 15572852295 then (if b < 15528437925 then 1342 else (if b < 15565009005 then 1343 else 1344)) else (if b < 15659128485 then 1345 else (if b < 15683053815 then 1346 else 1347)))) else (if b < 15888828375 then (if b < 15807787875 then (if b < 15754293555 then 1348 else (if b < 15784621125 then 1349 else 1350)) else (if b < 15846728625 then 1351 else (if b < 15848920395 then 1352 else 1353))) else (if b < 16042343625 then (if b < 15941333925 then 1354 else (if b < 15976089675 then 1355 else 1356)) else (if b < 16073254197 then (if b < 16049908875 then 1357 else 1358) else (if b < 16082705925 then 1359 else 1360)))))) else (if b < 16960363875 then (if b < 16581049485 then (if b < 16244437125 then (if b < 16188046875 then (if b < 16107580125 then 1361 else (if b < 16150372875 then 1362 else 1363)) else (if b < 16218574515 then 1364 else (if b < 16228551339 then 1365 else 1366))) else (if b < 16396755375 then (if b < 16338617295 then 1367 else (if b < 16345021875 then 1368 else 1369)) else (if b < 16402904595 then 1370 else (if b < 16512123375 then 1371 else 1372)))) else (if b < 16821303345 then (if b < 16634338875 then (if b < 16614365625 then 1373 else (if b < 16622767161 then 1374 else 1375)) else (if b < 16806528375 then 1376 else (if b < 16819486299 then 1377 else 1378))) else (if b < 16866995145 then (if b < 16845793965 then 1379 else (if b < 16855992405 then 1380 else 1381)) else (if b < 16883670375 then (if b < 16876913625 then 1382 else 1383) else (if b < 16907475375 then 1384 else 1385))))) else (if b < 17406392157 then (if b < 17217955755 then (if b < 17046797625 then (if b < 16978348035 then 1386 else (if b < 16993592343 then 1387 else 1388)) else (if b < 17124232125 then 1389 else (if b < 17209229625 then 1390 else 1391))) else (if b < 17257827015 then (if b < 17238397995 then 1392 else (if b < 17252838603 then 1393 else 1394)) else (if b < 17358341385 then (if b < 17355312975 then 1395 else 1396) else (if b < 17396186535 then 1397 else 1398)))) else (if b < 17602058565 then (if b < 17468329725 then (if b < 17442402705 then 1399 else (if b < 17460889875 then 1400 else 1401)) else (if b < 17487421875 then 1402 else (if b < 17501378895 then 1403 else 1404))) else (if b < 17660225583 then (if b < 17641635375 then 1405 else (if b < 17650078215 then 1406 else 1407)) else (if b < 17740563435 then (if b < 17667527625 then 1408 else 1409) else (if b < 17787119805 then 1410 else 1411)))))))) else (if b < 20867534415 then (if b < 19258734495 then (if b < 18333690375 then (if b < 18073330275 then (if b < 17964225279 then (if b < 17917428375 then (if b < 17829244125 then 1412 else (if b < 17914634595 then 1413 else 1414)) else (if b < 17953181415 then 1415 else (if b < 17957036097 then 1416 else 1417))) else (if b < 18038724165 then (if b < 17974788975 then 1418 else (if b < 18022879875 then 1419 else 1420)) else (if b < 18046505295 then 1421 else (if b < 18064346625 then 1422 else 1423)))) else (if b < 18220867665 then (if b < 18155547375 then (if b < 18080803125 then 1424 else (if b < 18086062995 then 1425 else 1426)) else (if b < 18176819661 then 1427 else (if b < 18178714125 then 1428 else 1429))) else (if b < 18260807565 then (if b < 18255257475 then 1430 else (if b < 18260073405 then 1431 else 1432)) else (if b < 18303755925 then (if b < 18267965625 then 1433 else 1434) else (if b < 18321730875 then 1435 else 1436))))) else (if b < 18705684375 then (if b < 18578386827 then (if b < 18454726125 then (if b < 18361702125 then 1437 else (if b < 18436499235 then 1438 else 1439)) else (if b < 18568971225 then 1440 else (if b < 18568996875 then 1441 else 1442))) else (if b < 18663479835 then (if b < 18583636071 then 1443 else (if b < 18622082115 then 1444 else 1445)) else (if b < 18670951845 then 1446 else (if b < 18687209625 then 1447 else 1448)))) else (if b < 18895966089 then (if b < 18758507625 then (if b < 18730542285 then 1449 else (if b < 18737389125 then 1450 else 1451)) else (if b < 18839758275 then 1452 else (if b < 18867762375 then 1453 else 1454))) else (if b < 19184867625 then (if b < 18959133375 then 1455 else (if b < 19003359375 then 1456 else 1457)) else (if b < 19220464809 then (if b < 19185535215 then 1458 else 1459) else (if b < 19233844875 then 1460 else 1461)))))) else (if b < 19988359875 then (if b < 19615766625 then (if b < 19343629305 then (if b < 19328203125 then (if b < 19283221125 then 1462 else (if b < 19303659375 then 1463 else 1464)) else (if b < 19339476975 then 1465 else (if b < 19342151829 then 1466 else 1467))) else (if b < 19498649625 then (if b < 19350822645 then 1468 else (if b < 19395019215 then 1469 else 1470)) else (if b < 19514327625 then 1471 else (if b < 19607308875 then 1472 else 1473)))) else (if b < 19797440355 then (if b < 19674289635 then (if b < 19633011255 then 1474 else (if b < 19645088463 then 1475 else 1476)) else (if b < 19687358691 then 1477 else (if b < 19726558005 then 1478 else 1479))) else (if b < 19847905875 then (if b < 19822702185 then 1480 else (if b < 19830638295 then 1481 else 1482)) else (if b < 19912877325 then (if b < 19879722135 then 1483 else 1484) else (if b < 19965134475 then 1485 else 1486))))) else (if b < 20552737095 then (if b < 20069628579 then (if b < 20025361125 then (if b < 20012154435 then 1487 else (if b < 20022238665 then 1488 else 1489)) else (if b < 20059520481 then 1490 else (if b < 20065320405 then 1491 else 1492))) else (if b < 20286391125 then (if b < 20189563875 then 1493 else (if b < 20259188235 then 1494 else 1495)) else (if b < 20392276905 then (if b < 20348493165 then 1496 else 1497) else (if b < 20514403455 then 1498 else 1499)))) else (if b < 20644389675 then (if b < 20601768495 then (if b < 20571190731 then 1500 else (if b < 20595121155 then 1501 else 1502)) else (if b < 20605499145 then 1503 else (if b < 20635597125 then 1504 else 1505))) else (if b < 20683607175 then (if b < 20666953125 then 1506 else (if b < 20679998625 then 1507 else 1508)) else (if b < 20769946197 then (if b < 20729333625 then 1509 else 1510) else (if b < 20853842625 then 1511 else 1512))))))) else (if b < 22478259375 then (if b < 21737464749 then (if b < 21267614907 then (if b < 21069153105 then (if b < 20960060121 then (if b < 20885015151 then 1513 else (if b < 20906353125 then 1514 else 1515)) else (if b < 21006793665 then 1516 else (if b < 21058541595 then 1517 else 1518))) else (if b < 21168984375 then (if b < 21081542625 then 1519 else (if b < 21119718375 then 1520 else 1521)) else (if b < 21175142625 then 1522 else (if b < 21185879715 then 1523 else 1524)))) else (if b < 21574678125 then (if b < 21378167811 then (if b < 21340229625 then 1525 else (if b < 21374438085 then 1526 else 1527)) else (if b < 21441910875 then 1528 else (if b < 21555041625 then 1529 else 1530))) else (if b < 21612164175 then (if b < 21593361699 then 1531 else (if b < 21602109375 then 1532 else 1533)) else (if b < 21682910865 then (if b < 21627390015 then 1534 else 1535) else (if b < 21686136615 then 1536 else 1537))))) else (if b < 22059253125 then (if b < 21956275341 then (if b < 21788590005 then (if b < 21739813095 then 1538 else (if b < 21758955075 then 1539 else 1540)) else (if b < 21810130875 then 1541 else (if b < 21825352395 then 1542 else 1543))) else (if b < 22003518537 then (if b < 21977767875 then 1544 else (if b < 21988911945 then 1545 else 1546)) else (if b < 22029115185 then 1547 else (if b < 22056839805 then 1548 else 1549)))) else (if b < 22249135755 then (if b < 22133293875 then (if b < 22060004967 then 1550 else (if b < 22098469575 then 1551 else 1552)) else (if b < 22165518375 then 1553 else (if b < 22178937375 then 1554 else 1555))) else (if b < 22366525545 then (if b < 22298264625 then 1556 else (if b < 22313973825 then 1557 else 1558)) else (if b < 22419464067 then (if b < 22393226625 then 1559 else 1560) else (if b < 22462622325 then 1561 else 1562)))))) else (if b < 23533400475 then (if b < 22889719125 then (if b < 22760322585 then (if b < 22692957705 then (if b < 22522150035 then 1563 else (if b < 22673814345 then 1564 else 1565)) else (if b < 22695409275 then 1566 else (if b < 22706004321 then 1567 else 1568))) else (if b < 22839922875 then (if b < 22809295845 then 1569 else (if b < 22820052255 then 1570 else 1571)) else (if b < 22842421875 then 1572 else (if b < 22869154035 then 1573 else 1574)))) else (if b < 23226328125 then (if b < 23026371225 then (if b < 22901253375 then 1575 else (if b < 23018076585 then 1576 else 1577)) else (if b < 23028130125 then 1578 else (if b < 23223787125 then 1579 else 1580))) else (if b < 23396974965 then (if b < 23251433205 then 1581 else (if b < 23342075757 then 1582 else 1583)) else (if b < 23478181155 then (if b < 23426829855 then 1584 else 1585) else (if b < 23505493275 then 1586 else 1587))))) else (if b < 24026412375 then (if b < 23666335875 then (if b < 23622607125 then (if b < 23568381375 then 1588 else (if b < 23571887625 then 1589 else 1590)) else (if b < 23651005455 then 1591 else (if b < 23659453125 then 1592 else 1593))) else (if b < 23879517585 then (if b < 23706706023 then 1594 else (if b < 23769687249 then 1595 else 1596)) else (if b < 23974825875 then (if b < 23888878125 then 1597 else 1598) else (if b < 23995902645 then 1599 else 1600)))) else (if b < 24297438165 then (if b < 24160957821 then (if b < 24027378375 then 1601 else (if b < 24096939867 then 1602 else 1603)) else (if b < 24282534375 then 1604 else (if b < 24289598385 then 1605 else 1606))) else (if b < 24444263025 then (if b < 24347544585 then 1607 else (if b < 24351953535 then 1608 else 1609)) else (if b < 24645450375 then (if b < 24517191699 then 1610 else 1611) else (if b < 24654459375 then 1612 else 1613)))))))))))

private def rKnown := hit rAt rIx 1614

private def rOK (i : ℕ) := packedCheck .paired 6 PrimeScan.empty (rAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh0 : RowSpan rOK 0 2 :=
  rowBlock_sound rOK 2 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh2 : RowSpan rOK 2 4 :=
  rowBlock_sound rOK 2 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh4 : RowSpan rOK 4 6 :=
  rowBlock_sound rOK 2 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh6 : RowSpan rOK 6 8 :=
  rowBlock_sound rOK 2 6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh8 : RowSpan rOK 8 10 :=
  rowBlock_sound rOK 2 8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh10 : RowSpan rOK 10 12 :=
  rowBlock_sound rOK 2 10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh12 : RowSpan rOK 12 14 :=
  rowBlock_sound rOK 2 12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh14 : RowSpan rOK 14 16 :=
  rowBlock_sound rOK 2 14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh16 : RowSpan rOK 16 18 :=
  rowBlock_sound rOK 2 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh18 : RowSpan rOK 18 20 :=
  rowBlock_sound rOK 2 18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh20 : RowSpan rOK 20 22 :=
  rowBlock_sound rOK 2 20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh22 : RowSpan rOK 22 24 :=
  rowBlock_sound rOK 2 22 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh24 : RowSpan rOK 24 26 :=
  rowBlock_sound rOK 2 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh26 : RowSpan rOK 26 28 :=
  rowBlock_sound rOK 2 26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh28 : RowSpan rOK 28 30 :=
  rowBlock_sound rOK 2 28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh30 : RowSpan rOK 30 32 :=
  rowBlock_sound rOK 2 30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh32 : RowSpan rOK 32 34 :=
  rowBlock_sound rOK 2 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh34 : RowSpan rOK 34 36 :=
  rowBlock_sound rOK 2 34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh36 : RowSpan rOK 36 38 :=
  rowBlock_sound rOK 2 36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh38 : RowSpan rOK 38 40 :=
  rowBlock_sound rOK 2 38 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh40 : RowSpan rOK 40 42 :=
  rowBlock_sound rOK 2 40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh42 : RowSpan rOK 42 44 :=
  rowBlock_sound rOK 2 42 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh44 : RowSpan rOK 44 46 :=
  rowBlock_sound rOK 2 44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh46 : RowSpan rOK 46 48 :=
  rowBlock_sound rOK 2 46 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh48 : RowSpan rOK 48 50 :=
  rowBlock_sound rOK 2 48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh50 : RowSpan rOK 50 52 :=
  rowBlock_sound rOK 2 50 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh52 : RowSpan rOK 52 54 :=
  rowBlock_sound rOK 2 52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh54 : RowSpan rOK 54 56 :=
  rowBlock_sound rOK 2 54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh56 : RowSpan rOK 56 58 :=
  rowBlock_sound rOK 2 56 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh58 : RowSpan rOK 58 60 :=
  rowBlock_sound rOK 2 58 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh60 : RowSpan rOK 60 62 :=
  rowBlock_sound rOK 2 60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh62 : RowSpan rOK 62 64 :=
  rowBlock_sound rOK 2 62 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh64 : RowSpan rOK 64 66 :=
  rowBlock_sound rOK 2 64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh66 : RowSpan rOK 66 68 :=
  rowBlock_sound rOK 2 66 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh68 : RowSpan rOK 68 70 :=
  rowBlock_sound rOK 2 68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh70 : RowSpan rOK 70 72 :=
  rowBlock_sound rOK 2 70 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh72 : RowSpan rOK 72 74 :=
  rowBlock_sound rOK 2 72 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh74 : RowSpan rOK 74 76 :=
  rowBlock_sound rOK 2 74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh76 : RowSpan rOK 76 78 :=
  rowBlock_sound rOK 2 76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh78 : RowSpan rOK 78 80 :=
  rowBlock_sound rOK 2 78 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh80 : RowSpan rOK 80 82 :=
  rowBlock_sound rOK 2 80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh82 : RowSpan rOK 82 84 :=
  rowBlock_sound rOK 2 82 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh84 : RowSpan rOK 84 86 :=
  rowBlock_sound rOK 2 84 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh86 : RowSpan rOK 86 88 :=
  rowBlock_sound rOK 2 86 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh88 : RowSpan rOK 88 90 :=
  rowBlock_sound rOK 2 88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh90 : RowSpan rOK 90 92 :=
  rowBlock_sound rOK 2 90 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh92 : RowSpan rOK 92 94 :=
  rowBlock_sound rOK 2 92 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh94 : RowSpan rOK 94 96 :=
  rowBlock_sound rOK 2 94 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh96 : RowSpan rOK 96 98 :=
  rowBlock_sound rOK 2 96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh98 : RowSpan rOK 98 100 :=
  rowBlock_sound rOK 2 98 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh100 : RowSpan rOK 100 102 :=
  rowBlock_sound rOK 2 100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh102 : RowSpan rOK 102 104 :=
  rowBlock_sound rOK 2 102 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh104 : RowSpan rOK 104 106 :=
  rowBlock_sound rOK 2 104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh106 : RowSpan rOK 106 108 :=
  rowBlock_sound rOK 2 106 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh108 : RowSpan rOK 108 110 :=
  rowBlock_sound rOK 2 108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh110 : RowSpan rOK 110 112 :=
  rowBlock_sound rOK 2 110 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh112 : RowSpan rOK 112 114 :=
  rowBlock_sound rOK 2 112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh114 : RowSpan rOK 114 116 :=
  rowBlock_sound rOK 2 114 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh116 : RowSpan rOK 116 118 :=
  rowBlock_sound rOK 2 116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh118 : RowSpan rOK 118 120 :=
  rowBlock_sound rOK 2 118 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh120 : RowSpan rOK 120 122 :=
  rowBlock_sound rOK 2 120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh122 : RowSpan rOK 122 124 :=
  rowBlock_sound rOK 2 122 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh124 : RowSpan rOK 124 126 :=
  rowBlock_sound rOK 2 124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh126 : RowSpan rOK 126 128 :=
  rowBlock_sound rOK 2 126 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh128 : RowSpan rOK 128 130 :=
  rowBlock_sound rOK 2 128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh130 : RowSpan rOK 130 132 :=
  rowBlock_sound rOK 2 130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh132 : RowSpan rOK 132 134 :=
  rowBlock_sound rOK 2 132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh134 : RowSpan rOK 134 136 :=
  rowBlock_sound rOK 2 134 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh136 : RowSpan rOK 136 138 :=
  rowBlock_sound rOK 2 136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh138 : RowSpan rOK 138 140 :=
  rowBlock_sound rOK 2 138 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh140 : RowSpan rOK 140 142 :=
  rowBlock_sound rOK 2 140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh142 : RowSpan rOK 142 144 :=
  rowBlock_sound rOK 2 142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh144 : RowSpan rOK 144 146 :=
  rowBlock_sound rOK 2 144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh146 : RowSpan rOK 146 148 :=
  rowBlock_sound rOK 2 146 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh148 : RowSpan rOK 148 150 :=
  rowBlock_sound rOK 2 148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh150 : RowSpan rOK 150 152 :=
  rowBlock_sound rOK 2 150 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh152 : RowSpan rOK 152 154 :=
  rowBlock_sound rOK 2 152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh154 : RowSpan rOK 154 156 :=
  rowBlock_sound rOK 2 154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh156 : RowSpan rOK 156 158 :=
  rowBlock_sound rOK 2 156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh158 : RowSpan rOK 158 160 :=
  rowBlock_sound rOK 2 158 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh160 : RowSpan rOK 160 162 :=
  rowBlock_sound rOK 2 160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh162 : RowSpan rOK 162 164 :=
  rowBlock_sound rOK 2 162 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh164 : RowSpan rOK 164 166 :=
  rowBlock_sound rOK 2 164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh166 : RowSpan rOK 166 168 :=
  rowBlock_sound rOK 2 166 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh168 : RowSpan rOK 168 170 :=
  rowBlock_sound rOK 2 168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh170 : RowSpan rOK 170 172 :=
  rowBlock_sound rOK 2 170 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh172 : RowSpan rOK 172 174 :=
  rowBlock_sound rOK 2 172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh174 : RowSpan rOK 174 176 :=
  rowBlock_sound rOK 2 174 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh176 : RowSpan rOK 176 178 :=
  rowBlock_sound rOK 2 176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh178 : RowSpan rOK 178 180 :=
  rowBlock_sound rOK 2 178 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh180 : RowSpan rOK 180 182 :=
  rowBlock_sound rOK 2 180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh182 : RowSpan rOK 182 184 :=
  rowBlock_sound rOK 2 182 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh184 : RowSpan rOK 184 186 :=
  rowBlock_sound rOK 2 184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh186 : RowSpan rOK 186 188 :=
  rowBlock_sound rOK 2 186 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh188 : RowSpan rOK 188 190 :=
  rowBlock_sound rOK 2 188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh190 : RowSpan rOK 190 192 :=
  rowBlock_sound rOK 2 190 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh192 : RowSpan rOK 192 194 :=
  rowBlock_sound rOK 2 192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh194 : RowSpan rOK 194 196 :=
  rowBlock_sound rOK 2 194 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh196 : RowSpan rOK 196 198 :=
  rowBlock_sound rOK 2 196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh198 : RowSpan rOK 198 200 :=
  rowBlock_sound rOK 2 198 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh200 : RowSpan rOK 200 202 :=
  rowBlock_sound rOK 2 200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh202 : RowSpan rOK 202 204 :=
  rowBlock_sound rOK 2 202 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh204 : RowSpan rOK 204 206 :=
  rowBlock_sound rOK 2 204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh206 : RowSpan rOK 206 208 :=
  rowBlock_sound rOK 2 206 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh208 : RowSpan rOK 208 210 :=
  rowBlock_sound rOK 2 208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh210 : RowSpan rOK 210 212 :=
  rowBlock_sound rOK 2 210 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh212 : RowSpan rOK 212 214 :=
  rowBlock_sound rOK 2 212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh214 : RowSpan rOK 214 216 :=
  rowBlock_sound rOK 2 214 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh216 : RowSpan rOK 216 218 :=
  rowBlock_sound rOK 2 216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh218 : RowSpan rOK 218 220 :=
  rowBlock_sound rOK 2 218 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh220 : RowSpan rOK 220 222 :=
  rowBlock_sound rOK 2 220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh222 : RowSpan rOK 222 224 :=
  rowBlock_sound rOK 2 222 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh224 : RowSpan rOK 224 226 :=
  rowBlock_sound rOK 2 224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh226 : RowSpan rOK 226 228 :=
  rowBlock_sound rOK 2 226 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh228 : RowSpan rOK 228 230 :=
  rowBlock_sound rOK 2 228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh230 : RowSpan rOK 230 232 :=
  rowBlock_sound rOK 2 230 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh232 : RowSpan rOK 232 234 :=
  rowBlock_sound rOK 2 232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh234 : RowSpan rOK 234 236 :=
  rowBlock_sound rOK 2 234 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh236 : RowSpan rOK 236 238 :=
  rowBlock_sound rOK 2 236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh238 : RowSpan rOK 238 240 :=
  rowBlock_sound rOK 2 238 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh240 : RowSpan rOK 240 242 :=
  rowBlock_sound rOK 2 240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh242 : RowSpan rOK 242 244 :=
  rowBlock_sound rOK 2 242 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh244 : RowSpan rOK 244 246 :=
  rowBlock_sound rOK 2 244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh246 : RowSpan rOK 246 248 :=
  rowBlock_sound rOK 2 246 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh248 : RowSpan rOK 248 250 :=
  rowBlock_sound rOK 2 248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh250 : RowSpan rOK 250 252 :=
  rowBlock_sound rOK 2 250 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh252 : RowSpan rOK 252 254 :=
  rowBlock_sound rOK 2 252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh254 : RowSpan rOK 254 256 :=
  rowBlock_sound rOK 2 254 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh256 : RowSpan rOK 256 258 :=
  rowBlock_sound rOK 2 256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh258 : RowSpan rOK 258 260 :=
  rowBlock_sound rOK 2 258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh260 : RowSpan rOK 260 262 :=
  rowBlock_sound rOK 2 260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh262 : RowSpan rOK 262 264 :=
  rowBlock_sound rOK 2 262 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh264 : RowSpan rOK 264 266 :=
  rowBlock_sound rOK 2 264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh266 : RowSpan rOK 266 268 :=
  rowBlock_sound rOK 2 266 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh268 : RowSpan rOK 268 270 :=
  rowBlock_sound rOK 2 268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh270 : RowSpan rOK 270 272 :=
  rowBlock_sound rOK 2 270 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh272 : RowSpan rOK 272 274 :=
  rowBlock_sound rOK 2 272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh274 : RowSpan rOK 274 276 :=
  rowBlock_sound rOK 2 274 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh276 : RowSpan rOK 276 278 :=
  rowBlock_sound rOK 2 276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh278 : RowSpan rOK 278 280 :=
  rowBlock_sound rOK 2 278 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh280 : RowSpan rOK 280 282 :=
  rowBlock_sound rOK 2 280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh282 : RowSpan rOK 282 284 :=
  rowBlock_sound rOK 2 282 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh284 : RowSpan rOK 284 286 :=
  rowBlock_sound rOK 2 284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh286 : RowSpan rOK 286 288 :=
  rowBlock_sound rOK 2 286 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh288 : RowSpan rOK 288 290 :=
  rowBlock_sound rOK 2 288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh290 : RowSpan rOK 290 292 :=
  rowBlock_sound rOK 2 290 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh292 : RowSpan rOK 292 294 :=
  rowBlock_sound rOK 2 292 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh294 : RowSpan rOK 294 296 :=
  rowBlock_sound rOK 2 294 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh296 : RowSpan rOK 296 298 :=
  rowBlock_sound rOK 2 296 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh298 : RowSpan rOK 298 300 :=
  rowBlock_sound rOK 2 298 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh300 : RowSpan rOK 300 302 :=
  rowBlock_sound rOK 2 300 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh302 : RowSpan rOK 302 304 :=
  rowBlock_sound rOK 2 302 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh304 : RowSpan rOK 304 306 :=
  rowBlock_sound rOK 2 304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh306 : RowSpan rOK 306 308 :=
  rowBlock_sound rOK 2 306 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh308 : RowSpan rOK 308 310 :=
  rowBlock_sound rOK 2 308 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh310 : RowSpan rOK 310 312 :=
  rowBlock_sound rOK 2 310 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh312 : RowSpan rOK 312 314 :=
  rowBlock_sound rOK 2 312 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh314 : RowSpan rOK 314 316 :=
  rowBlock_sound rOK 2 314 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh316 : RowSpan rOK 316 318 :=
  rowBlock_sound rOK 2 316 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh318 : RowSpan rOK 318 320 :=
  rowBlock_sound rOK 2 318 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh320 : RowSpan rOK 320 322 :=
  rowBlock_sound rOK 2 320 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh322 : RowSpan rOK 322 324 :=
  rowBlock_sound rOK 2 322 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh324 : RowSpan rOK 324 326 :=
  rowBlock_sound rOK 2 324 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh326 : RowSpan rOK 326 328 :=
  rowBlock_sound rOK 2 326 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh328 : RowSpan rOK 328 330 :=
  rowBlock_sound rOK 2 328 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh330 : RowSpan rOK 330 332 :=
  rowBlock_sound rOK 2 330 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh332 : RowSpan rOK 332 334 :=
  rowBlock_sound rOK 2 332 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh334 : RowSpan rOK 334 336 :=
  rowBlock_sound rOK 2 334 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh336 : RowSpan rOK 336 338 :=
  rowBlock_sound rOK 2 336 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh338 : RowSpan rOK 338 340 :=
  rowBlock_sound rOK 2 338 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh340 : RowSpan rOK 340 342 :=
  rowBlock_sound rOK 2 340 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh342 : RowSpan rOK 342 344 :=
  rowBlock_sound rOK 2 342 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh344 : RowSpan rOK 344 346 :=
  rowBlock_sound rOK 2 344 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh346 : RowSpan rOK 346 348 :=
  rowBlock_sound rOK 2 346 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh348 : RowSpan rOK 348 350 :=
  rowBlock_sound rOK 2 348 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh350 : RowSpan rOK 350 352 :=
  rowBlock_sound rOK 2 350 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh352 : RowSpan rOK 352 354 :=
  rowBlock_sound rOK 2 352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh354 : RowSpan rOK 354 356 :=
  rowBlock_sound rOK 2 354 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh356 : RowSpan rOK 356 358 :=
  rowBlock_sound rOK 2 356 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh358 : RowSpan rOK 358 360 :=
  rowBlock_sound rOK 2 358 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh360 : RowSpan rOK 360 362 :=
  rowBlock_sound rOK 2 360 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh362 : RowSpan rOK 362 364 :=
  rowBlock_sound rOK 2 362 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh364 : RowSpan rOK 364 366 :=
  rowBlock_sound rOK 2 364 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh366 : RowSpan rOK 366 368 :=
  rowBlock_sound rOK 2 366 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh368 : RowSpan rOK 368 370 :=
  rowBlock_sound rOK 2 368 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh370 : RowSpan rOK 370 372 :=
  rowBlock_sound rOK 2 370 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh372 : RowSpan rOK 372 374 :=
  rowBlock_sound rOK 2 372 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh374 : RowSpan rOK 374 376 :=
  rowBlock_sound rOK 2 374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh376 : RowSpan rOK 376 378 :=
  rowBlock_sound rOK 2 376 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh378 : RowSpan rOK 378 380 :=
  rowBlock_sound rOK 2 378 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh380 : RowSpan rOK 380 382 :=
  rowBlock_sound rOK 2 380 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh382 : RowSpan rOK 382 384 :=
  rowBlock_sound rOK 2 382 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh384 : RowSpan rOK 384 386 :=
  rowBlock_sound rOK 2 384 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh386 : RowSpan rOK 386 388 :=
  rowBlock_sound rOK 2 386 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh388 : RowSpan rOK 388 390 :=
  rowBlock_sound rOK 2 388 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh390 : RowSpan rOK 390 392 :=
  rowBlock_sound rOK 2 390 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh392 : RowSpan rOK 392 394 :=
  rowBlock_sound rOK 2 392 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh394 : RowSpan rOK 394 396 :=
  rowBlock_sound rOK 2 394 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh396 : RowSpan rOK 396 398 :=
  rowBlock_sound rOK 2 396 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh398 : RowSpan rOK 398 400 :=
  rowBlock_sound rOK 2 398 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh400 : RowSpan rOK 400 402 :=
  rowBlock_sound rOK 2 400 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh402 : RowSpan rOK 402 404 :=
  rowBlock_sound rOK 2 402 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh404 : RowSpan rOK 404 406 :=
  rowBlock_sound rOK 2 404 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh406 : RowSpan rOK 406 408 :=
  rowBlock_sound rOK 2 406 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh408 : RowSpan rOK 408 410 :=
  rowBlock_sound rOK 2 408 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh410 : RowSpan rOK 410 412 :=
  rowBlock_sound rOK 2 410 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh412 : RowSpan rOK 412 414 :=
  rowBlock_sound rOK 2 412 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh414 : RowSpan rOK 414 416 :=
  rowBlock_sound rOK 2 414 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh416 : RowSpan rOK 416 418 :=
  rowBlock_sound rOK 2 416 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh418 : RowSpan rOK 418 420 :=
  rowBlock_sound rOK 2 418 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh420 : RowSpan rOK 420 422 :=
  rowBlock_sound rOK 2 420 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh422 : RowSpan rOK 422 424 :=
  rowBlock_sound rOK 2 422 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh424 : RowSpan rOK 424 426 :=
  rowBlock_sound rOK 2 424 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh426 : RowSpan rOK 426 428 :=
  rowBlock_sound rOK 2 426 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh428 : RowSpan rOK 428 430 :=
  rowBlock_sound rOK 2 428 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh430 : RowSpan rOK 430 432 :=
  rowBlock_sound rOK 2 430 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh432 : RowSpan rOK 432 434 :=
  rowBlock_sound rOK 2 432 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh434 : RowSpan rOK 434 436 :=
  rowBlock_sound rOK 2 434 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh436 : RowSpan rOK 436 438 :=
  rowBlock_sound rOK 2 436 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh438 : RowSpan rOK 438 440 :=
  rowBlock_sound rOK 2 438 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh440 : RowSpan rOK 440 442 :=
  rowBlock_sound rOK 2 440 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh442 : RowSpan rOK 442 444 :=
  rowBlock_sound rOK 2 442 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh444 : RowSpan rOK 444 446 :=
  rowBlock_sound rOK 2 444 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh446 : RowSpan rOK 446 448 :=
  rowBlock_sound rOK 2 446 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh448 : RowSpan rOK 448 450 :=
  rowBlock_sound rOK 2 448 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh450 : RowSpan rOK 450 452 :=
  rowBlock_sound rOK 2 450 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh452 : RowSpan rOK 452 454 :=
  rowBlock_sound rOK 2 452 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh454 : RowSpan rOK 454 456 :=
  rowBlock_sound rOK 2 454 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh456 : RowSpan rOK 456 458 :=
  rowBlock_sound rOK 2 456 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh458 : RowSpan rOK 458 460 :=
  rowBlock_sound rOK 2 458 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh460 : RowSpan rOK 460 462 :=
  rowBlock_sound rOK 2 460 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh462 : RowSpan rOK 462 464 :=
  rowBlock_sound rOK 2 462 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh464 : RowSpan rOK 464 466 :=
  rowBlock_sound rOK 2 464 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh466 : RowSpan rOK 466 468 :=
  rowBlock_sound rOK 2 466 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh468 : RowSpan rOK 468 470 :=
  rowBlock_sound rOK 2 468 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh470 : RowSpan rOK 470 472 :=
  rowBlock_sound rOK 2 470 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh472 : RowSpan rOK 472 474 :=
  rowBlock_sound rOK 2 472 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh474 : RowSpan rOK 474 476 :=
  rowBlock_sound rOK 2 474 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh476 : RowSpan rOK 476 478 :=
  rowBlock_sound rOK 2 476 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh478 : RowSpan rOK 478 480 :=
  rowBlock_sound rOK 2 478 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh480 : RowSpan rOK 480 482 :=
  rowBlock_sound rOK 2 480 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh482 : RowSpan rOK 482 484 :=
  rowBlock_sound rOK 2 482 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh484 : RowSpan rOK 484 486 :=
  rowBlock_sound rOK 2 484 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh486 : RowSpan rOK 486 488 :=
  rowBlock_sound rOK 2 486 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh488 : RowSpan rOK 488 490 :=
  rowBlock_sound rOK 2 488 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh490 : RowSpan rOK 490 492 :=
  rowBlock_sound rOK 2 490 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh492 : RowSpan rOK 492 494 :=
  rowBlock_sound rOK 2 492 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh494 : RowSpan rOK 494 496 :=
  rowBlock_sound rOK 2 494 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh496 : RowSpan rOK 496 498 :=
  rowBlock_sound rOK 2 496 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh498 : RowSpan rOK 498 500 :=
  rowBlock_sound rOK 2 498 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh500 : RowSpan rOK 500 502 :=
  rowBlock_sound rOK 2 500 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh502 : RowSpan rOK 502 504 :=
  rowBlock_sound rOK 2 502 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh504 : RowSpan rOK 504 506 :=
  rowBlock_sound rOK 2 504 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh506 : RowSpan rOK 506 508 :=
  rowBlock_sound rOK 2 506 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh508 : RowSpan rOK 508 510 :=
  rowBlock_sound rOK 2 508 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh510 : RowSpan rOK 510 512 :=
  rowBlock_sound rOK 2 510 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh512 : RowSpan rOK 512 514 :=
  rowBlock_sound rOK 2 512 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh514 : RowSpan rOK 514 516 :=
  rowBlock_sound rOK 2 514 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh516 : RowSpan rOK 516 518 :=
  rowBlock_sound rOK 2 516 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh518 : RowSpan rOK 518 520 :=
  rowBlock_sound rOK 2 518 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh520 : RowSpan rOK 520 522 :=
  rowBlock_sound rOK 2 520 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh522 : RowSpan rOK 522 524 :=
  rowBlock_sound rOK 2 522 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh524 : RowSpan rOK 524 526 :=
  rowBlock_sound rOK 2 524 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh526 : RowSpan rOK 526 528 :=
  rowBlock_sound rOK 2 526 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh528 : RowSpan rOK 528 530 :=
  rowBlock_sound rOK 2 528 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh530 : RowSpan rOK 530 532 :=
  rowBlock_sound rOK 2 530 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh532 : RowSpan rOK 532 534 :=
  rowBlock_sound rOK 2 532 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh534 : RowSpan rOK 534 536 :=
  rowBlock_sound rOK 2 534 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh536 : RowSpan rOK 536 538 :=
  rowBlock_sound rOK 2 536 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh538 : RowSpan rOK 538 540 :=
  rowBlock_sound rOK 2 538 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh540 : RowSpan rOK 540 542 :=
  rowBlock_sound rOK 2 540 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh542 : RowSpan rOK 542 544 :=
  rowBlock_sound rOK 2 542 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh544 : RowSpan rOK 544 546 :=
  rowBlock_sound rOK 2 544 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh546 : RowSpan rOK 546 548 :=
  rowBlock_sound rOK 2 546 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh548 : RowSpan rOK 548 550 :=
  rowBlock_sound rOK 2 548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh550 : RowSpan rOK 550 552 :=
  rowBlock_sound rOK 2 550 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh552 : RowSpan rOK 552 554 :=
  rowBlock_sound rOK 2 552 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh554 : RowSpan rOK 554 556 :=
  rowBlock_sound rOK 2 554 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh556 : RowSpan rOK 556 558 :=
  rowBlock_sound rOK 2 556 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh558 : RowSpan rOK 558 560 :=
  rowBlock_sound rOK 2 558 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh560 : RowSpan rOK 560 562 :=
  rowBlock_sound rOK 2 560 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh562 : RowSpan rOK 562 564 :=
  rowBlock_sound rOK 2 562 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh564 : RowSpan rOK 564 566 :=
  rowBlock_sound rOK 2 564 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh566 : RowSpan rOK 566 568 :=
  rowBlock_sound rOK 2 566 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh568 : RowSpan rOK 568 570 :=
  rowBlock_sound rOK 2 568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh570 : RowSpan rOK 570 572 :=
  rowBlock_sound rOK 2 570 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh572 : RowSpan rOK 572 574 :=
  rowBlock_sound rOK 2 572 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh574 : RowSpan rOK 574 576 :=
  rowBlock_sound rOK 2 574 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh576 : RowSpan rOK 576 578 :=
  rowBlock_sound rOK 2 576 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh578 : RowSpan rOK 578 580 :=
  rowBlock_sound rOK 2 578 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh580 : RowSpan rOK 580 582 :=
  rowBlock_sound rOK 2 580 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh582 : RowSpan rOK 582 584 :=
  rowBlock_sound rOK 2 582 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh584 : RowSpan rOK 584 586 :=
  rowBlock_sound rOK 2 584 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh586 : RowSpan rOK 586 588 :=
  rowBlock_sound rOK 2 586 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh588 : RowSpan rOK 588 590 :=
  rowBlock_sound rOK 2 588 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh590 : RowSpan rOK 590 592 :=
  rowBlock_sound rOK 2 590 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh592 : RowSpan rOK 592 594 :=
  rowBlock_sound rOK 2 592 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh594 : RowSpan rOK 594 596 :=
  rowBlock_sound rOK 2 594 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh596 : RowSpan rOK 596 598 :=
  rowBlock_sound rOK 2 596 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh598 : RowSpan rOK 598 600 :=
  rowBlock_sound rOK 2 598 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh600 : RowSpan rOK 600 602 :=
  rowBlock_sound rOK 2 600 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh602 : RowSpan rOK 602 604 :=
  rowBlock_sound rOK 2 602 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh604 : RowSpan rOK 604 606 :=
  rowBlock_sound rOK 2 604 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh606 : RowSpan rOK 606 608 :=
  rowBlock_sound rOK 2 606 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh608 : RowSpan rOK 608 610 :=
  rowBlock_sound rOK 2 608 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh610 : RowSpan rOK 610 612 :=
  rowBlock_sound rOK 2 610 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh612 : RowSpan rOK 612 614 :=
  rowBlock_sound rOK 2 612 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh614 : RowSpan rOK 614 616 :=
  rowBlock_sound rOK 2 614 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh616 : RowSpan rOK 616 618 :=
  rowBlock_sound rOK 2 616 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh618 : RowSpan rOK 618 620 :=
  rowBlock_sound rOK 2 618 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh620 : RowSpan rOK 620 622 :=
  rowBlock_sound rOK 2 620 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh622 : RowSpan rOK 622 624 :=
  rowBlock_sound rOK 2 622 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh624 : RowSpan rOK 624 626 :=
  rowBlock_sound rOK 2 624 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh626 : RowSpan rOK 626 628 :=
  rowBlock_sound rOK 2 626 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh628 : RowSpan rOK 628 630 :=
  rowBlock_sound rOK 2 628 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh630 : RowSpan rOK 630 632 :=
  rowBlock_sound rOK 2 630 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh632 : RowSpan rOK 632 634 :=
  rowBlock_sound rOK 2 632 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh634 : RowSpan rOK 634 636 :=
  rowBlock_sound rOK 2 634 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh636 : RowSpan rOK 636 638 :=
  rowBlock_sound rOK 2 636 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh638 : RowSpan rOK 638 640 :=
  rowBlock_sound rOK 2 638 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh640 : RowSpan rOK 640 642 :=
  rowBlock_sound rOK 2 640 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh642 : RowSpan rOK 642 644 :=
  rowBlock_sound rOK 2 642 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh644 : RowSpan rOK 644 646 :=
  rowBlock_sound rOK 2 644 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh646 : RowSpan rOK 646 648 :=
  rowBlock_sound rOK 2 646 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh648 : RowSpan rOK 648 650 :=
  rowBlock_sound rOK 2 648 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh650 : RowSpan rOK 650 652 :=
  rowBlock_sound rOK 2 650 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh652 : RowSpan rOK 652 654 :=
  rowBlock_sound rOK 2 652 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh654 : RowSpan rOK 654 656 :=
  rowBlock_sound rOK 2 654 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh656 : RowSpan rOK 656 658 :=
  rowBlock_sound rOK 2 656 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh658 : RowSpan rOK 658 660 :=
  rowBlock_sound rOK 2 658 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh660 : RowSpan rOK 660 662 :=
  rowBlock_sound rOK 2 660 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh662 : RowSpan rOK 662 664 :=
  rowBlock_sound rOK 2 662 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh664 : RowSpan rOK 664 666 :=
  rowBlock_sound rOK 2 664 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh666 : RowSpan rOK 666 668 :=
  rowBlock_sound rOK 2 666 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh668 : RowSpan rOK 668 670 :=
  rowBlock_sound rOK 2 668 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh670 : RowSpan rOK 670 672 :=
  rowBlock_sound rOK 2 670 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh672 : RowSpan rOK 672 674 :=
  rowBlock_sound rOK 2 672 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh674 : RowSpan rOK 674 676 :=
  rowBlock_sound rOK 2 674 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh676 : RowSpan rOK 676 678 :=
  rowBlock_sound rOK 2 676 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh678 : RowSpan rOK 678 680 :=
  rowBlock_sound rOK 2 678 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh680 : RowSpan rOK 680 682 :=
  rowBlock_sound rOK 2 680 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh682 : RowSpan rOK 682 684 :=
  rowBlock_sound rOK 2 682 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh684 : RowSpan rOK 684 686 :=
  rowBlock_sound rOK 2 684 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh686 : RowSpan rOK 686 688 :=
  rowBlock_sound rOK 2 686 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh688 : RowSpan rOK 688 690 :=
  rowBlock_sound rOK 2 688 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh690 : RowSpan rOK 690 692 :=
  rowBlock_sound rOK 2 690 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh692 : RowSpan rOK 692 694 :=
  rowBlock_sound rOK 2 692 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh694 : RowSpan rOK 694 696 :=
  rowBlock_sound rOK 2 694 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh696 : RowSpan rOK 696 698 :=
  rowBlock_sound rOK 2 696 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh698 : RowSpan rOK 698 700 :=
  rowBlock_sound rOK 2 698 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh700 : RowSpan rOK 700 702 :=
  rowBlock_sound rOK 2 700 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh702 : RowSpan rOK 702 704 :=
  rowBlock_sound rOK 2 702 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh704 : RowSpan rOK 704 706 :=
  rowBlock_sound rOK 2 704 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh706 : RowSpan rOK 706 708 :=
  rowBlock_sound rOK 2 706 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh708 : RowSpan rOK 708 710 :=
  rowBlock_sound rOK 2 708 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh710 : RowSpan rOK 710 712 :=
  rowBlock_sound rOK 2 710 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh712 : RowSpan rOK 712 714 :=
  rowBlock_sound rOK 2 712 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh714 : RowSpan rOK 714 716 :=
  rowBlock_sound rOK 2 714 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh716 : RowSpan rOK 716 718 :=
  rowBlock_sound rOK 2 716 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh718 : RowSpan rOK 718 720 :=
  rowBlock_sound rOK 2 718 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh720 : RowSpan rOK 720 722 :=
  rowBlock_sound rOK 2 720 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh722 : RowSpan rOK 722 724 :=
  rowBlock_sound rOK 2 722 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh724 : RowSpan rOK 724 726 :=
  rowBlock_sound rOK 2 724 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh726 : RowSpan rOK 726 728 :=
  rowBlock_sound rOK 2 726 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh728 : RowSpan rOK 728 730 :=
  rowBlock_sound rOK 2 728 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh730 : RowSpan rOK 730 732 :=
  rowBlock_sound rOK 2 730 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh732 : RowSpan rOK 732 734 :=
  rowBlock_sound rOK 2 732 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh734 : RowSpan rOK 734 736 :=
  rowBlock_sound rOK 2 734 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh736 : RowSpan rOK 736 738 :=
  rowBlock_sound rOK 2 736 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh738 : RowSpan rOK 738 740 :=
  rowBlock_sound rOK 2 738 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh740 : RowSpan rOK 740 742 :=
  rowBlock_sound rOK 2 740 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh742 : RowSpan rOK 742 744 :=
  rowBlock_sound rOK 2 742 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh744 : RowSpan rOK 744 746 :=
  rowBlock_sound rOK 2 744 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh746 : RowSpan rOK 746 748 :=
  rowBlock_sound rOK 2 746 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh748 : RowSpan rOK 748 750 :=
  rowBlock_sound rOK 2 748 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh750 : RowSpan rOK 750 752 :=
  rowBlock_sound rOK 2 750 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh752 : RowSpan rOK 752 754 :=
  rowBlock_sound rOK 2 752 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh754 : RowSpan rOK 754 756 :=
  rowBlock_sound rOK 2 754 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh756 : RowSpan rOK 756 758 :=
  rowBlock_sound rOK 2 756 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh758 : RowSpan rOK 758 760 :=
  rowBlock_sound rOK 2 758 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh760 : RowSpan rOK 760 762 :=
  rowBlock_sound rOK 2 760 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh762 : RowSpan rOK 762 764 :=
  rowBlock_sound rOK 2 762 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh764 : RowSpan rOK 764 766 :=
  rowBlock_sound rOK 2 764 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh766 : RowSpan rOK 766 768 :=
  rowBlock_sound rOK 2 766 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh768 : RowSpan rOK 768 770 :=
  rowBlock_sound rOK 2 768 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh770 : RowSpan rOK 770 772 :=
  rowBlock_sound rOK 2 770 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh772 : RowSpan rOK 772 774 :=
  rowBlock_sound rOK 2 772 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh774 : RowSpan rOK 774 776 :=
  rowBlock_sound rOK 2 774 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh776 : RowSpan rOK 776 778 :=
  rowBlock_sound rOK 2 776 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh778 : RowSpan rOK 778 780 :=
  rowBlock_sound rOK 2 778 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh780 : RowSpan rOK 780 782 :=
  rowBlock_sound rOK 2 780 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh782 : RowSpan rOK 782 784 :=
  rowBlock_sound rOK 2 782 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh784 : RowSpan rOK 784 786 :=
  rowBlock_sound rOK 2 784 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh786 : RowSpan rOK 786 788 :=
  rowBlock_sound rOK 2 786 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh788 : RowSpan rOK 788 790 :=
  rowBlock_sound rOK 2 788 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh790 : RowSpan rOK 790 792 :=
  rowBlock_sound rOK 2 790 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh792 : RowSpan rOK 792 794 :=
  rowBlock_sound rOK 2 792 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh794 : RowSpan rOK 794 796 :=
  rowBlock_sound rOK 2 794 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh796 : RowSpan rOK 796 798 :=
  rowBlock_sound rOK 2 796 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh798 : RowSpan rOK 798 800 :=
  rowBlock_sound rOK 2 798 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh800 : RowSpan rOK 800 802 :=
  rowBlock_sound rOK 2 800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh802 : RowSpan rOK 802 804 :=
  rowBlock_sound rOK 2 802 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh804 : RowSpan rOK 804 806 :=
  rowBlock_sound rOK 2 804 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh806 : RowSpan rOK 806 808 :=
  rowBlock_sound rOK 2 806 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh808 : RowSpan rOK 808 810 :=
  rowBlock_sound rOK 2 808 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh810 : RowSpan rOK 810 812 :=
  rowBlock_sound rOK 2 810 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh812 : RowSpan rOK 812 814 :=
  rowBlock_sound rOK 2 812 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh814 : RowSpan rOK 814 816 :=
  rowBlock_sound rOK 2 814 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh816 : RowSpan rOK 816 818 :=
  rowBlock_sound rOK 2 816 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh818 : RowSpan rOK 818 820 :=
  rowBlock_sound rOK 2 818 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh820 : RowSpan rOK 820 822 :=
  rowBlock_sound rOK 2 820 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh822 : RowSpan rOK 822 824 :=
  rowBlock_sound rOK 2 822 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh824 : RowSpan rOK 824 826 :=
  rowBlock_sound rOK 2 824 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh826 : RowSpan rOK 826 828 :=
  rowBlock_sound rOK 2 826 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh828 : RowSpan rOK 828 830 :=
  rowBlock_sound rOK 2 828 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh830 : RowSpan rOK 830 832 :=
  rowBlock_sound rOK 2 830 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh832 : RowSpan rOK 832 834 :=
  rowBlock_sound rOK 2 832 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh834 : RowSpan rOK 834 836 :=
  rowBlock_sound rOK 2 834 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh836 : RowSpan rOK 836 838 :=
  rowBlock_sound rOK 2 836 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh838 : RowSpan rOK 838 840 :=
  rowBlock_sound rOK 2 838 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh840 : RowSpan rOK 840 842 :=
  rowBlock_sound rOK 2 840 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh842 : RowSpan rOK 842 844 :=
  rowBlock_sound rOK 2 842 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh844 : RowSpan rOK 844 846 :=
  rowBlock_sound rOK 2 844 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh846 : RowSpan rOK 846 848 :=
  rowBlock_sound rOK 2 846 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh848 : RowSpan rOK 848 850 :=
  rowBlock_sound rOK 2 848 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh850 : RowSpan rOK 850 852 :=
  rowBlock_sound rOK 2 850 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh852 : RowSpan rOK 852 854 :=
  rowBlock_sound rOK 2 852 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh854 : RowSpan rOK 854 856 :=
  rowBlock_sound rOK 2 854 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh856 : RowSpan rOK 856 858 :=
  rowBlock_sound rOK 2 856 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh858 : RowSpan rOK 858 860 :=
  rowBlock_sound rOK 2 858 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh860 : RowSpan rOK 860 862 :=
  rowBlock_sound rOK 2 860 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh862 : RowSpan rOK 862 864 :=
  rowBlock_sound rOK 2 862 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh864 : RowSpan rOK 864 866 :=
  rowBlock_sound rOK 2 864 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh866 : RowSpan rOK 866 868 :=
  rowBlock_sound rOK 2 866 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh868 : RowSpan rOK 868 870 :=
  rowBlock_sound rOK 2 868 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh870 : RowSpan rOK 870 872 :=
  rowBlock_sound rOK 2 870 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh872 : RowSpan rOK 872 874 :=
  rowBlock_sound rOK 2 872 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh874 : RowSpan rOK 874 876 :=
  rowBlock_sound rOK 2 874 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh876 : RowSpan rOK 876 878 :=
  rowBlock_sound rOK 2 876 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh878 : RowSpan rOK 878 880 :=
  rowBlock_sound rOK 2 878 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh880 : RowSpan rOK 880 882 :=
  rowBlock_sound rOK 2 880 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh882 : RowSpan rOK 882 884 :=
  rowBlock_sound rOK 2 882 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh884 : RowSpan rOK 884 886 :=
  rowBlock_sound rOK 2 884 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh886 : RowSpan rOK 886 888 :=
  rowBlock_sound rOK 2 886 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh888 : RowSpan rOK 888 890 :=
  rowBlock_sound rOK 2 888 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh890 : RowSpan rOK 890 892 :=
  rowBlock_sound rOK 2 890 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh892 : RowSpan rOK 892 894 :=
  rowBlock_sound rOK 2 892 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh894 : RowSpan rOK 894 896 :=
  rowBlock_sound rOK 2 894 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh896 : RowSpan rOK 896 898 :=
  rowBlock_sound rOK 2 896 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh898 : RowSpan rOK 898 900 :=
  rowBlock_sound rOK 2 898 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh900 : RowSpan rOK 900 902 :=
  rowBlock_sound rOK 2 900 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh902 : RowSpan rOK 902 904 :=
  rowBlock_sound rOK 2 902 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh904 : RowSpan rOK 904 906 :=
  rowBlock_sound rOK 2 904 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh906 : RowSpan rOK 906 908 :=
  rowBlock_sound rOK 2 906 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh908 : RowSpan rOK 908 910 :=
  rowBlock_sound rOK 2 908 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh910 : RowSpan rOK 910 912 :=
  rowBlock_sound rOK 2 910 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh912 : RowSpan rOK 912 914 :=
  rowBlock_sound rOK 2 912 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh914 : RowSpan rOK 914 916 :=
  rowBlock_sound rOK 2 914 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh916 : RowSpan rOK 916 918 :=
  rowBlock_sound rOK 2 916 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh918 : RowSpan rOK 918 920 :=
  rowBlock_sound rOK 2 918 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh920 : RowSpan rOK 920 922 :=
  rowBlock_sound rOK 2 920 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh922 : RowSpan rOK 922 924 :=
  rowBlock_sound rOK 2 922 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh924 : RowSpan rOK 924 926 :=
  rowBlock_sound rOK 2 924 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh926 : RowSpan rOK 926 928 :=
  rowBlock_sound rOK 2 926 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh928 : RowSpan rOK 928 930 :=
  rowBlock_sound rOK 2 928 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh930 : RowSpan rOK 930 932 :=
  rowBlock_sound rOK 2 930 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh932 : RowSpan rOK 932 934 :=
  rowBlock_sound rOK 2 932 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh934 : RowSpan rOK 934 936 :=
  rowBlock_sound rOK 2 934 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh936 : RowSpan rOK 936 938 :=
  rowBlock_sound rOK 2 936 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh938 : RowSpan rOK 938 940 :=
  rowBlock_sound rOK 2 938 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh940 : RowSpan rOK 940 942 :=
  rowBlock_sound rOK 2 940 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh942 : RowSpan rOK 942 944 :=
  rowBlock_sound rOK 2 942 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh944 : RowSpan rOK 944 946 :=
  rowBlock_sound rOK 2 944 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh946 : RowSpan rOK 946 948 :=
  rowBlock_sound rOK 2 946 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh948 : RowSpan rOK 948 950 :=
  rowBlock_sound rOK 2 948 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh950 : RowSpan rOK 950 952 :=
  rowBlock_sound rOK 2 950 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh952 : RowSpan rOK 952 954 :=
  rowBlock_sound rOK 2 952 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh954 : RowSpan rOK 954 956 :=
  rowBlock_sound rOK 2 954 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh956 : RowSpan rOK 956 958 :=
  rowBlock_sound rOK 2 956 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh958 : RowSpan rOK 958 960 :=
  rowBlock_sound rOK 2 958 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh960 : RowSpan rOK 960 962 :=
  rowBlock_sound rOK 2 960 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh962 : RowSpan rOK 962 964 :=
  rowBlock_sound rOK 2 962 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh964 : RowSpan rOK 964 966 :=
  rowBlock_sound rOK 2 964 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh966 : RowSpan rOK 966 968 :=
  rowBlock_sound rOK 2 966 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh968 : RowSpan rOK 968 970 :=
  rowBlock_sound rOK 2 968 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh970 : RowSpan rOK 970 972 :=
  rowBlock_sound rOK 2 970 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh972 : RowSpan rOK 972 974 :=
  rowBlock_sound rOK 2 972 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh974 : RowSpan rOK 974 976 :=
  rowBlock_sound rOK 2 974 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh976 : RowSpan rOK 976 978 :=
  rowBlock_sound rOK 2 976 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh978 : RowSpan rOK 978 980 :=
  rowBlock_sound rOK 2 978 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh980 : RowSpan rOK 980 982 :=
  rowBlock_sound rOK 2 980 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh982 : RowSpan rOK 982 984 :=
  rowBlock_sound rOK 2 982 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh984 : RowSpan rOK 984 986 :=
  rowBlock_sound rOK 2 984 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh986 : RowSpan rOK 986 988 :=
  rowBlock_sound rOK 2 986 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh988 : RowSpan rOK 988 990 :=
  rowBlock_sound rOK 2 988 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh990 : RowSpan rOK 990 992 :=
  rowBlock_sound rOK 2 990 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh992 : RowSpan rOK 992 994 :=
  rowBlock_sound rOK 2 992 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh994 : RowSpan rOK 994 996 :=
  rowBlock_sound rOK 2 994 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh996 : RowSpan rOK 996 998 :=
  rowBlock_sound rOK 2 996 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh998 : RowSpan rOK 998 1000 :=
  rowBlock_sound rOK 2 998 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1000 : RowSpan rOK 1000 1002 :=
  rowBlock_sound rOK 2 1000 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1002 : RowSpan rOK 1002 1004 :=
  rowBlock_sound rOK 2 1002 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1004 : RowSpan rOK 1004 1006 :=
  rowBlock_sound rOK 2 1004 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1006 : RowSpan rOK 1006 1008 :=
  rowBlock_sound rOK 2 1006 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1008 : RowSpan rOK 1008 1010 :=
  rowBlock_sound rOK 2 1008 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1010 : RowSpan rOK 1010 1012 :=
  rowBlock_sound rOK 2 1010 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1012 : RowSpan rOK 1012 1014 :=
  rowBlock_sound rOK 2 1012 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1014 : RowSpan rOK 1014 1016 :=
  rowBlock_sound rOK 2 1014 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1016 : RowSpan rOK 1016 1018 :=
  rowBlock_sound rOK 2 1016 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1018 : RowSpan rOK 1018 1020 :=
  rowBlock_sound rOK 2 1018 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1020 : RowSpan rOK 1020 1022 :=
  rowBlock_sound rOK 2 1020 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1022 : RowSpan rOK 1022 1024 :=
  rowBlock_sound rOK 2 1022 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1024 : RowSpan rOK 1024 1026 :=
  rowBlock_sound rOK 2 1024 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1026 : RowSpan rOK 1026 1028 :=
  rowBlock_sound rOK 2 1026 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1028 : RowSpan rOK 1028 1030 :=
  rowBlock_sound rOK 2 1028 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1030 : RowSpan rOK 1030 1032 :=
  rowBlock_sound rOK 2 1030 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1032 : RowSpan rOK 1032 1034 :=
  rowBlock_sound rOK 2 1032 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1034 : RowSpan rOK 1034 1036 :=
  rowBlock_sound rOK 2 1034 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1036 : RowSpan rOK 1036 1038 :=
  rowBlock_sound rOK 2 1036 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1038 : RowSpan rOK 1038 1040 :=
  rowBlock_sound rOK 2 1038 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1040 : RowSpan rOK 1040 1042 :=
  rowBlock_sound rOK 2 1040 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1042 : RowSpan rOK 1042 1044 :=
  rowBlock_sound rOK 2 1042 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1044 : RowSpan rOK 1044 1046 :=
  rowBlock_sound rOK 2 1044 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1046 : RowSpan rOK 1046 1048 :=
  rowBlock_sound rOK 2 1046 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1048 : RowSpan rOK 1048 1050 :=
  rowBlock_sound rOK 2 1048 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1050 : RowSpan rOK 1050 1052 :=
  rowBlock_sound rOK 2 1050 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1052 : RowSpan rOK 1052 1054 :=
  rowBlock_sound rOK 2 1052 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1054 : RowSpan rOK 1054 1056 :=
  rowBlock_sound rOK 2 1054 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1056 : RowSpan rOK 1056 1058 :=
  rowBlock_sound rOK 2 1056 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1058 : RowSpan rOK 1058 1060 :=
  rowBlock_sound rOK 2 1058 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1060 : RowSpan rOK 1060 1062 :=
  rowBlock_sound rOK 2 1060 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1062 : RowSpan rOK 1062 1064 :=
  rowBlock_sound rOK 2 1062 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1064 : RowSpan rOK 1064 1066 :=
  rowBlock_sound rOK 2 1064 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1066 : RowSpan rOK 1066 1068 :=
  rowBlock_sound rOK 2 1066 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1068 : RowSpan rOK 1068 1070 :=
  rowBlock_sound rOK 2 1068 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1070 : RowSpan rOK 1070 1072 :=
  rowBlock_sound rOK 2 1070 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1072 : RowSpan rOK 1072 1074 :=
  rowBlock_sound rOK 2 1072 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1074 : RowSpan rOK 1074 1076 :=
  rowBlock_sound rOK 2 1074 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1076 : RowSpan rOK 1076 1078 :=
  rowBlock_sound rOK 2 1076 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1078 : RowSpan rOK 1078 1080 :=
  rowBlock_sound rOK 2 1078 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1080 : RowSpan rOK 1080 1082 :=
  rowBlock_sound rOK 2 1080 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1082 : RowSpan rOK 1082 1084 :=
  rowBlock_sound rOK 2 1082 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1084 : RowSpan rOK 1084 1086 :=
  rowBlock_sound rOK 2 1084 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1086 : RowSpan rOK 1086 1088 :=
  rowBlock_sound rOK 2 1086 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1088 : RowSpan rOK 1088 1090 :=
  rowBlock_sound rOK 2 1088 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1090 : RowSpan rOK 1090 1092 :=
  rowBlock_sound rOK 2 1090 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1092 : RowSpan rOK 1092 1094 :=
  rowBlock_sound rOK 2 1092 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1094 : RowSpan rOK 1094 1096 :=
  rowBlock_sound rOK 2 1094 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1096 : RowSpan rOK 1096 1098 :=
  rowBlock_sound rOK 2 1096 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1098 : RowSpan rOK 1098 1100 :=
  rowBlock_sound rOK 2 1098 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1100 : RowSpan rOK 1100 1102 :=
  rowBlock_sound rOK 2 1100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1102 : RowSpan rOK 1102 1104 :=
  rowBlock_sound rOK 2 1102 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1104 : RowSpan rOK 1104 1106 :=
  rowBlock_sound rOK 2 1104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1106 : RowSpan rOK 1106 1108 :=
  rowBlock_sound rOK 2 1106 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1108 : RowSpan rOK 1108 1110 :=
  rowBlock_sound rOK 2 1108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1110 : RowSpan rOK 1110 1112 :=
  rowBlock_sound rOK 2 1110 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1112 : RowSpan rOK 1112 1114 :=
  rowBlock_sound rOK 2 1112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1114 : RowSpan rOK 1114 1116 :=
  rowBlock_sound rOK 2 1114 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1116 : RowSpan rOK 1116 1118 :=
  rowBlock_sound rOK 2 1116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1118 : RowSpan rOK 1118 1120 :=
  rowBlock_sound rOK 2 1118 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1120 : RowSpan rOK 1120 1122 :=
  rowBlock_sound rOK 2 1120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1122 : RowSpan rOK 1122 1124 :=
  rowBlock_sound rOK 2 1122 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1124 : RowSpan rOK 1124 1126 :=
  rowBlock_sound rOK 2 1124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1126 : RowSpan rOK 1126 1128 :=
  rowBlock_sound rOK 2 1126 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1128 : RowSpan rOK 1128 1130 :=
  rowBlock_sound rOK 2 1128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1130 : RowSpan rOK 1130 1132 :=
  rowBlock_sound rOK 2 1130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1132 : RowSpan rOK 1132 1134 :=
  rowBlock_sound rOK 2 1132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1134 : RowSpan rOK 1134 1136 :=
  rowBlock_sound rOK 2 1134 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1136 : RowSpan rOK 1136 1138 :=
  rowBlock_sound rOK 2 1136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1138 : RowSpan rOK 1138 1140 :=
  rowBlock_sound rOK 2 1138 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1140 : RowSpan rOK 1140 1142 :=
  rowBlock_sound rOK 2 1140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1142 : RowSpan rOK 1142 1144 :=
  rowBlock_sound rOK 2 1142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1144 : RowSpan rOK 1144 1146 :=
  rowBlock_sound rOK 2 1144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1146 : RowSpan rOK 1146 1148 :=
  rowBlock_sound rOK 2 1146 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1148 : RowSpan rOK 1148 1150 :=
  rowBlock_sound rOK 2 1148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1150 : RowSpan rOK 1150 1152 :=
  rowBlock_sound rOK 2 1150 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1152 : RowSpan rOK 1152 1154 :=
  rowBlock_sound rOK 2 1152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1154 : RowSpan rOK 1154 1156 :=
  rowBlock_sound rOK 2 1154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1156 : RowSpan rOK 1156 1158 :=
  rowBlock_sound rOK 2 1156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1158 : RowSpan rOK 1158 1160 :=
  rowBlock_sound rOK 2 1158 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1160 : RowSpan rOK 1160 1162 :=
  rowBlock_sound rOK 2 1160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1162 : RowSpan rOK 1162 1164 :=
  rowBlock_sound rOK 2 1162 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1164 : RowSpan rOK 1164 1166 :=
  rowBlock_sound rOK 2 1164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1166 : RowSpan rOK 1166 1168 :=
  rowBlock_sound rOK 2 1166 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1168 : RowSpan rOK 1168 1170 :=
  rowBlock_sound rOK 2 1168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1170 : RowSpan rOK 1170 1172 :=
  rowBlock_sound rOK 2 1170 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1172 : RowSpan rOK 1172 1174 :=
  rowBlock_sound rOK 2 1172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1174 : RowSpan rOK 1174 1176 :=
  rowBlock_sound rOK 2 1174 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1176 : RowSpan rOK 1176 1178 :=
  rowBlock_sound rOK 2 1176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1178 : RowSpan rOK 1178 1180 :=
  rowBlock_sound rOK 2 1178 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1180 : RowSpan rOK 1180 1182 :=
  rowBlock_sound rOK 2 1180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1182 : RowSpan rOK 1182 1184 :=
  rowBlock_sound rOK 2 1182 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1184 : RowSpan rOK 1184 1186 :=
  rowBlock_sound rOK 2 1184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1186 : RowSpan rOK 1186 1188 :=
  rowBlock_sound rOK 2 1186 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1188 : RowSpan rOK 1188 1190 :=
  rowBlock_sound rOK 2 1188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1190 : RowSpan rOK 1190 1192 :=
  rowBlock_sound rOK 2 1190 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1192 : RowSpan rOK 1192 1194 :=
  rowBlock_sound rOK 2 1192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1194 : RowSpan rOK 1194 1196 :=
  rowBlock_sound rOK 2 1194 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1196 : RowSpan rOK 1196 1198 :=
  rowBlock_sound rOK 2 1196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1198 : RowSpan rOK 1198 1200 :=
  rowBlock_sound rOK 2 1198 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1200 : RowSpan rOK 1200 1202 :=
  rowBlock_sound rOK 2 1200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1202 : RowSpan rOK 1202 1204 :=
  rowBlock_sound rOK 2 1202 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1204 : RowSpan rOK 1204 1206 :=
  rowBlock_sound rOK 2 1204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1206 : RowSpan rOK 1206 1208 :=
  rowBlock_sound rOK 2 1206 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1208 : RowSpan rOK 1208 1210 :=
  rowBlock_sound rOK 2 1208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1210 : RowSpan rOK 1210 1212 :=
  rowBlock_sound rOK 2 1210 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1212 : RowSpan rOK 1212 1214 :=
  rowBlock_sound rOK 2 1212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1214 : RowSpan rOK 1214 1216 :=
  rowBlock_sound rOK 2 1214 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1216 : RowSpan rOK 1216 1218 :=
  rowBlock_sound rOK 2 1216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1218 : RowSpan rOK 1218 1220 :=
  rowBlock_sound rOK 2 1218 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1220 : RowSpan rOK 1220 1222 :=
  rowBlock_sound rOK 2 1220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1222 : RowSpan rOK 1222 1224 :=
  rowBlock_sound rOK 2 1222 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1224 : RowSpan rOK 1224 1226 :=
  rowBlock_sound rOK 2 1224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1226 : RowSpan rOK 1226 1228 :=
  rowBlock_sound rOK 2 1226 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1228 : RowSpan rOK 1228 1230 :=
  rowBlock_sound rOK 2 1228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1230 : RowSpan rOK 1230 1232 :=
  rowBlock_sound rOK 2 1230 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1232 : RowSpan rOK 1232 1234 :=
  rowBlock_sound rOK 2 1232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1234 : RowSpan rOK 1234 1236 :=
  rowBlock_sound rOK 2 1234 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1236 : RowSpan rOK 1236 1238 :=
  rowBlock_sound rOK 2 1236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1238 : RowSpan rOK 1238 1240 :=
  rowBlock_sound rOK 2 1238 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1240 : RowSpan rOK 1240 1242 :=
  rowBlock_sound rOK 2 1240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1242 : RowSpan rOK 1242 1244 :=
  rowBlock_sound rOK 2 1242 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1244 : RowSpan rOK 1244 1246 :=
  rowBlock_sound rOK 2 1244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1246 : RowSpan rOK 1246 1248 :=
  rowBlock_sound rOK 2 1246 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1248 : RowSpan rOK 1248 1250 :=
  rowBlock_sound rOK 2 1248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1250 : RowSpan rOK 1250 1252 :=
  rowBlock_sound rOK 2 1250 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1252 : RowSpan rOK 1252 1254 :=
  rowBlock_sound rOK 2 1252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1254 : RowSpan rOK 1254 1256 :=
  rowBlock_sound rOK 2 1254 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1256 : RowSpan rOK 1256 1258 :=
  rowBlock_sound rOK 2 1256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1258 : RowSpan rOK 1258 1260 :=
  rowBlock_sound rOK 2 1258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1260 : RowSpan rOK 1260 1262 :=
  rowBlock_sound rOK 2 1260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1262 : RowSpan rOK 1262 1264 :=
  rowBlock_sound rOK 2 1262 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1264 : RowSpan rOK 1264 1266 :=
  rowBlock_sound rOK 2 1264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1266 : RowSpan rOK 1266 1268 :=
  rowBlock_sound rOK 2 1266 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1268 : RowSpan rOK 1268 1270 :=
  rowBlock_sound rOK 2 1268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1270 : RowSpan rOK 1270 1272 :=
  rowBlock_sound rOK 2 1270 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1272 : RowSpan rOK 1272 1274 :=
  rowBlock_sound rOK 2 1272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1274 : RowSpan rOK 1274 1276 :=
  rowBlock_sound rOK 2 1274 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1276 : RowSpan rOK 1276 1278 :=
  rowBlock_sound rOK 2 1276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1278 : RowSpan rOK 1278 1280 :=
  rowBlock_sound rOK 2 1278 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1280 : RowSpan rOK 1280 1282 :=
  rowBlock_sound rOK 2 1280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1282 : RowSpan rOK 1282 1284 :=
  rowBlock_sound rOK 2 1282 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1284 : RowSpan rOK 1284 1286 :=
  rowBlock_sound rOK 2 1284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1286 : RowSpan rOK 1286 1288 :=
  rowBlock_sound rOK 2 1286 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1288 : RowSpan rOK 1288 1290 :=
  rowBlock_sound rOK 2 1288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1290 : RowSpan rOK 1290 1292 :=
  rowBlock_sound rOK 2 1290 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1292 : RowSpan rOK 1292 1294 :=
  rowBlock_sound rOK 2 1292 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1294 : RowSpan rOK 1294 1296 :=
  rowBlock_sound rOK 2 1294 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1296 : RowSpan rOK 1296 1298 :=
  rowBlock_sound rOK 2 1296 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1298 : RowSpan rOK 1298 1300 :=
  rowBlock_sound rOK 2 1298 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1300 : RowSpan rOK 1300 1302 :=
  rowBlock_sound rOK 2 1300 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1302 : RowSpan rOK 1302 1304 :=
  rowBlock_sound rOK 2 1302 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1304 : RowSpan rOK 1304 1306 :=
  rowBlock_sound rOK 2 1304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1306 : RowSpan rOK 1306 1308 :=
  rowBlock_sound rOK 2 1306 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1308 : RowSpan rOK 1308 1310 :=
  rowBlock_sound rOK 2 1308 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1310 : RowSpan rOK 1310 1312 :=
  rowBlock_sound rOK 2 1310 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1312 : RowSpan rOK 1312 1314 :=
  rowBlock_sound rOK 2 1312 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1314 : RowSpan rOK 1314 1316 :=
  rowBlock_sound rOK 2 1314 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1316 : RowSpan rOK 1316 1318 :=
  rowBlock_sound rOK 2 1316 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1318 : RowSpan rOK 1318 1320 :=
  rowBlock_sound rOK 2 1318 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1320 : RowSpan rOK 1320 1322 :=
  rowBlock_sound rOK 2 1320 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1322 : RowSpan rOK 1322 1324 :=
  rowBlock_sound rOK 2 1322 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1324 : RowSpan rOK 1324 1326 :=
  rowBlock_sound rOK 2 1324 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1326 : RowSpan rOK 1326 1328 :=
  rowBlock_sound rOK 2 1326 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1328 : RowSpan rOK 1328 1330 :=
  rowBlock_sound rOK 2 1328 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1330 : RowSpan rOK 1330 1332 :=
  rowBlock_sound rOK 2 1330 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1332 : RowSpan rOK 1332 1334 :=
  rowBlock_sound rOK 2 1332 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1334 : RowSpan rOK 1334 1336 :=
  rowBlock_sound rOK 2 1334 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1336 : RowSpan rOK 1336 1338 :=
  rowBlock_sound rOK 2 1336 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1338 : RowSpan rOK 1338 1340 :=
  rowBlock_sound rOK 2 1338 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1340 : RowSpan rOK 1340 1342 :=
  rowBlock_sound rOK 2 1340 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1342 : RowSpan rOK 1342 1344 :=
  rowBlock_sound rOK 2 1342 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1344 : RowSpan rOK 1344 1346 :=
  rowBlock_sound rOK 2 1344 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1346 : RowSpan rOK 1346 1348 :=
  rowBlock_sound rOK 2 1346 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1348 : RowSpan rOK 1348 1350 :=
  rowBlock_sound rOK 2 1348 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1350 : RowSpan rOK 1350 1352 :=
  rowBlock_sound rOK 2 1350 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1352 : RowSpan rOK 1352 1354 :=
  rowBlock_sound rOK 2 1352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1354 : RowSpan rOK 1354 1356 :=
  rowBlock_sound rOK 2 1354 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1356 : RowSpan rOK 1356 1358 :=
  rowBlock_sound rOK 2 1356 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1358 : RowSpan rOK 1358 1360 :=
  rowBlock_sound rOK 2 1358 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1360 : RowSpan rOK 1360 1362 :=
  rowBlock_sound rOK 2 1360 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1362 : RowSpan rOK 1362 1364 :=
  rowBlock_sound rOK 2 1362 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1364 : RowSpan rOK 1364 1366 :=
  rowBlock_sound rOK 2 1364 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1366 : RowSpan rOK 1366 1368 :=
  rowBlock_sound rOK 2 1366 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1368 : RowSpan rOK 1368 1370 :=
  rowBlock_sound rOK 2 1368 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1370 : RowSpan rOK 1370 1372 :=
  rowBlock_sound rOK 2 1370 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1372 : RowSpan rOK 1372 1374 :=
  rowBlock_sound rOK 2 1372 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1374 : RowSpan rOK 1374 1376 :=
  rowBlock_sound rOK 2 1374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1376 : RowSpan rOK 1376 1378 :=
  rowBlock_sound rOK 2 1376 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1378 : RowSpan rOK 1378 1380 :=
  rowBlock_sound rOK 2 1378 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1380 : RowSpan rOK 1380 1382 :=
  rowBlock_sound rOK 2 1380 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1382 : RowSpan rOK 1382 1384 :=
  rowBlock_sound rOK 2 1382 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1384 : RowSpan rOK 1384 1386 :=
  rowBlock_sound rOK 2 1384 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1386 : RowSpan rOK 1386 1388 :=
  rowBlock_sound rOK 2 1386 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1388 : RowSpan rOK 1388 1390 :=
  rowBlock_sound rOK 2 1388 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1390 : RowSpan rOK 1390 1392 :=
  rowBlock_sound rOK 2 1390 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1392 : RowSpan rOK 1392 1394 :=
  rowBlock_sound rOK 2 1392 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1394 : RowSpan rOK 1394 1396 :=
  rowBlock_sound rOK 2 1394 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1396 : RowSpan rOK 1396 1398 :=
  rowBlock_sound rOK 2 1396 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1398 : RowSpan rOK 1398 1400 :=
  rowBlock_sound rOK 2 1398 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1400 : RowSpan rOK 1400 1402 :=
  rowBlock_sound rOK 2 1400 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1402 : RowSpan rOK 1402 1404 :=
  rowBlock_sound rOK 2 1402 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1404 : RowSpan rOK 1404 1406 :=
  rowBlock_sound rOK 2 1404 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1406 : RowSpan rOK 1406 1408 :=
  rowBlock_sound rOK 2 1406 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1408 : RowSpan rOK 1408 1410 :=
  rowBlock_sound rOK 2 1408 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1410 : RowSpan rOK 1410 1412 :=
  rowBlock_sound rOK 2 1410 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1412 : RowSpan rOK 1412 1414 :=
  rowBlock_sound rOK 2 1412 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1414 : RowSpan rOK 1414 1416 :=
  rowBlock_sound rOK 2 1414 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1416 : RowSpan rOK 1416 1418 :=
  rowBlock_sound rOK 2 1416 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1418 : RowSpan rOK 1418 1420 :=
  rowBlock_sound rOK 2 1418 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1420 : RowSpan rOK 1420 1422 :=
  rowBlock_sound rOK 2 1420 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1422 : RowSpan rOK 1422 1424 :=
  rowBlock_sound rOK 2 1422 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1424 : RowSpan rOK 1424 1426 :=
  rowBlock_sound rOK 2 1424 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1426 : RowSpan rOK 1426 1428 :=
  rowBlock_sound rOK 2 1426 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1428 : RowSpan rOK 1428 1430 :=
  rowBlock_sound rOK 2 1428 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1430 : RowSpan rOK 1430 1432 :=
  rowBlock_sound rOK 2 1430 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1432 : RowSpan rOK 1432 1434 :=
  rowBlock_sound rOK 2 1432 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1434 : RowSpan rOK 1434 1436 :=
  rowBlock_sound rOK 2 1434 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1436 : RowSpan rOK 1436 1438 :=
  rowBlock_sound rOK 2 1436 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1438 : RowSpan rOK 1438 1440 :=
  rowBlock_sound rOK 2 1438 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1440 : RowSpan rOK 1440 1442 :=
  rowBlock_sound rOK 2 1440 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1442 : RowSpan rOK 1442 1444 :=
  rowBlock_sound rOK 2 1442 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1444 : RowSpan rOK 1444 1446 :=
  rowBlock_sound rOK 2 1444 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1446 : RowSpan rOK 1446 1448 :=
  rowBlock_sound rOK 2 1446 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1448 : RowSpan rOK 1448 1450 :=
  rowBlock_sound rOK 2 1448 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1450 : RowSpan rOK 1450 1452 :=
  rowBlock_sound rOK 2 1450 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1452 : RowSpan rOK 1452 1454 :=
  rowBlock_sound rOK 2 1452 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1454 : RowSpan rOK 1454 1456 :=
  rowBlock_sound rOK 2 1454 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1456 : RowSpan rOK 1456 1458 :=
  rowBlock_sound rOK 2 1456 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1458 : RowSpan rOK 1458 1460 :=
  rowBlock_sound rOK 2 1458 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1460 : RowSpan rOK 1460 1462 :=
  rowBlock_sound rOK 2 1460 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1462 : RowSpan rOK 1462 1464 :=
  rowBlock_sound rOK 2 1462 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1464 : RowSpan rOK 1464 1466 :=
  rowBlock_sound rOK 2 1464 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1466 : RowSpan rOK 1466 1468 :=
  rowBlock_sound rOK 2 1466 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1468 : RowSpan rOK 1468 1470 :=
  rowBlock_sound rOK 2 1468 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1470 : RowSpan rOK 1470 1472 :=
  rowBlock_sound rOK 2 1470 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1472 : RowSpan rOK 1472 1474 :=
  rowBlock_sound rOK 2 1472 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1474 : RowSpan rOK 1474 1476 :=
  rowBlock_sound rOK 2 1474 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1476 : RowSpan rOK 1476 1478 :=
  rowBlock_sound rOK 2 1476 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1478 : RowSpan rOK 1478 1480 :=
  rowBlock_sound rOK 2 1478 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1480 : RowSpan rOK 1480 1482 :=
  rowBlock_sound rOK 2 1480 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1482 : RowSpan rOK 1482 1484 :=
  rowBlock_sound rOK 2 1482 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1484 : RowSpan rOK 1484 1486 :=
  rowBlock_sound rOK 2 1484 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1486 : RowSpan rOK 1486 1488 :=
  rowBlock_sound rOK 2 1486 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1488 : RowSpan rOK 1488 1490 :=
  rowBlock_sound rOK 2 1488 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1490 : RowSpan rOK 1490 1492 :=
  rowBlock_sound rOK 2 1490 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1492 : RowSpan rOK 1492 1494 :=
  rowBlock_sound rOK 2 1492 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1494 : RowSpan rOK 1494 1496 :=
  rowBlock_sound rOK 2 1494 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1496 : RowSpan rOK 1496 1498 :=
  rowBlock_sound rOK 2 1496 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1498 : RowSpan rOK 1498 1500 :=
  rowBlock_sound rOK 2 1498 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1500 : RowSpan rOK 1500 1502 :=
  rowBlock_sound rOK 2 1500 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1502 : RowSpan rOK 1502 1504 :=
  rowBlock_sound rOK 2 1502 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1504 : RowSpan rOK 1504 1506 :=
  rowBlock_sound rOK 2 1504 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1506 : RowSpan rOK 1506 1508 :=
  rowBlock_sound rOK 2 1506 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1508 : RowSpan rOK 1508 1510 :=
  rowBlock_sound rOK 2 1508 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1510 : RowSpan rOK 1510 1512 :=
  rowBlock_sound rOK 2 1510 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1512 : RowSpan rOK 1512 1514 :=
  rowBlock_sound rOK 2 1512 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1514 : RowSpan rOK 1514 1516 :=
  rowBlock_sound rOK 2 1514 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1516 : RowSpan rOK 1516 1518 :=
  rowBlock_sound rOK 2 1516 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1518 : RowSpan rOK 1518 1520 :=
  rowBlock_sound rOK 2 1518 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1520 : RowSpan rOK 1520 1522 :=
  rowBlock_sound rOK 2 1520 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1522 : RowSpan rOK 1522 1524 :=
  rowBlock_sound rOK 2 1522 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1524 : RowSpan rOK 1524 1526 :=
  rowBlock_sound rOK 2 1524 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1526 : RowSpan rOK 1526 1528 :=
  rowBlock_sound rOK 2 1526 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1528 : RowSpan rOK 1528 1530 :=
  rowBlock_sound rOK 2 1528 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1530 : RowSpan rOK 1530 1532 :=
  rowBlock_sound rOK 2 1530 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1532 : RowSpan rOK 1532 1534 :=
  rowBlock_sound rOK 2 1532 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1534 : RowSpan rOK 1534 1536 :=
  rowBlock_sound rOK 2 1534 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1536 : RowSpan rOK 1536 1538 :=
  rowBlock_sound rOK 2 1536 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1538 : RowSpan rOK 1538 1540 :=
  rowBlock_sound rOK 2 1538 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1540 : RowSpan rOK 1540 1542 :=
  rowBlock_sound rOK 2 1540 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1542 : RowSpan rOK 1542 1544 :=
  rowBlock_sound rOK 2 1542 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1544 : RowSpan rOK 1544 1546 :=
  rowBlock_sound rOK 2 1544 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1546 : RowSpan rOK 1546 1548 :=
  rowBlock_sound rOK 2 1546 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1548 : RowSpan rOK 1548 1550 :=
  rowBlock_sound rOK 2 1548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1550 : RowSpan rOK 1550 1552 :=
  rowBlock_sound rOK 2 1550 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1552 : RowSpan rOK 1552 1554 :=
  rowBlock_sound rOK 2 1552 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1554 : RowSpan rOK 1554 1556 :=
  rowBlock_sound rOK 2 1554 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1556 : RowSpan rOK 1556 1558 :=
  rowBlock_sound rOK 2 1556 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1558 : RowSpan rOK 1558 1560 :=
  rowBlock_sound rOK 2 1558 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1560 : RowSpan rOK 1560 1562 :=
  rowBlock_sound rOK 2 1560 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1562 : RowSpan rOK 1562 1564 :=
  rowBlock_sound rOK 2 1562 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1564 : RowSpan rOK 1564 1566 :=
  rowBlock_sound rOK 2 1564 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1566 : RowSpan rOK 1566 1568 :=
  rowBlock_sound rOK 2 1566 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1568 : RowSpan rOK 1568 1570 :=
  rowBlock_sound rOK 2 1568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1570 : RowSpan rOK 1570 1572 :=
  rowBlock_sound rOK 2 1570 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1572 : RowSpan rOK 1572 1574 :=
  rowBlock_sound rOK 2 1572 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1574 : RowSpan rOK 1574 1576 :=
  rowBlock_sound rOK 2 1574 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1576 : RowSpan rOK 1576 1578 :=
  rowBlock_sound rOK 2 1576 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1578 : RowSpan rOK 1578 1580 :=
  rowBlock_sound rOK 2 1578 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1580 : RowSpan rOK 1580 1582 :=
  rowBlock_sound rOK 2 1580 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1582 : RowSpan rOK 1582 1584 :=
  rowBlock_sound rOK 2 1582 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1584 : RowSpan rOK 1584 1586 :=
  rowBlock_sound rOK 2 1584 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1586 : RowSpan rOK 1586 1588 :=
  rowBlock_sound rOK 2 1586 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1588 : RowSpan rOK 1588 1590 :=
  rowBlock_sound rOK 2 1588 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1590 : RowSpan rOK 1590 1592 :=
  rowBlock_sound rOK 2 1590 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1592 : RowSpan rOK 1592 1594 :=
  rowBlock_sound rOK 2 1592 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1594 : RowSpan rOK 1594 1596 :=
  rowBlock_sound rOK 2 1594 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1596 : RowSpan rOK 1596 1598 :=
  rowBlock_sound rOK 2 1596 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1598 : RowSpan rOK 1598 1600 :=
  rowBlock_sound rOK 2 1598 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1600 : RowSpan rOK 1600 1602 :=
  rowBlock_sound rOK 2 1600 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1602 : RowSpan rOK 1602 1604 :=
  rowBlock_sound rOK 2 1602 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1604 : RowSpan rOK 1604 1606 :=
  rowBlock_sound rOK 2 1604 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1606 : RowSpan rOK 1606 1608 :=
  rowBlock_sound rOK 2 1606 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1608 : RowSpan rOK 1608 1610 :=
  rowBlock_sound rOK 2 1608 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1610 : RowSpan rOK 1610 1612 :=
  rowBlock_sound rOK 2 1610 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1612 : RowSpan rOK 1612 1614 :=
  rowBlock_sound rOK 2 1612 (by decide +kernel)

private theorem rAll : RowSpan rOK 0 1614 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh0 (RowSpan.join rh2 rh4)) (RowSpan.join rh6 (RowSpan.join rh8 rh10))) (RowSpan.join (RowSpan.join rh12 (RowSpan.join rh14 rh16)) (RowSpan.join rh18 (RowSpan.join rh20 rh22)))) (RowSpan.join (RowSpan.join (RowSpan.join rh24 (RowSpan.join rh26 rh28)) (RowSpan.join rh30 (RowSpan.join rh32 rh34))) (RowSpan.join (RowSpan.join rh36 (RowSpan.join rh38 rh40)) (RowSpan.join (RowSpan.join rh42 rh44) (RowSpan.join rh46 rh48))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh50 (RowSpan.join rh52 rh54)) (RowSpan.join rh56 (RowSpan.join rh58 rh60))) (RowSpan.join (RowSpan.join rh62 (RowSpan.join rh64 rh66)) (RowSpan.join rh68 (RowSpan.join rh70 rh72)))) (RowSpan.join (RowSpan.join (RowSpan.join rh74 (RowSpan.join rh76 rh78)) (RowSpan.join rh80 (RowSpan.join rh82 rh84))) (RowSpan.join (RowSpan.join rh86 (RowSpan.join rh88 rh90)) (RowSpan.join (RowSpan.join rh92 rh94) (RowSpan.join rh96 rh98)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh100 (RowSpan.join rh102 rh104)) (RowSpan.join rh106 (RowSpan.join rh108 rh110))) (RowSpan.join (RowSpan.join rh112 (RowSpan.join rh114 rh116)) (RowSpan.join rh118 (RowSpan.join rh120 rh122)))) (RowSpan.join (RowSpan.join (RowSpan.join rh124 (RowSpan.join rh126 rh128)) (RowSpan.join rh130 (RowSpan.join rh132 rh134))) (RowSpan.join (RowSpan.join rh136 (RowSpan.join rh138 rh140)) (RowSpan.join (RowSpan.join rh142 rh144) (RowSpan.join rh146 rh148))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh150 (RowSpan.join rh152 rh154)) (RowSpan.join rh156 (RowSpan.join rh158 rh160))) (RowSpan.join (RowSpan.join rh162 (RowSpan.join rh164 rh166)) (RowSpan.join rh168 (RowSpan.join rh170 rh172)))) (RowSpan.join (RowSpan.join (RowSpan.join rh174 (RowSpan.join rh176 rh178)) (RowSpan.join rh180 (RowSpan.join rh182 rh184))) (RowSpan.join (RowSpan.join rh186 (RowSpan.join rh188 rh190)) (RowSpan.join (RowSpan.join rh192 rh194) (RowSpan.join rh196 rh198))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh200 (RowSpan.join rh202 rh204)) (RowSpan.join rh206 (RowSpan.join rh208 rh210))) (RowSpan.join (RowSpan.join rh212 (RowSpan.join rh214 rh216)) (RowSpan.join rh218 (RowSpan.join rh220 rh222)))) (RowSpan.join (RowSpan.join (RowSpan.join rh224 (RowSpan.join rh226 rh228)) (RowSpan.join rh230 (RowSpan.join rh232 rh234))) (RowSpan.join (RowSpan.join rh236 (RowSpan.join rh238 rh240)) (RowSpan.join (RowSpan.join rh242 rh244) (RowSpan.join rh246 rh248))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh250 (RowSpan.join rh252 rh254)) (RowSpan.join rh256 (RowSpan.join rh258 rh260))) (RowSpan.join (RowSpan.join rh262 (RowSpan.join rh264 rh266)) (RowSpan.join rh268 (RowSpan.join rh270 rh272)))) (RowSpan.join (RowSpan.join (RowSpan.join rh274 (RowSpan.join rh276 rh278)) (RowSpan.join rh280 (RowSpan.join rh282 rh284))) (RowSpan.join (RowSpan.join rh286 (RowSpan.join rh288 rh290)) (RowSpan.join (RowSpan.join rh292 rh294) (RowSpan.join rh296 rh298)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh300 (RowSpan.join rh302 rh304)) (RowSpan.join rh306 (RowSpan.join rh308 rh310))) (RowSpan.join (RowSpan.join rh312 (RowSpan.join rh314 rh316)) (RowSpan.join rh318 (RowSpan.join rh320 rh322)))) (RowSpan.join (RowSpan.join (RowSpan.join rh324 (RowSpan.join rh326 rh328)) (RowSpan.join rh330 (RowSpan.join rh332 rh334))) (RowSpan.join (RowSpan.join rh336 (RowSpan.join rh338 rh340)) (RowSpan.join (RowSpan.join rh342 rh344) (RowSpan.join rh346 rh348))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh350 (RowSpan.join rh352 rh354)) (RowSpan.join rh356 (RowSpan.join rh358 rh360))) (RowSpan.join (RowSpan.join rh362 (RowSpan.join rh364 rh366)) (RowSpan.join (RowSpan.join rh368 rh370) (RowSpan.join rh372 rh374)))) (RowSpan.join (RowSpan.join (RowSpan.join rh376 (RowSpan.join rh378 rh380)) (RowSpan.join rh382 (RowSpan.join rh384 rh386))) (RowSpan.join (RowSpan.join rh388 (RowSpan.join rh390 rh392)) (RowSpan.join (RowSpan.join rh394 rh396) (RowSpan.join rh398 rh400)))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh402 (RowSpan.join rh404 rh406)) (RowSpan.join rh408 (RowSpan.join rh410 rh412))) (RowSpan.join (RowSpan.join rh414 (RowSpan.join rh416 rh418)) (RowSpan.join rh420 (RowSpan.join rh422 rh424)))) (RowSpan.join (RowSpan.join (RowSpan.join rh426 (RowSpan.join rh428 rh430)) (RowSpan.join rh432 (RowSpan.join rh434 rh436))) (RowSpan.join (RowSpan.join rh438 (RowSpan.join rh440 rh442)) (RowSpan.join (RowSpan.join rh444 rh446) (RowSpan.join rh448 rh450))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh452 (RowSpan.join rh454 rh456)) (RowSpan.join rh458 (RowSpan.join rh460 rh462))) (RowSpan.join (RowSpan.join rh464 (RowSpan.join rh466 rh468)) (RowSpan.join rh470 (RowSpan.join rh472 rh474)))) (RowSpan.join (RowSpan.join (RowSpan.join rh476 (RowSpan.join rh478 rh480)) (RowSpan.join rh482 (RowSpan.join rh484 rh486))) (RowSpan.join (RowSpan.join rh488 (RowSpan.join rh490 rh492)) (RowSpan.join (RowSpan.join rh494 rh496) (RowSpan.join rh498 rh500)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh502 (RowSpan.join rh504 rh506)) (RowSpan.join rh508 (RowSpan.join rh510 rh512))) (RowSpan.join (RowSpan.join rh514 (RowSpan.join rh516 rh518)) (RowSpan.join rh520 (RowSpan.join rh522 rh524)))) (RowSpan.join (RowSpan.join (RowSpan.join rh526 (RowSpan.join rh528 rh530)) (RowSpan.join rh532 (RowSpan.join rh534 rh536))) (RowSpan.join (RowSpan.join rh538 (RowSpan.join rh540 rh542)) (RowSpan.join (RowSpan.join rh544 rh546) (RowSpan.join rh548 rh550))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh552 (RowSpan.join rh554 rh556)) (RowSpan.join rh558 (RowSpan.join rh560 rh562))) (RowSpan.join (RowSpan.join rh564 (RowSpan.join rh566 rh568)) (RowSpan.join (RowSpan.join rh570 rh572) (RowSpan.join rh574 rh576)))) (RowSpan.join (RowSpan.join (RowSpan.join rh578 (RowSpan.join rh580 rh582)) (RowSpan.join rh584 (RowSpan.join rh586 rh588))) (RowSpan.join (RowSpan.join rh590 (RowSpan.join rh592 rh594)) (RowSpan.join (RowSpan.join rh596 rh598) (RowSpan.join rh600 rh602))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh604 (RowSpan.join rh606 rh608)) (RowSpan.join rh610 (RowSpan.join rh612 rh614))) (RowSpan.join (RowSpan.join rh616 (RowSpan.join rh618 rh620)) (RowSpan.join rh622 (RowSpan.join rh624 rh626)))) (RowSpan.join (RowSpan.join (RowSpan.join rh628 (RowSpan.join rh630 rh632)) (RowSpan.join rh634 (RowSpan.join rh636 rh638))) (RowSpan.join (RowSpan.join rh640 (RowSpan.join rh642 rh644)) (RowSpan.join (RowSpan.join rh646 rh648) (RowSpan.join rh650 rh652))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh654 (RowSpan.join rh656 rh658)) (RowSpan.join rh660 (RowSpan.join rh662 rh664))) (RowSpan.join (RowSpan.join rh666 (RowSpan.join rh668 rh670)) (RowSpan.join rh672 (RowSpan.join rh674 rh676)))) (RowSpan.join (RowSpan.join (RowSpan.join rh678 (RowSpan.join rh680 rh682)) (RowSpan.join rh684 (RowSpan.join rh686 rh688))) (RowSpan.join (RowSpan.join rh690 (RowSpan.join rh692 rh694)) (RowSpan.join (RowSpan.join rh696 rh698) (RowSpan.join rh700 rh702)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh704 (RowSpan.join rh706 rh708)) (RowSpan.join rh710 (RowSpan.join rh712 rh714))) (RowSpan.join (RowSpan.join rh716 (RowSpan.join rh718 rh720)) (RowSpan.join rh722 (RowSpan.join rh724 rh726)))) (RowSpan.join (RowSpan.join (RowSpan.join rh728 (RowSpan.join rh730 rh732)) (RowSpan.join rh734 (RowSpan.join rh736 rh738))) (RowSpan.join (RowSpan.join rh740 (RowSpan.join rh742 rh744)) (RowSpan.join (RowSpan.join rh746 rh748) (RowSpan.join rh750 rh752))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh754 (RowSpan.join rh756 rh758)) (RowSpan.join rh760 (RowSpan.join rh762 rh764))) (RowSpan.join (RowSpan.join rh766 (RowSpan.join rh768 rh770)) (RowSpan.join (RowSpan.join rh772 rh774) (RowSpan.join rh776 rh778)))) (RowSpan.join (RowSpan.join (RowSpan.join rh780 (RowSpan.join rh782 rh784)) (RowSpan.join rh786 (RowSpan.join rh788 rh790))) (RowSpan.join (RowSpan.join rh792 (RowSpan.join rh794 rh796)) (RowSpan.join (RowSpan.join rh798 rh800) (RowSpan.join rh802 rh804))))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh806 (RowSpan.join rh808 rh810)) (RowSpan.join rh812 (RowSpan.join rh814 rh816))) (RowSpan.join (RowSpan.join rh818 (RowSpan.join rh820 rh822)) (RowSpan.join rh824 (RowSpan.join rh826 rh828)))) (RowSpan.join (RowSpan.join (RowSpan.join rh830 (RowSpan.join rh832 rh834)) (RowSpan.join rh836 (RowSpan.join rh838 rh840))) (RowSpan.join (RowSpan.join rh842 (RowSpan.join rh844 rh846)) (RowSpan.join (RowSpan.join rh848 rh850) (RowSpan.join rh852 rh854))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh856 (RowSpan.join rh858 rh860)) (RowSpan.join rh862 (RowSpan.join rh864 rh866))) (RowSpan.join (RowSpan.join rh868 (RowSpan.join rh870 rh872)) (RowSpan.join rh874 (RowSpan.join rh876 rh878)))) (RowSpan.join (RowSpan.join (RowSpan.join rh880 (RowSpan.join rh882 rh884)) (RowSpan.join rh886 (RowSpan.join rh888 rh890))) (RowSpan.join (RowSpan.join rh892 (RowSpan.join rh894 rh896)) (RowSpan.join (RowSpan.join rh898 rh900) (RowSpan.join rh902 rh904)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh906 (RowSpan.join rh908 rh910)) (RowSpan.join rh912 (RowSpan.join rh914 rh916))) (RowSpan.join (RowSpan.join rh918 (RowSpan.join rh920 rh922)) (RowSpan.join rh924 (RowSpan.join rh926 rh928)))) (RowSpan.join (RowSpan.join (RowSpan.join rh930 (RowSpan.join rh932 rh934)) (RowSpan.join rh936 (RowSpan.join rh938 rh940))) (RowSpan.join (RowSpan.join rh942 (RowSpan.join rh944 rh946)) (RowSpan.join (RowSpan.join rh948 rh950) (RowSpan.join rh952 rh954))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh956 (RowSpan.join rh958 rh960)) (RowSpan.join rh962 (RowSpan.join rh964 rh966))) (RowSpan.join (RowSpan.join rh968 (RowSpan.join rh970 rh972)) (RowSpan.join (RowSpan.join rh974 rh976) (RowSpan.join rh978 rh980)))) (RowSpan.join (RowSpan.join (RowSpan.join rh982 (RowSpan.join rh984 rh986)) (RowSpan.join rh988 (RowSpan.join rh990 rh992))) (RowSpan.join (RowSpan.join rh994 (RowSpan.join rh996 rh998)) (RowSpan.join (RowSpan.join rh1000 rh1002) (RowSpan.join rh1004 rh1006))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1008 (RowSpan.join rh1010 rh1012)) (RowSpan.join rh1014 (RowSpan.join rh1016 rh1018))) (RowSpan.join (RowSpan.join rh1020 (RowSpan.join rh1022 rh1024)) (RowSpan.join rh1026 (RowSpan.join rh1028 rh1030)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1032 (RowSpan.join rh1034 rh1036)) (RowSpan.join rh1038 (RowSpan.join rh1040 rh1042))) (RowSpan.join (RowSpan.join rh1044 (RowSpan.join rh1046 rh1048)) (RowSpan.join (RowSpan.join rh1050 rh1052) (RowSpan.join rh1054 rh1056))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1058 (RowSpan.join rh1060 rh1062)) (RowSpan.join rh1064 (RowSpan.join rh1066 rh1068))) (RowSpan.join (RowSpan.join rh1070 (RowSpan.join rh1072 rh1074)) (RowSpan.join rh1076 (RowSpan.join rh1078 rh1080)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1082 (RowSpan.join rh1084 rh1086)) (RowSpan.join rh1088 (RowSpan.join rh1090 rh1092))) (RowSpan.join (RowSpan.join rh1094 (RowSpan.join rh1096 rh1098)) (RowSpan.join (RowSpan.join rh1100 rh1102) (RowSpan.join rh1104 rh1106)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1108 (RowSpan.join rh1110 rh1112)) (RowSpan.join rh1114 (RowSpan.join rh1116 rh1118))) (RowSpan.join (RowSpan.join rh1120 (RowSpan.join rh1122 rh1124)) (RowSpan.join rh1126 (RowSpan.join rh1128 rh1130)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1132 (RowSpan.join rh1134 rh1136)) (RowSpan.join rh1138 (RowSpan.join rh1140 rh1142))) (RowSpan.join (RowSpan.join rh1144 (RowSpan.join rh1146 rh1148)) (RowSpan.join (RowSpan.join rh1150 rh1152) (RowSpan.join rh1154 rh1156))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1158 (RowSpan.join rh1160 rh1162)) (RowSpan.join rh1164 (RowSpan.join rh1166 rh1168))) (RowSpan.join (RowSpan.join rh1170 (RowSpan.join rh1172 rh1174)) (RowSpan.join (RowSpan.join rh1176 rh1178) (RowSpan.join rh1180 rh1182)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1184 (RowSpan.join rh1186 rh1188)) (RowSpan.join rh1190 (RowSpan.join rh1192 rh1194))) (RowSpan.join (RowSpan.join rh1196 (RowSpan.join rh1198 rh1200)) (RowSpan.join (RowSpan.join rh1202 rh1204) (RowSpan.join rh1206 rh1208)))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1210 (RowSpan.join rh1212 rh1214)) (RowSpan.join rh1216 (RowSpan.join rh1218 rh1220))) (RowSpan.join (RowSpan.join rh1222 (RowSpan.join rh1224 rh1226)) (RowSpan.join rh1228 (RowSpan.join rh1230 rh1232)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1234 (RowSpan.join rh1236 rh1238)) (RowSpan.join rh1240 (RowSpan.join rh1242 rh1244))) (RowSpan.join (RowSpan.join rh1246 (RowSpan.join rh1248 rh1250)) (RowSpan.join (RowSpan.join rh1252 rh1254) (RowSpan.join rh1256 rh1258))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1260 (RowSpan.join rh1262 rh1264)) (RowSpan.join rh1266 (RowSpan.join rh1268 rh1270))) (RowSpan.join (RowSpan.join rh1272 (RowSpan.join rh1274 rh1276)) (RowSpan.join rh1278 (RowSpan.join rh1280 rh1282)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1284 (RowSpan.join rh1286 rh1288)) (RowSpan.join rh1290 (RowSpan.join rh1292 rh1294))) (RowSpan.join (RowSpan.join rh1296 (RowSpan.join rh1298 rh1300)) (RowSpan.join (RowSpan.join rh1302 rh1304) (RowSpan.join rh1306 rh1308)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1310 (RowSpan.join rh1312 rh1314)) (RowSpan.join rh1316 (RowSpan.join rh1318 rh1320))) (RowSpan.join (RowSpan.join rh1322 (RowSpan.join rh1324 rh1326)) (RowSpan.join rh1328 (RowSpan.join rh1330 rh1332)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1334 (RowSpan.join rh1336 rh1338)) (RowSpan.join rh1340 (RowSpan.join rh1342 rh1344))) (RowSpan.join (RowSpan.join rh1346 (RowSpan.join rh1348 rh1350)) (RowSpan.join (RowSpan.join rh1352 rh1354) (RowSpan.join rh1356 rh1358))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1360 (RowSpan.join rh1362 rh1364)) (RowSpan.join rh1366 (RowSpan.join rh1368 rh1370))) (RowSpan.join (RowSpan.join rh1372 (RowSpan.join rh1374 rh1376)) (RowSpan.join (RowSpan.join rh1378 rh1380) (RowSpan.join rh1382 rh1384)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1386 (RowSpan.join rh1388 rh1390)) (RowSpan.join rh1392 (RowSpan.join rh1394 rh1396))) (RowSpan.join (RowSpan.join rh1398 (RowSpan.join rh1400 rh1402)) (RowSpan.join (RowSpan.join rh1404 rh1406) (RowSpan.join rh1408 rh1410))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1412 (RowSpan.join rh1414 rh1416)) (RowSpan.join rh1418 (RowSpan.join rh1420 rh1422))) (RowSpan.join (RowSpan.join rh1424 (RowSpan.join rh1426 rh1428)) (RowSpan.join rh1430 (RowSpan.join rh1432 rh1434)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1436 (RowSpan.join rh1438 rh1440)) (RowSpan.join rh1442 (RowSpan.join rh1444 rh1446))) (RowSpan.join (RowSpan.join rh1448 (RowSpan.join rh1450 rh1452)) (RowSpan.join (RowSpan.join rh1454 rh1456) (RowSpan.join rh1458 rh1460))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1462 (RowSpan.join rh1464 rh1466)) (RowSpan.join rh1468 (RowSpan.join rh1470 rh1472))) (RowSpan.join (RowSpan.join rh1474 (RowSpan.join rh1476 rh1478)) (RowSpan.join rh1480 (RowSpan.join rh1482 rh1484)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1486 (RowSpan.join rh1488 rh1490)) (RowSpan.join rh1492 (RowSpan.join rh1494 rh1496))) (RowSpan.join (RowSpan.join rh1498 (RowSpan.join rh1500 rh1502)) (RowSpan.join (RowSpan.join rh1504 rh1506) (RowSpan.join rh1508 rh1510)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1512 (RowSpan.join rh1514 rh1516)) (RowSpan.join rh1518 (RowSpan.join rh1520 rh1522))) (RowSpan.join (RowSpan.join rh1524 (RowSpan.join rh1526 rh1528)) (RowSpan.join rh1530 (RowSpan.join rh1532 rh1534)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1536 (RowSpan.join rh1538 rh1540)) (RowSpan.join rh1542 (RowSpan.join rh1544 rh1546))) (RowSpan.join (RowSpan.join rh1548 (RowSpan.join rh1550 rh1552)) (RowSpan.join (RowSpan.join rh1554 rh1556) (RowSpan.join rh1558 rh1560))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1562 (RowSpan.join rh1564 rh1566)) (RowSpan.join rh1568 (RowSpan.join rh1570 rh1572))) (RowSpan.join (RowSpan.join rh1574 (RowSpan.join rh1576 rh1578)) (RowSpan.join (RowSpan.join rh1580 rh1582) (RowSpan.join rh1584 rh1586)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1588 (RowSpan.join rh1590 rh1592)) (RowSpan.join rh1594 (RowSpan.join rh1596 rh1598))) (RowSpan.join (RowSpan.join rh1600 (RowSpan.join rh1602 rh1604)) (RowSpan.join (RowSpan.join rh1606 rh1608) (RowSpan.join rh1610 rh1612))))))))))

private theorem rSound : ∀ d t l b, rKnown d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ rAt rIx 1614 rAll

private def root (d t b : ℕ) := rKnown d t 29 b

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : sweep 2304540315 24666258375 root primes 12 384 1=true := by decide +kernel

def finish := lower_bound 2304540315 24666258375 root (fun d t b => rSound d t 29 b) covered

end A340230.PairedLeaf

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeaf.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
