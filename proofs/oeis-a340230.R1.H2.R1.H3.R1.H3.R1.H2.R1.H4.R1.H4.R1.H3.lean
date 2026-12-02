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

private def rw0 : Array ℕ := #[0x16f8e4ef1c00e8017, 0x170087f5d400e8016, 0x170f898bc400e8016, 0x1715f921f400e8017, 0x17170b1aac00e8017, 0x171d4ef88400e8017, 0x1724d502ec00e8017, 0x17298f8fdc00e8017, 0x1737ff951c00e8017, 0x173f26fb3c00e8018, 0x1740df7a6c00e8017, 0x174cbadd0400e8016, 0x175837f46400e8015, 0x175ba787c400e8016, 0x176190eafc00e8017, 0x176885537400e8016, 0x176a7478c400e8015, 0x1776db3ad400e8016, 0x177fc9014400e8016, 0x178d68767c00e8015, 0x179ef16bec00e8016, 0x17a152f99400e8016, 0x17a2dcd5fc00e8016, 0x17c0cf45f400e8015, 0x17c6c53be400e8017, 0x17cd3c45cc00e8016, 0x17cde4c9e400e8016, 0x17dd89a4dc00e8015, 0x17f603727c00e8016, 0x1803e273ac00e8018, 0x1805ac4d3400e8017, 0x1833c240fc00e8016]

private def rw1 : Array ℕ := #[0x183610158c00e8016, 0x183f16365c00e8016, 0x1844380ee400e8015, 0x184a8da36c00e8017, 0x184c1e170c00e8017, 0x184d0afb9400e8017, 0x184e60ec4c00e8016, 0x1852b5d1a400e8016, 0x185aa0914c00e8017, 0x185c70e09400e8017, 0x185d87768c00e8017, 0x1879ec88bc00e8017, 0x189450eae400e8015, 0x1899cb8df400e8016, 0x189e3b613400e8016, 0x18a5ae771c00e8016, 0x18ad13095400e8017, 0x18be84584c00e8016, 0x18ca02071400e8017, 0x18ca43585400e8016, 0x18cd34a93c00e8015, 0x18d5ddbf7400e8016, 0x18f061a0f400e8016, 0x18f1fcc25400e8016, 0x18fad3a47400e8015, 0x1902befb0c00e8016, 0x191c13bafc00e8016, 0x19238bc37400e8016, 0x1924782e1c00e8017, 0x1929341d6c00e8016, 0x192f9250d400e8017, 0x19373f32d400e8017]

private def rw2 : Array ℕ := #[0x193a7fec7c00e8016, 0x193cde27a400e8018, 0x193ef3ffb400e8016, 0x1946868b1c00e8017, 0x1949c93d5400e8016, 0x195fe3c6dc00e8016, 0x19676ffb1400e8015, 0x198131136c00e8017, 0x19850aef6400e8017, 0x1986ee80b400e8016, 0x19906c1fac00e8017, 0x199253813400e8017, 0x199939793400e8016, 0x19a2f7282400e8017, 0x19acc3a1d400e8017, 0x19d576610c00e8017, 0x19d88a6a4c00e8016, 0x19db308cb400e8016, 0x19dddf034400e8017, 0x19f0cd43e400e8016, 0x1a004af6a400e8016, 0x1a0a767e8c00e8016, 0x1a1b24a6cc00e8016, 0x1a2985f3dc00e8016, 0x1a468357c400e8016, 0x1a6069745c00e8016, 0x1a6902623c00e8016, 0x1a69436ccc00e8016, 0x1a6a3bcea400e8016, 0x1a7ff771fc00e8017, 0x1a80b3107400e8017, 0x1ab94740a400e8016]

private def rw3 : Array ℕ := #[0x1aba06e04400e8017, 0x1ac9a4f28400e8015, 0x1acc3753f400e8016, 0x1ae4a0827400e8017, 0x1af21cadec00e8017, 0x1af7e612f400e8017, 0x1afeb960cc00e8017, 0x1b0470297400e8016, 0x1b1d4a63ec00e8017, 0x1b22102e8400e8015, 0x1b28ee283c00e8017, 0x1b2a6c536400e8016, 0x1b2aaa46fc00e8016, 0x1b2d02615400e8016, 0x1b40e85f5c00e8016, 0x1b4de61afc00e8017, 0x1b533795c400e8016, 0x1b5a13037400e8017, 0x1b603add6c00e8017, 0x1b61a48a5400e8017, 0x1b63c61b6c00e8016, 0x1b68929b6c00e8018, 0x1b6bee3e4c00e8017, 0x1b6c1bbe4400e8017, 0x1b7b36a7f400e8017, 0x1b96cdc3bc00e8015, 0x1b9cf4272c00e8016, 0x1bb82bcc3400e8015, 0x1bbf2fc38c00e8017, 0x1bc1d9b7dc00e8016, 0x1bcb926b0c00e8017, 0x1bcbd080c400e8016]

private def rw4 : Array ℕ := #[0x1bcefa2eec00e8017, 0x1c1052497400e8016, 0x1c2118af9400e8016, 0x1c261bfffc00e8017, 0x1c374cf09c00e8016, 0x1c46876e7400e8016, 0x1c4976200400e8017, 0x1c4daf6d4c00e8017, 0x1c61ae88b400e8018, 0x1c6d8c8bc400e8016, 0x1c97fbd37c00e8016, 0x1cadb69d3c00e8015, 0x1cb53306f400e8017, 0x1cc54f052400e8017, 0x1cc698087c00e8017, 0x1cc832201400e8017, 0x1cd2a56efc00e8016, 0x1cdbc8ab8400e8017, 0x1cdf3b95cc00e8017, 0x1d00db28fc00e8017, 0x1d0c2c0e9c00e8017, 0x1d0f62d76c00e8016, 0x1d12d94aac00e8016, 0x1d1749aaa400e8016, 0x1d1964577400e8016, 0x1d3e3f511400e8016, 0x1d43361d4c00e8016, 0x1d4898058400e8017, 0x1d4c210b4c00e8016, 0x1d59d7852c00e8016, 0x1d5b7484f400e8017, 0x1d7b13714c00e8016]

private def rw5 : Array ℕ := #[0x1d7e1196bc00e8016, 0x1d969781cc00e8016, 0x1d9768fde400e8015, 0x1d9e148e7400e8017, 0x1db25daa6400e8016, 0x1dba1e1dec00e8017, 0x1dbc54dcf400e8016, 0x1dc3db76cc00e8017, 0x1dc651127c00e8016, 0x1dc7a590e400e8016, 0x1dd60916ec00e8016, 0x1ddefc18c400e8017, 0x1dee35e95c00e8016, 0x1dfcf5eb0400e8016, 0x1e2bc020e400e8017, 0x1e3f08d5c400e8016, 0x1e533f430c00e8015, 0x1e5cdc6d7400e8016, 0x1e5d3bc40c00e8017, 0x1e870e183400e8015, 0x1e8a2f10cc00e8016, 0x1e8b8c4f1400e8016, 0x1e91d903dc00e8017, 0x1e98ba42c400e8017, 0x1e9cb03cc400e8016, 0x1eb7720bac00e8016, 0x1ebacbc69400e8016, 0x1ec3bbe57c00e8016, 0x1edcdec95c00e8016, 0x1ee46b8d9400e8017, 0x1ee8aaa1ac00e8016, 0x1efd6e80f400e8016]

private def rw6 : Array ℕ := #[0x1f179f75b400e8017, 0x1f20f01bb400e8016, 0x1f2c1f898400e8016, 0x1f332380dc00e8016, 0x1f3d4b423400e8017, 0x1f403378f400e8017, 0x1f4110ba5c00e8016, 0x1f45c5321c00e8017, 0x1f497f225c00e8016, 0x1f4ff303f400e8017, 0x1f5247fc2c00e8017, 0x1f5322ee7c00e8016, 0x1f69e1514400e8017, 0x1f867ee9c400e8018, 0x1f9525a97c00e8016, 0x1f9d65e78c00e8017, 0x1fab8734ac00e8016, 0x1fbbabc4b400e8015, 0x1fc8609a2c00e8017, 0x1fce9efe7400e8016, 0x1fd0fd65ac00e8015, 0x1fd850707400e8017, 0x1fdb58882400e8017, 0x1fdf272dac00e8017, 0x1fe343b50400e8016, 0x1fe42c108c00e8017, 0x1fe7382c9400e8017, 0x2001e68b6c00e8017, 0x200b57ea7400e8017, 0x201deb8a4c00e8016, 0x201e7ab83400e8017, 0x20277c102c00e8017]

private def rw7 : Array ℕ := #[0x2048aba74400e8017, 0x2048f3c3ac00e8016, 0x205a741cf400e8017, 0x206469141c00e8017, 0x20a98ff9ac00e8016, 0x20aeb4bc8c00e8015, 0x20b487c66400e8016, 0x20b4d25bfc00e8016, 0x20cdd2c20400e8016, 0x20cfa0585c00e8017, 0x20e283219400e8016, 0x20f64fe4b400e8016, 0x20f92bd91400e8015, 0x20fb4a03fc00e8017, 0x210d74dd4c00e8017, 0x2111b863e400e8016, 0x212ea0040c00e8016, 0x21444fa2e400e8017, 0x2145cc10bc00e8017, 0x2158a0bf4400e8016, 0x215f35af3400e8017, 0x2161ae0ac400e8016, 0x216d278dbc00e8016, 0x21775753bc00e8016, 0x21781b2f1c00e8016, 0x218be7076400e8017, 0x21c85fb9fc00e8017, 0x21e9ac27e400e8017, 0x21f8cf666400e8016, 0x22042a204400e8017, 0x2207547e0400e8016, 0x220a91cd7400e8016]

private def rw8 : Array ℕ := #[0x220daea57c00e8016, 0x221b046d9c00e8017, 0x221e792a1c00e8015, 0x2233fd5df400e8017, 0x2240d737ac00e8017, 0x225434114400e8017, 0x22548e858400e8016, 0x22624a78f400e8016, 0x2263d3ad2c00e8016, 0x227e13bf8c00e8016, 0x228951e2ec00e8016, 0x229b9c639c00e8017, 0x22a2c6cc5c00e8016, 0x22bc90354c00e8017, 0x22d12f0a3c00e8016, 0x22d5074cb400e8016, 0x22e2a7173c00e8016, 0x22ed66b45c00e8017, 0x22f8c1e63c00e8015, 0x23029073f400e8016, 0x230518bb0400e8016, 0x23189d3dbc00e8016, 0x231bfbd34c00e8017, 0x23208345e400e8016, 0x2321c6807400e8017, 0x2329ae986c00e8017, 0x232d9298fc00e8016, 0x2331c3ab3c00e8016, 0x2351e64b1400e8016, 0x237b503cd400e8015, 0x2380a7a01400e8017, 0x238c9394dc00e8016]

private def rw9 : Array ℕ := #[0x238f39538400e8015, 0x239acc5bec00e8017, 0x23a3a6068c00e8016, 0x23a4a9b82400e8017, 0x23a8119b3c00e8017, 0x23b38e8e0c00e8016, 0x23bce780fc00e8016, 0x23c5e38cc400e8017, 0x23c63ba63400e8017, 0x23ca80ea4c00e8017, 0x23ce74b4e400e8017, 0x23dfe0808c00e8018, 0x23e6ceea3c00e8016, 0x23efe5030400e8017, 0x2410a5ab2c00e8017, 0x2414fc154c00e8017, 0x24226b99b400e8017, 0x2428dc205c00e8017, 0x243aef456c00e8017, 0x2448c84e7c00e8017, 0x244d29b0b400e8016, 0x24511f5f0c00e8016, 0x2457f5f19c00e8015, 0x24594bbc1400e8016, 0x2471b7334c00e8016, 0x247304d78c00e8016, 0x2485cda11400e8017, 0x2487554ab400e8016, 0x248ddc0c7400e8016, 0x249035181c00e8017, 0x249d25a47400e8016, 0x24b59d6c1c00e8015]

private def rw10 : Array ℕ := #[0x24bdcc450c00e8016, 0x24c8d1832400e8016, 0x24dc9e047400e8017, 0x24df58810400e8016, 0x24f0ec066400e8017, 0x24f9c4cb8400e8016, 0x25016504ac00e8017, 0x2507d6c83400e8016, 0x2515fe22a400e8016, 0x251d46b2c400e8018, 0x25681e61d400e8016, 0x2569ca274c00e8016, 0x2599e5a6b400e8015, 0x259f8eb7f400e8017, 0x25a3553da400e8017, 0x25a67a503c00e8017, 0x25d3b35ef400e8017, 0x25eb3b2f8400e8017, 0x26006d8fdc00e8016, 0x260831418c00e8016, 0x2619fe556c00e8016, 0x2622c0543c00e8017, 0x2627abb8b400e8016, 0x26414dd1ac00e8016, 0x264545769c00e8017, 0x265f33a66400e8018, 0x26608f770c00e8016, 0x268d40cf3c00e8016, 0x26912ab16c00e8016, 0x269fecded400e8015, 0x26a72726e400e8016, 0x26efa5182c00e8016]

private def rw11 : Array ℕ := #[0x26f17b383400e8017, 0x26fa6ebee400e8017, 0x26fd51563400e8016, 0x2706024c8400e8017, 0x2723d0588c00e8016, 0x274103702400e8015, 0x277370985c00e8016, 0x27821b76c400e8017, 0x279596882400e8016, 0x27b7f7ff2c00e8017, 0x27f9cd050c00e8017, 0x2807fa281400e8016, 0x2814288c3c00e8017, 0x2820146f3400e8016, 0x282af7991c00e8016, 0x282c715a9400e8017, 0x282f1581e400e8017, 0x283b09672c00e8016, 0x284704800c00e8017, 0x28493b3f1400e8017, 0x2865c7b92400e8017, 0x2875f4b83c00e8017, 0x289279e39c00e8016, 0x289be1c59400e8017, 0x28a1956f6400e8016, 0x28bb54486400e8016, 0x28ccb8460c00e8016, 0x28d0d5237400e8016, 0x28dbe3839400e8016, 0x28e515904c00e8017, 0x28e821399400e8016, 0x28ebdec6dc00e8016]

private def rw12 : Array ℕ := #[0x28f571d39c00e8017, 0x2900caf0b400e8017, 0x291cadecec00e8016, 0x294d4f4dec00e8015, 0x297b12c7cc00e8018, 0x29806ca36400e8017, 0x298383de3c00e8016, 0x298e59f9f400e8017, 0x298fe0c99c00e8017, 0x2990a2b6ec00e8016, 0x29934fee8c00e8016, 0x29af3e4d1400e8016, 0x29cdc3e49c00e8016, 0x29e772f78400e8017, 0x2a0079184400e8017, 0x2a053184b400e8016, 0x2a065b059c00e8015, 0x2a083b9ac400e8015, 0x2a090e051400e8017, 0x2a0cae915c00e8017, 0x2a10e6cc6c00e8017, 0x2a329229b400e8017, 0x2a46f5a65c00e8017, 0x2a47cd2b2c00e8017, 0x2a60fbd4a400e8017, 0x2a6142260c00e8017, 0x2a616b7ee400e8016, 0x2a647c40b400e8016, 0x2a85ac621400e8016, 0x2aa33dfff400e8015, 0x2abd13bb7c00e8015, 0x2ac175178400e8016]

private def rw13 : Array ℕ := #[0x2ae1a6e86400e8017, 0x2ae5c4d65400e8016, 0x2ae820738c00e8017, 0x2af064641c00e8016, 0x2af52af58c00e8016, 0x2afa0e488400e8017, 0x2afb42732400e8017, 0x2b213967ac00e8017, 0x2b25a5075400e8017, 0x2b29c4788c00e8017, 0x2b3349e02c00e8016, 0x2b4ddd8f7400e8017, 0x2b5f0ace9c00e8016, 0x2b75b71b8c00e8016, 0x2b80b6e8b400e8017, 0x2b844f1b0400e8016, 0x2b865c8a1c00e8017, 0x2b905da82c00e8017, 0x2b9b485c9400e8016, 0x2b9d4ddd0c00e8017, 0x2bad9cf15c00e8017, 0x2badfe813400e8016, 0x2bb759774c00e8017, 0x2bbde091a400e8017, 0x2bc372326c00e8016, 0x2bdb8d6efc00e8017, 0x2bdc00febc00e8016, 0x2be135c8f400e8015, 0x2c1f71a69c00e8016, 0x2c280093cc00e8017, 0x2c3734ba1400e8016, 0x2c5248c47400e8015]

private def rw14 : Array ℕ := #[0x2c58f4d1b400e8017, 0x2c7eeda4a400e8017, 0x2c988a356c00e8016, 0x2c997bf1cc00e8017, 0x2c9f46056400e8017, 0x2ca491fd6c00e8016, 0x2ce93baa0400e8016, 0x2d2675ceec00e8017, 0x2d3df6335c00e8017, 0x2d41a51fcc00e8017, 0x2d435e5cd400e8017, 0x2d4b03f78c00e8016, 0x2d87b3aaec00e8016, 0x2d9e8bbbec00e8016, 0x2daa76c03c00e8016, 0x2db4bdbf6400e8017, 0x2db825223c00e8016, 0x2dba2ff72400e8016, 0x2dc706bf5400e8017, 0x2dc846bf0400e8016, 0x2dd3b5a39c00e8017, 0x2de51c646c00e8016, 0x2de6dbdb3400e8017, 0x2e0084a0ac00e8016, 0x2e03f1a83400e8016, 0x2e061d426c00e8017, 0x2e09eac89c00e8016, 0x2e10d9045c00e8017, 0x2e142e038c00e8017, 0x2e1f773efc00e8016, 0x2e2a113d8c00e8017, 0x2e324b596400e8018]

private def rw15 : Array ℕ := #[0x2e5864c84c00e8016, 0x2e74e3901c00e8016, 0x2e803745d400e8015, 0x2e94ea7dd400e8017, 0x2ea0b48fec00e8017, 0x2eaa93305400e8016, 0x2eafba6afc00e8016, 0x2eba3c36a400e8016, 0x2ebbf3a8ac00e8016, 0x2ec9ed1d0c00e8016, 0x2edb5941f400e8016, 0x2eec9a7a9c00e8016, 0x2ef178484c00e8017, 0x2f11da90cc00e8018, 0x2f29762e9c00e8017, 0x2f2dcff6dc00e8015, 0x2f32a5d42400e8016, 0x2f491fdb8c00e8017, 0x2f7f95972400e8017, 0x2fa763695c00e8015, 0x2fabdc83c400e8018, 0x2fb202cf4c00e8016, 0x2fb475840400e8017, 0x2fc4433af400e8015, 0x2fd0456e4c00e8017, 0x2feaf9975400e8016, 0x2ff033a66c00e8016, 0x2ff5a80e2400e8017, 0x3009c2bcec00e8017, 0x3018f91ddc00e8017, 0x302ceaebcc00e8016, 0x3049afca0c00e8016]

private def rw16 : Array ℕ := #[0x304d4865d400e8016, 0x305827440c00e8016, 0x306449061c00e8017, 0x30a0fdff7c00e8016, 0x30cc187e6c00e8016, 0x30d6e9ed5400e8016, 0x30e346486c00e8017, 0x30ea9de26400e8016, 0x310ac3a45c00e8015, 0x310c234cbc00e8017, 0x31172d1ee400e8017, 0x312275bcd400e8016, 0x312bb628c400e8015, 0x313827f9fc00e8017, 0x31961251d400e8017, 0x31a377d6dc00e8017, 0x31a90bf9ec00e8016, 0x31c466c07c00e8016, 0x31d8b7b3e400e8017, 0x31deacbcec00e8017, 0x31e2cb9d1c00e8015, 0x31e51ba2c400e8016, 0x31f1bc5ffc00e8017, 0x31fd373a8c00e8017, 0x320ac78c2400e8017, 0x321ecca11400e8017, 0x322233b3c400e8017, 0x322cd04cfc00e8016, 0x3231a17d8c00e8017, 0x3236aaf1dc00e8018, 0x3240e2ff8c00e8016, 0x32bd2f64f400e8015]

private def rw17 : Array ℕ := #[0x32ed03984400e8017, 0x331158f75c00e8017, 0x3314cbe1a400e8017, 0x332d7a352c00e8017, 0x33480e91e400e8016, 0x3358bfa80c00e8017, 0x3369fda48400e8016, 0x336dd1da1c00e8016, 0x33701dfa4400e8016, 0x33703ed1c400e8017, 0x338c94557400e8016, 0x33986d9f2400e8017, 0x339f15816c00e8016, 0x33aa23ea1400e8017, 0x33b2ba35fc00e8016, 0x33cbde75ac00e8017, 0x33cc34676400e8016, 0x33d1999d3c00e8017, 0x33db9ca7ac00e8015, 0x33f093129c00e8017, 0x33f202ce5400e8017, 0x3415ab1eec00e8017, 0x34491c1a4c00e8017, 0x345e90ef5c00e8016, 0x348086586c00e8016, 0x3480fb9de400e8015, 0x34886da92c00e8017, 0x34b01f2dec00e8017, 0x34bc3b7abc00e8017, 0x34d947dd0c00e8017, 0x34e904f0ec00e8017, 0x34f437ff5400e8016]

private def rw18 : Array ℕ := #[0x351e18afe400e8015, 0x3543bcfc3400e8016, 0x354e7b9c6400e8016, 0x355797446400e8016, 0x35704d996400e8017, 0x3570d1345400e8017, 0x3573cacddc00e8017, 0x358337040c00e8016, 0x3587333bd400e8016, 0x358e26037c00e8016, 0x35dffaa40c00e8017, 0x35f800b4a400e8016, 0x35fc059efc00e8016, 0x36082be2a400e8016, 0x3615bb06d400e8017, 0x361f26384c00e8016, 0x3649850eec00e8016, 0x36583fed4400e8016, 0x365db403b400e8016, 0x3682b3eea400e8016, 0x3685461b7c00e8017, 0x368937a92c00e8017, 0x3695d8457c00e8016, 0x369b8178ac00e8017, 0x36f3195ec400e8016, 0x3715c079ac00e8017, 0x3735135c2400e8017, 0x373b373bb400e8016, 0x37479d398c00e8016, 0x374919d98c00e8017, 0x374bbb225400e8016, 0x376b05f1cc00e8016]

private def rw19 : Array ℕ := #[0x376bb3f4b400e8016, 0x37798b096c00e8017, 0x377a76e11400e8017, 0x37a0bc7c9400e8018, 0x37bca2f14400e8017, 0x37c1c73b0400e8015, 0x37c35709a400e8017, 0x38081baacc00e8017, 0x381a29285c00e8016, 0x383b2110c400e8017, 0x383e384b9c00e8017, 0x38405ca68400e8017, 0x385e03521400e8016, 0x3860e7f91c00e8017, 0x38636cb34400e8017, 0x386ab2ddcc00e8016, 0x3871b2277c00e8017, 0x387e25879c00e8016, 0x388a2fe47400e8017, 0x38b19b8b1c00e8017, 0x38d376a85c00e8017, 0x38d7b20c0400e8017, 0x38fc146a4c00e8016, 0x391e9b954400e8016, 0x392f195a2400e8017, 0x3944fb509c00e8016, 0x3945007fd400e8018, 0x3956688dd400e8017, 0x395ac6396c00e8016, 0x398f0536ec00e8017, 0x39afae3c2c00e8015, 0x39ce22795c00e8016]

private def rw20 : Array ℕ := #[0x39cf74c5bc00e8016, 0x39d2a239e400e8015, 0x39f572d98400e8015, 0x3a041e0d3c00e8017, 0x3a074e666400e8016, 0x3a0ce09c5400e8017, 0x3a0db6d52c00e8016, 0x3a26c3507c00e8017, 0x3a2fd44d7400e8017, 0x3a30e3cce400e8016, 0x3a3655d74400e8017, 0x3aadc353c400e8016, 0x3ab4f3b86400e8016, 0x3ab698ae0400e8017, 0x3acc70345400e8016, 0x3aeed148bc00e8015, 0x3b1202b3fc00e8016, 0x3b228d0d4400e8017, 0x3b2a2debcc00e8017, 0x3b30b6796400e8017, 0x3b3743109400e8018, 0x3b4d82ca0c00e8018, 0x3bb156ccbc00e8015, 0x3bb78798ec00e8016, 0x3bc96ba2ec00e8016, 0x3bf264087400e8016, 0x3bffe1d06c00e8017, 0x3c0681f74400e8017, 0x3c2830dc3400e8017, 0x3c2a23e19400e8016, 0x3c3d36c9ec00e8017, 0x3c3d6a8f8c00e8017]

private def rw21 : Array ℕ := #[0x3c5e65507c00e8017, 0x3c9af9f23c00e8016, 0x3cbc5c1e8c00e8017, 0x3cbcfc274c00e8016, 0x3cbfb2bc9400e8016, 0x3cc3147c9c00e8016, 0x3cec6ebf6c00e8016, 0x3cef4e5af400e8017, 0x3d190a9ce400e8016, 0x3d1b5e4cfc00e8016, 0x3d2f7125fc00e8016, 0x3d3ab23a1400e8017, 0x3d4064e2d400e8017, 0x3d42168bfc00e8016, 0x3d4aadcdfc00e8018, 0x3d5295e5f400e8017, 0x3d63d4c54c00e8017, 0x3d6a0d4bcc00e8016, 0x3d6bc01be400e8015, 0x3d997a9bf400e8016, 0x3dc2dcd46c00e8016, 0x3dcac41f1400e8017, 0x3df09bc17400e8017, 0x3df0d82f9c00e8016, 0x3e13dbbe1400e8016, 0x3e1598df3400e8017, 0x3e1a3882ec00e8017, 0x3e28106d1c00e8017, 0x3e4481f07400e8017, 0x3e87c0057400e8017, 0x3ec1cdcd6400e8016, 0x3ec67a443c00e8015]

private def rw22 : Array ℕ := #[0x3ed1afe35c00e8017, 0x3ede85ab0c00e8017, 0x3ef2f69e6c00e8016, 0x3effa95bbc00e8016, 0x3f092c83d400e8017, 0x3f0dd6f7e400e8016, 0x3f15a8fef400e8017, 0x3f254856fc00e8016, 0x3f383358fc00e8016, 0x3f3dfb335400e8016, 0x3f4b07125c00e8017, 0x3f7d1fdfbc00e8017, 0x3f9cfd676400e8017, 0x3fceaef3c400e8017, 0x3fddf6d3e400e8016, 0x4001cd965400e8016, 0x400eb6f60400e8016, 0x401a28d6c400e8016, 0x4023909f6c00e8017, 0x4040c1596400e8016, 0x405d2095ac00e8017, 0x406bebeb7c00e8016, 0x406ef5c36400e8017, 0x40893bebb400e8017, 0x409273be9400e8016, 0x409b17789400e8016, 0x40b05def9400e8017, 0x40db912c7400e8016, 0x40f28cab9400e8015, 0x412db64e1400e8016, 0x413c6181cc00e8016, 0x414fcef3ac00e8017]

private def rw23 : Array ℕ := #[0x4154a289d400e8016, 0x416b21194c00e8016, 0x418405d85c00e8016, 0x419d1064ac00e8016, 0x41b7503a7c00e8016, 0x41f950383c00e8016, 0x420512147400e8016, 0x420ceff33400e8015, 0x4213b4f5cc00e8016, 0x422149be9400e8015, 0x424fe5ff4c00e8017, 0x4259db840400e8015, 0x427f6b06cc00e8017, 0x428db6982c00e8018, 0x42a7b5cec400e8017, 0x42aca4d79400e8016, 0x42ae8aae3c00e8017, 0x42b575086c00e8018, 0x42b724c6b400e8015, 0x42c971526c00e8017, 0x42ecb3809c00e8017, 0x42f4bcec4c00e8017, 0x4315c3d3dc00e8016, 0x432874f58400e8017, 0x4340d7584c00e8016, 0x4353b3552400e8017, 0x436910be8400e8016, 0x4380acbad400e8017, 0x439af381ac00e8016, 0x43ae9d5f4400e8016, 0x43aea37fcc00e8018, 0x43b108fe0400e8016]

private def rw24 : Array ℕ := #[0x43c352b9ec00e8017, 0x43d3eb98dc00e8017, 0x43e5ea216400e8016, 0x4427a344ac00e8016, 0x444b444fdc00e8016, 0x444bc3bf7400e8016, 0x4462332a7400e8016, 0x44752575fc00e8017, 0x447ba9d68c00e8016, 0x44897a5b5c00e8017, 0x45106449fc00e8016, 0x451c22e5fc00e8017, 0x45636e9f1c00e8017, 0x456899834400e8017, 0x457b52db4400e8016, 0x45a0b8b31400e8016, 0x45a5e0102400e8015, 0x45e303c9dc00e8017, 0x45e43b6e2c00e8016, 0x45f9880c2c00e8016, 0x460f175dcc00e8017, 0x461446e63c00e8016, 0x461e22fe1400e8017, 0x4650661aac00e8018, 0x4673aa38fc00e8017, 0x4677ab47f400e8017, 0x46d2d2e59400e8017, 0x4712eeb7b400e8017, 0x471839be6c00e8017, 0x4720b8db0400e8017, 0x473675a86400e8017, 0x47434d92a400e8017]

private def rw25 : Array ℕ := #[0x474bd1d52c00e8017, 0x47959d45f400e8017, 0x47dd6cb1bc00e8015, 0x47ef9ce38400e8017, 0x480025caf400e8016, 0x48038b25ac00e8017, 0x482b36113c00e8016, 0x4849f4fc7c00e8016, 0x484fff3ca400e8017, 0x485ffca27c00e8017, 0x4878dfb2ac00e8017, 0x488c7412a400e8017, 0x48be80542400e8018, 0x48d4b22c0400e8016, 0x4945ae06bc00e8017, 0x495d49838c00e8016, 0x4989bd6b0400e8016, 0x499e632db400e8017, 0x49b9cce34c00e8017, 0x49c35ed9e400e8017, 0x4a087c6e2c00e8017, 0x4a2adbf2bc00e8016, 0x4a3da1528400e8017, 0x4a5523e85400e8017, 0x4a57f525dc00e8016, 0x4a6e18f23c00e8017, 0x4a84b83c3c00e8016, 0x4a86d73b3400e8017, 0x4a9badf15c00e8017, 0x4aa3eb121400e8017, 0x4acc50265400e8017, 0x4acd085b8400e8017]

private def rw26 : Array ℕ := #[0x4afa35381400e8016, 0x4b2759ff3400e8016, 0x4b3f2d684c00e8017, 0x4b68a0375c00e8017, 0x4b71b1fdfc00e8017, 0x4b8283426c00e8017, 0x4b9768288c00e8016, 0x4ba50a3d4c00e8016, 0x4bb44c971c00e8016, 0x4bbc2f484400e8017, 0x4bddffe9ec00e8017, 0x4be22b723400e8016, 0x4be728a00400e8016, 0x4bf814139400e8016, 0x4c0b4e2e2c00e8017, 0x4c0f3ad59400e8017, 0x4c10f7f6b400e8017, 0x4c1ad7b41c00e8017, 0x4c2324db2400e8017, 0x4c4e79414400e8017, 0x4c7c6ae7e400e8017, 0x4cbf6f998400e8016, 0x4cc765325400e8017, 0x4cf010fa8400e8015, 0x4d1312e64c00e8017, 0x4d2fc608b400e8017, 0x4d3070167400e8016, 0x4d3d906a7400e8017, 0x4d5dd7017c00e8017, 0x4dcf25624c00e8018, 0x4e0f4a1f6c00e8015, 0x4e1b0a602c00e8017]

private def rw27 : Array ℕ := #[0x4e645b6d8400e8016, 0x4e6a31f91c00e8015, 0x4eaab60c4400e8017, 0x4eb41cd40c00e8017, 0x4eb92e4aac00e8017, 0x4ec081b5ec00e8017, 0x4ec633f45c00e8017, 0x4ed67309f400e8018, 0x4ee09e91dc00e8016, 0x4eec43acd400e8017, 0x4eee118ff400e8017, 0x4ef26830ec00e8017, 0x4ef84023dc00e8016, 0x4efbc7368400e8016, 0x4f29f9513c00e8017, 0x4f507d68d400e8017, 0x4f6d49bd3c00e8016, 0x4f75422ccc00e8016, 0x4faab6b29c00e8016, 0x4fb4db325400e8017, 0x4fc74fc80400e8016, 0x4fd587704c00e8017, 0x4fdcf5518c00e8016, 0x500534268c00e8017, 0x500d59450400e8015, 0x503e433ebc00e8016, 0x504778b33c00e8017, 0x5051d3d5b400e8015, 0x50b0089a5c00e8017, 0x50b60aea0400e8016, 0x50c2c0baa400e8015, 0x50c3be50dc00e8016]

private def rw28 : Array ℕ := #[0x50cb20ddf400e8016, 0x50ef3d14d400e8016, 0x50ff909a8400e8017, 0x510c51ff2400e8016, 0x512fef4b4400e8017, 0x513d6dc28c00e8016, 0x5146665da400e8016, 0x514d623fec00e8018, 0x517dad077c00e8015, 0x518044e05400e8017, 0x518872988400e8018, 0x51ace36ce400e8017, 0x51f140c7b400e8016, 0x524994768c00e8016, 0x52663f586400e8017, 0x5280d31d3c00e8016, 0x52818b65d400e8015, 0x52995d823400e8016, 0x52a294c40c00e8017, 0x52a416569c00e8016, 0x52ac8ea46400e8016, 0x52b900b8a400e8018, 0x52da18cb9400e8017, 0x52dea69c4c00e8017, 0x5313dcd67c00e8017, 0x532fc1873400e8017, 0x533824374c00e8017, 0x536801172c00e8016, 0x5380fe012c00e8016, 0x53b396b0e400e8016, 0x53cd0ef6ac00e8017, 0x53e77bf45400e8016]

private def rw29 : Array ℕ := #[0x53ff1a1eec00e8017, 0x54494b5f8400e8016, 0x545850aecc00e8017, 0x5464b0d1c400e8017, 0x548e4dab2400e8016, 0x54998b52ac00e8017, 0x54d05b618400e8016, 0x54d52d678c00e8016, 0x54ec0fef8c00e8016, 0x54ee692f2400e8015, 0x54fd939d0400e8017, 0x5503e7f59c00e8017, 0x55063a3e2c00e8016, 0x550956225c00e8016, 0x550c60a19c00e8016, 0x554ef5a9bc00e8016, 0x557509ef3c00e8016, 0x557bff032c00e8017, 0x557f40767400e8017, 0x5591a19f1400e8018, 0x55bbd6e00400e8017, 0x55c4bb0ad400e8018, 0x55c6e6240c00e8016, 0x55cef3539400e8018, 0x5642f0baac00e8016, 0x565566698400e8016, 0x565bd45d1c00e8015, 0x56982ac22400e8017, 0x56aa7f109c00e8016, 0x56c6b49b7400e8017, 0x56cac4826400e8016, 0x570100d8ec00e8017]

private def rw30 : Array ℕ := #[0x570361083c00e8016, 0x572cb5ea3c00e8017, 0x57686b0c8c00e8016, 0x57d2718fd400e8017, 0x57ebf8a44c00e8017, 0x580454bc4400e8017, 0x58353c93fc00e8017, 0x583b319d0400e8017, 0x5846935b0c00e8016, 0x585cead13400e8017, 0x5881e17c9400e8016, 0x5893bc134400e8016, 0x589847f52c00e8017, 0x58aca51cfc00e8017, 0x58b2aa3e0c00e8017, 0x58d926b02400e8017, 0x590efc5d8c00e8017, 0x59115cac8c00e8017, 0x59423f5b2400e8016, 0x597854b68c00e8015, 0x59b94aaa3400e8017, 0x59c817ba0c00e8016, 0x59dc4c691400e8017, 0x59dcf416dc00e8017, 0x59ded0c23400e8017, 0x5a197c838c00e8017, 0x5a442f0f1400e8016, 0x5a49fb45fc00e8017, 0x5aba8fee6c00e8016, 0x5b0d404ca400e8016, 0x5b13fd9ef400e8015, 0x5b48c1f22c00e8017]

private def rw31 : Array ℕ := #[0x5b5488828400e8016, 0x5b63f1430c00e8017, 0x5b681827fc00e8017, 0x5b7749733400e8016, 0x5b8163239c00e8016, 0x5bade864f400e8017, 0x5bb4bc432c00e8016, 0x5bf4cf171400e8018, 0x5c35a0a83400e8016, 0x5c4a2ea68400e8016, 0x5c65d4e48400e8016, 0x5ca5263b9c00e8016, 0x5cd641ff0400e8017, 0x5cf15f8dc400e8017, 0x5d0282d46400e8017, 0x5d0367e35400e8017, 0x5d0e82612c00e8017, 0x5d3799a00400e8017, 0x5d5819fa9c00e8016, 0x5d7087af6400e8016, 0x5d7b9f1b6c00e8016, 0x5dc67b7a7c00e8016, 0x5e0034e88400e8017, 0x5e2793e20400e8016, 0x5e32d4814c00e8017, 0x5e33ccb60c00e8016, 0x5e5fe43dec00e8016, 0x5e6c84c3ec00e8016, 0x5e8b5cf4c400e8016, 0x5e8c85d2bc00e8017, 0x5e8f233ab400e8016, 0x5e91c944d400e8017]

private def rw32 : Array ℕ := #[0x5eabf44cb400e8016, 0x5ec4a6306c00e8016, 0x5eec5770ec00e8015, 0x5f0231933400e8017, 0x5f0a6f539400e8016, 0x5f5131986400e8017, 0x5f5bad138400e8017, 0x5f82cede3400e8016, 0x5f9c92d63400e8016, 0x5fd1f0278c00e8017, 0x603178916400e8017, 0x607619d33c00e8016, 0x607c9d8dc400e8017, 0x60a42ab05c00e8017, 0x60d0052d9c00e8017, 0x60e75e5cfc00e8016, 0x614003093400e8016, 0x616b44cbbc00e8017, 0x6181d349cc00e8015, 0x619081008c00e8017, 0x619333c22400e8016, 0x61acac192c00e8017, 0x61e3302b1400e8018, 0x61e40ad09c00e8017, 0x61ef2e4c3400e8018, 0x62276fdcfc00e8017, 0x626b26177c00e8018, 0x629c82be8c00e8017, 0x62a59b8fcc00e8015, 0x62ff77d94c00e8016, 0x63220990a400e8017, 0x636b66190c00e8017]

private def rw33 : Array ℕ := #[0x637660a12400e8017, 0x63906b45f400e8017, 0x639435ff6c00e8017, 0x639c70599c00e8016, 0x63ba05dffc00e8016, 0x63c49fcd4c00e8017, 0x63e9cf3f1c00e8017, 0x643c0ee79c00e8016, 0x64463bcd4c00e8016, 0x645ccd03d400e8016, 0x64717fe81c00e8017, 0x64ca2c683c00e8017, 0x64d1adf72400e8016, 0x64f092938400e8016, 0x64f729bdbc00e8016, 0x655cdd0ccc00e8018, 0x6569f0726400e8017, 0x6590937bdc00e8017, 0x65adb5feec00e8016, 0x65c384196c00e8016, 0x660f6f56c400e8015, 0x666c679f4400e8016, 0x667ad0ae6c00e8017, 0x66aa7703ec00e8016, 0x66ec9758bc00e8016, 0x66ef700cb400e8016, 0x66f4092f6c00e8016, 0x67186f0d0400e8018, 0x6725bbab0c00e8016, 0x6737520b0400e8017, 0x673aced67c00e8016, 0x673cfe675c00e8017]

private def rw34 : Array ℕ := #[0x6744a2a50c00e8016, 0x67b806756400e8017, 0x67d5d3391c00e8016, 0x67e097f8cc00e8017, 0x680ca4740c00e8017, 0x6833bc865400e8017, 0x6834696c9c00e8017, 0x685368545400e8016, 0x686dcfb16c00e8017, 0x687b1b3cc400e8016, 0x68be66d73400e8017, 0x68d326495400e8017, 0x68f368ef3c00e8017, 0x698c5d109c00e8016, 0x69cf3e379c00e8016, 0x6a0f4e851c00e8016, 0x6a144582ec00e8016, 0x6a32e5f08c00e8017, 0x6a3ca3397c00e8016, 0x6a40af01a400e8017, 0x6a568f420400e8016, 0x6a8bfac8f400e8017, 0x6ac72e624c00e8017, 0x6b3c93b01400e8017, 0x6bcf4a0a3400e8016, 0x6c11a70ecc00e8016, 0x6c33c98d5400e8017, 0x6c4de1ef7400e8016, 0x6c613b953400e8016, 0x6cbed334cc00e8016, 0x6d11da0a9c00e8016, 0x6d32873c9c00e8016]

private def rw35 : Array ℕ := #[0x6d530c36fc00e8017, 0x6ddf9f0f0400e8017, 0x6de09e6cc400e8017, 0x6df9dfe73400e8017, 0x6e223c098400e8018, 0x6e2f5b8f4400e8017, 0x6e387641d400e8016, 0x6e43c22f2c00e8017, 0x6e7ad34ef400e8016, 0x6e8529fed400e8017, 0x6e8ec0323400e8016, 0x6ea1676c1c00e8017, 0x6ec729de9400e8017, 0x6ee720652400e8016, 0x6f2c7e19cc00e8017, 0x6f547d915400e8016, 0x6f758e187400e8016, 0x6f8899607400e8016, 0x6fb81d863400e8016, 0x6fc06f73ec00e8016, 0x6fda29583400e8017, 0x6fdfc5e60400e8017, 0x6fe7dd765400e8017, 0x7014a2548400e8017, 0x708be7b6ec00e8017, 0x7097400e9400e8017, 0x70d1b9a75c00e8016, 0x70d80179b400e8016, 0x70fedc146c00e8016, 0x71551c50cc00e8016, 0x7177a5fecc00e8016, 0x71847a86cc00e8016]

private def rw36 : Array ℕ := #[0x71a13fd8d400e8016, 0x71c63c2f5c00e8017, 0x71e06d474400e8018, 0x7207a2ed5c00e8017, 0x721658a41400e8015, 0x722de02adc00e8017, 0x723307272c00e8017, 0x72662cd87c00e8016, 0x726a34aa4400e8017, 0x7272ced77400e8016, 0x72b8277dfc00e8016, 0x73073dd37400e8017, 0x73086ceab400e8016, 0x73396d0e8c00e8018, 0x7350e013fc00e8016, 0x735bf2488c00e8017, 0x736249829400e8017, 0x736ef9ef3400e8017, 0x7395bd1b3c00e8016, 0x73dad4409c00e8017, 0x73ebcafbac00e8017, 0x741027497400e8018, 0x744a5d72a400e8017, 0x74760ef07c00e8017, 0x748c7e344c00e8016, 0x74e7ca01a400e8016, 0x74ffd13d7c00e8015, 0x752839d97c00e8017, 0x75a119b8bc00e8017, 0x75aaad52ac00e8017, 0x75b9470b2400e8016, 0x75c5174e1400e8017]

private def rw37 : Array ℕ := #[0x75eda41f0c00e8017, 0x760ec08f1c00e8018, 0x7611f9d1ac00e8017, 0x76194447e400e8016, 0x761dfb495400e8016, 0x7660d322cc00e8016, 0x76a8851f3c00e8017, 0x76c58149bc00e8017, 0x7708b7f0a400e8016, 0x771d7a4ca400e8017, 0x775c9dfebc00e8017, 0x775f25019c00e8017, 0x776e8b20d400e8016, 0x77c30fe8cc00e8016, 0x77cbe2451c00e8018, 0x77ec58a69c00e8016, 0x78402280a400e8018, 0x78b8c3be4c00e8016, 0x78e6f61bf400e8015, 0x791cc813f400e8017, 0x79627e495c00e8016, 0x799376700c00e8017, 0x79a0d2783400e8017, 0x79b0831c9c00e8017, 0x79e63f0c5400e8017, 0x79e6c6845400e8016, 0x7a0b4bda5400e8016, 0x7a30b16f3400e8016, 0x7a5549c6d400e8018, 0x7aa117a02c00e8016, 0x7accc0d48c00e8017, 0x7adb6dd76400e8017]

private def rw38 : Array ℕ := #[0x7b3929f52c00e8015, 0x7b637a0cf400e8017, 0x7b7a37765c00e8016, 0x7ba55578d400e8017, 0x7baaf3816400e8017, 0x7c0def23fc00e8017, 0x7c48b8f72400e8016, 0x7c50b4852c00e8017, 0x7c58cc924400e8017, 0x7c633629cc00e8017, 0x7c6687c8cc00e8017, 0x7d02e2ea1c00e8017, 0x7d0928798c00e8017, 0x7d4195feac00e8016, 0x7d57e86ec400e8016, 0x7d5dc6837400e8016, 0x7d741df99c00e8017, 0x7df45b491c00e8017, 0x7e23ae51c400e8017, 0x7e6fa10c6400e8017, 0x7eb867b4ac00e8016, 0x7eff8397fc00e8016, 0x7f28d9da9400e8017, 0x7f2be5716400e8016, 0x7f2c52bd4400e8016, 0x7f2ecdb30400e8016, 0x7f826311bc00e8015, 0x7fb7c56e9400e8016, 0x7fbffeeaf400e8016, 0x7fc4dc726c00e8016, 0x7fe01cbe4c00e8017, 0x8002d310cc00e8017]

private def rw39 : Array ℕ := #[0x801f8f81f400e8018, 0x803850b24400e8017, 0x8045f207f400e8017, 0x80846df89400e8016, 0x80ec9607f400e8017, 0x8100e3861400e8015, 0x814f0ddedc00e8016, 0x815b5d3fec00e8016, 0x817c1a665400e8017, 0x81cc6e5ee400e8016, 0x81d011188400e8017, 0x81dae9c65c00e8017, 0x822d114af400e8017, 0x823226f6c400e8017, 0x8237f7d7dc00e8017, 0x82810a466c00e8017, 0x8281aa782400e8016, 0x82a7e7a14c00e8017, 0x82fb524cc400e8017, 0x83112648fc00e8016, 0x831ae9146400e8016, 0x833822ad7400e8016, 0x833bd8b06c00e8017, 0x8359587e4c00e8017, 0x83f5f9178400e8017, 0x83ffbd975400e8017, 0x840822e46c00e8016, 0x84586b7e0c00e8017, 0x845cb556ac00e8016, 0x846b9d6e0400e8018, 0x848d2110bc00e8018, 0x849e3a6e3400e8017]

private def rw40 : Array ℕ := #[0x84b95313c400e8017, 0x84d0c0dd0c00e8017, 0x854279931c00e8017, 0x85502e37c400e8016, 0x8576a54a1400e8015, 0x860826d85400e8016, 0x864034b05400e8016, 0x864a342ecc00e8016, 0x864b6c4c0c00e8017, 0x865a40ba2400e8017, 0x8665cc356c00e8018, 0x869b9286c400e8016, 0x86aba8cb8c00e8017, 0x86b454e62c00e8017, 0x86c76f110400e8018, 0x86f67cd13400e8017, 0x870ed4187400e8017, 0x88108848fc00e8017, 0x883d91c27c00e8017, 0x885cd2ab2400e8017, 0x888f9971dc00e8017, 0x8890c64f1c00e8016, 0x889216a22c00e8016, 0x88b86f0bbc00e8017, 0x88eb57ef4400e8017, 0x88fcc6674c00e8016, 0x894f98e1ac00e8017, 0x89910cd8cc00e8017, 0x89ae2b317400e8016, 0x8a1b0cfc8400e8015, 0x8a37889fac00e8017, 0x8adbd24d4c00e8017]

private def rw41 : Array ℕ := #[0x8ae11c235400e8017, 0x8af0c9c20400e8017, 0x8af21fee7400e8017, 0x8b0ebb565400e8016, 0x8b2ebe738c00e8017, 0x8b391bf85400e8017, 0x8b3ea9286400e8017, 0x8b7b69119c00e8018, 0x8b8c60ee5c00e8017, 0x8b8d6750d400e8016, 0x8b97cbe24c00e8016, 0x8bd723ec8c00e8016, 0x8c3b860da400e8017, 0x8c5354083c00e8017, 0x8c6253b90400e8016, 0x8c9712ad1c00e8017, 0x8cb7635f2c00e8016, 0x8ced2c1d3c00e8016, 0x8d15dc245c00e8016, 0x8d258d26cc00e8016, 0x8d4f95e0ac00e8017, 0x8ddadaaf1c00e8017, 0x8e22006fac00e8016, 0x8e816ca6dc00e8016, 0x8eccf661c400e8016, 0x8ee268acac00e8015, 0x8eeb96114400e8017, 0x8f4dffd64c00e8017, 0x8fa393ac8c00e8017, 0x8fae46275400e8017, 0x8faf94181400e8017, 0x8fbb736be400e8016]

private def rw42 : Array ℕ := #[0x8fbe10026c00e8017, 0x8fc4e68c7400e8016, 0x90056233d400e8018, 0x90180715d400e8016, 0x901c0344fc00e8016, 0x90934a1a4400e8016, 0x90eced603400e8016, 0x9115b8c10c00e8017, 0x9195ce5dac00e8016, 0x9206f3d26400e8017, 0x923b5f2afc00e8017, 0x924b850ef400e8017, 0x92958e547c00e8017, 0x929c1a9ee400e8017, 0x92af0440ac00e8016, 0x92e194c6fc00e8016, 0x933bf14e2400e8017, 0x93fc076f2c00e8017, 0x94254312b400e8018, 0x9443693e4400e8017, 0x944a08bc5c00e8017, 0x9470d78da400e8017, 0x94722a12bc00e8016, 0x949bf3230400e8017, 0x94b8c8559400e8017, 0x94c0f5024c00e8017, 0x94e69ae5f400e8018, 0x94ff42b6cc00e8016, 0x951f36954c00e8016, 0x952a4043bc00e8015, 0x9540d39d7c00e8017, 0x95994e562c00e8016]

private def rw43 : Array ℕ := #[0x95fdcf287400e8016, 0x960b862e7c00e8016, 0x9616b2cae400e8016, 0x966d7abcc400e8016, 0x9671a3c3cc00e8016, 0x96cc38b7ac00e8016, 0x96dfcbd70400e8016, 0x9726460fec00e8016, 0x97452800dc00e8016, 0x974927fc9400e8017, 0x9754560dec00e8017, 0x975a5ed2dc00e8018, 0x975beda09c00e8017, 0x97a372361c00e8017, 0x97c9d3012400e8018, 0x97dd67a76c00e8017, 0x98e056ee7400e8016, 0x990707ed4c00e8017, 0x991647894c00e8017, 0x99349a6b2c00e8017, 0x99c03b88e400e8017, 0x99d2b9684400e8018, 0x99d410feac00e8017, 0x99f1c4e79400e8016, 0x99f24935f400e8016, 0x9a01bc03a400e8017, 0x9acbece65c00e8017, 0x9b294f0fdc00e8017, 0x9b36b286f400e8017, 0x9b37d4277c00e8017, 0x9b6ad1607c00e8016, 0x9b7217dacc00e8016]

private def rw44 : Array ℕ := #[0x9c10eb82e400e8017, 0x9c297f368400e8015, 0x9c3b0e275c00e8017, 0x9c4acdcc2400e8016, 0x9c798e946c00e8017, 0x9c881e43ac00e8016, 0x9cab02d8dc00e8017, 0x9cb69b848c00e8016, 0x9cbaff3c6c00e8017, 0x9d25ca12fc00e8018, 0x9d558d7cfc00e8017, 0x9d90aacce400e8017, 0x9d92f0429c00e8016, 0x9d94df09e400e8017, 0x9e4a71990c00e8016, 0x9ea8f8734c00e8016, 0x9f3235ca3400e8017, 0x9f6ec9e52400e8017, 0x9fbc02134c00e8017, 0x9fbdf7a33400e8017, 0x9fc7d4d9bc00e8016, 0xa028a52f1400e8016, 0xa03a54c73c00e8016, 0xa0a8cab73400e8017, 0xa0f6f548fc00e8018, 0xa10a235b3c00e8017, 0xa10b2e909400e8017, 0xa10bcbaefc00e8016, 0xa11771c2ac00e8016, 0xa127e1b2fc00e8017, 0xa15ab34c0400e8017, 0xa1a77594ac00e8018]

private def rw45 : Array ℕ := #[0xa1d8dcdbcc00e8017, 0xa1e4ea7a1400e8016, 0xa29b81ab9400e8017, 0xa2b11f9efc00e8018, 0xa2df78259400e8017, 0xa354541f9400e8016, 0xa382213c7c00e8017, 0xa3e91c421400e8016, 0xa3f0c8848400e8016, 0xa4356b8e2c00e8017, 0xa4573a7d4c00e8016, 0xa48e49edec00e8017, 0xa4a38435c400e8017, 0xa4ae5735d400e8017, 0xa4b5b2734c00e8017, 0xa4badd14cc00e8018, 0xa4ecee76cc00e8016, 0xa4f45faa5c00e8016, 0xa5121fac1c00e8017, 0xa55692cb0c00e8016, 0xa5dc923eac00e8016, 0xa5e901d8b400e8016, 0xa6130e8bac00e8016, 0xa64d18593400e8016, 0xa69d726cdc00e8016, 0xa6a8b30c2400e8017, 0xa6aa6a2e6400e8016, 0xa738c3203c00e8017, 0xa77efefddc00e8016, 0xa7a332d2dc00e8016, 0xa7aaafdf8400e8016, 0xa830f43bb400e8017]

private def rw46 : Array ℕ := #[0xa844eb315c00e8017, 0xa8b5e3714c00e8017, 0xa8ee8a8a4400e8016, 0xa976d9fe3400e8016, 0xa9bdcd0ebc00e8016, 0xa9c1516ed400e8017, 0xa9f04a66b400e8016, 0xa9f68893dc00e8017, 0xaa302414ec00e8017, 0xaa574265bc00e8016, 0xaa68b7bd4400e8017, 0xaa8bbe2edc00e8016, 0xaaa8beaadc00e8017, 0xaadc9d64dc00e8016, 0xab33cc57fc00e8017, 0xab653210ac00e8016, 0xac00002d8c00e8017, 0xac0eca4b5c00e8016, 0xac200e5e6c00e8017, 0xac833abda400e8015, 0xad112a1afc00e8017, 0xad30ff711400e8017, 0xada161af6c00e8017, 0xada1f6e90c00e8018, 0xada559d64c00e8017, 0xadacafb50400e8017, 0xae0105e7fc00e8017, 0xae433c854c00e8017, 0xae88bb5b0c00e8015, 0xaee408c93400e8017, 0xaef27c2d8400e8016, 0xaf2671942400e8016]

private def rw47 : Array ℕ := #[0xaf445ebc2400e8016, 0xaf5bd1fe2400e8016, 0xaf6fa6162400e8016, 0xaf9c1cdabc00e8016, 0xaf9db500fc00e8017, 0xafc612b78c00e8016, 0xb021b5747c00e8017, 0xb05b916d7c00e8017, 0xb09d3cbd8400e8017, 0xb0c50c349400e8017, 0xb15370086400e8016, 0xb1907e693c00e8016, 0xb24e4dfe1c00e8016, 0xb2a1989e7400e8016, 0xb2b1f06e3c00e8016, 0xb2b8c8ab5c00e8017, 0xb2c9cc4a6c00e8017, 0xb3239d35bc00e8017, 0xb34389e4f400e8018, 0xb3558716a400e8018, 0xb36ca967ec00e8017, 0xb37a0622f400e8017, 0xb3b104eed400e8017, 0xb40b24ca8400e8016, 0xb4564feb8c00e8017, 0xb535f2688c00e8016, 0xb53e0aad5400e8016, 0xb5b107d65400e8017, 0xb5cc1415b400e8017, 0xb616813f0c00e8016, 0xb646368cac00e8017, 0xb68b6d143c00e8016]

private def rw48 : Array ℕ := #[0xb7acc8e66400e8016, 0xb7b562029400e8016, 0xb8b745bd8c00e8017, 0xb8d896224c00e8017, 0xb8defb34ec00e8018, 0xb8fcacc8d400e8018, 0xb911249f4400e8017, 0xb934e656d400e8016, 0xb946ae4d0400e8017, 0xb950dd555c00e8017, 0xb955fd5e9400e8016, 0xb9b84be7e400e8018, 0xb9c60b133400e8017, 0xb9d0411bac00e8017, 0xba1e98e91400e8017, 0xbad94dce1c00e8015, 0xbb3395761400e8016, 0xbb918a904c00e8017, 0xbbe5442fcc00e8017, 0xbc0331374400e8017, 0xbc10caa09400e8017, 0xbc17f437cc00e8017, 0xbc3ebf17c400e8018, 0xbc6ba8c8fc00e8017, 0xbc7366bcac00e8016, 0xbd32218b5400e8016, 0xbd6aba11fc00e8017, 0xbdb4a14f9c00e8016, 0xbdb6034cb400e8016, 0xbe7509974c00e8017, 0xbe9c2ee91400e8016, 0xbeaa4abe2400e8016]

private def rw49 : Array ℕ := #[0xbeb102711c00e8017, 0xbebc98dd1400e8017, 0xbebf58bc6c00e8016, 0xbf39f29aac00e8017, 0xbf3f3c7c8400e8016, 0xbf461c499400e8017, 0xbf5802807400e8017, 0xbf8f37f48400e8016, 0xc0241865ac00e8018, 0xc03c3c6f2400e8017, 0xc04c1eb53400e8016, 0xc07c76b80c00e8017, 0xc09ee76c4c00e8017, 0xc0e68f8c3c00e8016, 0xc0f832ff1400e8016, 0xc15cda175c00e8017, 0xc16d89697400e8017, 0xc184a7429c00e8017, 0xc1e1ffc79400e8017, 0xc1fb2aa6bc00e8017, 0xc20eb878c400e8017, 0xc255c7cb5400e8017, 0xc26604990c00e8017, 0xc2799d307400e8017, 0xc27b7c212400e8017, 0xc27d7c936400e8017, 0xc2862cb43c00e8017, 0xc2bc5ffc2400e8018, 0xc2c39dfe6400e8017, 0xc2da1b734c00e8018, 0xc2e89e4e9400e8017, 0xc2f153388c00e8017]

private def rw50 : Array ℕ := #[0xc3156b3fc400e8017, 0xc32d637f2c00e8017, 0xc376d8509c00e8016, 0xc40c8033e400e8017, 0xc4135f45ec00e8016, 0xc43674642c00e8016, 0xc4d3808bf400e8017, 0xc4d4c7227c00e8016, 0xc4f7daf73400e8016, 0xc540ddcf4c00e8017, 0xc56471100c00e8017, 0xc5af082e5400e8016, 0xc5ee5e20cc00e8017, 0xc6af6aca5400e8017, 0xc6dd15f48400e8017]

private def rAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then rw0 else (if j < 2 then rw1 else rw2)) else (if j < 4 then rw3 else (if j < 5 then rw4 else rw5))) else (if j < 9 then (if j < 7 then rw6 else (if j < 8 then rw7 else rw8)) else (if j < 10 then rw9 else (if j < 11 then rw10 else rw11)))) else (if j < 18 then (if j < 15 then (if j < 13 then rw12 else (if j < 14 then rw13 else rw14)) else (if j < 16 then rw15 else (if j < 17 then rw16 else rw17))) else (if j < 21 then (if j < 19 then rw18 else (if j < 20 then rw19 else rw20)) else (if j < 23 then (if j < 22 then rw21 else rw22) else (if j < 24 then rw23 else rw24))))) else (if j < 38 then (if j < 31 then (if j < 28 then (if j < 26 then rw25 else (if j < 27 then rw26 else rw27)) else (if j < 29 then rw28 else (if j < 30 then rw29 else rw30))) else (if j < 34 then (if j < 32 then rw31 else (if j < 33 then rw32 else rw33)) else (if j < 36 then (if j < 35 then rw34 else rw35) else (if j < 37 then rw36 else rw37)))) else (if j < 44 then (if j < 41 then (if j < 39 then rw38 else (if j < 40 then rw39 else rw40)) else (if j < 42 then rw41 else (if j < 43 then rw42 else rw43))) else (if j < 47 then (if j < 45 then rw44 else (if j < 46 then rw45 else rw46)) else (if j < 49 then (if j < 48 then rw47 else rw48) else (if j < 50 then rw49 else rw50)))))))[i%32]?.getD 0

private def rIx (b : ℕ) : ℕ := (if b < 77619609375 then (if b < 45150348375 then (if b < 33621328125 then (if b < 28932778875 then (if b < 26617086405 then (if b < 25556881779 then (if b < 25066077465 then (if b < 24850546875 then (if b < 24788224125 then (if b < 24698289525 then 0 else (if b < 24761230065 then 1 else 2)) else (if b < 24792712875 then 3 else (if b < 24818990625 then 4 else 5))) else (if b < 24960941775 then (if b < 24870380535 then 6 else (if b < 24930936135 then 7 else 8)) else (if b < 24968158875 then 9 else (if b < 25017890625 then 10 else 11)))) else (if b < 25232031825 then (if b < 25134453981 then (if b < 25080488433 then 12 else (if b < 25105283775 then 13 else 14)) else (if b < 25142566449 then 15 else (if b < 25194581685 then 16 else 17))) else (if b < 25372704357 then (if b < 25289170335 then 18 else (if b < 25362717435 then 19 else 20)) else (if b < 25504764285 then (if b < 25379157375 then 21 else 22) else (if b < 25529765625 then 23 else 24))))) else (if b < 26092945125 then (if b < 25986895935 then (if b < 25727917215 then (if b < 25559642745 then 25 else (if b < 25625258295 then 26 else 27)) else (if b < 25786096875 then 28 else (if b < 25793598285 then 29 else 30))) else (if b < 26055934905 then (if b < 25996559715 then 31 else (if b < 26034408855 then 32 else 33)) else (if b < 26082502875 then 34 else (if b < 26089063875 then 35 else 36)))) else (if b < 26281189935 then (if b < 26149921875 then (if b < 26098547475 then 37 else (if b < 26116715625 then 38 else 39)) else (if b < 26157529125 then 40 else (if b < 26162093475 then 41 else 42))) else (if b < 26433476685 then (if b < 26391886521 then 43 else (if b < 26414867325 then 44 else 45)) else (if b < 26495730261 then (if b < 26464722375 then 46 else 47) else (if b < 26568889875 then 48 else 49)))))) else (if b < 27457282125 then (if b < 27043075125 then (if b < 26821847325 then (if b < 26666823645 then (if b < 26618156565 then 50 else (if b < 26630498895 then 51 else 52)) else (if b < 26778036285 then 53 else (if b < 26784772245 then 54 else 55))) else (if b < 26992636125 then (if b < 26855063235 then 56 else (if b < 26961309375 then 57 else 58)) else (if b < 26996509575 then 59 else (if b < 27016365915 then 60 else 61)))) else (if b < 27153026901 then (if b < 27098843625 then (if b < 27075267765 then 62 else (if b < 27088911135 then 63 else 64)) else (if b < 27107590125 then 65 else (if b < 27139351239 then 66 else 67))) else (if b < 27385414875 then (if b < 27245736375 then 68 else (if b < 27277393605 then 69 else 70)) else (if b < 27409489965 then (if b < 27401567193 then 71 else 72) else (if b < 27449296875 then 73 else 74))))) else (if b < 28091448567 then (if b < 27762893613 then (if b < 27568171125 then (if b < 27486215757 then 75 else (if b < 27527072265 then 76 else 77)) else (if b < 27738871875 then 78 else (if b < 27751783059 then 79 else 80))) else (if b < 27918515625 then (if b < 27774140625 then 81 else (if b < 27853541625 then 82 else 83)) else (if b < 27961171875 then 84 else (if b < 28031134131 then 85 else 86)))) else (if b < 28454018175 then (if b < 28357728399 then (if b < 28213040625 then 87 else (if b < 28321668375 then 88 else 89)) else (if b < 28358794035 then 90 else (if b < 28362863529 then 91 else 92))) else (if b < 28697540625 then (if b < 28457092125 then 93 else (if b < 28694401065 then 94 else 95)) else (if b < 28773831933 then (if b < 28763045025 then 96 else 97) else (if b < 28876218525 then 98 else 99))))))) else (if b < 31217570475 then (if b < 29804097015 then (if b < 29340067185 then (if b < 29162703375 then (if b < 29009644125 then (if b < 28957050045 then 100 else (if b < 28985677875 then 101 else 102)) else (if b < 29113882875 then 103 else (if b < 29133900705 then 104 else 105))) else (if b < 29179811925 then (if b < 29168964825 then 106 else (if b < 29169979839 then 107 else 108)) else (if b < 29263271895 then 109 else (if b < 29317760703 then 110 else 111)))) else (if b < 29443723155 then (if b < 29400572565 then (if b < 29368828125 then 112 else (if b < 29394646875 then 113 else 114)) else (if b < 29409511131 then 115 else (if b < 29429638875 then 116 else 117))) else (if b < 29623546095 then (if b < 29444468625 then 118 else (if b < 29507824125 then 119 else 120)) else (if b < 29763498765 then (if b < 29649340875 then 121 else 122) else (if b < 29792923875 then 123 else 124))))) else (if b < 30524252913 then (if b < 30224613375 then (if b < 29859154875 then (if b < 29844871875 then 125 else (if b < 29845889073 then 126 else 127)) else (if b < 30133228125 then 128 else (if b < 30203587557 then 129 else 130))) else (if b < 30372890625 then (if b < 30296718375 then 131 else (if b < 30360591261 then 132 else 133)) else (if b < 30390606675 then 134 else (if b < 30474478125 then 135 else 136)))) else (if b < 30904453125 then (if b < 30824776125 then (if b < 30702236895 then 137 else (if b < 30793377615 then 138 else 139)) else (if b < 30892343625 then 140 else (if b < 30897734175 then 141 else 142))) else (if b < 31001077107 then (if b < 30948285375 then 143 else (if b < 30986611425 then 144 else 145)) else (if b < 31189566375 then (if b < 31142103615 then 146 else 147) else (if b < 31203046875 then 148 else 149)))))) else (if b < 32476640625 then (if b < 31773572985 then (if b < 31457821395 then (if b < 31399597125 then (if b < 31236188841 then 150 else (if b < 31245014493 then 151 else 152)) else (if b < 31420417875 then 153 else (if b < 31442993505 then 154 else 155))) else (if b < 31654730835 then (if b < 31515337035 then 156 else (if b < 31522103613 then 157 else 158)) else (if b < 31667283375 then 159 else (if b < 31770140787 then 160 else 161)))) else (if b < 31970313375 then (if b < 31919146875 then (if b < 31801549725 then 162 else (if b < 31886633625 then 163 else 164)) else (if b < 31928432445 then 165 else (if b < 31959997875 then 166 else 167))) else (if b < 32073778737 then (if b < 31975892025 then 168 else (if b < 32036242875 then 169 else 170)) else (if b < 32199506625 then (if b < 32137640535 then 171 else 172) else (if b < 32395757625 then 173 else 174))))) else (if b < 33138651735 then (if b < 32797561797 then (if b < 32603304195 then (if b < 32561418435 then 175 else (if b < 32601742173 then 176 else 177)) else (if b < 32778716685 then 178 else (if b < 32791839795 then 179 else 180))) else (if b < 32869453617 then (if b < 32823984375 then 181 else (if b < 32852840625 then 182 else 183)) else (if b < 32995733925 then (if b < 32981680875 then 184 else 185) else (if b < 33033222495 then 186 else 187)))) else (if b < 33471062625 then (if b < 33275224125 then (if b < 33170318181 then 188 else (if b < 33188128875 then 189 else 190)) else (if b < 33385078125 then 191 else (if b < 33424148205 then 192 else 193))) else (if b < 33555275325 then (if b < 33500487735 then 194 else (if b < 33543082125 then 195 else 196)) else (if b < 33578634375 then (if b < 33558900375 then 197 else 198) else (if b < 33594263703 then 199 else 200)))))))) else (if b < 38724528843 then (if b < 36413573625 then (if b < 34739128125 then (if b < 34193284125 then (if b < 33946171875 then (if b < 33730090065 then (if b < 33631108875 then 201 else (if b < 33634696095 then 202 else 203)) else (if b < 33850112625 then 204 else (if b < 33911564895 then 205 else 206))) else (if b < 34126440075 then (if b < 34005437739 then 207 else (if b < 34073145645 then 208 else 209)) else (if b < 34152628125 then 210 else (if b < 34162563435 then 211 else 212)))) else (if b < 34367709915 then (if b < 34239212865 then (if b < 34205999625 then 213 else (if b < 34221968235 then 214 else 215)) else (if b < 34243019811 then 216 else (if b < 34255801125 then 217 else 218))) else (if b < 34487578125 then (if b < 34407316125 then 219 else (if b < 34485232275 then 220 else 221)) else (if b < 34664540625 then (if b < 34525348875 then 222 else 223) else (if b < 34665722091 then 224 else 225))))) else (if b < 35489920851 then (if b < 35223023745 then (if b < 35092508451 then (if b < 34780890375 then 226 else (if b < 35070934635 then 227 else 228)) else (if b < 35116937625 then 229 else (if b < 35118159615 then 230 else 231))) else (if b < 35392846125 then (if b < 35230586391 then 232 else (if b < 35309799525 then 233 else 234)) else (if b < 35404838469 then 235 else (if b < 35413721343 then 236 else 237)))) else (if b < 35832818637 then (if b < 35719997625 then (if b < 35507804409 then 238 else (if b < 35629039875 then 239 else 240)) else (if b < 35726230575 then 241 else (if b < 35805212625 then 242 else 243))) else (if b < 35934033135 then (if b < 35843179185 then 244 else (if b < 35891307375 then 245 else 246)) else (if b < 36020273625 then (if b < 35937242055 then 247 else 248) else (if b < 36273909375 then 249 else 250)))))) else (if b < 37602340545 then (if b < 36919483965 then (if b < 36620540775 then (if b < 36537966465 then (if b < 36477065625 then 251 else (if b < 36524689425 then 252 else 253)) else (if b < 36551553885 then 254 else (if b < 36564609375 then 255 else 256))) else (if b < 36779183595 then (if b < 36635036295 then 257 else (if b < 36725282685 then 258 else 259)) else (if b < 36860396625 then 260 else (if b < 36861878625 then 261 else 262)))) else (if b < 37298113875 then (if b < 37083183291 then (if b < 36925926219 then 263 else (if b < 37036027875 then 264 else 265)) else (if b < 37159901415 then 266 else (if b < 37189956375 then 267 else 268))) else (if b < 37457872335 then (if b < 37384602255 then 269 else (if b < 37400728365 then 270 else 271)) else (if b < 37550586255 then (if b < 37502954775 then 272 else 273) else (if b < 37591719165 then 274 else 275))))) else (if b < 38230234875 then (if b < 37772109375 then (if b < 37717332345 then (if b < 37684203375 then 276 else (if b < 37698335955 then 277 else 278)) else (if b < 37722628125 then 279 else (if b < 37755790875 then 280 else 281))) else (if b < 38098177845 then (if b < 37789690575 then 282 else (if b < 37924475589 then 283 else 284)) else (if b < 38170584375 then (if b < 38120581125 then 285 else 286) else (if b < 38181688545 then 287 else 288)))) else (if b < 38410969905 then (if b < 38285895375 then (if b < 38267355555 then 289 else (if b < 38271610377 then 290 else 291)) else (if b < 38334079875 then 292 else (if b < 38373285951 then 293 else 294))) else (if b < 38446902585 then (if b < 38412413325 then 295 else (if b < 38430325395 then 296 else 297)) else (if b < 38549043855 then (if b < 38519971875 then 298 else 299) else (if b < 38587154625 then 300 else 301))))))) else (if b < 41815035405 then (if b < 39761326605 then (if b < 39215917125 then (if b < 38978350125 then (if b < 38826084375 then (if b < 38742721875 then 302 else (if b < 38799074925 then 303 else 304)) else (if b < 38901895515 then 305 else (if b < 38959977375 then 306 else 307))) else (if b < 39029239557 then (if b < 38994958275 then 308 else (if b < 39023639655 then 309 else 310)) else (if b < 39131663571 then 311 else (if b < 39137129955 then 312 else 313)))) else (if b < 39450775875 then (if b < 39259555335 then (if b < 39222334125 then 314 else (if b < 39249707805 then 315 else 316)) else (if b < 39313828125 then 317 else (if b < 39416453895 then 318 else 319))) else (if b < 39591485505 then (if b < 39496999113 then 320 else (if b < 39580041501 then 321 else 322)) else (if b < 39702311649 then (if b < 39665205657 then 323 else 324) else (if b < 39734296875 then 325 else 326))))) else (if b < 40836550755 then (if b < 40397680125 then (if b < 40165152885 then (if b < 39820691625 then 327 else (if b < 39851240625 then 328 else 329)) else (if b < 40172161491 then 330 else (if b < 40373938605 then 331 else 332))) else (if b < 40616384445 then (if b < 40413515625 then 333 else (if b < 40426705935 then 334 else 335)) else (if b < 40715078625 then 336 else (if b < 40803984375 then 337 else 338)))) else (if b < 41201494425 then (if b < 40968580653 then (if b < 40911213915 then 339 else (if b < 40947946767 then 340 else 341)) else (if b < 41076094059 then 342 else (if b < 41092734375 then 343 else 344))) else (if b < 41411062875 then (if b < 41207193027 then 345 else (if b < 41394648015 then 346 else 347)) else (if b < 41503279545 then (if b < 41472964533 then 348 else 349) else (if b < 41807332875 then 350 else 351)))))) else (if b < 43735388697 then (if b < 43034223375 then (if b < 42360120855 then (if b < 41901134625 then (if b < 41852579769 then 352 else (if b < 41864680845 then 353 else 354)) else (if b < 42026145315 then 355 else (if b < 42148617225 then 356 else 357))) else (if b < 42647551947 then (if b < 42421640625 then 358 else (if b < 42503348745 then 359 else 360)) else (if b < 42923671875 then 361 else (if b < 42983131653 then 362 else 363)))) else (if b < 43247542275 then (if b < 43136079525 then (if b < 43084225485 then 364 else (if b < 43129890375 then 365 else 366)) else (if b < 43147157625 then 367 else (if b < 43197290955 then 368 else 369))) else (if b < 43444416015 then (if b < 43256827845 then 370 else (if b < 43376569929 then 371 else 372)) else (if b < 43603489125 then (if b < 43564038375 then 373 else 374) else (if b < 43627404249 then 375 else 376))))) else (if b < 44575029135 then (if b < 43938984375 then (if b < 43871953125 then (if b < 43808330115 then 377 else (if b < 43825580253 then 378 else 379)) else (if b < 43910521875 then 380 else (if b < 43923295845 then 381 else 382))) else (if b < 44143704891 then (if b < 43979142375 then 383 else (if b < 44026739757 then 384 else 385)) else (if b < 44539621875 then (if b < 44347675515 then 386 else 387) else (if b < 44562065625 then 388 else 389)))) else (if b < 44886456615 then (if b < 44630060475 then (if b < 44620480125 then 390 else (if b < 44626883175 then 391 else 392)) else (if b < 44641287075 then 393 else (if b < 44758438725 then 394 else 395))) else (if b < 45118939437 then (if b < 44994182625 then 396 else (if b < 45099140625 then 397 else 398)) else (if b < 45131687601 then (if b < 45123813735 then 399 else 400) else (if b < 45135135045 then 401 else 402))))))))) else (if b < 59362408035 then (if b < 51339418515 then (if b < 47934898011 then (if b < 46569534375 then (if b < 45908575713 then (if b < 45505087875 then (if b < 45394782615 then (if b < 45168046875 then 403 else (if b < 45309266541 then 404 else 405)) else (if b < 45398313675 then 406 else (if b < 45503935785 then 407 else 408))) else (if b < 45657823365 then (if b < 45505765305 then 409 else (if b < 45518622765 then 410 else 411)) else (if b < 45781843965 then 412 else (if b < 45890203359 then 413 else 414)))) else (if b < 46145966625 then (if b < 46070766819 then (if b < 46043609625 then 415 else (if b < 46060877205 then 416 else 417)) else (if b < 46105434375 then 418 else (if b < 46125464931 then 419 else 420))) else (if b < 46328791509 then (if b < 46151015625 then 421 else (if b < 46310250987 then 422 else 423)) else (if b < 46386018315 then (if b < 46346083875 then 424 else 425) else (if b < 46497489885 then 426 else 427))))) else (if b < 46990658715 then (if b < 46822201125 then (if b < 46725842625 then (if b < 46664632035 then 428 else (if b < 46710766125 then 429 else 430)) else (if b < 46734451335 then 431 else (if b < 46776412683 then 432 else 433))) else (if b < 46900682829 then (if b < 46830679875 then 434 else (if b < 46899084375 then 435 else 436)) else (if b < 46939921875 then 437 else (if b < 46967301225 then 438 else 439)))) else (if b < 47476190853 then (if b < 47115498045 then (if b < 47091768255 then 440 else (if b < 47093661615 then 441 else 442)) else (if b < 47376525735 then 443 else (if b < 47412421875 then 444 else 445))) else (if b < 47777016105 then (if b < 47589765405 then 446 else (if b < 47617750125 then 447 else 448)) else (if b < 47888399475 then (if b < 47884438875 then 449 else 450) else (if b < 47912681817 then 451 else 452)))))) else (if b < 49568567139 then (if b < 49099308489 then (if b < 48633019875 then (if b < 48578268375 then (if b < 48222890625 then 453 else (if b < 48479695803 then 454 else 455)) else (if b < 48593717235 then 456 else (if b < 48600946485 then 457 else 458))) else (if b < 49033359375 then (if b < 48887556795 then 459 else (if b < 48983371515 then 460 else 461)) else (if b < 49076465625 then 462 else (if b < 49090742415 then 463 else 464)))) else (if b < 49394296875 then (if b < 49206356199 then (if b < 49153159125 then 465 else (if b < 49158401985 then 466 else 467)) else (if b < 49279342875 then 468 else (if b < 49286674125 then 469 else 470))) else (if b < 49433719335 then (if b < 49408666125 then 471 else (if b < 49417769115 then 472 else 473)) else (if b < 49476763875 then (if b < 49462788375 then 474 else 475) else (if b < 49524101055 then 476 else 477))))) else (if b < 50384510631 then (if b < 50066170875 then (if b < 49882391559 then (if b < 49603073625 then 478 else (if b < 49762873875 then 479 else 480)) else (if b < 49929900405 then 481 else (if b < 50016722805 then 482 else 483))) else (if b < 50173250985 then (if b < 50107567125 then 484 else (if b < 50129181375 then 485 else 486)) else (if b < 50239063875 then (if b < 50180450859 then 487 else 488) else (if b < 50312138877 then 489 else 490)))) else (if b < 50772571875 then (if b < 50639768487 then (if b < 50404921875 then 491 else (if b < 50540749875 then 492 else 493)) else (if b < 50658016695 then 494 else (if b < 50678297865 then 495 else 496))) else (if b < 51186704625 then (if b < 51000993225 then 497 else (if b < 51167943255 then 498 else 499)) else (if b < 51222765825 then (if b < 51212497875 then 500 else 501) else (if b < 51289050813 then 502 else 503))))))) else (if b < 55350465885 then (if b < 53437116447 then (if b < 52395646875 then (if b < 51728005875 then (if b < 51496223625 then (if b < 51451422165 then 504 else (if b < 51473344923 then 505 else 506)) else (if b < 51580546875 then 507 else (if b < 51644352375 then 508 else 509))) else (if b < 51909349635 then (if b < 51848671875 then 510 else (if b < 51863755125 then 511 else 512)) else (if b < 51960234375 then 513 else (if b < 52214857695 then 514 else 515)))) else (if b < 52710557625 then (if b < 52523661465 then (if b < 52441021269 then 516 else (if b < 52492866075 then 517 else 518)) else (if b < 52658497815 then 519 else (if b < 52664259375 then 520 else 521))) else (if b < 52848885375 then (if b < 52757884725 then 522 else (if b < 52796688945 then 523 else 524)) else (if b < 53298984375 then (if b < 53242795125 then 525 else 526) else (if b < 53322382971 then 527 else 528))))) else (if b < 53916384375 then (if b < 53675413155 then (if b < 53564598087 then (if b < 53522328825 then 529 else (if b < 53547315003 then 530 else 531)) else (if b < 53574297777 then 532 else (if b < 53627262975 then 533 else 534))) else (if b < 53830544625 then (if b < 53732303625 then 535 else (if b < 53816272965 then 536 else 537)) else (if b < 53875053375 then 538 else (if b < 53895257955 then 539 else 540)))) else (if b < 54951578955 then (if b < 54681200145 then (if b < 53959245795 then 541 else (if b < 54480591165 then 542 else 543)) else (if b < 54833593815 then 544 else (if b < 54848059497 then 545 else 546))) else (if b < 55205390625 then (if b < 55063061625 then 547 else (if b < 55133071875 then 548 else 549)) else (if b < 55231086225 then (if b < 55221450375 then 550 else 551) else (if b < 55231624305 then 552 else 553)))))) else (if b < 57275699481 then (if b < 56141219475 then (if b < 55617329625 then (if b < 55474453125 then (if b < 55400163273 then 554 else (if b < 55428079707 then 555 else 556)) else (if b < 55510470015 then 557 else (if b < 55615921515 then 558 else 559))) else (if b < 55769875623 then (if b < 55639959375 then 560 else (if b < 55681952235 then 561 else 562)) else (if b < 55775900565 then 563 else (if b < 55925458875 then 564 else 565)))) else (if b < 56624078511 then (if b < 56375568249 then (if b < 56231214039 then 566 else (if b < 56373646875 then 567 else 568)) else (if b < 56406796875 then 569 else (if b < 56573283195 then 570 else 571))) else (if b < 56858902485 then (if b < 56745916227 then 572 else (if b < 56811928635 then 573 else 574)) else (if b < 57192431373 then (if b < 57034550265 then 575 else 576) else (if b < 57237497625 then 577 else 578))))) else (if b < 58290422715 then (if b < 57504530655 then (if b < 57393984375 then (if b < 57379350105 then 579 else (if b < 57381506325 then 580 else 581)) else (if b < 57458671875 then 582 else (if b < 57475387125 then 583 else 584))) else (if b < 57965373375 then (if b < 57847752963 then 585 else (if b < 57948515625 then 586 else 587)) else (if b < 58073203125 then (if b < 58016331945 then 588 else 589) else (if b < 58112708115 then 590 else 591)))) else (if b < 58610553183 then (if b < 58530266025 then (if b < 58352204625 then 592 else (if b < 58375078125 then 593 else 594)) else (if b < 58541049567 then 595 else (if b < 58557590091 then 596 else 597))) else (if b < 59147034219 then (if b < 58634296875 then 598 else (if b < 59001690033 then 599 else 600)) else (if b < 59304169197 then (if b < 59278415625 then 601 else 602) else (if b < 59356171875 then 603 else 604)))))))) else (if b < 67591055259 then (if b < 63278699055 then (if b < 61186841235 then (if b < 60377547825 then (if b < 59729977125 then (if b < 59507539245 then (if b < 59373439125 then 605 else (if b < 59504688243 then 606 else 607)) else (if b < 59565589083 then 608 else (if b < 59569453125 then 609 else 610))) else (if b < 59875115625 then (if b < 59846999121 then 611 else (if b < 59868565185 then 612 else 613)) else (if b < 60163549875 then 614 else (if b < 60239268375 then 615 else 616)))) else (if b < 60577068915 then (if b < 60523861125 then (if b < 60390511335 then 617 else (if b < 60399495585 then 618 else 619)) else (if b < 60535995975 then 620 else (if b < 60546559185 then 621 else 622))) else (if b < 60709140765 then (if b < 60606417375 then 623 else (if b < 60658639335 then 624 else 625)) else (if b < 61016484375 then (if b < 60874482375 then 626 else 627) else (if b < 61034234625 then 628 else 629))))) else (if b < 62232770145 then (if b < 61584019035 then (if b < 61492614183 then (if b < 61331662161 then 630 else (if b < 61400831625 then 631 else 632)) else (if b < 61492699125 then 633 else (if b < 61565707125 then 634 else 635))) else (if b < 62067875415 then (if b < 61803154875 then 636 else (if b < 61940141835 then 637 else 638)) else (if b < 62073418095 then 639 else (if b < 62086745721 then 640 else 641)))) else (if b < 62477636445 then (if b < 62331037461 then (if b < 62294295375 then 642 else (if b < 62307670425 then 643 else 644)) else (if b < 62334547275 then 645 else (if b < 62439609375 then 646 else 647))) else (if b < 63005840625 then (if b < 62482084665 then 648 else (if b < 62504924625 then 649 else 650)) else (if b < 63042890625 then (if b < 63035993625 then 651 else 652) else (if b < 63134502165 then 653 else 654)))))) else (if b < 65603282745 then (if b < 64451804625 then (if b < 63675871875 then (if b < 63527680755 then (if b < 63426309375 then 655 else (if b < 63495684945 then 656 else 657)) else (if b < 63555083865 then 658 else (if b < 63582553125 then 659 else 660))) else (if b < 64195586235 then (if b < 64094581551 then 661 else (if b < 64120546875 then 662 else 663)) else (if b < 64367428125 then 664 else (if b < 64424014875 then 665 else 666)))) else (if b < 65074527375 then (if b < 64681259643 then (if b < 64593082125 then 667 else (if b < 64601258085 then 668 else 669)) else (if b < 64682107875 then 670 else (if b < 64820433951 then 671 else 672))) else (if b < 65228549925 then (if b < 65214547875 then 673 else (if b < 65217169875 then 674 else 675)) else (if b < 65416179675 then (if b < 65242734375 then 676 else 677) else (if b < 65428231869 then 678 else 679))))) else (if b < 66348713925 then (if b < 65811477375 then (if b < 65744440965 then (if b < 65613042495 then 680 else (if b < 65697237375 then 681 else 682)) else (if b < 65768339637 then 683 else (if b < 65775444735 then 684 else 685))) else (if b < 65943065331 then (if b < 65844640125 then 686 else (if b < 65916973395 then 687 else 688)) else (if b < 66141988605 then (if b < 65950189305 then 689 else 690) else (if b < 66315564315 then 691 else 692)))) else (if b < 66740034375 then (if b < 66655285125 then (if b < 66507436125 then 693 else (if b < 66508426215 then 694 else 695)) else (if b < 66662578125 then 696 else (if b < 66681970875 then 697 else 698))) else (if b < 67384865625 then (if b < 66859334685 then 699 else (if b < 67141370205 then 700 else 701)) else (if b < 67451484375 then (if b < 67404468495 then 702 else 703) else (if b < 67505318595 then 704 else 705))))))) else (if b < 71859757095 then (if b < 69640407837 then (if b < 68576720121 then (if b < 67881457215 then (if b < 67703782905 then (if b < 67644315375 then 706 else (if b < 67684212981 then 707 else 708)) else (if b < 67736584125 then 709 else (if b < 67802109375 then 710 else 711))) else (if b < 68170545135 then (if b < 67905703125 then 712 else (if b < 67960423575 then 713 else 714)) else (if b < 68304198105 then 715 else (if b < 68512627953 then 716 else 717)))) else (if b < 69110080875 then (if b < 68829197745 then (if b < 68727039381 then 718 else (if b < 68781194625 then 719 else 720)) else (if b < 68868646875 then 721 else (if b < 68991080025 then 722 else 723))) else (if b < 69295078125 then (if b < 69172132575 then 724 else (if b < 69184876761 then 725 else 726)) else (if b < 69369978405 then (if b < 69333741477 then 727 else 728) else (if b < 69459213285 then 729 else 730))))) else (if b < 70921223373 then (if b < 70242551379 then (if b < 70046474355 then (if b < 69736803045 then 731 else (if b < 69984949125 then 732 else 733)) else (if b < 70127959275 then 734 else (if b < 70148203125 then 735 else 736))) else (if b < 70562090655 then (if b < 70346962455 then 737 else (if b < 70451992875 then 738 else 739)) else (if b < 70838914575 then 740 else (if b < 70888228125 then 741 else 742)))) else (if b < 71461348875 then (if b < 71202078675 then (if b < 70949617011 then 743 else (if b < 71006580645 then 744 else 745)) else (if b < 71243849985 then 746 else (if b < 71401390515 then 747 else 748))) else (if b < 71599041423 then (if b < 71570387889 then 749 else (if b < 71591081445 then 750 else 751)) else (if b < 71635120557 then (if b < 71628046875 then 752 else 753) else (if b < 71711872155 then 754 else 755)))))) else (if b < 74526908625 then (if b < 72759946875 then (if b < 72381378465 then (if b < 72110390625 then (if b < 71893465875 then 756 else (if b < 72031991031 then 757 else 758)) else (if b < 72212665875 then 759 else (if b < 72291767625 then 760 else 761))) else (if b < 72673089489 then (if b < 72480403125 then 762 else (if b < 72590614635 then 763 else 764)) else (if b < 72673189875 then 765 else (if b < 72683241345 then 766 else 767)))) else (if b < 73426324125 then (if b < 73180696875 then (if b < 72829560375 then 768 else (if b < 72905033817 then 769 else 770)) else (if b < 73330136055 then 771 else (if b < 73332223965 then 772 else 773))) else (if b < 73591068375 then (if b < 73505791359 then 774 else (if b < 73533126051 then 775 else 776)) else (if b < 74206198143 then (if b < 74156937855 then 777 else 778) else (if b < 74505234375 then 779 else 780))))) else (if b < 76046186853 then (if b < 75134796555 then (if b < 74783917065 then (if b < 74605442769 then 781 else (if b < 74762300613 then 782 else 783)) else (if b < 75040354935 then 784 else (if b < 75045460875 then 785 else 786))) else (if b < 75288330117 then (if b < 75225225075 then 787 else (if b < 75246975375 then 788 else 789)) else (if b < 75647061567 then (if b < 75499144875 then 790 else 791) else (if b < 75663856125 then 792 else 793)))) else (if b < 76553680203 then (if b < 76372915905 then (if b < 76315078125 then 794 else (if b < 76337278875 then 795 else 796)) else (if b < 76464089625 then 797 else (if b < 76517958825 then 798 else 799))) else (if b < 77240678625 then (if b < 76863197565 then 800 else (if b < 77164391535 then 801 else 802)) else (if b < 77324274027 then (if b < 77310030525 then 803 else 804) else (if b < 77490652239 then 805 else 806)))))))))) else (if b < 131200736205 then (if b < 100091193345 then (if b < 87984976365 then (if b < 82878497325 then (if b < 80506342917 then (if b < 79202596473 then (if b < 78201522945 then (if b < 77816392875 then (if b < 77644943145 then 807 else (if b < 77712009375 then 808 else 809)) else (if b < 77898515625 then 810 else (if b < 78108431625 then 811 else 812))) else (if b < 78960876225 then (if b < 78675411375 then 813 else (if b < 78774427875 then 814 else 815)) else (if b < 79047478125 then 816 else (if b < 79162456275 then 817 else 818)))) else (if b < 79918677135 then (if b < 79715390625 then (if b < 79492488075 then 819 else (if b < 79636659375 then 820 else 821)) else (if b < 79813999125 then 822 else (if b < 79825815927 then 823 else 824))) else (if b < 80109861975 then (if b < 80013561615 then 825 else (if b < 80022458061 then 826 else 827)) else (if b < 80313846165 then (if b < 80144417925 then 828 else 829) else (if b < 80316864225 then 830 else 831))))) else (if b < 81500186625 then (if b < 81165683235 then (if b < 80969469399 then (if b < 80695689165 then 832 else (if b < 80795621907 then 833 else 834)) else (if b < 81007509375 then 835 else (if b < 81078046875 then 836 else 837))) else (if b < 81319940625 then (if b < 81222864723 then 838 else (if b < 81286866375 then 839 else 840)) else (if b < 81461770875 then 841 else (if b < 81479261325 then 842 else 843)))) else (if b < 81751783113 then (if b < 81668257125 then (if b < 81571153125 then 844 else (if b < 81651796875 then 845 else 846)) else (if b < 81675550125 then 847 else (if b < 81716964615 then 848 else 849))) else (if b < 82407319137 then (if b < 81933520977 then 850 else (if b < 82126223865 then 851 else 852)) else (if b < 82611289761 then (if b < 82440703125 then 853 else 854) else (if b < 82758121875 then 855 else 856)))))) else (if b < 85541629095 then (if b < 84559293819 then (if b < 83865278475 then (if b < 83071713375 then (if b < 82881283485 then 857 else (if b < 82936339101 then 858 else 859)) else (if b < 83546953875 then 860 else (if b < 83815991259 then 861 else 862))) else (if b < 84467876625 then (if b < 84172790625 then 863 else (if b < 84197277255 then 864 else 865)) else (if b < 84507309315 then 866 else (if b < 84528566955 then 867 else 868)))) else (if b < 84768590907 then (if b < 84693984375 then (if b < 84583185687 then 869 else (if b < 84651328125 then 870 else 871)) else (if b < 84742826805 then 872 else (if b < 84750394365 then 873 else 874))) else (if b < 85001655375 then (if b < 84793100535 then 875 else (if b < 84807896481 then 876 else 877)) else (if b < 85283991375 then (if b < 85163203125 then 878 else 879) else (if b < 85317421875 then 880 else 881))))) else (if b < 86720353335 then (if b < 85955334465 then (if b < 85721209875 then (if b < 85584170133 then 882 else (if b < 85661577729 then 883 else 884)) else (if b < 85752370275 then 885 else (if b < 85921171875 then 886 else 887))) else (if b < 86242555245 then (if b < 86160494511 then 888 else (if b < 86199119055 then 889 else 890)) else (if b < 86662888065 then (if b < 86637684375 then 891 else 892) else (if b < 86716198569 then 893 else 894)))) else (if b < 87230738595 then (if b < 86971262625 then (if b < 86751328125 then 895 else (if b < 86902785333 then 896 else 897)) else (if b < 87024762825 then 898 else (if b < 87174140625 then 899 else 900))) else (if b < 87500210655 then (if b < 87268366185 then 901 else (if b < 87297658875 then 902 else 903)) else (if b < 87545390625 then (if b < 87511087125 then 904 else 905) else (if b < 87698234169 then 906 else 907))))))) else (if b < 93192265881 then (if b < 90838324395 then (if b < 89203881375 then (if b < 88728744195 then (if b < 88587159375 then (if b < 88355446179 then 908 else (if b < 88475686425 then 909 else 910)) else (if b < 88590178677 then 911 else (if b < 88690090125 then 912 else 913))) else (if b < 88822787625 then (if b < 88735061415 then 914 else (if b < 88770586905 then 915 else 916)) else (if b < 88961594085 then 917 else (if b < 88980694803 then 918 else 919)))) else (if b < 89980648875 then (if b < 89556796875 then (if b < 89320874445 then 920 else (if b < 89356045779 then 921 else 922)) else (if b < 89661603915 then 923 else (if b < 89873820729 then 924 else 925))) else (if b < 90501732321 then (if b < 90091486485 then 926 else (if b < 90190546875 then 927 else 928)) else (if b < 90616640625 then (if b < 90564733875 then 929 else 930) else (if b < 90791176905 then 931 else 932))))) else (if b < 91788132555 then (if b < 91284438375 then (if b < 91184430051 then (if b < 91068225633 then 933 else (if b < 91088443875 then 934 else 935)) else (if b < 91194280905 then 936 else (if b < 91257890625 then 937 else 938))) else (if b < 91319969895 then (if b < 91294175115 then 939 else (if b < 91307214999 then 940 else 941)) else (if b < 91599235695 then 942 else (if b < 91758951375 then 943 else 944)))) else (if b < 92136068325 then (if b < 92055910401 then (if b < 91801787805 then 945 else (if b < 91878877125 then 946 else 947)) else (if b < 92093203125 then 948 else (if b < 92102297859 then 949 else 950))) else (if b < 92726957895 then (if b < 92622565035 then 951 else (if b < 92699990625 then 952 else 953)) else (if b < 93056910375 then (if b < 92980031625 then 954 else 955) else (if b < 93175228125 then 956 else 957)))))) else (if b < 96489768375 then (if b < 95034040101 then (if b < 94405273875 then (if b < 93603068559 then (if b < 93419746875 then 958 else (if b < 93429711375 then 959 else 960)) else (if b < 93853500195 then 961 else (if b < 94298203125 then 962 else 963))) else (if b < 94737557313 then (if b < 94507446033 then 964 else (if b < 94712571135 then 965 else 966)) else (if b < 94785296067 then 967 else (if b < 94879003725 then 968 else 969)))) else (if b < 95625877347 then (if b < 95213406015 then (if b < 95108924625 then 970 else (if b < 95127993675 then 971 else 972)) else (if b < 95238655875 then 973 else (if b < 95400078345 then 974 else 975))) else (if b < 96067726755 then (if b < 95635843875 then 976 else (if b < 95840884425 then 977 else 978)) else (if b < 96402271875 then (if b < 96340191885 then 979 else 980) else (if b < 96487021125 then 981 else 982))))) else (if b < 98253195495 then (if b < 97766085417 then (if b < 96922747845 then (if b < 96497578125 then 983 else (if b < 96743661795 then 984 else 985)) else (if b < 96947065215 then 986 else (if b < 97419262875 then 987 else 988))) else (if b < 98065064097 then (if b < 97794353085 then 989 else (if b < 98015673483 then 990 else 991)) else (if b < 98147109375 then (if b < 98129694915 then 992 else 993) else (if b < 98210831565 then 994 else 995)))) else (if b < 99211360545 then (if b < 98737309125 then (if b < 98439928125 then 996 else (if b < 98468565195 then 997 else 998)) else (if b < 99009178125 then 999 else (if b < 99095390625 then 1000 else 1001))) else (if b < 99796640625 then (if b < 99476934375 then 1002 else (if b < 99682910145 then 1003 else 1004)) else (if b < 99872274645 then (if b < 99868521753 then 1005 else 1006) else (if b < 99918846027 then 1007 else 1008)))))))) else (if b < 114652059795 then (if b < 106956592743 then (if b < 103286711385 then (if b < 101521126575 then (if b < 101097732225 then (if b < 100376495835 then (if b < 100227514023 then 1009 else (if b < 100329974745 then 1010 else 1011)) else (if b < 100690484895 then 1012 else (if b < 100932598305 then 1013 else 1014))) else (if b < 101333929851 then (if b < 101144928339 then 1015 else (if b < 101148994947 then 1016 else 1017)) else (if b < 101386891515 then 1018 else (if b < 101516262705 then 1019 else 1020)))) else (if b < 102014674125 then (if b < 101652960045 then (if b < 101532094125 then 1021 else (if b < 101543203125 then 1022 else 1023)) else (if b < 101756537883 then 1024 else (if b < 101923019835 then 1025 else 1026))) else (if b < 102389990625 then (if b < 102049240293 then 1027 else (if b < 102346024473 then 1028 else 1029)) else (if b < 102662190477 then (if b < 102554122125 then 1030 else 1031) else (if b < 102886017507 then 1032 else 1033))))) else (if b < 105105853125 then (if b < 104421442125 then (if b < 103767780375 then (if b < 103574566095 then 1034 else (if b < 103601890161 then 1035 else 1036)) else (if b < 103951715175 then 1037 else (if b < 104049645375 then 1038 else 1039))) else (if b < 104759050275 then (if b < 104602874607 then 1040 else (if b < 104697483891 then 1041 else 1042)) else (if b < 104770367625 then 1043 else (if b < 104877196875 then 1044 else 1045)))) else (if b < 105921307635 then (if b < 105392109375 then (if b < 105109435431 then 1046 else (if b < 105156154125 then 1047 else 1048)) else (if b < 105676113375 then 1049 else (if b < 105883152291 then 1050 else 1051))) else (if b < 106750903875 then (if b < 106298209875 then 1052 else (if b < 106443203625 then 1053 else 1054)) else (if b < 106906177917 then (if b < 106796951625 then 1055 else 1056) else (if b < 106922082267 then 1057 else 1058)))))) else (if b < 110753671875 then (if b < 108837421875 then (if b < 107763417333 then (if b < 107281108935 then (if b < 107080677375 then 1059 else (if b < 107125142355 then 1060 else 1061)) else (if b < 107626084839 then 1062 else (if b < 107668763475 then 1063 else 1064))) else (if b < 108253642185 then (if b < 107850234375 then 1065 else (if b < 108222159375 then 1066 else 1067)) else (if b < 108383216865 then 1068 else (if b < 108410859375 then 1069 else 1070)))) else (if b < 109976348625 then (if b < 109176520635 then (if b < 108892265625 then 1071 else (if b < 109054320375 then 1072 else 1073)) else (if b < 109267977819 then 1074 else (if b < 109586404785 then 1075 else 1076))) else (if b < 110514001455 then (if b < 110036790171 then 1077 else (if b < 110236647675 then 1078 else 1079)) else (if b < 110545226715 then (if b < 110525940525 then 1080 else 1081) else (if b < 110697890625 then 1082 else 1083))))) else (if b < 112185495345 then (if b < 111492255303 then (if b < 110851234263 then (if b < 110827438785 then 1084 else (if b < 110842066335 then 1085 else 1086)) else (if b < 110883285315 then 1087 else (if b < 111367265625 then 1088 else 1089))) else (if b < 111886147989 then (if b < 111537421875 then 1090 else (if b < 111722175747 then 1091 else 1092)) else (if b < 112018986261 then (if b < 111888980775 then 1093 else 1094) else (if b < 112129731675 then 1095 else 1096)))) else (if b < 113880834375 then (if b < 112690084815 then (if b < 112467752397 then 1097 else (if b < 112554775125 then 1098 else 1099)) else (if b < 113331618855 then 1100 else (if b < 113612131815 then 1101 else 1102))) else (if b < 114070965855 then (if b < 113901658299 then 1103 else (if b < 114030115875 then 1104 else 1105)) else (if b < 114179690625 then (if b < 114087936105 then 1106 else 1107) else (if b < 114403750461 then 1108 else 1109))))))) else (if b < 122852027025 then (if b < 119539721301 then (if b < 117979978545 then (if b < 116371940685 then (if b < 116038157235 then (if b < 115144453125 then 1110 else (if b < 115759809165 then 1111 else 1112)) else (if b < 116181328725 then 1113 else (if b < 116290780125 then 1114 else 1115))) else (if b < 117249789735 then (if b < 116764495155 then 1116 else (if b < 117112734375 then 1117 else 1118)) else (if b < 117386186175 then 1119 else (if b < 117975794625 then 1120 else 1121)))) else (if b < 118626767805 then (if b < 118310233041 then (if b < 118085908941 then 1122 else (if b < 118255190625 then 1123 else 1124)) else (if b < 118348419189 then 1125 else (if b < 118395800523 then 1126 else 1127))) else (if b < 118788578055 then (if b < 118670131125 then 1128 else (if b < 118710340749 then 1129 else 1130)) else (if b < 119081015625 then (if b < 118946953125 then 1131 else 1132) else (if b < 119371957875 then 1133 else 1134))))) else (if b < 121165078125 then (if b < 120123914625 then (if b < 119957578125 then (if b < 119678404125 then 1135 else (if b < 119758280733 then 1136 else 1137)) else (if b < 119992474875 then 1138 else (if b < 120100378125 then 1139 else 1140))) else (if b < 120845888955 then (if b < 120157855125 then 1141 else (if b < 120345629985 then 1142 else 1143)) else (if b < 120893473701 then 1144 else (if b < 121138735575 then 1145 else 1146)))) else (if b < 122164284375 then (if b < 121834667955 then (if b < 121328043291 then 1147 else (if b < 121689805875 then 1148 else 1149)) else (if b < 121888481715 then 1150 else (if b < 122009155125 then 1151 else 1152))) else (if b < 122500294917 then (if b < 122274140625 then 1153 else (if b < 122438597463 then 1154 else 1155)) else (if b < 122620594635 then (if b < 122598984375 then 1156 else 1157) else (if b < 122835121695 then 1158 else 1159)))))) else (if b < 126763410375 then (if b < 124469296875 then (if b < 123819525375 then (if b < 123510682845 then (if b < 122888107485 then 1160 else (if b < 123178966911 then 1161 else 1162)) else (if b < 123515648685 then 1163 else (if b < 123721171875 then 1164 else 1165))) else (if b < 123945778125 then (if b < 123865960995 then 1166 else (if b < 123892555941 then 1167 else 1168)) else (if b < 124108359375 then 1169 else (if b < 124398145575 then 1170 else 1171)))) else (if b < 125627027295 then (if b < 125049224223 then (if b < 124621804125 then 1172 else (if b < 124865961129 then 1173 else 1174)) else (if b < 125143321875 then 1175 else (if b < 125526245481 then 1176 else 1177))) else (if b < 126343664811 then (if b < 125796513375 then 1178 else (if b < 126303497775 then 1179 else 1180)) else (if b < 126454453125 then (if b < 126404903625 then 1181 else 1182) else (if b < 126624532419 then 1183 else 1184))))) else (if b < 128630427975 then (if b < 127529931375 then (if b < 126827287125 then (if b < 126776931435 then 1185 else (if b < 126807511545 then 1186 else 1187)) else (if b < 127107647667 then 1188 else (if b < 127408359375 then 1189 else 1190))) else (if b < 128163741615 then (if b < 127811845161 then 1191 else (if b < 127898915625 then 1192 else 1193)) else (if b < 128238929973 then (if b < 128174342247 then 1194 else 1195) else (if b < 128593426995 then 1196 else 1197)))) else (if b < 130335871575 then (if b < 129623977875 then (if b < 128766585255 then 1198 else (if b < 129118019625 then 1199 else 1200)) else (if b < 129817741053 then 1201 else (if b < 130043479293 then 1202 else 1203))) else (if b < 130663106343 then (if b < 130541263875 then 1204 else (if b < 130597297677 then 1205 else 1206)) else (if b < 130890703125 then (if b < 130888483605 then 1207 else 1208) else (if b < 131043882645 then 1209 else 1210))))))))) else (if b < 168074645739 then (if b < 149120551125 then (if b < 139796790705 then (if b < 136064920875 then (if b < 133482488139 then (if b < 132487480125 then (if b < 131855299875 then (if b < 131354227125 then 1211 else (if b < 131672172555 then 1212 else 1213)) else (if b < 131916854745 then 1214 else (if b < 132310007115 then 1215 else 1216))) else (if b < 132787265625 then (if b < 132582858135 then 1217 else (if b < 132763704885 then 1218 else 1219)) else (if b < 133202430207 then 1220 else (if b < 133449006537 then 1221 else 1222)))) else (if b < 134492815275 then (if b < 133574029875 then (if b < 133516436625 then 1223 else (if b < 133560109683 then 1224 else 1225)) else (if b < 134229834375 then 1226 else (if b < 134256139875 then 1227 else 1228))) else (if b < 134704758375 then (if b < 134586440625 then 1229 else (if b < 134611050717 then 1230 else 1231)) else (if b < 135441126513 then (if b < 135242633799 then 1232 else 1233) else (if b < 135759676185 then 1234 else 1235))))) else (if b < 137571328125 then (if b < 136912094319 then (if b < 136549325913 then (if b < 136363173375 then 1236 else (if b < 136536553125 then 1237 else 1238)) else (if b < 136551116625 then 1239 else (if b < 136561519809 then 1240 else 1241))) else (if b < 137190907035 then (if b < 137136004005 then 1242 else (if b < 137170500285 then 1243 else 1244)) else (if b < 137305206675 then 1245 else (if b < 137450800179 then 1246 else 1247)))) else (if b < 138844272567 then (if b < 137994403365 then (if b < 137675156625 then 1248 else (if b < 137732325885 then 1249 else 1250)) else (if b < 138431267325 then 1251 else (if b < 138516423045 then 1252 else 1253))) else (if b < 139370141625 then (if b < 138895904763 then 1254 else (if b < 139033221525 then 1255 else 1256)) else (if b < 139430883735 then (if b < 139385390625 then 1257 else 1258) else (if b < 139775464125 then 1259 else 1260)))))) else (if b < 144150703125 then (if b < 141732832725 then (if b < 140732109375 then (if b < 140130295305 then (if b < 139821184503 then 1261 else (if b < 140127670683 then 1262 else 1263)) else (if b < 140290680915 then 1264 else (if b < 140640555825 then 1265 else 1266))) else (if b < 140911193115 then (if b < 140773049625 then 1267 else (if b < 140895628125 then 1268 else 1269)) else (if b < 141034921875 then 1270 else (if b < 141691864545 then 1271 else 1272)))) else (if b < 142397578125 then (if b < 142122767787 then (if b < 141768046875 then 1273 else (if b < 142104780675 then 1274 else 1275)) else (if b < 142185290625 then 1276 else (if b < 142325859375 then 1277 else 1278))) else (if b < 143086478535 then (if b < 142511228145 then 1279 else (if b < 142609495875 then 1280 else 1281)) else (if b < 143305298565 then (if b < 143143964145 then 1282 else 1283) else (if b < 143915595285 then 1284 else 1285))))) else (if b < 146418215625 then (if b < 144601395939 then (if b < 144259952265 then (if b < 144192637875 then 1286 else (if b < 144197751555 then 1287 else 1288)) else (if b < 144308374875 then 1289 else (if b < 144533922225 then 1290 else 1291))) else (if b < 144915248205 then (if b < 144637770123 then 1292 else (if b < 144717890625 then 1293 else 1294)) else (if b < 146098229823 then (if b < 145017341469 then 1295 else 1296) else (if b < 146287128735 then 1297 else 1298)))) else (if b < 147089103315 then (if b < 146641627275 then (if b < 146631187575 then 1299 else (if b < 146636116935 then 1300 else 1301)) else (if b < 146802459375 then 1302 else (if b < 147015990225 then 1303 else 1304))) else (if b < 147833146461 then (if b < 147436484715 then 1305 else (if b < 147711014451 then 1306 else 1307)) else (if b < 148409296875 then (if b < 148289830689 then 1308 else 1309) else (if b < 149098369875 then 1310 else 1311))))))) else (if b < 159070078125 then (if b < 153420966699 then (if b < 150573515625 then (if b < 149512931865 then (if b < 149311903125 then (if b < 149186310273 then 1312 else (if b < 149191916445 then 1313 else 1314)) else (if b < 149446171875 then 1315 else (if b < 149489647125 then 1316 else 1317))) else (if b < 149843203125 then (if b < 149767734375 then 1318 else (if b < 149838904215 then 1319 else 1320)) else (if b < 149886793875 then 1321 else (if b < 150152477475 then 1322 else 1323)))) else (if b < 151489284375 then (if b < 150957501255 then (if b < 150673359375 then 1324 else (if b < 150736268865 then 1325 else 1326)) else (if b < 151093041099 then 1327 else (if b < 151318628175 then 1328 else 1329))) else (if b < 152315538375 then (if b < 151555099059 then 1330 else (if b < 151731402795 then 1331 else 1332)) else (if b < 153014184375 then (if b < 152613952491 then 1333 else 1334) else (if b < 153331013745 then 1335 else 1336))))) else (if b < 155236599441 then (if b < 154331306745 then (if b < 154231171875 then (if b < 153459459153 then 1337 else (if b < 153872233875 then 1338 else 1339)) else (if b < 154276039125 then 1340 else (if b < 154281510405 then 1341 else 1342))) else (if b < 154641403125 then (if b < 154342260891 then 1343 else (if b < 154370941725 then 1344 else 1345)) else (if b < 154719602037 then 1346 else (if b < 154736316735 then 1347 else 1348)))) else (if b < 157083059133 then (if b < 156320896875 then (if b < 155612567565 then 1349 else (if b < 155783671875 then 1350 else 1351)) else (if b < 156795466905 then 1352 else (if b < 157015329471 then 1353 else 1354))) else (if b < 157500379179 then (if b < 157393589535 then 1355 else (if b < 157421053881 then 1356 else 1357)) else (if b < 158091465609 then (if b < 157712462271 then 1358 else 1359) else (if b < 158897134539 then 1360 else 1361)))))) else (if b < 162514056375 then (if b < 160259434335 then (if b < 159688824165 then (if b < 159387083625 then (if b < 159196532625 then 1362 else (if b < 159224311575 then 1363 else 1364)) else (if b < 159392629935 then 1365 else (if b < 159567890625 then 1366 else 1367))) else (if b < 159984430515 then (if b < 159723110547 then 1368 else (if b < 159881017725 then 1369 else 1370)) else (if b < 160118449491 then 1371 else (if b < 160164745455 then 1372 else 1373)))) else (if b < 161537913075 then (if b < 161109609375 then (if b < 160630543755 then 1374 else (if b < 161052084765 then 1375 else 1376)) else (if b < 161156477625 then 1377 else (if b < 161520463665 then 1378 else 1379))) else (if b < 162295546875 then (if b < 161917840875 then 1380 else (if b < 161999943105 then 1381 else 1382)) else (if b < 162441854757 then (if b < 162425077815 then 1383 else 1384) else (if b < 162488746875 then 1385 else 1386))))) else (if b < 165298720125 then (if b < 164311989075 then (if b < 162981527625 then (if b < 162520590375 then 1387 else (if b < 162820558215 then 1388 else 1389)) else (if b < 163063654875 then 1390 else (if b < 164149705629 then 1391 else 1392))) else (if b < 165088780857 then (if b < 164375945811 then 1393 else (if b < 164503132875 then 1394 else 1395)) else (if b < 165171969963 then (if b < 165166340625 then 1396 else 1397) else (if b < 165296552421 then 1398 else 1399)))) else (if b < 166878009375 then (if b < 166603244535 then (if b < 165363515625 then 1400 else (if b < 166211565975 then 1401 else 1402)) else (if b < 166659400125 then 1403 else (if b < 166664145375 then 1404 else 1405))) else (if b < 167677775265 then (if b < 166908524211 then 1406 else (if b < 167574692025 then 1407 else 1408)) else (if b < 167817474825 then (if b < 167751420375 then 1409 else 1410) else (if b < 168013571355 then 1411 else 1412)))))))) else (if b < 190402265625 then (if b < 178564503117 then (if b < 173252858625 then (if b < 171189631305 then (if b < 169184244537 then (if b < 168288046875 then (if b < 168220997175 then 1413 else (if b < 168269635875 then 1414 else 1415)) else (if b < 168735966399 then 1416 else (if b < 168936300351 then 1417 else 1418))) else (if b < 169963447875 then (if b < 169193771175 then 1419 else (if b < 169201877625 then 1420 else 1421)) else (if b < 170359921875 then 1422 else (if b < 170935546509 then 1423 else 1424)))) else (if b < 172506656205 then (if b < 171563103855 then (if b < 171513513171 then 1425 else (if b < 171521730765 then 1426 else 1427)) else (if b < 171969170373 then 1428 else (if b < 172043350479 then 1429 else 1430))) else (if b < 172919333925 then (if b < 172834509375 then 1431 else (if b < 172914955983 then 1432 else 1433)) else (if b < 172970766507 then (if b < 172921908159 then 1434 else 1435) else (if b < 173039709375 then 1436 else 1437))))) else (if b < 176459521875 then (if b < 174883473765 then (if b < 173832576645 then (if b < 173574808875 then 1438 else (if b < 173782021875 then 1439 else 1440)) else (if b < 174598417125 then 1441 else (if b < 174689085375 then 1442 else 1443))) else (if b < 175997653125 then (if b < 175373617125 then 1444 else (if b < 175565721375 then 1445 else 1446)) else (if b < 176029835553 then 1447 else (if b < 176317719435 then 1448 else 1449)))) else (if b < 177087421875 then (if b < 176824896885 then (if b < 176690461563 then 1450 else (if b < 176779496817 then 1451 else 1452)) else (if b < 176855751891 then 1453 else (if b < 176877421875 then 1454 else 1455))) else (if b < 177530516163 then (if b < 177118636695 then 1456 else (if b < 177243417351 then 1457 else 1458)) else (if b < 178144704045 then (if b < 178092543915 then 1459 else 1460) else (if b < 178321072875 then 1461 else 1462)))))) else (if b < 184683596643 then (if b < 181960867725 then (if b < 179999388855 then (if b < 178955914137 then (if b < 178901523255 then 1463 else (if b < 178948719369 then 1464 else 1465)) else (if b < 179552962575 then 1466 else (if b < 179847544695 then 1467 else 1468))) else (if b < 180677692503 then (if b < 180030797793 then 1469 else (if b < 180593954541 then 1470 else 1471)) else (if b < 181151521875 then 1472 else (if b < 181389140625 then 1473 else 1474)))) else (if b < 182902102383 then (if b < 182470220205 then (if b < 182258451375 then 1475 else (if b < 182273203125 then 1476 else 1477)) else (if b < 182496404727 then 1478 else (if b < 182738027835 then 1479 else 1480))) else (if b < 183243877047 then (if b < 182975328081 then 1481 else (if b < 183122234295 then 1482 else 1483)) else (if b < 183827109375 then (if b < 183461435703 then 1484 else 1485) else (if b < 184034296875 then 1486 else 1487))))) else (if b < 187787522637 then (if b < 186434218971 then (if b < 185234009961 then (if b < 184745628375 then 1488 else (if b < 184818046875 then 1489 else 1490)) else (if b < 185829328575 then 1491 else (if b < 185962847301 then 1492 else 1493))) else (if b < 186481634625 then (if b < 186436663875 then 1494 else (if b < 186450867603 then 1495 else 1496)) else (if b < 187113087315 then (if b < 186835368447 then 1497 else 1498) else (if b < 187404572355 then 1499 else 1500)))) else (if b < 188559603375 then (if b < 188191584009 then (if b < 187848133473 then 1501 else (if b < 188066063625 then 1502 else 1503)) else (if b < 188289941385 then 1504 else (if b < 188373108105 then 1505 else 1506))) else (if b < 189119946015 then (if b < 188566290495 then 1507 else (if b < 188735598051 then 1508 else 1509)) else (if b < 189638061921 then (if b < 189362625375 then 1510 else 1511) else (if b < 189805038885 then 1512 else 1513))))))) else (if b < 203700622125 then (if b < 198476925075 then (if b < 192942259125 then (if b < 191972446875 then (if b < 191803828125 then (if b < 190658353743 then 1514 else (if b < 191454478215 then 1515 else 1516)) else (if b < 191872375695 then 1517 else (if b < 191901084375 then 1518 else 1519))) else (if b < 192558515625 then (if b < 192349162863 then 1520 else (if b < 192483064125 then 1521 else 1522)) else (if b < 192655546875 then 1523 else (if b < 192711592125 then 1524 else 1525)))) else (if b < 195203237229 then (if b < 194573539875 then (if b < 193320268449 then 1526 else (if b < 193635547875 then 1527 else 1528)) else (if b < 194607491925 then 1529 else (if b < 195089790357 then 1530 else 1531))) else (if b < 196005807375 then (if b < 195515404227 then 1532 else (if b < 195715506987 then 1533 else 1534)) else (if b < 197255528613 then (if b < 197219465625 then 1535 else 1536) else (if b < 198337195875 then 1537 else 1538))))) else (if b < 200627417991 then (if b < 198981408087 then (if b < 198714140625 then (if b < 198503746875 then 1539 else (if b < 198628291125 then 1540 else 1541)) else (if b < 198864115125 then 1542 else (if b < 198938694465 then 1543 else 1544))) else (if b < 199472891085 then (if b < 199002904485 then 1545 else (if b < 199415233017 then 1546 else 1547)) else (if b < 199515719403 then 1548 else (if b < 199844313669 then 1549 else 1550)))) else (if b < 201963933171 then (if b < 201751333875 then (if b < 201006079365 then 1551 else (if b < 201400165395 then 1552 else 1553)) else (if b < 201876852177 then 1554 else (if b < 201933891621 then 1555 else 1556))) else (if b < 202347491115 then (if b < 202126640625 then 1557 else (if b < 202315018815 then 1558 else 1559)) else (if b < 203384849535 then (if b < 203147469525 then 1560 else 1561) else (if b < 203694822375 then 1562 else 1563)))))) else (if b < 208665703125 then (if b < 206309824875 then (if b < 204813512475 then (if b < 204725202825 then (if b < 204501837267 then 1564 else (if b < 204666026565 then 1565 else 1566)) else (if b < 204753378375 then 1567 else (if b < 204801980229 then 1568 else 1569))) else (if b < 205378753125 then (if b < 205327738539 then 1570 else (if b < 205349920545 then 1571 else 1572)) else (if b < 205453828125 then 1573 else (if b < 205685390625 then 1574 else 1575)))) else (if b < 207199453125 then (if b < 206680468995 then (if b < 206411078601 then 1576 else (if b < 206477700429 then 1577 else 1578)) else (if b < 206824921875 then 1579 else (if b < 207125472015 then 1580 else 1581))) else (if b < 207788560551 then (if b < 207621621207 then 1582 else (if b < 207691602525 then 1583 else 1584)) else (if b < 208285641135 then (if b < 208180081125 then 1585 else 1586) else (if b < 208367656497 then 1587 else 1588))))) else (if b < 209878127655 then (if b < 209096015625 then (if b < 208823846985 then (if b < 208733808195 then 1589 else (if b < 208816000029 then 1590 else 1591)) else (if b < 208832242905 then 1592 else (if b < 208868683023 then 1593 else 1594))) else (if b < 209281586085 then (if b < 209126391705 then 1595 else (if b < 209220721875 then 1596 else 1597)) else (if b < 209469493233 then (if b < 209318104611 then 1598 else 1599) else (if b < 209570029515 then 1600 else 1601)))) else (if b < 211492978125 then (if b < 210681796875 then (if b < 210505829625 then 1602 else (if b < 210534650235 then 1603 else 1604)) else (if b < 211340501757 then 1605 else (if b < 211345852575 then 1606 else 1607))) else (if b < 212261276565 then (if b < 211799208915 then 1608 else (if b < 211948422147 then 1609 else 1610)) else (if b < 213336634005 then (if b < 212526925875 then 1611 else 1612) else (if b < 213528182049 then 1613 else 1614)))))))))))

private def rKnown := hit rAt rIx 1615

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

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh1614 : RowSpan rOK 1614 1615 :=
  rowBlock_sound rOK 1 1614 (by decide +kernel)

private theorem rAll : RowSpan rOK 0 1615 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh0 (RowSpan.join rh2 rh4)) (RowSpan.join rh6 (RowSpan.join rh8 rh10))) (RowSpan.join (RowSpan.join rh12 (RowSpan.join rh14 rh16)) (RowSpan.join rh18 (RowSpan.join rh20 rh22)))) (RowSpan.join (RowSpan.join (RowSpan.join rh24 (RowSpan.join rh26 rh28)) (RowSpan.join rh30 (RowSpan.join rh32 rh34))) (RowSpan.join (RowSpan.join rh36 (RowSpan.join rh38 rh40)) (RowSpan.join (RowSpan.join rh42 rh44) (RowSpan.join rh46 rh48))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh50 (RowSpan.join rh52 rh54)) (RowSpan.join rh56 (RowSpan.join rh58 rh60))) (RowSpan.join (RowSpan.join rh62 (RowSpan.join rh64 rh66)) (RowSpan.join rh68 (RowSpan.join rh70 rh72)))) (RowSpan.join (RowSpan.join (RowSpan.join rh74 (RowSpan.join rh76 rh78)) (RowSpan.join rh80 (RowSpan.join rh82 rh84))) (RowSpan.join (RowSpan.join rh86 (RowSpan.join rh88 rh90)) (RowSpan.join (RowSpan.join rh92 rh94) (RowSpan.join rh96 rh98)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh100 (RowSpan.join rh102 rh104)) (RowSpan.join rh106 (RowSpan.join rh108 rh110))) (RowSpan.join (RowSpan.join rh112 (RowSpan.join rh114 rh116)) (RowSpan.join rh118 (RowSpan.join rh120 rh122)))) (RowSpan.join (RowSpan.join (RowSpan.join rh124 (RowSpan.join rh126 rh128)) (RowSpan.join rh130 (RowSpan.join rh132 rh134))) (RowSpan.join (RowSpan.join rh136 (RowSpan.join rh138 rh140)) (RowSpan.join (RowSpan.join rh142 rh144) (RowSpan.join rh146 rh148))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh150 (RowSpan.join rh152 rh154)) (RowSpan.join rh156 (RowSpan.join rh158 rh160))) (RowSpan.join (RowSpan.join rh162 (RowSpan.join rh164 rh166)) (RowSpan.join (RowSpan.join rh168 rh170) (RowSpan.join rh172 rh174)))) (RowSpan.join (RowSpan.join (RowSpan.join rh176 (RowSpan.join rh178 rh180)) (RowSpan.join rh182 (RowSpan.join rh184 rh186))) (RowSpan.join (RowSpan.join rh188 (RowSpan.join rh190 rh192)) (RowSpan.join (RowSpan.join rh194 rh196) (RowSpan.join rh198 rh200))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh202 (RowSpan.join rh204 rh206)) (RowSpan.join rh208 (RowSpan.join rh210 rh212))) (RowSpan.join (RowSpan.join rh214 (RowSpan.join rh216 rh218)) (RowSpan.join rh220 (RowSpan.join rh222 rh224)))) (RowSpan.join (RowSpan.join (RowSpan.join rh226 (RowSpan.join rh228 rh230)) (RowSpan.join rh232 (RowSpan.join rh234 rh236))) (RowSpan.join (RowSpan.join rh238 (RowSpan.join rh240 rh242)) (RowSpan.join (RowSpan.join rh244 rh246) (RowSpan.join rh248 rh250))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh252 (RowSpan.join rh254 rh256)) (RowSpan.join rh258 (RowSpan.join rh260 rh262))) (RowSpan.join (RowSpan.join rh264 (RowSpan.join rh266 rh268)) (RowSpan.join rh270 (RowSpan.join rh272 rh274)))) (RowSpan.join (RowSpan.join (RowSpan.join rh276 (RowSpan.join rh278 rh280)) (RowSpan.join rh282 (RowSpan.join rh284 rh286))) (RowSpan.join (RowSpan.join rh288 (RowSpan.join rh290 rh292)) (RowSpan.join (RowSpan.join rh294 rh296) (RowSpan.join rh298 rh300)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh302 (RowSpan.join rh304 rh306)) (RowSpan.join rh308 (RowSpan.join rh310 rh312))) (RowSpan.join (RowSpan.join rh314 (RowSpan.join rh316 rh318)) (RowSpan.join rh320 (RowSpan.join rh322 rh324)))) (RowSpan.join (RowSpan.join (RowSpan.join rh326 (RowSpan.join rh328 rh330)) (RowSpan.join rh332 (RowSpan.join rh334 rh336))) (RowSpan.join (RowSpan.join rh338 (RowSpan.join rh340 rh342)) (RowSpan.join (RowSpan.join rh344 rh346) (RowSpan.join rh348 rh350))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh352 (RowSpan.join rh354 rh356)) (RowSpan.join rh358 (RowSpan.join rh360 rh362))) (RowSpan.join (RowSpan.join rh364 (RowSpan.join rh366 rh368)) (RowSpan.join (RowSpan.join rh370 rh372) (RowSpan.join rh374 rh376)))) (RowSpan.join (RowSpan.join (RowSpan.join rh378 (RowSpan.join rh380 rh382)) (RowSpan.join rh384 (RowSpan.join rh386 rh388))) (RowSpan.join (RowSpan.join rh390 (RowSpan.join rh392 rh394)) (RowSpan.join (RowSpan.join rh396 rh398) (RowSpan.join rh400 rh402)))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh404 (RowSpan.join rh406 rh408)) (RowSpan.join rh410 (RowSpan.join rh412 rh414))) (RowSpan.join (RowSpan.join rh416 (RowSpan.join rh418 rh420)) (RowSpan.join rh422 (RowSpan.join rh424 rh426)))) (RowSpan.join (RowSpan.join (RowSpan.join rh428 (RowSpan.join rh430 rh432)) (RowSpan.join rh434 (RowSpan.join rh436 rh438))) (RowSpan.join (RowSpan.join rh440 (RowSpan.join rh442 rh444)) (RowSpan.join (RowSpan.join rh446 rh448) (RowSpan.join rh450 rh452))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh454 (RowSpan.join rh456 rh458)) (RowSpan.join rh460 (RowSpan.join rh462 rh464))) (RowSpan.join (RowSpan.join rh466 (RowSpan.join rh468 rh470)) (RowSpan.join rh472 (RowSpan.join rh474 rh476)))) (RowSpan.join (RowSpan.join (RowSpan.join rh478 (RowSpan.join rh480 rh482)) (RowSpan.join rh484 (RowSpan.join rh486 rh488))) (RowSpan.join (RowSpan.join rh490 (RowSpan.join rh492 rh494)) (RowSpan.join (RowSpan.join rh496 rh498) (RowSpan.join rh500 rh502)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh504 (RowSpan.join rh506 rh508)) (RowSpan.join rh510 (RowSpan.join rh512 rh514))) (RowSpan.join (RowSpan.join rh516 (RowSpan.join rh518 rh520)) (RowSpan.join rh522 (RowSpan.join rh524 rh526)))) (RowSpan.join (RowSpan.join (RowSpan.join rh528 (RowSpan.join rh530 rh532)) (RowSpan.join rh534 (RowSpan.join rh536 rh538))) (RowSpan.join (RowSpan.join rh540 (RowSpan.join rh542 rh544)) (RowSpan.join (RowSpan.join rh546 rh548) (RowSpan.join rh550 rh552))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh554 (RowSpan.join rh556 rh558)) (RowSpan.join rh560 (RowSpan.join rh562 rh564))) (RowSpan.join (RowSpan.join rh566 (RowSpan.join rh568 rh570)) (RowSpan.join (RowSpan.join rh572 rh574) (RowSpan.join rh576 rh578)))) (RowSpan.join (RowSpan.join (RowSpan.join rh580 (RowSpan.join rh582 rh584)) (RowSpan.join rh586 (RowSpan.join rh588 rh590))) (RowSpan.join (RowSpan.join rh592 (RowSpan.join rh594 rh596)) (RowSpan.join (RowSpan.join rh598 rh600) (RowSpan.join rh602 rh604))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh606 (RowSpan.join rh608 rh610)) (RowSpan.join rh612 (RowSpan.join rh614 rh616))) (RowSpan.join (RowSpan.join rh618 (RowSpan.join rh620 rh622)) (RowSpan.join rh624 (RowSpan.join rh626 rh628)))) (RowSpan.join (RowSpan.join (RowSpan.join rh630 (RowSpan.join rh632 rh634)) (RowSpan.join rh636 (RowSpan.join rh638 rh640))) (RowSpan.join (RowSpan.join rh642 (RowSpan.join rh644 rh646)) (RowSpan.join (RowSpan.join rh648 rh650) (RowSpan.join rh652 rh654))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh656 (RowSpan.join rh658 rh660)) (RowSpan.join rh662 (RowSpan.join rh664 rh666))) (RowSpan.join (RowSpan.join rh668 (RowSpan.join rh670 rh672)) (RowSpan.join rh674 (RowSpan.join rh676 rh678)))) (RowSpan.join (RowSpan.join (RowSpan.join rh680 (RowSpan.join rh682 rh684)) (RowSpan.join rh686 (RowSpan.join rh688 rh690))) (RowSpan.join (RowSpan.join rh692 (RowSpan.join rh694 rh696)) (RowSpan.join (RowSpan.join rh698 rh700) (RowSpan.join rh702 rh704)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh706 (RowSpan.join rh708 rh710)) (RowSpan.join rh712 (RowSpan.join rh714 rh716))) (RowSpan.join (RowSpan.join rh718 (RowSpan.join rh720 rh722)) (RowSpan.join rh724 (RowSpan.join rh726 rh728)))) (RowSpan.join (RowSpan.join (RowSpan.join rh730 (RowSpan.join rh732 rh734)) (RowSpan.join rh736 (RowSpan.join rh738 rh740))) (RowSpan.join (RowSpan.join rh742 (RowSpan.join rh744 rh746)) (RowSpan.join (RowSpan.join rh748 rh750) (RowSpan.join rh752 rh754))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh756 (RowSpan.join rh758 rh760)) (RowSpan.join rh762 (RowSpan.join rh764 rh766))) (RowSpan.join (RowSpan.join rh768 (RowSpan.join rh770 rh772)) (RowSpan.join (RowSpan.join rh774 rh776) (RowSpan.join rh778 rh780)))) (RowSpan.join (RowSpan.join (RowSpan.join rh782 (RowSpan.join rh784 rh786)) (RowSpan.join rh788 (RowSpan.join rh790 rh792))) (RowSpan.join (RowSpan.join rh794 (RowSpan.join rh796 rh798)) (RowSpan.join (RowSpan.join rh800 rh802) (RowSpan.join rh804 rh806))))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh808 (RowSpan.join rh810 rh812)) (RowSpan.join rh814 (RowSpan.join rh816 rh818))) (RowSpan.join (RowSpan.join rh820 (RowSpan.join rh822 rh824)) (RowSpan.join rh826 (RowSpan.join rh828 rh830)))) (RowSpan.join (RowSpan.join (RowSpan.join rh832 (RowSpan.join rh834 rh836)) (RowSpan.join rh838 (RowSpan.join rh840 rh842))) (RowSpan.join (RowSpan.join rh844 (RowSpan.join rh846 rh848)) (RowSpan.join (RowSpan.join rh850 rh852) (RowSpan.join rh854 rh856))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh858 (RowSpan.join rh860 rh862)) (RowSpan.join rh864 (RowSpan.join rh866 rh868))) (RowSpan.join (RowSpan.join rh870 (RowSpan.join rh872 rh874)) (RowSpan.join rh876 (RowSpan.join rh878 rh880)))) (RowSpan.join (RowSpan.join (RowSpan.join rh882 (RowSpan.join rh884 rh886)) (RowSpan.join rh888 (RowSpan.join rh890 rh892))) (RowSpan.join (RowSpan.join rh894 (RowSpan.join rh896 rh898)) (RowSpan.join (RowSpan.join rh900 rh902) (RowSpan.join rh904 rh906)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh908 (RowSpan.join rh910 rh912)) (RowSpan.join rh914 (RowSpan.join rh916 rh918))) (RowSpan.join (RowSpan.join rh920 (RowSpan.join rh922 rh924)) (RowSpan.join rh926 (RowSpan.join rh928 rh930)))) (RowSpan.join (RowSpan.join (RowSpan.join rh932 (RowSpan.join rh934 rh936)) (RowSpan.join rh938 (RowSpan.join rh940 rh942))) (RowSpan.join (RowSpan.join rh944 (RowSpan.join rh946 rh948)) (RowSpan.join (RowSpan.join rh950 rh952) (RowSpan.join rh954 rh956))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh958 (RowSpan.join rh960 rh962)) (RowSpan.join rh964 (RowSpan.join rh966 rh968))) (RowSpan.join (RowSpan.join rh970 (RowSpan.join rh972 rh974)) (RowSpan.join (RowSpan.join rh976 rh978) (RowSpan.join rh980 rh982)))) (RowSpan.join (RowSpan.join (RowSpan.join rh984 (RowSpan.join rh986 rh988)) (RowSpan.join rh990 (RowSpan.join rh992 rh994))) (RowSpan.join (RowSpan.join rh996 (RowSpan.join rh998 rh1000)) (RowSpan.join (RowSpan.join rh1002 rh1004) (RowSpan.join rh1006 rh1008))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1010 (RowSpan.join rh1012 rh1014)) (RowSpan.join rh1016 (RowSpan.join rh1018 rh1020))) (RowSpan.join (RowSpan.join rh1022 (RowSpan.join rh1024 rh1026)) (RowSpan.join rh1028 (RowSpan.join rh1030 rh1032)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1034 (RowSpan.join rh1036 rh1038)) (RowSpan.join rh1040 (RowSpan.join rh1042 rh1044))) (RowSpan.join (RowSpan.join rh1046 (RowSpan.join rh1048 rh1050)) (RowSpan.join (RowSpan.join rh1052 rh1054) (RowSpan.join rh1056 rh1058))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1060 (RowSpan.join rh1062 rh1064)) (RowSpan.join rh1066 (RowSpan.join rh1068 rh1070))) (RowSpan.join (RowSpan.join rh1072 (RowSpan.join rh1074 rh1076)) (RowSpan.join rh1078 (RowSpan.join rh1080 rh1082)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1084 (RowSpan.join rh1086 rh1088)) (RowSpan.join rh1090 (RowSpan.join rh1092 rh1094))) (RowSpan.join (RowSpan.join rh1096 (RowSpan.join rh1098 rh1100)) (RowSpan.join (RowSpan.join rh1102 rh1104) (RowSpan.join rh1106 rh1108)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1110 (RowSpan.join rh1112 rh1114)) (RowSpan.join rh1116 (RowSpan.join rh1118 rh1120))) (RowSpan.join (RowSpan.join rh1122 (RowSpan.join rh1124 rh1126)) (RowSpan.join rh1128 (RowSpan.join rh1130 rh1132)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1134 (RowSpan.join rh1136 rh1138)) (RowSpan.join rh1140 (RowSpan.join rh1142 rh1144))) (RowSpan.join (RowSpan.join rh1146 (RowSpan.join rh1148 rh1150)) (RowSpan.join (RowSpan.join rh1152 rh1154) (RowSpan.join rh1156 rh1158))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1160 (RowSpan.join rh1162 rh1164)) (RowSpan.join rh1166 (RowSpan.join rh1168 rh1170))) (RowSpan.join (RowSpan.join rh1172 (RowSpan.join rh1174 rh1176)) (RowSpan.join (RowSpan.join rh1178 rh1180) (RowSpan.join rh1182 rh1184)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1186 (RowSpan.join rh1188 rh1190)) (RowSpan.join rh1192 (RowSpan.join rh1194 rh1196))) (RowSpan.join (RowSpan.join rh1198 (RowSpan.join rh1200 rh1202)) (RowSpan.join (RowSpan.join rh1204 rh1206) (RowSpan.join rh1208 rh1210)))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1212 (RowSpan.join rh1214 rh1216)) (RowSpan.join rh1218 (RowSpan.join rh1220 rh1222))) (RowSpan.join (RowSpan.join rh1224 (RowSpan.join rh1226 rh1228)) (RowSpan.join rh1230 (RowSpan.join rh1232 rh1234)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1236 (RowSpan.join rh1238 rh1240)) (RowSpan.join rh1242 (RowSpan.join rh1244 rh1246))) (RowSpan.join (RowSpan.join rh1248 (RowSpan.join rh1250 rh1252)) (RowSpan.join (RowSpan.join rh1254 rh1256) (RowSpan.join rh1258 rh1260))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1262 (RowSpan.join rh1264 rh1266)) (RowSpan.join rh1268 (RowSpan.join rh1270 rh1272))) (RowSpan.join (RowSpan.join rh1274 (RowSpan.join rh1276 rh1278)) (RowSpan.join rh1280 (RowSpan.join rh1282 rh1284)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1286 (RowSpan.join rh1288 rh1290)) (RowSpan.join rh1292 (RowSpan.join rh1294 rh1296))) (RowSpan.join (RowSpan.join rh1298 (RowSpan.join rh1300 rh1302)) (RowSpan.join (RowSpan.join rh1304 rh1306) (RowSpan.join rh1308 rh1310)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1312 (RowSpan.join rh1314 rh1316)) (RowSpan.join rh1318 (RowSpan.join rh1320 rh1322))) (RowSpan.join (RowSpan.join rh1324 (RowSpan.join rh1326 rh1328)) (RowSpan.join rh1330 (RowSpan.join rh1332 rh1334)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1336 (RowSpan.join rh1338 rh1340)) (RowSpan.join rh1342 (RowSpan.join rh1344 rh1346))) (RowSpan.join (RowSpan.join rh1348 (RowSpan.join rh1350 rh1352)) (RowSpan.join (RowSpan.join rh1354 rh1356) (RowSpan.join rh1358 rh1360))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1362 (RowSpan.join rh1364 rh1366)) (RowSpan.join rh1368 (RowSpan.join rh1370 rh1372))) (RowSpan.join (RowSpan.join rh1374 (RowSpan.join rh1376 rh1378)) (RowSpan.join (RowSpan.join rh1380 rh1382) (RowSpan.join rh1384 rh1386)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1388 (RowSpan.join rh1390 rh1392)) (RowSpan.join rh1394 (RowSpan.join rh1396 rh1398))) (RowSpan.join (RowSpan.join rh1400 (RowSpan.join rh1402 rh1404)) (RowSpan.join (RowSpan.join rh1406 rh1408) (RowSpan.join rh1410 rh1412))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1414 (RowSpan.join rh1416 rh1418)) (RowSpan.join rh1420 (RowSpan.join rh1422 rh1424))) (RowSpan.join (RowSpan.join rh1426 (RowSpan.join rh1428 rh1430)) (RowSpan.join rh1432 (RowSpan.join rh1434 rh1436)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1438 (RowSpan.join rh1440 rh1442)) (RowSpan.join rh1444 (RowSpan.join rh1446 rh1448))) (RowSpan.join (RowSpan.join rh1450 (RowSpan.join rh1452 rh1454)) (RowSpan.join (RowSpan.join rh1456 rh1458) (RowSpan.join rh1460 rh1462))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1464 (RowSpan.join rh1466 rh1468)) (RowSpan.join rh1470 (RowSpan.join rh1472 rh1474))) (RowSpan.join (RowSpan.join rh1476 (RowSpan.join rh1478 rh1480)) (RowSpan.join rh1482 (RowSpan.join rh1484 rh1486)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1488 (RowSpan.join rh1490 rh1492)) (RowSpan.join rh1494 (RowSpan.join rh1496 rh1498))) (RowSpan.join (RowSpan.join rh1500 (RowSpan.join rh1502 rh1504)) (RowSpan.join (RowSpan.join rh1506 rh1508) (RowSpan.join rh1510 rh1512)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1514 (RowSpan.join rh1516 rh1518)) (RowSpan.join rh1520 (RowSpan.join rh1522 rh1524))) (RowSpan.join (RowSpan.join rh1526 (RowSpan.join rh1528 rh1530)) (RowSpan.join rh1532 (RowSpan.join rh1534 rh1536)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1538 (RowSpan.join rh1540 rh1542)) (RowSpan.join rh1544 (RowSpan.join rh1546 rh1548))) (RowSpan.join (RowSpan.join rh1550 (RowSpan.join rh1552 rh1554)) (RowSpan.join (RowSpan.join rh1556 rh1558) (RowSpan.join rh1560 rh1562))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1564 (RowSpan.join rh1566 rh1568)) (RowSpan.join rh1570 (RowSpan.join rh1572 rh1574))) (RowSpan.join (RowSpan.join rh1576 (RowSpan.join rh1578 rh1580)) (RowSpan.join (RowSpan.join rh1582 rh1584) (RowSpan.join rh1586 rh1588)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1590 (RowSpan.join rh1592 rh1594)) (RowSpan.join rh1596 (RowSpan.join rh1598 rh1600))) (RowSpan.join (RowSpan.join rh1602 (RowSpan.join rh1604 rh1606)) (RowSpan.join (RowSpan.join rh1608 rh1610) (RowSpan.join rh1612 rh1614))))))))))

private theorem rSound : ∀ d t l b, rKnown d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ rAt rIx 1615 rAll

private def root (d t b : ℕ) := rKnown d t 29 b

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : sweep 24666258375 4322971159405098555016844682960662088394814334126440048030673623466624578466489016696463617 root primes 12 384 1=true := by decide +kernel

def finish := lower_bound 24666258375 4322971159405098555016844682960662088394814334126440048030673623466624578466489016696463617 root (fun d t b => rSound d t 29 b) covered

end A340230.PairedLeaf

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeaf.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
