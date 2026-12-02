import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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

private def rw0 : Array ℕ := #[0x130aafc00e8089, 0x131552400e8088, 0x13210bc00e8047, 0x1322cdc00e8048, 0x132e12400e8089, 0x133b35400e8088, 0x133bf0c00e8068, 0x134798400e8047, 0x1365c6c00e8088, 0x137636400e8047, 0x13a3a2400e8046, 0x13cb60c00e8047, 0x13d063400e8069, 0x13eac1400e8037, 0x13ef3cc00e8047, 0x13f3d1c00e8067, 0x13f821c00e8088, 0x140427c00e8088, 0x14208b400e8047, 0x143d66c00e8067, 0x144072c00e8048, 0x1447fd400e8068, 0x145044c00e8048, 0x147ab8400e8036, 0x148283400e8047, 0x149912400e8047, 0x14a120c00e8047, 0x14aab5400e8048, 0x14ad5fc00e8046, 0x14cab3400e8047, 0x14d456c00e8046, 0x14f19fc00e8088]

private def rw1 : Array ℕ := #[0x14f55b400e8047, 0x14f97e400e8089, 0x14fa12c00e8047, 0x14ffde400e8087, 0x151505400e8089, 0x151595400e8089, 0x152df5400e8046, 0x153113400e8047, 0x154862400e8047, 0x154bbc400e8088, 0x155777400e8047, 0x155f96400e8048, 0x156ddc400e8088, 0x157f3a400e8068, 0x158274c00e8087, 0x158c40c00e8047, 0x158dcfc00e8088, 0x15960cc00e8088, 0x15a584c00e8067, 0x15aaff400e8048, 0x15affa400e8047, 0x15b4dbc00e8047, 0x15d059c00e8047, 0x15dd4cc00e8046, 0x15fff5400e8068, 0x1602a7400e8088, 0x1604e8c00e8047, 0x161109c00e8089, 0x161240400e8068, 0x161e83c00e8088, 0x161f8a400e8047, 0x16429bc00e8037]

private def rw2 : Array ℕ := #[0x16479e400e8047, 0x164cbd400e8067, 0x166544400e8035, 0x1666f1400e8089, 0x166f07400e8088, 0x167bd3400e8048, 0x1680fe400e8089, 0x16a405400e8047, 0x16aacfc00e8068, 0x16c563c00e8089, 0x16c59fc00e8067, 0x16c8f9c00e8047, 0x16cd09400e8037, 0x16d586c00e8068, 0x16d769c00e8088, 0x16f982400e8088, 0x17056ec00e8047, 0x1705a3400e8047, 0x170e01400e8047, 0x172b02400e8089, 0x1735bfc00e8046, 0x1737c5400e8089, 0x176147400e8046, 0x176867400e8088, 0x177132c00e8089, 0x178226400e8067, 0x178f19400e8047, 0x179064c00e8067, 0x17a6d4400e8089, 0x17c95ec00e8036, 0x17ef13400e8048, 0x17f631c00e8047]

private def rw3 : Array ℕ := #[0x17f7fcc00e8089, 0x17fc42400e8069, 0x17fd93c00e8048, 0x180ae8400e8089, 0x1816f7400e8088, 0x181ed5c00e8088, 0x183176400e8046, 0x183795c00e8048, 0x183d26c00e8047, 0x18429b400e8047, 0x1857cfc00e8036, 0x185cfdc00e8088, 0x185d4a400e8047, 0x185df6c00e8088, 0x186155400e8047, 0x18998dc00e8067, 0x18b9d6c00e8068, 0x18c08c400e8068, 0x18c89ac00e8048, 0x18ca73400e8047, 0x18cb8ec00e8089, 0x18d1d5400e8048, 0x18d3e2400e8047, 0x190620c00e8048, 0x1907c4c00e8035, 0x19426bc00e8037, 0x196ba1400e8087, 0x197735400e8047, 0x1982c9400e8088, 0x19853c400e8068, 0x199511400e8067, 0x199b8ac00e8048]

private def rw4 : Array ℕ := #[0x19a732400e8047, 0x19bb01c00e8047, 0x19df2ec00e8089, 0x19e6a5c00e8046, 0x1a05cd400e8068, 0x1a0b9a400e8048, 0x1a1231c00e808a, 0x1a1591c00e8047, 0x1a1774c00e8088, 0x1a1f7ec00e8068, 0x1a462ac00e8067, 0x1a54a3c00e8047, 0x1a5616400e8067, 0x1a77adc00e8046, 0x1a7ba9c00e8048, 0x1a8586400e8089, 0x1a9256c00e8048, 0x1a95c4400e8047, 0x1ab4f0400e8088, 0x1ac7dd400e8036, 0x1ac9de400e8089, 0x1aed84400e8068, 0x1af250c00e8037, 0x1afe94400e8088, 0x1b069e400e8048, 0x1b0a1ac00e8046, 0x1b14ae400e8088, 0x1b26dfc00e8088, 0x1b2816400e8088, 0x1b3074400e8047, 0x1b34f7400e8036, 0x1b3b16c00e8047]

private def rw5 : Array ℕ := #[0x1b3f18c00e8047, 0x1b615fc00e8089, 0x1b683c400e8047, 0x1b7074c00e8068, 0x1b7e71400e8088, 0x1b8136c00e8088, 0x1ba182c00e8046, 0x1bbd57c00e8048, 0x1bd4cf400e8068, 0x1bde27c00e8047, 0x1be888400e8047, 0x1bf7ca400e8048, 0x1c05d1400e8088, 0x1c1c87400e8047, 0x1c2d8fc00e8047, 0x1c4916c00e8069, 0x1c55f6400e8088, 0x1c609bc00e8089, 0x1c978bc00e8046, 0x1c9ec8400e8048, 0x1ca09c400e8047, 0x1cabcec00e8047, 0x1cc4de400e8047, 0x1ccb57c00e8036, 0x1d0a2f400e8047, 0x1d1290400e8046, 0x1d1c06c00e8037, 0x1d2946400e8067, 0x1d4959400e8046, 0x1d4a2b400e8048, 0x1d50c2c00e8048, 0x1d577fc00e8047]

private def rw6 : Array ℕ := #[0x1d6d9b400e8089, 0x1d6f85c00e8089, 0x1d7e0ac00e8088, 0x1d8119c00e8089, 0x1d94d1400e8046, 0x1d9945400e8048, 0x1da44ac00e8068, 0x1dc75ac00e8067, 0x1dcbbcc00e8047, 0x1dd347400e8048, 0x1dda22400e8048, 0x1dee6fc00e8047, 0x1e1884c00e8068, 0x1e3492c00e8048, 0x1e3878400e8067, 0x1e4bef400e8068, 0x1e4cc5c00e8046, 0x1e4e20400e8088, 0x1e6354c00e8047, 0x1ea1acc00e8047, 0x1ed083c00e8088, 0x1ed3ac400e8047, 0x1edf67400e8047, 0x1ee4a7400e8089, 0x1f1b05c00e8047, 0x1f3110c00e8047, 0x1f4c54400e8037, 0x1f543d400e8089, 0x1f57fbc00e8089, 0x1f5a92c00e8046, 0x1f7a27c00e8069, 0x1fb26dc00e8047]

private def rw7 : Array ℕ := #[0x1fca5d400e8089, 0x1fce33c00e8067, 0x1fd54ac00e8047, 0x1fe125400e8089, 0x1fe179400e8067, 0x1fe1be400e8047, 0x1ff4ab400e8046, 0x1ffeccc00e8047, 0x202752c00e8047, 0x202a1cc00e8088, 0x202e8f400e8036, 0x20544b400e8088, 0x205e41400e8068, 0x206b34400e8047, 0x206da1400e8089, 0x2088bc400e8048, 0x20978ac00e8088, 0x20bb63c00e8035, 0x20e3e9c00e8089, 0x20e43ac00e8068, 0x20e968c00e8067, 0x20ef46400e8036, 0x20f648400e8088, 0x20fb89c00e8047, 0x210816c00e8037, 0x212108400e8089, 0x214838400e8067, 0x214d1e400e8036, 0x215c42400e8088, 0x21945cc00e8048, 0x219635400e8048, 0x21db1d400e8048]

private def rw8 : Array ℕ := #[0x220796400e8047, 0x221c34c00e8047, 0x225bc1c00e8046, 0x226eaec00e8047, 0x229c80c00e8046, 0x22a543400e8048, 0x22a72ac00e8047, 0x22bf5dc00e8048, 0x22c3d9400e8047, 0x22faf4c00e8037, 0x230ae0400e8046, 0x23316b400e8046, 0x233cdfc00e8037, 0x2354de400e8048, 0x239408400e8036, 0x23cc6dc00e8047, 0x23d47c400e8048, 0x243b94c00e8047, 0x247908c00e8046, 0x247c62c00e8047, 0x24907bc00e8048, 0x249533400e8046, 0x24c2d8400e8047, 0x24c915c00e8047, 0x24dce5400e8047, 0x24eaec400e8037, 0x24fd1dc00e8048, 0x253812c00e8047, 0x256d2d400e8048, 0x257e35c00e8047, 0x259efb400e8047, 0x25a772c00e8047]

private def rw9 : Array ℕ := #[0x26087ac00e8047, 0x261f86400e8047, 0x2640d8c00e8047, 0x264d4c400e8048, 0x265ebac00e8047, 0x26aeea400e8035, 0x26bb2dc00e8047, 0x26d5e1400e8048, 0x26ec3bc00e8047, 0x26f4fe400e8047, 0x270098400e8048, 0x27098f400e8037, 0x275559c00e8046, 0x275b23c00e8047, 0x276227400e8037, 0x279986400e8048, 0x279f78c00e8046, 0x27be70400e8049, 0x27c390c00e8047, 0x27fbf6400e8048, 0x284fe1400e8036, 0x285f38400e8047, 0x28b396c00e8046, 0x28eda9400e8048, 0x291600c00e8047, 0x295721400e8048, 0x29977ec00e8046, 0x29c163c00e8037, 0x29d70bc00e8047, 0x2a0c09c00e8036, 0x2a1580400e8036, 0x2a5835c00e8037]

private def rw10 : Array ℕ := #[0x2ac0f2400e8047, 0x2acedcc00e8048, 0x2ad0ddc00e8047, 0x2ae258400e8047, 0x2b1183400e8036, 0x2b2ed6c00e8048, 0x2b3bf6c00e8046, 0x2b8c3b400e8047, 0x2b9740c00e8048, 0x2ba145c00e8037, 0x2bd142c00e8026, 0x2c48d2400e8046, 0x2c8013400e8047, 0x2c8dc9400e8048, 0x2cb097400e8037, 0x2ce131c00e8047, 0x2cee24c00e8046, 0x2d0dfbc00e8036, 0x2d1f20c00e8047, 0x2d355d400e8047, 0x2d4e44400e8048, 0x2d50c1c00e8047, 0x2d778ec00e8048, 0x2dbe53c00e8037, 0x2dd325400e8046, 0x2e06d6400e8048, 0x2e17f9c00e8048, 0x2e7c24400e8046, 0x2ed040c00e8047, 0x2ed3bd400e8046, 0x2efe65400e8047, 0x2f02e8400e8048]

private def rw11 : Array ℕ := #[0x2f08f8c00e8047, 0x2fa438c00e8047, 0x2facb6400e8048, 0x2fb659c00e8036, 0x301a0f400e8046, 0x3022a1c00e8036, 0x30348e400e8047, 0x305eb0c00e8048, 0x30664ec00e8047, 0x3083a2400e8047, 0x30936cc00e8038, 0x30abc9c00e8047, 0x30f8f0400e8026, 0x31452fc00e8046, 0x3158ea400e8048, 0x317282400e8047, 0x31bc51c00e8036, 0x320b28400e8048, 0x3228dd400e8047, 0x323756400e8046, 0x327e8ec00e8047, 0x3286efc00e8047, 0x3295f7400e8046, 0x32a2c4c00e8048, 0x32a58d400e8047, 0x32a600c00e8047, 0x32e626c00e8036, 0x32f19b400e8047, 0x330c80400e8048, 0x33196bc00e8049, 0x332003400e8048, 0x336f9cc00e8046]

private def rw12 : Array ℕ := #[0x33772ec00e8047, 0x338435400e8048, 0x33c125400e8047, 0x33d1fdc00e8048, 0x33d46ac00e8047, 0x34522a400e8047, 0x34549d400e8047, 0x34560fc00e8046, 0x34b73a400e8047, 0x34c491c00e8048, 0x34d0b2c00e8037, 0x353f12400e8047, 0x355355400e8036, 0x360f7a400e8037, 0x362814c00e8046, 0x3663a5c00e8046, 0x368a30c00e8047, 0x369a6ec00e8037, 0x369ef1c00e8047, 0x36fc0cc00e8047, 0x371117400e8046, 0x375335400e8047, 0x375fa8c00e8037, 0x377088c00e8048, 0x378087c00e8025, 0x379220400e8048, 0x37963d400e8047, 0x37e89f400e8047, 0x386324400e8047, 0x386f54400e8047, 0x38897dc00e8046, 0x389b6a400e8047]

private def rw13 : Array ℕ := #[0x38e31c400e8036, 0x38efe9c00e8047, 0x390df8c00e8037, 0x396869400e8038, 0x398534400e8047, 0x39ed68400e8047, 0x3a3a7e400e8046, 0x3a4342400e8048, 0x3a44dec00e8047, 0x3a7525400e8048, 0x3aeae6c00e8036, 0x3b1e66400e8047, 0x3b484b400e8026, 0x3b5eda400e8048, 0x3b74f5c00e8048, 0x3bdb75400e8047, 0x3c3053400e8048, 0x3c34cec00e8047, 0x3c6ba6c00e8048, 0x3cb834400e8047, 0x3cc9b9400e8035, 0x3d06f4400e8037, 0x3d2a14c00e8047, 0x3d4f24400e8047, 0x3d582a400e8026, 0x3d740e400e8047, 0x3dd577c00e8047, 0x3dd85cc00e8047, 0x3de362400e8037, 0x3e3a65400e8048, 0x3e4ce7c00e8047, 0x3e5cac400e8048]

private def rw14 : Array ℕ := #[0x3e6019c00e8037, 0x3e649cc00e8047, 0x3ee700400e8046, 0x3f0564c00e8047, 0x3f55fd400e8047, 0x3f58f4400e8047, 0x3f710f400e8047, 0x3fc452400e8048, 0x400a75400e8026, 0x4087f7400e8037, 0x408d4c400e8036, 0x40f08e400e8047, 0x4109f4c00e8047, 0x411432c00e8046, 0x411dfec00e8048, 0x41710d400e8037, 0x419d9cc00e8048, 0x41acb1c00e8048, 0x41d95c400e8047, 0x41ffdfc00e8048, 0x4212eac00e8036, 0x4273a9400e8048, 0x428f6dc00e8047, 0x42e637c00e8047, 0x432fccc00e8025, 0x434511c00e8048, 0x434a14400e8047, 0x435e1e400e8048, 0x43adce400e8047, 0x43c26e400e8047, 0x43f083c00e8046, 0x4450df400e8047]

private def rw15 : Array ℕ := #[0x44708ac00e8046, 0x448fb6c00e8026, 0x44dd07400e8047, 0x4510e9c00e8037, 0x45a13f400e8036, 0x45bbbe400e8036, 0x462a47c00e8037, 0x464468400e8048, 0x464d78c00e8046, 0x468672c00e8047, 0x46b12e400e8047, 0x46b1c7400e8048, 0x46ccd4c00e8047, 0x46e7c5c00e8047, 0x4721d6c00e8048, 0x47478b400e8048, 0x47523fc00e8047, 0x4789fd400e8049, 0x47d720c00e8046, 0x4802a8400e8046, 0x481f7dc00e8037, 0x48ab65400e8048, 0x48b0c6400e8047, 0x49076f400e8026, 0x4923ffc00e8037, 0x4995e0400e8046, 0x49bcb9400e8047, 0x49cca9400e8047, 0x49d8e8400e8047, 0x49dfff400e8037, 0x4a41a4c00e8048, 0x4a6411400e8036]

private def rw16 : Array ℕ := #[0x4acca8400e8047, 0x4ad9fcc00e8047, 0x4add7dc00e8047, 0x4aead5400e8048, 0x4b1262400e8038, 0x4b174e400e8025, 0x4ba422c00e8047, 0x4baf44c00e8026, 0x4bc04d400e8047, 0x4c251b400e8046, 0x4c49e5c00e8047, 0x4c71ce400e8048, 0x4cbf33c00e8047, 0x4d3105400e8037, 0x4d85ec400e8026, 0x4d8bb9400e8048, 0x4dd255c00e8047, 0x4deff2c00e8047, 0x4e165b400e8047, 0x4e5e7c400e8048, 0x4e88b0c00e8048, 0x4ed280400e8047, 0x4ed377c00e8048, 0x4edf11c00e8026, 0x4f0242c00e8047, 0x4f02edc00e8048, 0x4f7df2400e8046, 0x4f802c400e8048, 0x4fb647400e8047, 0x4ffbf3c00e8036, 0x50326a400e8048, 0x504c84c00e8038]

private def rw17 : Array ℕ := #[0x507110400e8048, 0x50dc12c00e8047, 0x50dfdbc00e8047, 0x513807c00e8048, 0x516e8ec00e8048, 0x518ce1400e8048, 0x51915cc00e8037, 0x519ee5c00e8026, 0x523e18c00e8046, 0x526983c00e8036, 0x52ec26400e8048, 0x52fecfc00e8026, 0x53248bc00e8047, 0x539970c00e8047, 0x53ac41400e8047, 0x53e75ec00e8038, 0x542843400e8047, 0x5449ee400e8047, 0x546308400e8048, 0x546a01400e8036, 0x551a69c00e8035, 0x557022c00e8048, 0x5593d6400e8048, 0x55ce1bc00e8048, 0x55d532c00e8047, 0x55e1d4c00e8037, 0x566781c00e8047, 0x56a4bcc00e8026, 0x56f078400e8047, 0x571e8dc00e8037, 0x574e8ac00e8037, 0x575357400e8048]

private def rw18 : Array ℕ := #[0x577bd2c00e8047, 0x57fe69400e8047, 0x58267d400e8026, 0x5889e4c00e8048, 0x588dd9400e8048, 0x58d80ec00e8046, 0x595610400e8047, 0x5964e3400e8036, 0x59862cc00e8047, 0x59a83dc00e8026, 0x5a0d58400e8047, 0x5a1908c00e8047, 0x5a365c400e8027, 0x5a57f3c00e8048, 0x5a639b400e8047, 0x5aa968c00e8047, 0x5b0df0400e8047, 0x5b24fbc00e8048, 0x5b29fe400e8037, 0x5b9e45c00e8026, 0x5bc122c00e8037, 0x5bdca8400e8048, 0x5c1b93400e8047, 0x5c80e2400e8025, 0x5c95b3c00e8047, 0x5d4be9400e8048, 0x5d713c400e8048, 0x5df1efc00e8046, 0x5e0ee1c00e8047, 0x5e3482c00e8047, 0x5e5090c00e8037, 0x5e585bc00e8036]

private def rw19 : Array ℕ := #[0x5e86da400e8047, 0x5ee611400e8038, 0x5f1141c00e8048, 0x5f1d85400e8046, 0x5f356ec00e8048, 0x5f6a9b400e8047, 0x5fa46bc00e8047, 0x5fa53ac00e8037, 0x5fe65b400e8048, 0x5ffc66400e8037, 0x602bb3c00e8048, 0x603cd7400e8048, 0x6065f9400e8026, 0x6091cd400e8047, 0x611ac3c00e8048, 0x612ae0c00e8047, 0x61e1fbc00e8047, 0x61e690c00e8047, 0x62322b400e8025, 0x62514cc00e8048, 0x62bc3a400e8047, 0x62cdd2c00e8026, 0x63c318c00e8036, 0x63d8a8c00e8047, 0x649394400e8046, 0x64a580c00e8047, 0x64f8e3400e8048, 0x653301c00e8047, 0x6567f2400e8037, 0x657f41400e8048, 0x659157c00e8038, 0x65c448c00e8047]

private def rw20 : Array ℕ := #[0x661d3c400e8047, 0x666599400e8026, 0x668c90400e8037, 0x66b2bfc00e8048, 0x670506c00e8046, 0x6751b9c00e8047, 0x676ccbc00e8048, 0x67b6a8c00e8048, 0x67f661400e8048, 0x68983ec00e8047, 0x68b81ec00e8047, 0x68df77400e8048, 0x68f792400e8047, 0x68ff57400e8046, 0x69691a400e8048, 0x69a5c6c00e8047, 0x69f560400e8026, 0x6a7aad400e8047, 0x6ab554400e8026, 0x6abc18c00e8026, 0x6ae5d8400e8048, 0x6b254d400e8047, 0x6b7c23400e8048, 0x6b8c47c00e8046, 0x6bbd43c00e8026, 0x6bc50ec00e8047, 0x6c36c2400e8047, 0x6c3b97c00e8047, 0x6c6fe3400e8037, 0x6c8753400e8048, 0x6c884ac00e8026, 0x6c9069c00e8048]

private def rw21 : Array ℕ := #[0x6d65fb400e8047, 0x6d6b1a400e8036, 0x6e59e6c00e8047, 0x6e5b41400e8037, 0x6e6654400e8049, 0x6f49ecc00e8046, 0x6f7fb2400e8036, 0x6ffa55400e8025, 0x7002b6400e8048, 0x702b24400e8047, 0x704694c00e8048, 0x704eb3c00e8048, 0x7084f7400e8048, 0x71560ec00e8037, 0x71701bc00e8048, 0x71dc1ec00e8047, 0x71ece0c00e8026, 0x7220acc00e8047, 0x722ba1c00e8037, 0x7231e8400e8048, 0x723510c00e8047, 0x7323bc400e8046, 0x734606400e8026, 0x73c803c00e8048, 0x73d70b400e8048, 0x73fcbfc00e8027, 0x740cbec00e8025, 0x7416da400e8048, 0x743189400e8037, 0x74e664400e8036, 0x750a04400e8047, 0x7535fdc00e8048]

private def rw22 : Array ℕ := #[0x7550eec00e8047, 0x758abf400e8047, 0x759fb1c00e8047, 0x75d1f7c00e8036, 0x75f851400e8027, 0x76eed9c00e8026, 0x77d7efc00e8048, 0x77f3e2c00e8038, 0x78208d400e8048, 0x7872d4400e8047, 0x789a2cc00e8047, 0x7931c1c00e8037, 0x794d08400e8026, 0x79d0f4c00e8047, 0x79f793400e8048, 0x7a3ac2400e8048, 0x7a4a86c00e8047, 0x7affc4c00e8047, 0x7b30f9c00e8047, 0x7b9ca7400e8047, 0x7ba131c00e8048, 0x7bf9c9c00e8048, 0x7c0d4fc00e8047, 0x7c192a400e8038, 0x7c236b400e8037, 0x7c51a4c00e8048, 0x7c61ae400e8046, 0x7d1216c00e8047, 0x7d26d7c00e8025, 0x7d8523400e8037, 0x7dd968400e8048, 0x7e241d400e8026]

private def rw23 : Array ℕ := #[0x7e2f19c00e8049, 0x7e4c1ac00e8027, 0x7f10afc00e8047, 0x7f1a26400e8046, 0x7f540a400e8026, 0x7f9a2d400e8037, 0x7fa130c00e8048, 0x7fe956400e8047, 0x8043fb400e8026, 0x813489c00e8026, 0x815007c00e8047, 0x815be9c00e8048, 0x816713400e8048, 0x81813cc00e8025, 0x821d02400e8048, 0x826bd8c00e8026, 0x827547c00e8047, 0x829d79c00e8048, 0x82a724c00e8047, 0x835ed5c00e8047, 0x836072400e8048, 0x8385e9400e8046, 0x83ae6f400e8036, 0x83d94bc00e8027, 0x840a64400e8048, 0x84742d400e8047, 0x849b9f400e8048, 0x84ba1a400e8048, 0x85953fc00e8047, 0x85bbcac00e8046, 0x85e752400e8026, 0x85f157400e8048]

private def rw24 : Array ℕ := #[0x86427fc00e8048, 0x86a395400e8037, 0x86eed8c00e8048, 0x86f8e5400e8047, 0x87c86f400e8047, 0x883b7bc00e8026, 0x88e6dec00e8048, 0x893247c00e8037, 0x8951d0c00e8048, 0x898611c00e8047, 0x8a278dc00e8036, 0x8aa577400e8047, 0x8ab2b6c00e8038, 0x8af1d6400e8048, 0x8b280c400e8048, 0x8b6b48c00e8027, 0x8b8aa9400e8026, 0x8bc8ec400e8047, 0x8c1d16400e8047, 0x8c4981c00e8048, 0x8ca7b0c00e8048, 0x8ce3cec00e8026, 0x8d82af400e8047, 0x8dadcf400e8047, 0x8dc323400e8027, 0x8dcd64400e8048, 0x8de30ac00e8048, 0x8df7ecc00e8037, 0x8e03a7c00e8047, 0x8f15e7400e8047, 0x8f230d400e8026, 0x8f5b09c00e8026]

private def rw25 : Array ℕ := #[0x8ff8b6c00e8026, 0x9067e5400e8026, 0x91ce5f400e8036, 0x92b57ec00e8037, 0x92d273c00e8048, 0x92ff13c00e8046, 0x932408400e8048, 0x937635c00e8047, 0x939714c00e8048, 0x94095fc00e8047, 0x943575c00e8037, 0x945786c00e8037, 0x94e4c5c00e8047, 0x94faafc00e8026, 0x952064400e8038, 0x962afe400e8047, 0x967a97c00e8037, 0x969131400e8046, 0x971a59400e8047, 0x977bac400e8037, 0x9786a1400e8047, 0x97acfac00e8027, 0x97f202400e8037, 0x98b274400e8026, 0x9969d5c00e8047, 0x99d0d4c00e8047, 0x99ffb4c00e8048, 0x9a1292c00e8047, 0x9a225d400e8026, 0x9a3991400e8049, 0x9a6871400e8047, 0x9a7744400e8048]

private def rw26 : Array ℕ := #[0x9a7fc1c00e8048, 0x9bd242400e8027, 0x9bf553c00e8026, 0x9cb7eac00e8048, 0x9cc4ddc00e8025, 0x9cd098c00e8048, 0x9d62c6c00e8038, 0x9e0c7b400e8046, 0x9e28a5c00e8047, 0x9e7c24c00e8037, 0x9eabae400e8037, 0x9f0702c00e8047, 0x9f65ba400e8048, 0x9f675e400e8036, 0x9f775d400e8048, 0x9f9b40c00e8027, 0x9fd6af400e8048, 0x9feb4dc00e8047, 0x9ff9ffc00e8026, 0xa048d6400e8048, 0xa0d28fc00e8047, 0xa0e8cc400e8026, 0xa22426400e8048, 0xa22d0fc00e8048, 0xa238cac00e8047, 0xa28664c00e8048, 0xa2f5b5c00e8047, 0xa3a8f2c00e8025, 0xa41863400e8048, 0xa47390c00e8048, 0xa47525c00e8048, 0xa48f0bc00e8036]

private def rw27 : Array ℕ := #[0xa4cf69400e8047, 0xa4e9b0c00e8026, 0xa4f2c1400e8047, 0xa52871c00e8027, 0xa5a529400e8048, 0xa5cb3c400e8048, 0xa66919400e8047, 0xa73d5ac00e8047, 0xa78986c00e8027, 0xa7c7e9400e8048, 0xa7d5c6400e8047, 0xa7e5cfc00e8038, 0xa85f30400e8047, 0xa8d7d8400e8047, 0xa919e2c00e8047, 0xa94dfcc00e8037, 0xa98518400e8027, 0xa9d23ec00e8037, 0xaa66ae400e8026, 0xaa8af0400e8047, 0xaa8d07c00e8026, 0xaaa954c00e8026, 0xabe966400e8047, 0xac32e0400e8036, 0xad14df400e8048, 0xad1b76c00e8048, 0xad43d5c00e8037, 0xaf27e8400e8037, 0xaf3661400e8025, 0xb03d8dc00e8049, 0xb043cb400e8047, 0xb0808e400e8047]

private def rw28 : Array ℕ := #[0xb12156400e8048, 0xb1f168c00e8046, 0xb29380c00e8047, 0xb2a4a5c00e8048, 0xb31378c00e8047, 0xb3243ac00e8048, 0xb340cb400e8027, 0xb36922c00e8037, 0xb3925fc00e8037, 0xb3d6b4c00e8047, 0xb4a9e0c00e8047, 0xb54e88400e8036, 0xb5c841400e8047, 0xb6289cc00e8037, 0xb65d2bc00e8025, 0xb67f5c400e8049, 0xb7eb2b400e8036, 0xb8507a400e8026, 0xb85a9bc00e8047, 0xb8969d400e8027, 0xb961a4400e8027, 0xb9a6abc00e8048, 0xb9b602c00e8047, 0xba005f400e8038, 0xba185dc00e8026, 0xbaea38400e8047, 0xbaf291c00e8047, 0xbb770cc00e8026, 0xbb8513c00e8048, 0xbc7e9dc00e8048, 0xbca035400e8027, 0xbcfed0400e8047]

private def rw29 : Array ℕ := #[0xbd90c3c00e8047, 0xbe101e400e8047, 0xbe72c2c00e8026, 0xbe9d9f400e8026, 0xbfa99e400e8048, 0xbfd9a5c00e8037, 0xbfe0eb400e8047, 0xc01331400e8037, 0xc07518c00e8047, 0xc16a93400e8025, 0xc1790c400e8048, 0xc1961ac00e8047, 0xc1a7e4c00e8026, 0xc1fc4dc00e8048, 0xc24672c00e8048, 0xc2d1aac00e8037, 0xc302f9400e8038, 0xc32fcc400e8027, 0xc3c330c00e8048, 0xc4c7b2c00e8026, 0xc54462c00e8047, 0xc5ff9f400e8038, 0xc617e1400e8048, 0xc638c0400e8026, 0xc6a442400e8048, 0xc712a1c00e8048, 0xc85779c00e8027, 0xc88490400e8037, 0xc8b2a7400e8037, 0xc8ff06400e8047, 0xc900f5400e8047, 0xc9eb0a400e8047]

private def rw30 : Array ℕ := #[0xcaa310c00e8047, 0xcb06ed400e8047, 0xcb2b1bc00e8047, 0xcb81f1c00e8025, 0xcbc276400e8048, 0xcbc42f400e8027, 0xccf29dc00e8037, 0xcd3553400e8027, 0xcd92b7c00e8048, 0xce0ca8400e8048, 0xce724b400e8047, 0xce87b4400e8048, 0xceaddc400e8046, 0xcf30e4c00e8027, 0xcf7e0b400e8037, 0xcf8f30400e8047, 0xd0501ec00e8047, 0xd0737b400e8036, 0xd08866400e8048, 0xd0c6f2c00e8027, 0xd1333ac00e8026, 0xd26b81400e8026, 0xd27ed7400e8027, 0xd2aba1400e8048, 0xd38b49c00e8047, 0xd39358400e8037, 0xd407e3400e8037, 0xd4138ac00e8037, 0xd48961400e8047, 0xd55f8a400e8047, 0xd61454c00e8026, 0xd64589c00e8047]

private def rw31 : Array ℕ := #[0xd66bb9400e8037, 0xd79930400e8048, 0xd8622a400e8049, 0xd8ceb1400e8048, 0xd8db03c00e8048, 0xd9bd28400e8026, 0xd9f443c00e8038, 0xda265cc00e8027, 0xdacf15400e8047, 0xdb4dacc00e8048, 0xdb67e2400e8048, 0xdb7a03400e8036, 0xdc2db5400e8047, 0xdd65fbc00e8037, 0xde888cc00e8048, 0xdea36a400e8036, 0xdec4ee400e8038, 0xdf17e1c00e8048, 0xdf2a50c00e8047, 0xdf2c33c00e8026, 0xdf72f4400e8027, 0xe24e0ec00e8047, 0xe293c8c00e8037, 0xe2ff68c00e8048, 0xe355c9c00e8027, 0xe4c8ab400e8047, 0xe50ccd400e8048, 0xe51fba400e8025, 0xe59913400e8048, 0xe63d9b400e8037, 0xe661dd400e8047, 0xe677e0c00e8038]

private def rw32 : Array ℕ := #[0xe68aebc00e8026, 0xe6bbf9c00e8047, 0xe6fe8cc00e8046, 0xe7e739c00e8048, 0xe7ed69c00e8048, 0xe8462a400e8047, 0xe8f989c00e8036, 0xe910eac00e8048, 0xe91bd3c00e8026, 0xe985cfc00e8047, 0xea3437400e8048, 0xead31ac00e8048, 0xeb1b74c00e8038, 0xebb876c00e8047, 0xec7780c00e8037, 0xecf9c1c00e8037, 0xed06c8400e8037, 0xed17ed400e8047, 0xed8a7bc00e8047, 0xee1cb4400e8047, 0xee351bc00e8026, 0xee8fc0c00e8026, 0xeff3db400e8026, 0xf05c72400e8048, 0xf0824c400e8025, 0xf106c7400e8026, 0xf11406c00e8047, 0xf1ff89c00e8037, 0xf259a6400e8048, 0xf284d6c00e8027, 0xf2bb6b400e8048, 0xf2f336400e8048]

private def rw33 : Array ℕ := #[0xf33b90400e8038, 0xf34fa9400e8047, 0xf35af0c00e8026, 0xf414bdc00e8048, 0xf46d5d400e8047, 0xf48d17c00e8047, 0xf537dec00e8037, 0xf54c21c00e8036, 0xf5c504400e8047, 0xf659eec00e8025, 0xf6aa1e400e8027, 0xf6c54fc00e8047, 0xf73c8b400e8026, 0xf771fb400e8048, 0xf78aecc00e8048, 0xf88b3b400e8047, 0xf8ad98c00e8026, 0xf90c39c00e8026, 0xf956ed400e8048, 0xfa01b4400e8047, 0xfa7b49400e8048, 0xfacf65c00e8027, 0xfb2cca400e8037, 0xfc2b17c00e8047, 0xfd3bc2400e8037, 0xfd3e03c00e8026, 0xfe516f400e8047, 0xfe91ccc00e8049, 0xff05a8400e8048, 0xff4f3d400e8025, 0xffff3fc00e8048, 0x10153e9c00e8026]

private def rw34 : Array ℕ := #[0x1017c6fc00e8047, 0x101950a400e8038, 0x10297a4c00e8047, 0x102ebd0400e8027, 0x1032615c00e8026, 0x10361a6c00e8047, 0x1038fe0400e8048, 0x10399b6c00e8047, 0x1042b1ec00e8048, 0x1043604c00e8047, 0x105a712400e8026, 0x105b9ff400e8047, 0x105fc3cc00e8027, 0x1067378400e8037, 0x1079423400e8026, 0x107a7dc400e8048, 0x107d6d8c00e8038, 0x108137dc00e8027, 0x10877fac00e8048, 0x108fc9fc00e8047, 0x109ae86c00e8047, 0x10a3b5b400e8026, 0x10a7473400e8048, 0x10aa0aa400e8026, 0x10bc5ed400e8026, 0x10bfee7400e8047, 0x10c0230c00e8037, 0x10c099a400e8047, 0x10c2ea9c00e8026, 0x10ec867c00e8025, 0x10edcaac00e8048, 0x10fd928c00e8038]

private def rw35 : Array ℕ := #[0x10ffc3a400e8037, 0x110ab69400e8048, 0x110b2f3c00e8026, 0x110bf22400e8048, 0x1110429c00e8027, 0x1121144400e8048, 0x1121894400e8048, 0x112af04c00e8047, 0x1134368400e8027, 0x1135574400e8025, 0x113af12c00e8027, 0x1154564400e8048, 0x11554a1c00e8048, 0x1159ad2400e8049, 0x115c8c9c00e8047, 0x115daa1400e8027, 0x1179fedc00e8046, 0x118338cc00e8047, 0x1189ea5c00e8047, 0x118b996c00e8037, 0x11967bdc00e8036, 0x119aef6400e8027, 0x11a05a6c00e8047, 0x11a21f3c00e8048, 0x11a2f28c00e8026, 0x11b0913400e8026, 0x11c3ce5c00e8036, 0x11c9702400e8048, 0x11d45dbc00e8027, 0x11e227e400e8047, 0x11e3fd1c00e8037, 0x11e7fa0c00e8027]

private def rw36 : Array ℕ := #[0x11ec823400e8049, 0x11edd7ec00e8048, 0x11eed43400e8037, 0x11f0204400e8047, 0x11f8cb0c00e8047, 0x11f9a05400e8026, 0x12103d6400e8047, 0x12146d6c00e8048, 0x12161e8c00e8027, 0x121a309400e8026, 0x121e59c400e8047, 0x122f6a5400e8048, 0x1232477400e8025, 0x123504b400e8038, 0x123a35e400e8047, 0x123d4dfc00e8047, 0x12449ba400e8027, 0x12553e0c00e8048, 0x125c652c00e8047, 0x1265444400e8026, 0x126ac8cc00e8048, 0x1280610c00e8048, 0x128091cc00e8047, 0x12834aec00e8037, 0x128d7d7c00e8037, 0x128f05ec00e8047, 0x12948ccc00e8027, 0x129cd71c00e8048, 0x129e37cc00e8047, 0x12aab9d400e8047, 0x12ab8f4c00e8047, 0x12b469fc00e8026]

private def rw37 : Array ℕ := #[0x12b494a400e8026, 0x12b89fa400e8037, 0x12bb610400e8026, 0x12c3e54400e8048, 0x12d61afc00e8049, 0x12d7a96c00e8026, 0x12dd504400e8048, 0x12ff09e400e8025, 0x130bf93c00e8048, 0x13122c5400e8027, 0x13224e7c00e8048, 0x132551dc00e8047, 0x1328bb5400e8037, 0x1330658400e8048, 0x13378c7400e8048, 0x133a5b0c00e8027, 0x1343ffdc00e8047, 0x13539cfc00e8026, 0x135e424c00e8037, 0x135f52d400e8037, 0x136a166c00e8047, 0x13723fa400e8038, 0x1378086c00e8026, 0x137b194c00e8047, 0x137cf5d400e8038, 0x137e080c00e8027, 0x1388dcb400e8048, 0x1392a8e400e8047, 0x13a8301400e8025, 0x13ad29ac00e8027, 0x13b61e2400e8026, 0x13bf146400e8047]

private def rw38 : Array ℕ := #[0x13c758cc00e8026, 0x13cbcc5400e8026, 0x13cc587c00e8047, 0x13cd3ae400e8047, 0x13d23ddc00e8027, 0x13dad79400e8047, 0x13db433400e8048, 0x13f2ed0c00e8048, 0x13fcc32c00e8036, 0x140ab85c00e8048, 0x140c604c00e8036, 0x1416fe7c00e8037, 0x141c71f400e8048, 0x1422fdbc00e8027, 0x142563fc00e8048, 0x142a7d4400e8027, 0x142c27d400e8026, 0x143b5abc00e8048, 0x143cabf400e8048, 0x1446a76400e8047, 0x1454fa9c00e8027, 0x14564fdc00e8025, 0x14595f9c00e8038, 0x1460f36400e8048, 0x1462a27400e8047, 0x146ee89400e8047, 0x146fafcc00e8048, 0x147e2b3c00e8048, 0x1485f78c00e8027, 0x1491459c00e8038, 0x1493ecd400e8026, 0x14b0db4400e8037]

private def rw39 : Array ℕ := #[0x14bc40f400e8037, 0x14c424e400e8027, 0x14c6d2ac00e8047, 0x14c91e0400e8047, 0x14d33aec00e8048, 0x14e7f16c00e8026, 0x150816cc00e8037, 0x150d697400e8038, 0x150f26c400e8026, 0x15296d5400e8027, 0x152ec86c00e8049, 0x15330edc00e8047, 0x1537a3dc00e8047, 0x153996fc00e8037, 0x153d32fc00e8048, 0x1565f21400e8047, 0x15813d2c00e8036, 0x158479ec00e8027, 0x1586085c00e8048, 0x1589ea1c00e8048, 0x158c7d1400e8048, 0x1595490c00e8027, 0x15a3fb5400e8049, 0x15a5956400e8048, 0x15a6c5fc00e8048, 0x15b3033400e8047, 0x15caab7400e8026, 0x15db201c00e8048, 0x15ddc39400e8047, 0x15e4e19c00e8027, 0x15eac99c00e8048, 0x15eb32cc00e8026]

private def rw40 : Array ℕ := #[0x15f5609400e8027, 0x15f835bc00e8025, 0x1600cd9400e8047, 0x1610921400e8047, 0x16175e7400e8026, 0x161b08e400e8026, 0x1620027c00e8026, 0x1627361400e8027, 0x16314b1c00e8048, 0x1639f3bc00e8047, 0x1644b0f400e8026, 0x1649b3ec00e8026, 0x164b5edc00e8048, 0x164bbda400e8048, 0x1656bc0400e8047, 0x165b1f2400e8039, 0x165e016c00e8027, 0x1666559400e8048, 0x16682f6400e8047, 0x1680d49400e8025, 0x1687f6ec00e8048, 0x1689d74c00e8027, 0x169cb0b400e8048, 0x169ce86400e8037, 0x16a0780400e8047, 0x16a4804c00e8026, 0x16a951ac00e8047, 0x16a998d400e8048, 0x16aceeb400e8026, 0x16b58fa400e8027, 0x16b9545400e8027, 0x16c4ba0400e8047]

private def rw41 : Array ℕ := #[0x16d72de400e8037, 0x16d8175400e8048, 0x16e504cc00e8026, 0x16ef6d8c00e8047, 0x1708dc0400e8047, 0x170e7e8c00e8048, 0x1715ffc400e8027, 0x1746a41c00e8027, 0x175ff49400e8037, 0x1765374c00e8026, 0x17721a5c00e8048, 0x1773644400e8037, 0x17740a4c00e8047, 0x17806bfc00e8047, 0x178775dc00e8049, 0x17ac182400e8026, 0x17b1891400e8036, 0x17c486ac00e8048, 0x17cb988400e8025, 0x17cc784c00e8048, 0x17cd605400e8048, 0x17d19e3c00e8027, 0x17e3907400e8027, 0x17e90e2400e8048, 0x17ea9cac00e8048, 0x17f8e4ec00e8048, 0x1808ea0400e8036, 0x180c884400e8027, 0x18157cbc00e8037, 0x181f51a400e8027, 0x1831f9bc00e8036, 0x18413bd400e8038]

private def rw42 : Array ℕ := #[0x1842df2c00e8048, 0x1844e05c00e8047, 0x184a58cc00e8038, 0x1851bacc00e8026, 0x18691a6400e8047, 0x1875c5ac00e8026, 0x188ab73c00e8027, 0x188de1b400e8036, 0x189db26400e8048, 0x189f7a3400e8047, 0x18a2156c00e8038, 0x18a48e3c00e8049, 0x18ab419400e8048, 0x18abf03c00e8048, 0x18b0b4dc00e8026, 0x18deedb400e8047, 0x18e35c5c00e8026, 0x18e845ec00e8048, 0x18e8f64400e8026, 0x18fa48a400e8047, 0x19096b0c00e8047, 0x1909a13c00e8048, 0x190bfbf400e8037, 0x1919c7e400e8048, 0x1921418400e8048, 0x1923551400e8027, 0x193db5e400e8048, 0x1945f4ac00e8026, 0x1949ef8c00e8047, 0x1957dd9c00e8026, 0x1961826c00e8027, 0x1963635c00e8048]

private def rw43 : Array ℕ := #[0x196e047400e8027, 0x197471c400e8048, 0x197594dc00e8037, 0x197c066400e8038, 0x197d6cfc00e8027, 0x1987152c00e8048, 0x198b96c400e8048, 0x1993404c00e8038, 0x19b48da400e8036, 0x19bb0f1c00e8027, 0x19c0f92c00e8026, 0x19c6c4f400e8026, 0x19d46bc400e8048, 0x19dd4cbc00e8026, 0x19e3d62c00e8047, 0x19e6ee4400e8048, 0x19e7328400e8047, 0x19e76a9400e8026, 0x1a10b48400e8047, 0x1a1ff33c00e8037, 0x1a22375c00e8047, 0x1a23269c00e8047, 0x1a25d46400e8026, 0x1a343b9400e8048, 0x1a35ac4c00e8037, 0x1a443c7400e8047, 0x1a447d2400e8047, 0x1a45742c00e8037, 0x1a4c950400e8037, 0x1a55246c00e8027, 0x1a571a7400e8026, 0x1a61206400e8026]

private def rw44 : Array ℕ := #[0x1a6f18f400e8027, 0x1a7316bc00e8049, 0x1a7b20bc00e8047, 0x1a9a3e7c00e8048, 0x1ab30adc00e8027, 0x1ab67c9400e8048, 0x1ab92dec00e8048, 0x1ab96fbc00e8048, 0x1ac2691400e8026, 0x1ac6705400e8049, 0x1ac9a11400e8048, 0x1aead6b400e8048, 0x1afd5ed400e8048, 0x1b0a667400e8048, 0x1b0aadb400e8036, 0x1b0ea89400e8026, 0x1b1af5d400e8047, 0x1b1d900400e8037, 0x1b1fcd9400e8047, 0x1b398c4c00e8027, 0x1b484aac00e8047, 0x1b488b5c00e8027, 0x1b4a0b4400e8027, 0x1b52ed2c00e8028, 0x1b56b1dc00e8026, 0x1b5f5ca400e8048, 0x1b7d21ac00e8048, 0x1b8207c400e8027, 0x1b8312ac00e8048, 0x1b923a3c00e8048, 0x1ba354ec00e8047, 0x1ba51c8c00e8047]

private def rw45 : Array ℕ := #[0x1ba62a1400e8037, 0x1bac53e400e8038, 0x1bb354dc00e8049, 0x1bb6eadc00e8026, 0x1bb7af1400e8047, 0x1bc176ac00e8037, 0x1bea8d6c00e8036, 0x1bf9edfc00e8026, 0x1bfb77a400e8036, 0x1c161c0c00e8048, 0x1c20311400e8048, 0x1c3b7c2c00e8027, 0x1c3f208400e8026, 0x1c6be6dc00e8027, 0x1c745b1400e8026, 0x1c767c2400e8048, 0x1c7b8eac00e8038, 0x1c7d1f7400e8027, 0x1c8cf3cc00e8048, 0x1c9c5c8400e8048, 0x1ca39a3c00e8049, 0x1ca49dd400e8047, 0x1cae7d8400e8047, 0x1cb4f49400e8027, 0x1cc5f92400e8047, 0x1cd94dbc00e8047, 0x1ceec82c00e8026, 0x1cef950400e8047, 0x1d04c4ec00e8047, 0x1d1775bc00e8048, 0x1d1843b400e8047, 0x1d1ca4f400e8027]

private def rw46 : Array ℕ := #[0x1d277c0c00e8037, 0x1d36585400e8047, 0x1d394a2c00e8047, 0x1d64a68c00e8037, 0x1d6e37c400e8027, 0x1d7068dc00e8026, 0x1d71b98400e8048, 0x1d792d3c00e8027, 0x1d7b9cac00e8026, 0x1d9c0a3c00e8026, 0x1da5103c00e8037, 0x1db5648c00e8027, 0x1db746e400e8027, 0x1db939a400e8025, 0x1de361ac00e8026, 0x1e0c833400e8048, 0x1e0da82c00e8038, 0x1e1b55a400e8047, 0x1e1e74f400e8048, 0x1e220bb400e8048, 0x1e26a57c00e8048, 0x1e277af400e8037, 0x1e32b82400e8048, 0x1e39a91400e8049, 0x1e4e378c00e8048, 0x1e4f068c00e8048, 0x1e61047c00e8036, 0x1e68b4c400e8027, 0x1e768bac00e8026, 0x1e980d3c00e8026, 0x1e992cf400e8048, 0x1e9cde9c00e8047]

private def rw47 : Array ℕ := #[0x1eb9078400e8048, 0x1eb967fc00e8027, 0x1ecdec9c00e8047, 0x1edad23400e8026, 0x1ee6e3bc00e8037, 0x1eedc72c00e8027, 0x1ef59b1400e8049, 0x1ef99d1400e8026, 0x1efbdaa400e8047, 0x1f05668400e8037, 0x1f07b25400e8047, 0x1f1c8b0c00e8047, 0x1f1deed400e8036, 0x1f1ecdf400e8027, 0x1f25ceec00e8027, 0x1f2cf7bc00e8026, 0x1f3352c400e8047, 0x1f463a6c00e8047, 0x1f467e1c00e8048, 0x1f592b5c00e8048, 0x1f5f930c00e8048, 0x1f6e1e5400e8025, 0x1f72d99400e8027, 0x1f7e8f6c00e8048, 0x1f8dc70400e8027, 0x1f91d90c00e8037, 0x1f9ff08c00e8037, 0x1fa3d06c00e8047, 0x1fa8788c00e8037, 0x1faf000400e8049, 0x1fb07bb400e8027, 0x1fb7c46400e8027]

private def rw48 : Array ℕ := #[0x1fba3c5c00e8048, 0x1fcd56bc00e8026, 0x1ffa0d0c00e8037, 0x200e500c00e8047, 0x2017dbec00e8027, 0x201bffc400e8036, 0x2030ae3400e8048, 0x2031921c00e8025, 0x2033facc00e8048, 0x203e29b400e8047, 0x203f9a6c00e8047, 0x20498a0c00e8026, 0x204abb3400e8028, 0x204ee59c00e8026, 0x2051ffac00e8027, 0x20596d7c00e8048, 0x207cb81400e8027, 0x2083a1b400e8048, 0x208bc78c00e8026, 0x20958aa400e8037, 0x20a9710400e8047, 0x20a9c17400e8047, 0x20bbbf6400e8048, 0x20bc15a400e8047, 0x20c0e70400e8026, 0x20c6bd4c00e8027, 0x20cd5db400e8026, 0x20d2f1b400e8048, 0x210cb61c00e8037, 0x2117cf3400e8026, 0x212421cc00e8026, 0x2141198400e8027]

private def rw49 : Array ℕ := #[0x2149811400e8048, 0x214dd33c00e8048, 0x21655ac400e8028, 0x2171ca3c00e8038, 0x2196cb0400e8038, 0x21a6146c00e8047, 0x21b2b8f400e8048, 0x21c7031400e8048, 0x21cb16fc00e8036, 0x21d29f6c00e8037, 0x21df90d400e8036, 0x21ed210c00e8027, 0x21feb98c00e8026, 0x21ffd11c00e8048, 0x2201af8400e8049, 0x2229c7ec00e8026, 0x222cbe8c00e8047, 0x225fef3400e8048, 0x22603bfc00e8047]

private def rAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then rw0 else (if j < 2 then rw1 else rw2)) else (if j < 4 then rw3 else (if j < 5 then rw4 else rw5))) else (if j < 9 then (if j < 7 then rw6 else (if j < 8 then rw7 else rw8)) else (if j < 10 then rw9 else (if j < 11 then rw10 else rw11)))) else (if j < 18 then (if j < 15 then (if j < 13 then rw12 else (if j < 14 then rw13 else rw14)) else (if j < 16 then rw15 else (if j < 17 then rw16 else rw17))) else (if j < 21 then (if j < 19 then rw18 else (if j < 20 then rw19 else rw20)) else (if j < 23 then (if j < 22 then rw21 else rw22) else (if j < 24 then rw23 else rw24))))) else (if j < 37 then (if j < 31 then (if j < 28 then (if j < 26 then rw25 else (if j < 27 then rw26 else rw27)) else (if j < 29 then rw28 else (if j < 30 then rw29 else rw30))) else (if j < 34 then (if j < 32 then rw31 else (if j < 33 then rw32 else rw33)) else (if j < 35 then rw34 else (if j < 36 then rw35 else rw36)))) else (if j < 43 then (if j < 40 then (if j < 38 then rw37 else (if j < 39 then rw38 else rw39)) else (if j < 41 then rw40 else (if j < 42 then rw41 else rw42))) else (if j < 46 then (if j < 44 then rw43 else (if j < 45 then rw44 else rw45)) else (if j < 48 then (if j < 47 then rw46 else rw47) else (if j < 49 then rw48 else rw49)))))))[i%32]?.getD 0

private def rIx (b : ℕ) : ℕ := (if b < 37172625 then (if b < 13978965 then (if b < 7770411 then (if b < 6302625 then (if b < 5658675 then (if b < 5376525 then (if b < 5194125 then (if b < 5042115 then (if b < 5016375 then (if b < 5002569 then 0 else (if b < 5014575 then 1 else 2)) else (if b < 5027913 then 3 else (if b < 5041365 then 4 else 5))) else (if b < 5101785 then (if b < 5054049 then 6 else (if b < 5084955 then 7 else 8)) else (if b < 5148297 then 9 else (if b < 5188995 then 10 else 11)))) else (if b < 5276205 then (if b < 5230407 then (if b < 5221125 then 12 else (if b < 5225715 then 13 else 14)) else (if b < 5234823 then 15 else (if b < 5247135 then 16 else 17))) else (if b < 5316597 then (if b < 5305755 then 18 else (if b < 5308875 then 19 else 20)) else (if b < 5325075 then 21 else (if b < 5368545 then 22 else 23))))) else (if b < 5526549 then (if b < 5460315 then (if b < 5417685 then (if b < 5399625 then 24 else (if b < 5407875 then 25 else 26)) else (if b < 5420415 then 27 else (if b < 5450445 then 28 else 29))) else (if b < 5498361 then (if b < 5490303 then 30 else (if b < 5494125 then 31 else 32)) else (if b < 5498955 then 33 else (if b < 5504889 then 34 else 35)))) else (if b < 5594589 then (if b < 5555277 then (if b < 5527125 then 36 else (if b < 5552085 then 37 else 38)) else (if b < 5579145 then 39 else (if b < 5582577 then 40 else 41))) else (if b < 5635305 then (if b < 5602905 then 42 else (if b < 5617521 then 43 else 44)) else (if b < 5648643 then (if b < 5638611 then 45 else 46) else (if b < 5650239 then 47 else 48)))))) else (if b < 5969535 then (if b < 5798415 then (if b < 5731635 then (if b < 5685225 then (if b < 5674515 then 49 else (if b < 5680125 then 50 else 51)) else (if b < 5690223 then 52 else (if b < 5718375 then 53 else 54))) else (if b < 5772195 then (if b < 5767125 then 55 else (if b < 5769885 then 56 else 57)) else (if b < 5784615 then 58 else (if b < 5785857 then 59 else 60)))) else (if b < 5872581 then (if b < 5840505 then (if b < 5799465 then 61 else (if b < 5835375 then 62 else 63)) else (if b < 5845749 then 64 else (if b < 5870865 then 65 else 66))) else (if b < 5899257 then (if b < 5880861 then 67 else (if b < 5893965 then 68 else 69)) else (if b < 5942079 then (if b < 5935125 then 70 else 71) else (if b < 5969295 then 72 else 73))))) else (if b < 6128925 then (if b < 6034875 then (if b < 5985819 then (if b < 5972967 then 74 else (if b < 5977125 then 75 else 76)) else (if b < 5987751 then 77 else (if b < 6022665 then 78 else 79))) else (if b < 6073353 then (if b < 6035085 then 80 else (if b < 6043653 then 81 else 82)) else (if b < 6084351 then 83 else (if b < 6086421 then 84 else 85)))) else (if b < 6200145 then (if b < 6162585 then (if b < 6136221 then 86 else (if b < 6145227 then 87 else 88)) else (if b < 6175845 then 89 else (if b < 6177171 then 90 else 91))) else (if b < 6281415 then (if b < 6235515 then 92 else (if b < 6274125 then 93 else 94)) else (if b < 6287625 then (if b < 6283251 then 95 else 96) else (if b < 6288975 then 97 else 98))))))) else (if b < 7022457 then (if b < 6675669 then (if b < 6448695 then (if b < 6359661 then (if b < 6342105 then (if b < 6314973 then 99 else (if b < 6323031 then 100 else 101)) else (if b < 6348375 then 102 else (if b < 6354075 then 103 else 104))) else (if b < 6386985 then (if b < 6381375 then 105 else (if b < 6386679 then 106 else 107)) else (if b < 6387675 then 108 else (if b < 6391125 then 109 else 110)))) else (if b < 6506325 then (if b < 6496875 then (if b < 6481755 then 111 else (if b < 6488625 then 112 else 113)) else (if b < 6498765 then 114 else (if b < 6499899 then 115 else 116))) else (if b < 6561555 then (if b < 6508425 then 117 else (if b < 6559875 then 118 else 119)) else (if b < 6621615 then 120 else (if b < 6663813 then 121 else 122))))) else (if b < 6837831 then (if b < 6745095 then (if b < 6706245 then (if b < 6687525 then 123 else (if b < 6690033 then 124 else 125)) else (if b < 6712875 then 126 else (if b < 6724809 then 127 else 128))) else (if b < 6821685 then (if b < 6782139 then 129 else (if b < 6789783 then 130 else 131)) else (if b < 6827625 then 132 else (if b < 6834375 then 133 else 134)))) else (if b < 6938295 then (if b < 6887595 then (if b < 6839763 then 135 else (if b < 6847995 then 136 else 137)) else (if b < 6902415 then 138 else (if b < 6903897 then 139 else 140))) else (if b < 6965595 then (if b < 6942375 then 141 else (if b < 6952473 then 142 else 143)) else (if b < 7001025 then (if b < 6969105 then 144 else 145) else (if b < 7020405 then 146 else 147)))))) else (if b < 7369245 then (if b < 7142499 then (if b < 7099065 then (if b < 7076433 then (if b < 7058961 then 148 else (if b < 7063875 then 149 else 150)) else (if b < 7084665 then 151 else (if b < 7088235 then 152 else 153))) else (if b < 7127505 then (if b < 7117695 then 154 else (if b < 7118937 then 155 else 156)) else (if b < 7132125 then 157 else (if b < 7138395 then 158 else 159)))) else (if b < 7243275 then (if b < 7193043 then (if b < 7177599 then 160 else (if b < 7184625 then 161 else 162)) else (if b < 7207365 then 163 else (if b < 7210203 then 164 else 165))) else (if b < 7305375 then (if b < 7271775 then 166 else (if b < 7295805 then 167 else 168)) else (if b < 7331625 then (if b < 7316001 then 169 else 170) else (if b < 7345989 then 171 else 172))))) else (if b < 7621185 then (if b < 7502625 then (if b < 7428057 then (if b < 7386687 then 173 else (if b < 7414875 then 174 else 175)) else (if b < 7438959 then 176 else (if b < 7495215 then 177 else 178))) else (if b < 7541625 then (if b < 7504497 then 179 else (if b < 7515963 then 180 else 181)) else (if b < 7548255 then 182 else (if b < 7612605 then 183 else 184)))) else (if b < 7691775 then (if b < 7677285 then (if b < 7630875 then 185 else (if b < 7644441 then 186 else 187)) else (if b < 7678125 then 188 else (if b < 7684875 then 189 else 190))) else (if b < 7731243 then (if b < 7714413 then 191 else (if b < 7716375 then 192 else 193)) else (if b < 7754565 then (if b < 7734375 then 194 else 195) else (if b < 7759125 then 196 else 197)))))))) else (if b < 10212345 then (if b < 8646183 then (if b < 8251551 then (if b < 7966035 then (if b < 7889427 then (if b < 7818525 then (if b < 7806315 then 198 else (if b < 7810803 then 199 else 200)) else (if b < 7825545 then 201 else (if b < 7846335 then 202 else 203))) else (if b < 7942077 then (if b < 7918155 then 204 else (if b < 7922145 then 205 else 206)) else (if b < 7942935 then 207 else (if b < 7944321 then 208 else 209)))) else (if b < 8154135 then (if b < 8081073 then (if b < 8029875 then 210 else (if b < 8077839 then 211 else 212)) else (if b < 8093085 then 213 else (if b < 8098461 then 214 else 215))) else (if b < 8212725 then (if b < 8176707 then 216 else (if b < 8204625 then 217 else 218)) else (if b < 8216559 then 219 else (if b < 8219211 then 220 else 221))))) else (if b < 8436285 then (if b < 8357349 then (if b < 8337615 then (if b < 8309175 then 222 else (if b < 8333685 then 223 else 224)) else (if b < 8344875 then 225 else (if b < 8357013 then 226 else 227))) else (if b < 8387379 then (if b < 8357625 then 228 else (if b < 8377005 then 229 else 230)) else (if b < 8428875 then 231 else (if b < 8431731 then 232 else 233)))) else (if b < 8543787 then (if b < 8498385 then (if b < 8474925 then 234 else (if b < 8485125 then 235 else 236)) else (if b < 8500869 then 237 else (if b < 8528625 then 238 else 239))) else (if b < 8622315 then (if b < 8580495 then 240 else (if b < 8621991 then 241 else 242)) else (if b < 8633625 then (if b < 8627619 then 243 else 244) else (if b < 8640801 then 245 else 246)))))) else (if b < 9392625 then (if b < 9026235 then (if b < 8802675 then (if b < 8724705 then (if b < 8659035 then 247 else (if b < 8684577 then 248 else 249)) else (if b < 8729721 then 250 else (if b < 8745225 then 251 else 252))) else (if b < 8920665 then (if b < 8804565 then 253 else (if b < 8875125 then 254 else 255)) else (if b < 8941779 then 256 else (if b < 9006855 then 257 else 258)))) else (if b < 9169875 then (if b < 9084075 then (if b < 9073155 then 259 else (if b < 9082125 then 260 else 261)) else (if b < 9108855 then 262 else (if b < 9113445 then 263 else 264))) else (if b < 9237375 then (if b < 9186177 then 265 else (if b < 9225645 then 266 else 267)) else (if b < 9326625 then (if b < 9261945 then 268 else 269) else (if b < 9384375 then 270 else 271))))) else (if b < 9811125 then (if b < 9636705 then (if b < 9564555 then (if b < 9498195 then 272 else (if b < 9561123 then 273 else 274)) else (if b < 9585135 then 275 else (if b < 9589965 then 276 else 277))) else (if b < 9677745 then (if b < 9643095 then 278 else (if b < 9663381 then 279 else 280)) else (if b < 9696375 then 281 else (if b < 9756747 then 282 else 283)))) else (if b < 10027875 then (if b < 9870795 then (if b < 9828567 then 284 else (if b < 9862125 then 285 else 286)) else (if b < 9970155 then 287 else (if b < 9993753 then 288 else 289))) else (if b < 10140585 then (if b < 10040625 then 290 else (if b < 10058475 then 291 else 292)) else (if b < 10180485 then (if b < 10153143 then 293 else 294) else (if b < 10203375 then 295 else 296))))))) else (if b < 12083175 then (if b < 11221875 then (if b < 10583265 then (if b < 10380825 then (if b < 10311015 then (if b < 10224225 then 297 else (if b < 10233405 then 298 else 299)) else (if b < 10316943 then 300 else (if b < 10324125 then 301 else 302))) else (if b < 10423875 then (if b < 10386915 then 303 else (if b < 10418625 then 304 else 305)) else (if b < 10481625 then 306 else (if b < 10567557 then 307 else 308)))) else (if b < 10945935 then (if b < 10770435 then (if b < 10669659 then 309 else (if b < 10729125 then 310 else 311)) else (if b < 10837125 then 312 else (if b < 10903035 then 313 else 314))) else (if b < 11032065 then (if b < 10968111 then 315 else (if b < 11022375 then 316 else 317)) else (if b < 11100375 then 318 else (if b < 11207625 then 319 else 320))))) else (if b < 11679525 then (if b < 11415789 then (if b < 11290125 then (if b < 11223927 then 321 else (if b < 11241825 then 322 else 323)) else (if b < 11320155 then 324 else (if b < 11333595 then 325 else 326))) else (if b < 11486475 then (if b < 11427075 then 327 else (if b < 11437335 then 328 else 329)) else (if b < 11608905 then 330 else (if b < 11665485 then 331 else 332)))) else (if b < 11851125 then (if b < 11778195 then (if b < 11715165 then 333 else (if b < 11764935 then 334 else 335)) else (if b < 11810799 then 336 else (if b < 11828355 then 337 else 338))) else (if b < 11918907 then (if b < 11876625 then 339 else (if b < 11879175 then 340 else 341)) else (if b < 12012693 then (if b < 11991375 then 342 else 343) else (if b < 12065625 then 344 else 345)))))) else (if b < 13163865 then (if b < 12636729 then (if b < 12329955 then (if b < 12275445 then (if b < 12185745 then 346 else (if b < 12271875 then 347 else 348)) else (if b < 12319125 then 349 else (if b < 12323745 then 350 else 351))) else (if b < 12507495 then (if b < 12488931 then 352 else (if b < 12497625 then 353 else 354)) else (if b < 12609597 then 355 else (if b < 12618375 then 356 else 357)))) else (if b < 12837825 then (if b < 12717705 then (if b < 12679875 then 358 else (if b < 12687675 then 359 else 360)) else (if b < 12733875 then 361 else (if b < 12758823 then 362 else 363))) else (if b < 12962313 then (if b < 12915903 then 364 else (if b < 12936105 then 365 else 366)) else (if b < 13118625 then (if b < 13037895 then 367 else 368) else (if b < 13149045 then 369 else 370))))) else (if b < 13483635 then (if b < 13277187 then (if b < 13260765 then (if b < 13236795 then 371 else (if b < 13245375 then 372 else 373)) else (if b < 13273875 then 374 else (if b < 13276725 then 375 else 376))) else (if b < 13382145 then (if b < 13342875 then 377 else (if b < 13354605 then 378 else 379)) else (if b < 13395375 then 380 else (if b < 13402125 then 381 else 382)))) else (if b < 13715625 then (if b < 13567125 then (if b < 13491387 then 383 else (if b < 13504725 then 384 else 385)) else (if b < 13584375 then 386 else (if b < 13586859 then 387 else 388))) else (if b < 13819113 then (if b < 13718133 then 389 else (if b < 13719615 then 390 else 391)) else (if b < 13845195 then (if b < 13832775 then 392 else 393) else (if b < 13958217 then 394 else 395))))))))) else (if b < 23898105 then (if b < 18685485 then (if b < 16312725 then (if b < 15078609 then (if b < 14549535 then (if b < 14318535 then (if b < 14257815 then (if b < 14171625 then 396 else (if b < 14196819 then 397 else 398)) else (if b < 14297283 then 399 else (if b < 14313915 then 400 else 401))) else (if b < 14503125 then (if b < 14413875 then 402 else (if b < 14435421 then 403 else 404)) else (if b < 14515875 then 405 else (if b < 14533155 then 406 else 407)))) else (if b < 14820855 then (if b < 14656125 then (if b < 14567553 then 408 else (if b < 14571765 then 409 else 410)) else (if b < 14781585 then 411 else (if b < 14794065 then 412 else 413))) else (if b < 14925735 then (if b < 14839209 then 414 else (if b < 14912625 then 415 else 416)) else (if b < 14956515 then 417 else (if b < 15049125 then 418 else 419))))) else (if b < 15778125 then (if b < 15444891 then (if b < 15273225 then (if b < 15185313 then 420 else (if b < 15264249 then 421 else 422)) else (if b < 15274875 then 423 else (if b < 15324309 then 424 else 425))) else (if b < 15563625 then (if b < 15497625 then 426 else (if b < 15540525 then 427 else 428)) else (if b < 15586263 then 429 else (if b < 15691221 then 430 else 431)))) else (if b < 16033875 then (if b < 15917265 then (if b < 15782715 then 432 else (if b < 15838875 then 433 else 434)) else (if b < 15935205 then 435 else (if b < 15997905 then 436 else 437))) else (if b < 16109625 then (if b < 16071825 then 438 else (if b < 16081065 then 439 else 440)) else (if b < 16212339 then (if b < 16209375 then 441 else 442) else (if b < 16223625 then 443 else 444)))))) else (if b < 17448375 then (if b < 16916445 then (if b < 16520595 then (if b < 16351335 then (if b < 16331679 then 445 else (if b < 16347825 then 446 else 447)) else (if b < 16355955 then 448 else (if b < 16489473 then 449 else 450))) else (if b < 16630845 then (if b < 16603125 then 451 else (if b < 16606161 then 452 else 453)) else (if b < 16716105 then 454 else (if b < 16787925 then 455 else 456)))) else (if b < 17155125 then (if b < 17049555 then (if b < 16921905 then 457 else (if b < 17023545 then 458 else 459)) else (if b < 17060043 then 460 else (if b < 17070075 then 461 else 462))) else (if b < 17261937 then (if b < 17200755 then 463 else (if b < 17216199 then 464 else 465)) else (if b < 17320875 then (if b < 17301375 then 466 else 467) else (if b < 17419941 then 468 else 469))))) else (if b < 18052125 then (if b < 17741625 then (if b < 17634375 then (if b < 17537247 then 470 else (if b < 17612595 then 471 else 472)) else (if b < 17639505 then 473 else (if b < 17660025 then 474 else 475))) else (if b < 17908605 then (if b < 17762745 then 476 else (if b < 17809935 then 477 else 478)) else (if b < 17941035 then 479 else (if b < 17972955 then 480 else 481)))) else (if b < 18429411 then (if b < 18280185 then (if b < 18105255 then 482 else (if b < 18253053 then 483 else 484)) else (if b < 18393375 then 485 else (if b < 18420129 then 486 else 487))) else (if b < 18532125 then (if b < 18487755 then 488 else (if b < 18531513 then 489 else 490)) else (if b < 18587415 then (if b < 18559827 then 491 else 492) else (if b < 18646875 then 493 else 494))))))) else (if b < 21087297 then (if b < 19840275 then (if b < 19346085 then (if b < 19049877 then (if b < 18832515 then (if b < 18696447 then 495 else (if b < 18753525 then 496 else 497)) else (if b < 18877089 then 498 else (if b < 18906615 then 499 else 500))) else (if b < 19173375 then (if b < 19055385 then 501 else (if b < 19144125 then 502 else 503)) else (if b < 19289985 then 504 else (if b < 19329765 then 505 else 506)))) else (if b < 19621875 then (if b < 19465875 then (if b < 19358625 then 507 else (if b < 19365885 then 508 else 509)) else (if b < 19501125 then 510 else (if b < 19608225 then 511 else 512))) else (if b < 19679625 then (if b < 19625463 then 513 else (if b < 19639125 then 514 else 515)) else (if b < 19684665 then 516 else (if b < 19828875 then 517 else 518))))) else (if b < 20543985 then (if b < 20235285 then (if b < 19998615 then (if b < 19857717 then 519 else (if b < 19960941 then 520 else 521)) else (if b < 20039481 then 522 else (if b < 20118735 then 523 else 524))) else (if b < 20400471 then (if b < 20322225 then 525 else (if b < 20328165 then 526 else 527)) else (if b < 20430795 then 528 else (if b < 20470125 then 529 else 530)))) else (if b < 20712375 then (if b < 20663775 then (if b < 20587203 then 531 else (if b < 20662785 then 532 else 533)) else (if b < 20675655 then 534 else (if b < 20711691 then 535 else 536))) else (if b < 20896029 then (if b < 20838345 then 537 else (if b < 20840625 then 538 else 539)) else (if b < 21023145 then (if b < 20967375 then 540 else 541) else (if b < 21049875 then 542 else 543)))))) else (if b < 22513491 then (if b < 21795375 then (if b < 21382515 then (if b < 21291039 then (if b < 21196875 then 544 else (if b < 21200751 then 545 else 546)) else (if b < 21346875 then 547 else (if b < 21377925 then 548 else 549))) else (if b < 21603855 then (if b < 21396375 then 550 else (if b < 21559395 then 551 else 552)) else (if b < 21737625 then 553 else (if b < 21756735 then 554 else 555)))) else (if b < 22121505 then (if b < 21994875 then (if b < 21915075 then 556 else (if b < 21934341 then 557 else 558)) else (if b < 22061325 then 559 else (if b < 22095801 then 560 else 561))) else (if b < 22397067 then (if b < 22128645 then 562 else (if b < 22309287 then 563 else 564)) else (if b < 22493295 then (if b < 22433625 then 565 else 566) else (if b < 22500555 then 567 else 568))))) else (if b < 23289915 then (if b < 22891869 then (if b < 22790625 then (if b < 22650375 then 569 else (if b < 22713075 then 570 else 571)) else (if b < 22837815 then 572 else (if b < 22886955 then 573 else 574))) else (if b < 23108085 then (if b < 22933323 then 575 else (if b < 23067045 then 576 else 577)) else (if b < 23209875 then 578 else (if b < 23213925 then 579 else 580)))) else (if b < 23618595 then (if b < 23468211 then (if b < 23418945 then 581 else (if b < 23434125 then 582 else 583)) else (if b < 23503095 then 584 else (if b < 23606625 then 585 else 586))) else (if b < 23694957 then (if b < 23648625 then 587 else (if b < 23683023 then 588 else 589)) else (if b < 23869377 then (if b < 23766435 then 590 else 591) else (if b < 23892975 then 592 else 593)))))))) else (if b < 30183153 then (if b < 26921727 then (if b < 25210575 then (if b < 24724035 then (if b < 24270543 then (if b < 24081057 then (if b < 24017175 then 594 else (if b < 24052875 then 595 else 596)) else (if b < 24145485 then 597 else (if b < 24249225 then 598 else 599))) else (if b < 24627135 then (if b < 24457125 then 600 else (if b < 24495345 then 601 else 602)) else (if b < 24656775 then 603 else (if b < 24695307 then 604 else 605)))) else (if b < 24958395 then (if b < 24877125 then (if b < 24732015 then 606 else (if b < 24779625 then 607 else 608)) else (if b < 24921351 then 609 else (if b < 24933909 then 610 else 611))) else (if b < 25072875 then (if b < 25012845 then 612 else (if b < 25072047 then 613 else 614)) else (if b < 25139565 then 615 else (if b < 25162137 then 616 else 617))))) else (if b < 26152035 then (if b < 25659375 then (if b < 25315125 then (if b < 25228125 then 618 else (if b < 25270245 then 619 else 620)) else (if b < 25455375 then 621 else (if b < 25471875 then 622 else 623))) else (if b < 25773363 then (if b < 25664067 then 624 else (if b < 25741485 then 625 else 626)) else (if b < 25882857 then 627 else (if b < 25900875 then 628 else 629)))) else (if b < 26582985 then (if b < 26383875 then (if b < 26174115 then 630 else (if b < 26365521 then 631 else 632)) else (if b < 26469261 then 633 else (if b < 26528775 then 634 else 635))) else (if b < 26677539 then (if b < 26606853 then 636 else (if b < 26625375 then 637 else 638)) else (if b < 26842725 then (if b < 26768625 then 639 else 640) else (if b < 26882625 then 641 else 642)))))) else (if b < 28426125 then (if b < 27694875 then (if b < 27418875 then (if b < 27112239 then (if b < 27005979 then 643 else (if b < 27084519 then 644 else 645)) else (if b < 27187875 then 646 else (if b < 27253125 then 647 else 648))) else (if b < 27516489 then (if b < 27451515 then 649 else (if b < 27491805 then 650 else 651)) else (if b < 27524445 then 652 else (if b < 27632745 then 653 else 654)))) else (if b < 28087605 then (if b < 27972945 then (if b < 27776385 then 655 else (if b < 27912885 then 656 else 657)) else (if b < 27979875 then 658 else (if b < 28022625 then 659 else 660))) else (if b < 28243215 then (if b < 28176525 then 661 else (if b < 28193055 then 662 else 663)) else (if b < 28367625 then (if b < 28251195 then 664 else 665) else (if b < 28372575 then 666 else 667))))) else (if b < 29362905 then (if b < 28927899 then (if b < 28459431 then (if b < 28450125 then 668 else (if b < 28451115 then 669 else 670)) else (if b < 28678125 then 671 else (if b < 28683369 then 672 else 673))) else (if b < 29173683 then (if b < 28929285 then 674 else (if b < 28940625 then 675 else 676)) else (if b < 29228745 then 677 else (if b < 29354325 then 678 else 679)))) else (if b < 29737071 then (if b < 29440719 then (if b < 29404305 then 680 else (if b < 29432403 then 681 else 682)) else (if b < 29496285 then 683 else (if b < 29710395 then 684 else 685))) else (if b < 29917875 then (if b < 29847675 then 686 else (if b < 29864835 then 687 else 688)) else (if b < 29935521 then (if b < 29929095 then 689 else 690) else (if b < 29938755 then 691 else 692))))))) else (if b < 33531225 then (if b < 31972941 then (if b < 30812925 then (if b < 30432105 then (if b < 30366765 then (if b < 30218265 then 693 else (if b < 30351375 then 694 else 695)) else (if b < 30405375 then 696 else (if b < 30421755 then 697 else 698))) else (if b < 30681105 then (if b < 30459429 then 699 else (if b < 30644625 then 700 else 701)) else (if b < 30726135 then 702 else (if b < 30753723 then 703 else 704)))) else (if b < 31444875 then (if b < 30925125 then (if b < 30834375 then 705 else (if b < 30885855 then 706 else 707)) else (if b < 31177575 then 708 else (if b < 31416255 then 709 else 710))) else (if b < 31615155 then (if b < 31490613 then 711 else (if b < 31574865 then 712 else 713)) else (if b < 31798305 then (if b < 31770375 then 714 else 715) else (if b < 31933395 then 716 else 717))))) else (if b < 32605881 then (if b < 32408775 then (if b < 32243475 then (if b < 32041737 then 718 else (if b < 32057883 then 719 else 720)) else (if b < 32293863 then 721 else (if b < 32404125 then 722 else 723))) else (if b < 32531625 then (if b < 32499495 then 724 else (if b < 32519487 then 725 else 726)) else (if b < 32542125 then 727 else (if b < 32589459 then 728 else 729)))) else (if b < 33078375 then (if b < 32904333 then (if b < 32786523 then 730 else (if b < 32807775 then 731 else 732)) else (if b < 32990625 then 733 else (if b < 33067125 then 734 else 735))) else (if b < 33319065 then (if b < 33108075 then 736 else (if b < 33309375 then 737 else 738)) else (if b < 33450165 then (if b < 33378345 then 739 else 740) else (if b < 33457347 then 741 else 742)))))) else (if b < 35195391 then (if b < 34437975 then (if b < 33948915 then (if b < 33898527 then (if b < 33624045 then 743 else (if b < 33870375 then 744 else 745)) else (if b < 33910695 then 746 else (if b < 33922125 then 747 else 748))) else (if b < 34198815 then (if b < 34108425 then 749 else (if b < 34189155 then 750 else 751)) else (if b < 34239975 then 752 else (if b < 34249875 then 753 else 754)))) else (if b < 34721973 then (if b < 34519485 then (if b < 34439625 then 755 else (if b < 34477989 then 756 else 757)) else (if b < 34563375 then 758 else (if b < 34613649 then 759 else 760))) else (if b < 35017983 then (if b < 34762365 then 761 else (if b < 34793577 then 762 else 763)) else (if b < 35102025 then (if b < 35057451 then 764 else 765) else (if b < 35112285 then 766 else 767))))) else (if b < 36358875 then (if b < 35887995 then (if b < 35382165 then (if b < 35294805 then 768 else (if b < 35371875 then 769 else 770)) else (if b < 35594685 then 771 else (if b < 35712495 then 772 else 773))) else (if b < 36051015 then (if b < 35965215 then 774 else (if b < 35997507 then 775 else 776)) else (if b < 36216375 then 777 else (if b < 36345309 then 778 else 779)))) else (if b < 36729945 then (if b < 36547875 then (if b < 36423513 then 780 else (if b < 36479025 then 781 else 782)) else (if b < 36580005 then 783 else (if b < 36643761 then 784 else 785))) else (if b < 36933435 then (if b < 36775431 then 786 else (if b < 36871875 then 787 else 788)) else (if b < 37140285 then (if b < 37096125 then 789 else 790) else (if b < 37162125 then 791 else 792)))))))))) else (if b < 79123473 then (if b < 56170023 then (if b < 45930885 then (if b < 41594553 then (if b < 39470277 then (if b < 38534223 then (if b < 37579815 then (if b < 37228191 then (if b < 37194795 then 793 else (if b < 37216179 then 794 else 795)) else (if b < 37509021 then 796 else (if b < 37522485 then 797 else 798))) else (if b < 38222205 then (if b < 37741275 then 799 else (if b < 37855125 then 800 else 801)) else (if b < 38458875 then 802 else (if b < 38488527 then 803 else 804)))) else (if b < 38886939 then (if b < 38689875 then (if b < 38572065 then 805 else (if b < 38656215 then 806 else 807)) else (if b < 38806911 then 808 else (if b < 38852055 then 809 else 810))) else (if b < 39092625 then (if b < 39031575 then 811 else (if b < 39054015 then 812 else 813)) else (if b < 39365625 then 814 else (if b < 39447135 then 815 else 816))))) else (if b < 40429125 then (if b < 40028625 then (if b < 39721605 then (if b < 39610725 then 817 else (if b < 39710385 then 818 else 819)) else (if b < 39760875 then 820 else (if b < 39831561 then 821 else 822))) else (if b < 40369875 then (if b < 40216407 then 823 else (if b < 40321875 then 824 else 825)) else (if b < 40389195 then 826 else (if b < 40405365 then 827 else 828)))) else (if b < 41082795 then (if b < 40500999 then (if b < 40477125 then 829 else (if b < 40492305 then 830 else 831)) else (if b < 40847625 then 832 else (if b < 40883535 then 833 else 834))) else (if b < 41257755 then (if b < 41096055 then 835 else (if b < 41108067 then 836 else 837)) else (if b < 41460375 then (if b < 41431533 then 838 else 839) else (if b < 41545875 then 840 else 841)))))) else (if b < 43295175 then (if b < 42504345 then (if b < 41900733 then (if b < 41786745 then (if b < 41688075 then 842 else (if b < 41785065 then 843 else 844)) else (if b < 41803125 then 845 else (if b < 41839875 then 846 else 847))) else (if b < 42017625 then (if b < 41921847 then 848 else (if b < 41936895 then 849 else 850)) else (if b < 42158655 then 851 else (if b < 42181425 then 852 else 853)))) else (if b < 43016589 then (if b < 42604947 then (if b < 42513471 then 854 else (if b < 42525483 then 855 else 856)) else (if b < 42718935 then 857 else (if b < 42902475 then 858 else 859))) else (if b < 43138095 then (if b < 43109955 then 860 else (if b < 43111575 then 861 else 862)) else (if b < 43230915 then (if b < 43204005 then 863 else 864) else (if b < 43240197 then 865 else 866))))) else (if b < 44382195 then (if b < 43982757 then (if b < 43623525 then (if b < 43422885 then 867 else (if b < 43461873 then 868 else 869)) else (if b < 43840875 then 870 else (if b < 43918875 then 871 else 872))) else (if b < 44137665 then (if b < 43996953 then 873 else (if b < 44013375 then 874 else 875)) else (if b < 44261217 then 876 else (if b < 44328843 then 877 else 878)))) else (if b < 44737875 then (if b < 44669625 then (if b < 44438625 then 879 else (if b < 44517627 then 880 else 881)) else (if b < 44706753 then 882 else (if b < 44708895 then 883 else 884))) else (if b < 45372285 then (if b < 45065625 then 885 else (if b < 45140865 then 886 else 887)) else (if b < 45420375 then (if b < 45379035 then 888 else 889) else (if b < 45916065 then 890 else 891))))))) else (if b < 50852151 then (if b < 48596625 then (if b < 47073663 then (if b < 46812675 then (if b < 46268985 then (if b < 46200375 then 892 else (if b < 46206765 then 893 else 894)) else (if b < 46433625 then 895 else (if b < 46646691 then 896 else 897))) else (if b < 46960875 then (if b < 46830231 then 898 else (if b < 46943715 then 899 else 900)) else (if b < 46990125 then 901 else (if b < 47031435 then 902 else 903)))) else (if b < 47805615 then (if b < 47528481 then (if b < 47143635 then 904 else (if b < 47359875 then 905 else 906)) else (if b < 47653125 then 907 else (if b < 47751795 then 908 else 909))) else (if b < 48316905 then (if b < 47840625 then 910 else (if b < 48213165 then 911 else 912)) else (if b < 48327279 then 913 else (if b < 48388725 then 914 else 915))))) else (if b < 49693455 then (if b < 49007175 then (if b < 48759165 then (if b < 48667311 then 916 else (if b < 48683019 then 917 else 918)) else (if b < 48783735 then 919 else (if b < 48998625 then 920 else 921))) else (if b < 49412727 then (if b < 49142835 then 922 else (if b < 49157199 then 923 else 924)) else (if b < 49447125 then 925 else (if b < 49544001 then 926 else 927)))) else (if b < 50299821 then (if b < 49968765 then (if b < 49823865 then 928 else (if b < 49924875 then 929 else 930)) else (if b < 50243193 then 931 else (if b < 50292375 then 932 else 933))) else (if b < 50702925 then (if b < 50351301 then 934 else (if b < 50451555 then 935 else 936)) else (if b < 50747499 then (if b < 50717745 then 937 else 938) else (if b < 50765715 then 939 else 940)))))) else (if b < 53725815 then (if b < 52185735 then (if b < 51584715 then (if b < 51121125 then (if b < 50928075 then 941 else (if b < 51070635 then 942 else 943)) else (if b < 51167025 then 944 else (if b < 51317955 then 945 else 946))) else (if b < 51928965 then (if b < 51712395 then 947 else (if b < 51904125 then 948 else 949)) else (if b < 51962625 then 950 else (if b < 52072713 then 951 else 952)))) else (if b < 52931625 then (if b < 52611741 then (if b < 52518375 then 953 else (if b < 52564545 then 954 else 955)) else (if b < 52689945 then 956 else (if b < 52691925 then 957 else 958))) else (if b < 53259375 then (if b < 53120067 then 959 else (if b < 53222325 then 960 else 961)) else (if b < 53414361 then (if b < 53348295 then 962 else 963) else (if b < 53416125 then 964 else 965))))) else (if b < 54665625 then (if b < 54179697 then (if b < 54014625 then (if b < 53794125 then 966 else (if b < 53889759 then 967 else 968)) else (if b < 54118701 then 969 else (if b < 54140625 then 970 else 971))) else (if b < 54410433 then (if b < 54313875 then 972 else (if b < 54392877 then 973 else 974)) else (if b < 54607995 then 975 else (if b < 54644205 then 976 else 977)))) else (if b < 55455015 then (if b < 55160325 then (if b < 54729675 then 978 else (if b < 54840555 then 979 else 980)) else (if b < 55180125 then 981 else (if b < 55225989 then 982 else 983))) else (if b < 55594539 then (if b < 55463265 then 984 else (if b < 55582605 then 985 else 986)) else (if b < 55934505 then (if b < 55715205 then 987 else 988) else (if b < 56119635 then 989 else 990)))))))) else (if b < 67788435 then (if b < 62135073 then (if b < 59506083 then (if b < 57534477 then (if b < 57078945 then (if b < 56723625 then (if b < 56209125 then 991 else (if b < 56517825 then 992 else 993)) else (if b < 56834757 then 994 else (if b < 56847375 then 995 else 996))) else (if b < 57359445 then (if b < 57135375 then 997 else (if b < 57186675 then 998 else 999)) else (if b < 57489075 then 1000 else (if b < 57515913 then 1001 else 1002)))) else (if b < 58482567 then (if b < 58335795 then (if b < 57718485 then 1003 else (if b < 58038255 then 1004 else 1005)) else (if b < 58363305 then 1006 else (if b < 58397625 then 1007 else 1008))) else (if b < 58575825 then (if b < 58501443 then 1009 else (if b < 58503375 then 1010 else 1011)) else (if b < 59324475 then 1012 else (if b < 59395875 then 1013 else 1014))))) else (if b < 60792039 then (if b < 60356205 then (if b < 60044085 then (if b < 59594535 then 1015 else (if b < 59974317 then 1016 else 1017)) else (if b < 60063465 then 1018 else (if b < 60187725 then 1019 else 1020))) else (if b < 60435375 then (if b < 60393333 then 1021 else (if b < 60415875 then 1022 else 1023)) else (if b < 60485607 then 1024 else (if b < 60553779 then 1025 else 1026)))) else (if b < 61216575 then (if b < 61072935 then (if b < 60798375 then 1027 else (if b < 60889257 then 1028 else 1029)) else (if b < 61096875 then 1030 else (if b < 61108047 then 1031 else 1032))) else (if b < 61631955 then (if b < 61395165 then 1033 else (if b < 61557867 then 1034 else 1035)) else (if b < 61988355 then (if b < 61792731 then 1036 else 1037) else (if b < 62121735 then 1038 else 1039)))))) else (if b < 64579515 then (if b < 63530649 then (if b < 62902125 then (if b < 62419665 then (if b < 62152629 then 1040 else (if b < 62269935 then 1041 else 1042)) else (if b < 62444655 then 1043 else (if b < 62537475 then 1044 else 1045))) else (if b < 63183645 then (if b < 63009225 then 1046 else (if b < 63047985 then 1047 else 1048)) else (if b < 63197211 then 1049 else (if b < 63438375 then 1050 else 1051)))) else (if b < 63794115 then (if b < 63687897 then (if b < 63574875 then 1052 else (if b < 63630765 then 1053 else 1054)) else (if b < 63761985 then 1055 else (if b < 63782565 then 1056 else 1057))) else (if b < 64107615 then (if b < 63984375 then 1058 else (if b < 64075125 then 1059 else 1060)) else (if b < 64303239 then (if b < 64282491 then 1061 else 1062) else (if b < 64427025 then 1063 else 1064))))) else (if b < 65748375 then (if b < 65154285 then (if b < 64811565 then (if b < 64661625 then 1065 else (if b < 64689471 then 1066 else 1067)) else (if b < 64866285 then 1068 else (if b < 64891827 then 1069 else 1070))) else (if b < 65362869 then (if b < 65189475 then 1071 else (if b < 65286375 then 1072 else 1073)) else (if b < 65537745 then 1074 else (if b < 65662245 then 1075 else 1076)))) else (if b < 66733875 then (if b < 66383625 then (if b < 65844009 then 1077 else (if b < 66104415 then 1078 else 1079)) else (if b < 66385935 then 1080 else (if b < 66667965 then 1081 else 1082))) else (if b < 67108095 then (if b < 66852513 then 1083 else (if b < 66927861 then 1084 else 1085)) else (if b < 67498431 then (if b < 67456935 then 1086 else 1087) else (if b < 67523625 then 1088 else 1089))))))) else (if b < 73768695 then (if b < 70264425 then (if b < 69095565 then (if b < 68201595 then (if b < 67995291 then (if b < 67874625 then 1090 else (if b < 67934295 then 1091 else 1092)) else (if b < 68042625 then 1093 else (if b < 68052699 then 1094 else 1095))) else (if b < 68610045 then (if b < 68212755 then 1096 else (if b < 68590665 then 1097 else 1098)) else (if b < 68677875 then 1099 else (if b < 68799969 then 1100 else 1101)))) else (if b < 69646875 then (if b < 69225975 then (if b < 69115761 then 1102 else (if b < 69163875 then 1103 else 1104)) else (if b < 69328875 then 1105 else (if b < 69464703 then 1106 else 1107))) else (if b < 69894825 then (if b < 69791085 then 1108 else (if b < 69849549 then 1109 else 1110)) else (if b < 70253469 then (if b < 70195125 then 1111 else 1112) else (if b < 70256835 then 1113 else 1114))))) else (if b < 72006675 then (if b < 71478693 then (if b < 71004843 then (if b < 70302375 then 1115 else (if b < 70984095 then 1116 else 1117)) else (if b < 71263395 then 1118 else (if b < 71299305 then 1119 else 1120))) else (if b < 71569575 then (if b < 71486415 then 1121 else (if b < 71498889 then 1122 else 1123)) else (if b < 71845137 then 1124 else (if b < 71852625 then 1125 else 1126)))) else (if b < 72772425 then (if b < 72268875 then (if b < 72158625 then 1127 else (if b < 72177105 then 1128 else 1129)) else (if b < 72684945 then 1130 else (if b < 72700551 then 1131 else 1132))) else (if b < 73301943 then (if b < 72819495 then 1133 else (if b < 72837765 then 1134 else 1135)) else (if b < 73562775 then (if b < 73453107 then 1136 else 1137) else (if b < 73590363 then 1138 else 1139)))))) else (if b < 76366125 then (if b < 75178125 then (if b < 74511255 then (if b < 73959375 then (if b < 73841625 then 1140 else (if b < 73930395 then 1141 else 1142)) else (if b < 73972899 then 1143 else (if b < 74196045 then 1144 else 1145))) else (if b < 75008505 then (if b < 74603529 then 1146 else (if b < 74782575 then 1147 else 1148)) else (if b < 75038535 then 1149 else (if b < 75103875 then 1150 else 1151)))) else (if b < 75763545 then (if b < 75237393 then (if b < 75199995 then 1152 else (if b < 75216141 then 1153 else 1154)) else (if b < 75379395 then 1155 else (if b < 75393045 then 1156 else 1157))) else (if b < 75926565 then (if b < 75832155 then 1158 else (if b < 75859875 then 1159 else 1160)) else (if b < 76274325 then (if b < 75994737 then 1161 else 1162) else (if b < 76321245 then 1163 else 1164))))) else (if b < 77840763 then (if b < 77156625 then (if b < 76621545 then (if b < 76451193 then 1165 else (if b < 76501887 then 1166 else 1167)) else (if b < 76894083 then 1168 else (if b < 77011275 then 1169 else 1170))) else (if b < 77603955 then (if b < 77247027 then 1171 else (if b < 77600835 then 1172 else 1173)) else (if b < 77648571 then 1174 else (if b < 77815647 then 1175 else 1176)))) else (if b < 78453375 then (if b < 78089715 then (if b < 77931315 then 1177 else (if b < 78067143 then 1178 else 1179)) else (if b < 78294645 then 1180 else (if b < 78308307 then 1181 else 1182))) else (if b < 78567489 then (if b < 78456105 then 1183 else (if b < 78522345 then 1184 else 1185)) else (if b < 79005375 then (if b < 78707025 then 1186 else 1187) else (if b < 79030875 then 1188 else 1189))))))))) else (if b < 108337905 then (if b < 93224175 then (if b < 85474521 then (if b < 82675593 then (if b < 81236115 then (if b < 80359125 then (if b < 79989525 then (if b < 79676025 then 1190 else (if b < 79887951 then 1191 else 1192)) else (if b < 80253855 then 1193 else (if b < 80303223 then 1194 else 1195))) else (if b < 80647875 then (if b < 80484705 then 1196 else (if b < 80601885 then 1197 else 1198)) else (if b < 80805879 then 1199 else (if b < 81061695 then 1200 else 1201)))) else (if b < 81739125 then (if b < 81563625 then (if b < 81253557 then 1202 else (if b < 81429915 then 1203 else 1204)) else (if b < 81658395 then 1205 else (if b < 81708627 then 1206 else 1207))) else (if b < 82094649 then (if b < 81756675 then 1208 else (if b < 81934125 then 1209 else 1210)) else (if b < 82447365 then 1211 else (if b < 82528875 then 1212 else 1213))))) else (if b < 84088851 then (if b < 83136375 then (if b < 83030805 then (if b < 82822425 then 1214 else (if b < 82957875 then 1215 else 1216)) else (if b < 83039775 then 1217 else (if b < 83054265 then 1218 else 1219))) else (if b < 83671875 then (if b < 83277285 then 1220 else (if b < 83284173 then 1221 else 1222)) else (if b < 83833035 then 1223 else (if b < 84061719 then 1224 else 1225)))) else (if b < 84609525 then (if b < 84459375 then (if b < 84262815 then 1226 else (if b < 84352125 then 1227 else 1228)) else (if b < 84498687 then 1229 else (if b < 84582225 then 1230 else 1231))) else (if b < 85043673 then (if b < 84858543 then 1232 else (if b < 84880125 then 1233 else 1234)) else (if b < 85300215 then (if b < 85278375 then 1235 else 1236) else (if b < 85350375 then 1237 else 1238)))))) else (if b < 90197835 then (if b < 87181185 then (if b < 86266215 then (if b < 85715955 then (if b < 85502109 then 1239 else (if b < 85703205 then 1240 else 1241)) else (if b < 85953231 then 1242 else (if b < 86080995 then 1243 else 1244))) else (if b < 86970429 then (if b < 86309685 then 1245 else (if b < 86783697 then 1246 else 1247)) else (if b < 87099705 then 1248 else (if b < 87143595 then 1249 else 1250)))) else (if b < 88759125 then (if b < 88212915 then (if b < 87346875 then 1251 else (if b < 87686235 then 1252 else 1253)) else (if b < 88300125 then 1254 else (if b < 88328625 then 1255 else 1256))) else (if b < 88991991 then (if b < 88846875 then 1257 else (if b < 88916919 then 1258 else 1259)) else (if b < 89083071 then (if b < 89023935 then 1260 else 1261) else (if b < 89750661 then 1262 else 1263))))) else (if b < 91713765 then (if b < 90767061 then (if b < 90339975 then (if b < 90250875 then 1264 else (if b < 90276375 then 1265 else 1266)) else (if b < 90382149 then 1267 else (if b < 90526275 then 1268 else 1269))) else (if b < 91013325 then (if b < 90793305 then 1270 else (if b < 90812799 then 1271 else 1272)) else (if b < 91400925 then 1273 else (if b < 91670535 then 1274 else 1275)))) else (if b < 92287845 then (if b < 91933875 then (if b < 91830375 then 1276 else (if b < 91927143 then 1277 else 1278)) else (if b < 92100645 then 1279 else (if b < 92147055 then 1280 else 1281))) else (if b < 92717625 then (if b < 92546181 then 1282 else (if b < 92657565 then 1283 else 1284)) else (if b < 92917125 then (if b < 92799135 then 1285 else 1286) else (if b < 93082311 then 1287 else 1288))))))) else (if b < 100809345 then (if b < 95815125 then (if b < 94533075 then (if b < 93767625 then (if b < 93509559 then (if b < 93400125 then 1289 else (if b < 93482235 then 1290 else 1291)) else (if b < 93515625 then 1292 else (if b < 93695745 then 1293 else 1294))) else (if b < 93981657 then (if b < 93814875 then 1295 else (if b < 93951333 then 1296 else 1297)) else (if b < 94385445 then 1298 else (if b < 94502331 then 1299 else 1300)))) else (if b < 95053365 then (if b < 94903809 then (if b < 94841901 then 1301 else (if b < 94845465 then 1302 else 1303)) else (if b < 94969875 then 1304 else (if b < 95048811 then 1305 else 1306))) else (if b < 95311125 then (if b < 95108013 then 1307 else (if b < 95249385 then 1308 else 1309)) else (if b < 95497857 then 1310 else (if b < 95800185 then 1311 else 1312))))) else (if b < 98573055 then (if b < 97626375 then (if b < 96614145 then (if b < 96026931 then 1313 else (if b < 96197475 then 1314 else 1315)) else (if b < 96706467 then 1316 else (if b < 96829425 then 1317 else 1318))) else (if b < 98338455 then (if b < 98041125 then 1319 else (if b < 98127315 then 1320 else 1321)) else (if b < 98359569 then 1322 else (if b < 98370195 then 1323 else 1324)))) else (if b < 99819027 then (if b < 99377733 then (if b < 98688375 then 1325 else (if b < 99288585 then 1326 else 1327)) else (if b < 99688875 then 1328 else (if b < 99804705 then 1329 else 1330))) else (if b < 100197405 then (if b < 99833877 then 1331 else (if b < 99903375 then 1332 else 1333)) else (if b < 100312875 then (if b < 100287369 then 1334 else 1335) else (if b < 100546875 then 1336 else 1337)))))) else (if b < 104763945 then (if b < 102936015 then (if b < 101758923 then (if b < 101176425 then (if b < 100868625 then 1338 else (if b < 101015343 then 1339 else 1340)) else (if b < 101482095 then 1341 else (if b < 101732085 then 1342 else 1343))) else (if b < 102002355 then (if b < 101791767 then 1344 else (if b < 101881395 then 1345 else 1346)) else (if b < 102385305 then 1347 else (if b < 102592875 then 1348 else 1349)))) else (if b < 103469157 then (if b < 103276173 then (if b < 102987885 then 1350 else (if b < 103247001 then 1351 else 1352)) else (if b < 103318875 then 1353 else (if b < 103359375 then 1354 else 1355))) else (if b < 104315757 then (if b < 103480335 then 1356 else (if b < 103558455 then 1357 else 1358)) else (if b < 104468859 then (if b < 104388375 then 1359 else 1360) else (if b < 104480145 then 1361 else 1362))))) else (if b < 106485975 then (if b < 105436485 then (if b < 105053949 then (if b < 105011907 then 1363 else (if b < 105015375 then 1364 else 1365)) else (if b < 105279993 then 1366 else (if b < 105402465 then 1367 else 1368))) else (if b < 106068963 then (if b < 105868665 then 1369 else (if b < 106003755 then 1370 else 1371)) else (if b < 106297191 then 1372 else (if b < 106455195 then 1373 else 1374)))) else (if b < 107070795 then (if b < 106784055 then (if b < 106660125 then 1375 else (if b < 106765425 then 1376 else 1377)) else (if b < 106889625 then 1378 else (if b < 106912575 then 1379 else 1380))) else (if b < 107815785 then (if b < 107144625 then 1381 else (if b < 107270163 then 1382 else 1383)) else (if b < 108019275 then (if b < 107922375 then 1384 else 1385) else (if b < 108114237 then 1386 else 1387)))))))) else (if b < 126034125 then (if b < 115641999 then (if b < 111985335 then (if b < 109931283 then (if b < 109325601 then (if b < 108641169 then (if b < 108483375 then 1388 else (if b < 108590475 then 1389 else 1390)) else (if b < 108645537 then 1391 else (if b < 108649125 then 1392 else 1393))) else (if b < 109627815 then (if b < 109575375 then 1394 else (if b < 109612503 then 1395 else 1396)) else (if b < 109671705 then 1397 else (if b < 109907685 then 1398 else 1399)))) else (if b < 110479005 then (if b < 110189835 then (if b < 110169885 then 1400 else (if b < 110174025 then 1401 else 1402)) else (if b < 110306625 then 1403 else (if b < 110446875 then 1404 else 1405))) else (if b < 110937519 then (if b < 110643225 then 1406 else (if b < 110872125 then 1407 else 1408)) else (if b < 111069231 then 1409 else (if b < 111579039 then 1410 else 1411))))) else (if b < 113687925 then (if b < 112355397 then (if b < 112090095 then (if b < 112041765 then 1412 else (if b < 112085883 then 1413 else 1414)) else (if b < 112237125 then 1415 else (if b < 112303125 then 1416 else 1417))) else (if b < 113416605 then (if b < 112899501 then 1418 else (if b < 113203125 then 1419 else 1420)) else (if b < 113421165 then 1421 else (if b < 113486373 then 1422 else 1423)))) else (if b < 114459345 then (if b < 114189075 then (if b < 113730561 then 1424 else (if b < 113767269 then 1425 else 1426)) else (if b < 114430635 then 1427 else (if b < 114434775 then 1428 else 1429))) else (if b < 114808617 then (if b < 114604875 then 1430 else (if b < 114666615 then 1431 else 1432)) else (if b < 115376625 then (if b < 115296363 then 1433 else 1434) else (if b < 115393707 then 1435 else 1436)))))) else (if b < 120299361 then (if b < 117802755 then (if b < 116243127 then (if b < 115968645 then (if b < 115922235 then 1437 else (if b < 115951395 then 1438 else 1439)) else (if b < 116069625 then 1440 else (if b < 116184375 then 1441 else 1442))) else (if b < 117089115 then (if b < 116255685 then 1443 else (if b < 116415915 then 1444 else 1445)) else (if b < 117341055 then 1446 else (if b < 117366249 then 1447 else 1448)))) else (if b < 119381769 then (if b < 118474785 then (if b < 117967941 then 1449 else (if b < 118415115 then 1450 else 1451)) else (if b < 119208375 then 1452 else (if b < 119346885 then 1453 else 1454))) else (if b < 119749875 then (if b < 119464875 then 1455 else (if b < 119490525 then 1456 else 1457)) else (if b < 120120975 then (if b < 120002337 then 1458 else 1459) else (if b < 120137589 then 1460 else 1461))))) else (if b < 122573451 then (if b < 121712955 then (if b < 121000815 then (if b < 120405285 then 1462 else (if b < 120684105 then 1463 else 1464)) else (if b < 121352715 then 1465 else (if b < 121365825 then 1466 else 1467))) else (if b < 122104125 then (if b < 122019183 then 1468 else (if b < 122032365 then 1469 else 1470)) else (if b < 122281731 then 1471 else (if b < 122525205 then 1472 else 1473)))) else (if b < 123660075 then (if b < 123476535 then (if b < 123283875 then 1474 else (if b < 123440625 then 1475 else 1476)) else (if b < 123498081 then 1477 else (if b < 123620175 then 1478 else 1479))) else (if b < 124606755 then (if b < 124191375 then 1480 else (if b < 124339215 then 1481 else 1482)) else (if b < 124669545 then (if b < 124637625 then 1483 else 1484) else (if b < 125360235 then 1485 else 1486))))))) else (if b < 133387695 then (if b < 129955497 then (if b < 127544625 then (if b < 126475965 then (if b < 126328125 then (if b < 126052875 then 1487 else (if b < 126276969 then 1488 else 1489)) else (if b < 126386925 then 1490 else (if b < 126462303 then 1491 else 1492))) else (if b < 127110627 then (if b < 126660105 then 1493 else (if b < 126773829 then 1494 else 1495)) else (if b < 127123875 then 1496 else (if b < 127418655 then 1497 else 1498)))) else (if b < 128866815 then (if b < 128338749 then (if b < 127771371 then 1499 else (if b < 128320335 then 1500 else 1501)) else (if b < 128399271 then 1502 else (if b < 128860641 then 1503 else 1504))) else (if b < 129612015 then (if b < 129202983 then 1505 else (if b < 129414285 then 1506 else 1507)) else (if b < 129853125 then (if b < 129724875 then 1508 else 1509) else (if b < 129918789 then 1510 else 1511))))) else (if b < 131589315 then (if b < 130642875 then (if b < 130491075 then (if b < 130111905 then 1512 else (if b < 130149525 then 1513 else 1514)) else (if b < 130513845 then 1515 else (if b < 130528125 then 1516 else 1517))) else (if b < 131174043 then (if b < 130760175 then 1518 else (if b < 130864305 then 1519 else 1520)) else (if b < 131178375 then 1521 else (if b < 131484375 then 1522 else 1523)))) else (if b < 132643875 then (if b < 132096987 then (if b < 131827605 then 1524 else (if b < 131905125 then 1525 else 1526)) else (if b < 132346305 then 1527 else (if b < 132412995 then 1528 else 1529))) else (if b < 132890625 then (if b < 132707355 then 1530 else (if b < 132783651 then 1531 else 1532)) else (if b < 133034265 then (if b < 132914925 then 1533 else 1534) else (if b < 133074711 then 1535 else 1536)))))) else (if b < 137582445 then (if b < 135510375 then (if b < 135029895 then (if b < 134608635 then (if b < 134120259 then 1537 else (if b < 134452227 then 1538 else 1539)) else (if b < 134676465 then 1540 else (if b < 135015309 then 1541 else 1542))) else (if b < 135259803 then (if b < 135069363 then 1543 else (if b < 135236205 then 1544 else 1545)) else (if b < 135422595 then 1546 else (if b < 135442125 then 1547 else 1548)))) else (if b < 136667817 then (if b < 136261125 then (if b < 135561195 then 1549 else (if b < 135682911 then 1550 else 1551)) else (if b < 136374381 then 1552 else (if b < 136507875 then 1553 else 1554))) else (if b < 137293785 then (if b < 136993857 then 1555 else (if b < 136999005 then 1556 else 1557)) else (if b < 137378241 then (if b < 137299305 then 1558 else 1559) else (if b < 137473875 then 1560 else 1561))))) else (if b < 141340221 then (if b < 139616325 then (if b < 138802125 then (if b < 137673837 then 1562 else (if b < 138620295 then 1563 else 1564)) else (if b < 139004019 then 1565 else (if b < 139478625 then 1566 else 1567))) else (if b < 140276367 then (if b < 139687119 then 1568 else (if b < 140072625 then 1569 else 1570)) else (if b < 140882625 then 1571 else (if b < 141133083 then 1572 else 1573)))) else (if b < 142585443 then (if b < 141862875 then (if b < 141672645 then 1574 else (if b < 141739455 then 1575 else 1576)) else (if b < 142074933 then 1577 else (if b < 142297155 then 1578 else 1579))) else (if b < 143290875 then (if b < 142603335 then 1580 else (if b < 142633953 then 1581 else 1582)) else (if b < 144178125 then (if b < 143339427 then 1583 else 1584) else (if b < 144183039 then 1585 else 1586)))))))))))

private def rKnown := hit rAt rIx 1587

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
private theorem rh1586 : RowSpan rOK 1586 1587 :=
  rowBlock_sound rOK 1 1586 (by decide +kernel)

private theorem rAll : RowSpan rOK 0 1587 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh0 (RowSpan.join rh2 rh4)) (RowSpan.join rh6 (RowSpan.join rh8 rh10))) (RowSpan.join (RowSpan.join rh12 (RowSpan.join rh14 rh16)) (RowSpan.join rh18 (RowSpan.join rh20 rh22)))) (RowSpan.join (RowSpan.join (RowSpan.join rh24 (RowSpan.join rh26 rh28)) (RowSpan.join rh30 (RowSpan.join rh32 rh34))) (RowSpan.join (RowSpan.join rh36 (RowSpan.join rh38 rh40)) (RowSpan.join rh42 (RowSpan.join rh44 rh46))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh48 (RowSpan.join rh50 rh52)) (RowSpan.join rh54 (RowSpan.join rh56 rh58))) (RowSpan.join (RowSpan.join rh60 (RowSpan.join rh62 rh64)) (RowSpan.join rh66 (RowSpan.join rh68 rh70)))) (RowSpan.join (RowSpan.join (RowSpan.join rh72 (RowSpan.join rh74 rh76)) (RowSpan.join rh78 (RowSpan.join rh80 rh82))) (RowSpan.join (RowSpan.join rh84 (RowSpan.join rh86 rh88)) (RowSpan.join (RowSpan.join rh90 rh92) (RowSpan.join rh94 rh96)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh98 (RowSpan.join rh100 rh102)) (RowSpan.join rh104 (RowSpan.join rh106 rh108))) (RowSpan.join (RowSpan.join rh110 (RowSpan.join rh112 rh114)) (RowSpan.join rh116 (RowSpan.join rh118 rh120)))) (RowSpan.join (RowSpan.join (RowSpan.join rh122 (RowSpan.join rh124 rh126)) (RowSpan.join rh128 (RowSpan.join rh130 rh132))) (RowSpan.join (RowSpan.join rh134 (RowSpan.join rh136 rh138)) (RowSpan.join (RowSpan.join rh140 rh142) (RowSpan.join rh144 rh146))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh148 (RowSpan.join rh150 rh152)) (RowSpan.join rh154 (RowSpan.join rh156 rh158))) (RowSpan.join (RowSpan.join rh160 (RowSpan.join rh162 rh164)) (RowSpan.join rh166 (RowSpan.join rh168 rh170)))) (RowSpan.join (RowSpan.join (RowSpan.join rh172 (RowSpan.join rh174 rh176)) (RowSpan.join rh178 (RowSpan.join rh180 rh182))) (RowSpan.join (RowSpan.join rh184 (RowSpan.join rh186 rh188)) (RowSpan.join (RowSpan.join rh190 rh192) (RowSpan.join rh194 rh196))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh198 (RowSpan.join rh200 rh202)) (RowSpan.join rh204 (RowSpan.join rh206 rh208))) (RowSpan.join (RowSpan.join rh210 (RowSpan.join rh212 rh214)) (RowSpan.join rh216 (RowSpan.join rh218 rh220)))) (RowSpan.join (RowSpan.join (RowSpan.join rh222 (RowSpan.join rh224 rh226)) (RowSpan.join rh228 (RowSpan.join rh230 rh232))) (RowSpan.join (RowSpan.join rh234 (RowSpan.join rh236 rh238)) (RowSpan.join rh240 (RowSpan.join rh242 rh244))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh246 (RowSpan.join rh248 rh250)) (RowSpan.join rh252 (RowSpan.join rh254 rh256))) (RowSpan.join (RowSpan.join rh258 (RowSpan.join rh260 rh262)) (RowSpan.join rh264 (RowSpan.join rh266 rh268)))) (RowSpan.join (RowSpan.join (RowSpan.join rh270 (RowSpan.join rh272 rh274)) (RowSpan.join rh276 (RowSpan.join rh278 rh280))) (RowSpan.join (RowSpan.join rh282 (RowSpan.join rh284 rh286)) (RowSpan.join (RowSpan.join rh288 rh290) (RowSpan.join rh292 rh294)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh296 (RowSpan.join rh298 rh300)) (RowSpan.join rh302 (RowSpan.join rh304 rh306))) (RowSpan.join (RowSpan.join rh308 (RowSpan.join rh310 rh312)) (RowSpan.join rh314 (RowSpan.join rh316 rh318)))) (RowSpan.join (RowSpan.join (RowSpan.join rh320 (RowSpan.join rh322 rh324)) (RowSpan.join rh326 (RowSpan.join rh328 rh330))) (RowSpan.join (RowSpan.join rh332 (RowSpan.join rh334 rh336)) (RowSpan.join (RowSpan.join rh338 rh340) (RowSpan.join rh342 rh344))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh346 (RowSpan.join rh348 rh350)) (RowSpan.join rh352 (RowSpan.join rh354 rh356))) (RowSpan.join (RowSpan.join rh358 (RowSpan.join rh360 rh362)) (RowSpan.join rh364 (RowSpan.join rh366 rh368)))) (RowSpan.join (RowSpan.join (RowSpan.join rh370 (RowSpan.join rh372 rh374)) (RowSpan.join rh376 (RowSpan.join rh378 rh380))) (RowSpan.join (RowSpan.join rh382 (RowSpan.join rh384 rh386)) (RowSpan.join (RowSpan.join rh388 rh390) (RowSpan.join rh392 rh394)))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh396 (RowSpan.join rh398 rh400)) (RowSpan.join rh402 (RowSpan.join rh404 rh406))) (RowSpan.join (RowSpan.join rh408 (RowSpan.join rh410 rh412)) (RowSpan.join rh414 (RowSpan.join rh416 rh418)))) (RowSpan.join (RowSpan.join (RowSpan.join rh420 (RowSpan.join rh422 rh424)) (RowSpan.join rh426 (RowSpan.join rh428 rh430))) (RowSpan.join (RowSpan.join rh432 (RowSpan.join rh434 rh436)) (RowSpan.join rh438 (RowSpan.join rh440 rh442))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh444 (RowSpan.join rh446 rh448)) (RowSpan.join rh450 (RowSpan.join rh452 rh454))) (RowSpan.join (RowSpan.join rh456 (RowSpan.join rh458 rh460)) (RowSpan.join rh462 (RowSpan.join rh464 rh466)))) (RowSpan.join (RowSpan.join (RowSpan.join rh468 (RowSpan.join rh470 rh472)) (RowSpan.join rh474 (RowSpan.join rh476 rh478))) (RowSpan.join (RowSpan.join rh480 (RowSpan.join rh482 rh484)) (RowSpan.join (RowSpan.join rh486 rh488) (RowSpan.join rh490 rh492)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh494 (RowSpan.join rh496 rh498)) (RowSpan.join rh500 (RowSpan.join rh502 rh504))) (RowSpan.join (RowSpan.join rh506 (RowSpan.join rh508 rh510)) (RowSpan.join rh512 (RowSpan.join rh514 rh516)))) (RowSpan.join (RowSpan.join (RowSpan.join rh518 (RowSpan.join rh520 rh522)) (RowSpan.join rh524 (RowSpan.join rh526 rh528))) (RowSpan.join (RowSpan.join rh530 (RowSpan.join rh532 rh534)) (RowSpan.join (RowSpan.join rh536 rh538) (RowSpan.join rh540 rh542))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh544 (RowSpan.join rh546 rh548)) (RowSpan.join rh550 (RowSpan.join rh552 rh554))) (RowSpan.join (RowSpan.join rh556 (RowSpan.join rh558 rh560)) (RowSpan.join rh562 (RowSpan.join rh564 rh566)))) (RowSpan.join (RowSpan.join (RowSpan.join rh568 (RowSpan.join rh570 rh572)) (RowSpan.join rh574 (RowSpan.join rh576 rh578))) (RowSpan.join (RowSpan.join rh580 (RowSpan.join rh582 rh584)) (RowSpan.join (RowSpan.join rh586 rh588) (RowSpan.join rh590 rh592))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh594 (RowSpan.join rh596 rh598)) (RowSpan.join rh600 (RowSpan.join rh602 rh604))) (RowSpan.join (RowSpan.join rh606 (RowSpan.join rh608 rh610)) (RowSpan.join rh612 (RowSpan.join rh614 rh616)))) (RowSpan.join (RowSpan.join (RowSpan.join rh618 (RowSpan.join rh620 rh622)) (RowSpan.join rh624 (RowSpan.join rh626 rh628))) (RowSpan.join (RowSpan.join rh630 (RowSpan.join rh632 rh634)) (RowSpan.join (RowSpan.join rh636 rh638) (RowSpan.join rh640 rh642))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh644 (RowSpan.join rh646 rh648)) (RowSpan.join rh650 (RowSpan.join rh652 rh654))) (RowSpan.join (RowSpan.join rh656 (RowSpan.join rh658 rh660)) (RowSpan.join rh662 (RowSpan.join rh664 rh666)))) (RowSpan.join (RowSpan.join (RowSpan.join rh668 (RowSpan.join rh670 rh672)) (RowSpan.join rh674 (RowSpan.join rh676 rh678))) (RowSpan.join (RowSpan.join rh680 (RowSpan.join rh682 rh684)) (RowSpan.join (RowSpan.join rh686 rh688) (RowSpan.join rh690 rh692)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh694 (RowSpan.join rh696 rh698)) (RowSpan.join rh700 (RowSpan.join rh702 rh704))) (RowSpan.join (RowSpan.join rh706 (RowSpan.join rh708 rh710)) (RowSpan.join rh712 (RowSpan.join rh714 rh716)))) (RowSpan.join (RowSpan.join (RowSpan.join rh718 (RowSpan.join rh720 rh722)) (RowSpan.join rh724 (RowSpan.join rh726 rh728))) (RowSpan.join (RowSpan.join rh730 (RowSpan.join rh732 rh734)) (RowSpan.join (RowSpan.join rh736 rh738) (RowSpan.join rh740 rh742))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh744 (RowSpan.join rh746 rh748)) (RowSpan.join rh750 (RowSpan.join rh752 rh754))) (RowSpan.join (RowSpan.join rh756 (RowSpan.join rh758 rh760)) (RowSpan.join rh762 (RowSpan.join rh764 rh766)))) (RowSpan.join (RowSpan.join (RowSpan.join rh768 (RowSpan.join rh770 rh772)) (RowSpan.join rh774 (RowSpan.join rh776 rh778))) (RowSpan.join (RowSpan.join rh780 (RowSpan.join rh782 rh784)) (RowSpan.join (RowSpan.join rh786 rh788) (RowSpan.join rh790 rh792))))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh794 (RowSpan.join rh796 rh798)) (RowSpan.join rh800 (RowSpan.join rh802 rh804))) (RowSpan.join (RowSpan.join rh806 (RowSpan.join rh808 rh810)) (RowSpan.join rh812 (RowSpan.join rh814 rh816)))) (RowSpan.join (RowSpan.join (RowSpan.join rh818 (RowSpan.join rh820 rh822)) (RowSpan.join rh824 (RowSpan.join rh826 rh828))) (RowSpan.join (RowSpan.join rh830 (RowSpan.join rh832 rh834)) (RowSpan.join rh836 (RowSpan.join rh838 rh840))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh842 (RowSpan.join rh844 rh846)) (RowSpan.join rh848 (RowSpan.join rh850 rh852))) (RowSpan.join (RowSpan.join rh854 (RowSpan.join rh856 rh858)) (RowSpan.join rh860 (RowSpan.join rh862 rh864)))) (RowSpan.join (RowSpan.join (RowSpan.join rh866 (RowSpan.join rh868 rh870)) (RowSpan.join rh872 (RowSpan.join rh874 rh876))) (RowSpan.join (RowSpan.join rh878 (RowSpan.join rh880 rh882)) (RowSpan.join (RowSpan.join rh884 rh886) (RowSpan.join rh888 rh890)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh892 (RowSpan.join rh894 rh896)) (RowSpan.join rh898 (RowSpan.join rh900 rh902))) (RowSpan.join (RowSpan.join rh904 (RowSpan.join rh906 rh908)) (RowSpan.join rh910 (RowSpan.join rh912 rh914)))) (RowSpan.join (RowSpan.join (RowSpan.join rh916 (RowSpan.join rh918 rh920)) (RowSpan.join rh922 (RowSpan.join rh924 rh926))) (RowSpan.join (RowSpan.join rh928 (RowSpan.join rh930 rh932)) (RowSpan.join (RowSpan.join rh934 rh936) (RowSpan.join rh938 rh940))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh942 (RowSpan.join rh944 rh946)) (RowSpan.join rh948 (RowSpan.join rh950 rh952))) (RowSpan.join (RowSpan.join rh954 (RowSpan.join rh956 rh958)) (RowSpan.join rh960 (RowSpan.join rh962 rh964)))) (RowSpan.join (RowSpan.join (RowSpan.join rh966 (RowSpan.join rh968 rh970)) (RowSpan.join rh972 (RowSpan.join rh974 rh976))) (RowSpan.join (RowSpan.join rh978 (RowSpan.join rh980 rh982)) (RowSpan.join (RowSpan.join rh984 rh986) (RowSpan.join rh988 rh990))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh992 (RowSpan.join rh994 rh996)) (RowSpan.join rh998 (RowSpan.join rh1000 rh1002))) (RowSpan.join (RowSpan.join rh1004 (RowSpan.join rh1006 rh1008)) (RowSpan.join rh1010 (RowSpan.join rh1012 rh1014)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1016 (RowSpan.join rh1018 rh1020)) (RowSpan.join rh1022 (RowSpan.join rh1024 rh1026))) (RowSpan.join (RowSpan.join rh1028 (RowSpan.join rh1030 rh1032)) (RowSpan.join rh1034 (RowSpan.join rh1036 rh1038))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1040 (RowSpan.join rh1042 rh1044)) (RowSpan.join rh1046 (RowSpan.join rh1048 rh1050))) (RowSpan.join (RowSpan.join rh1052 (RowSpan.join rh1054 rh1056)) (RowSpan.join rh1058 (RowSpan.join rh1060 rh1062)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1064 (RowSpan.join rh1066 rh1068)) (RowSpan.join rh1070 (RowSpan.join rh1072 rh1074))) (RowSpan.join (RowSpan.join rh1076 (RowSpan.join rh1078 rh1080)) (RowSpan.join (RowSpan.join rh1082 rh1084) (RowSpan.join rh1086 rh1088)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1090 (RowSpan.join rh1092 rh1094)) (RowSpan.join rh1096 (RowSpan.join rh1098 rh1100))) (RowSpan.join (RowSpan.join rh1102 (RowSpan.join rh1104 rh1106)) (RowSpan.join rh1108 (RowSpan.join rh1110 rh1112)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1114 (RowSpan.join rh1116 rh1118)) (RowSpan.join rh1120 (RowSpan.join rh1122 rh1124))) (RowSpan.join (RowSpan.join rh1126 (RowSpan.join rh1128 rh1130)) (RowSpan.join (RowSpan.join rh1132 rh1134) (RowSpan.join rh1136 rh1138))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1140 (RowSpan.join rh1142 rh1144)) (RowSpan.join rh1146 (RowSpan.join rh1148 rh1150))) (RowSpan.join (RowSpan.join rh1152 (RowSpan.join rh1154 rh1156)) (RowSpan.join rh1158 (RowSpan.join rh1160 rh1162)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1164 (RowSpan.join rh1166 rh1168)) (RowSpan.join rh1170 (RowSpan.join rh1172 rh1174))) (RowSpan.join (RowSpan.join rh1176 (RowSpan.join rh1178 rh1180)) (RowSpan.join (RowSpan.join rh1182 rh1184) (RowSpan.join rh1186 rh1188)))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1190 (RowSpan.join rh1192 rh1194)) (RowSpan.join rh1196 (RowSpan.join rh1198 rh1200))) (RowSpan.join (RowSpan.join rh1202 (RowSpan.join rh1204 rh1206)) (RowSpan.join rh1208 (RowSpan.join rh1210 rh1212)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1214 (RowSpan.join rh1216 rh1218)) (RowSpan.join rh1220 (RowSpan.join rh1222 rh1224))) (RowSpan.join (RowSpan.join rh1226 (RowSpan.join rh1228 rh1230)) (RowSpan.join rh1232 (RowSpan.join rh1234 rh1236))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1238 (RowSpan.join rh1240 rh1242)) (RowSpan.join rh1244 (RowSpan.join rh1246 rh1248))) (RowSpan.join (RowSpan.join rh1250 (RowSpan.join rh1252 rh1254)) (RowSpan.join rh1256 (RowSpan.join rh1258 rh1260)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1262 (RowSpan.join rh1264 rh1266)) (RowSpan.join rh1268 (RowSpan.join rh1270 rh1272))) (RowSpan.join (RowSpan.join rh1274 (RowSpan.join rh1276 rh1278)) (RowSpan.join (RowSpan.join rh1280 rh1282) (RowSpan.join rh1284 rh1286)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1288 (RowSpan.join rh1290 rh1292)) (RowSpan.join rh1294 (RowSpan.join rh1296 rh1298))) (RowSpan.join (RowSpan.join rh1300 (RowSpan.join rh1302 rh1304)) (RowSpan.join rh1306 (RowSpan.join rh1308 rh1310)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1312 (RowSpan.join rh1314 rh1316)) (RowSpan.join rh1318 (RowSpan.join rh1320 rh1322))) (RowSpan.join (RowSpan.join rh1324 (RowSpan.join rh1326 rh1328)) (RowSpan.join (RowSpan.join rh1330 rh1332) (RowSpan.join rh1334 rh1336))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1338 (RowSpan.join rh1340 rh1342)) (RowSpan.join rh1344 (RowSpan.join rh1346 rh1348))) (RowSpan.join (RowSpan.join rh1350 (RowSpan.join rh1352 rh1354)) (RowSpan.join rh1356 (RowSpan.join rh1358 rh1360)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1362 (RowSpan.join rh1364 rh1366)) (RowSpan.join rh1368 (RowSpan.join rh1370 rh1372))) (RowSpan.join (RowSpan.join rh1374 (RowSpan.join rh1376 rh1378)) (RowSpan.join (RowSpan.join rh1380 rh1382) (RowSpan.join rh1384 rh1386))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1388 (RowSpan.join rh1390 rh1392)) (RowSpan.join rh1394 (RowSpan.join rh1396 rh1398))) (RowSpan.join (RowSpan.join rh1400 (RowSpan.join rh1402 rh1404)) (RowSpan.join rh1406 (RowSpan.join rh1408 rh1410)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1412 (RowSpan.join rh1414 rh1416)) (RowSpan.join rh1418 (RowSpan.join rh1420 rh1422))) (RowSpan.join (RowSpan.join rh1424 (RowSpan.join rh1426 rh1428)) (RowSpan.join (RowSpan.join rh1430 rh1432) (RowSpan.join rh1434 rh1436))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1438 (RowSpan.join rh1440 rh1442)) (RowSpan.join rh1444 (RowSpan.join rh1446 rh1448))) (RowSpan.join (RowSpan.join rh1450 (RowSpan.join rh1452 rh1454)) (RowSpan.join rh1456 (RowSpan.join rh1458 rh1460)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1462 (RowSpan.join rh1464 rh1466)) (RowSpan.join rh1468 (RowSpan.join rh1470 rh1472))) (RowSpan.join (RowSpan.join rh1474 (RowSpan.join rh1476 rh1478)) (RowSpan.join (RowSpan.join rh1480 rh1482) (RowSpan.join rh1484 rh1486)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1488 (RowSpan.join rh1490 rh1492)) (RowSpan.join rh1494 (RowSpan.join rh1496 rh1498))) (RowSpan.join (RowSpan.join rh1500 (RowSpan.join rh1502 rh1504)) (RowSpan.join rh1506 (RowSpan.join rh1508 rh1510)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1512 (RowSpan.join rh1514 rh1516)) (RowSpan.join rh1518 (RowSpan.join rh1520 rh1522))) (RowSpan.join (RowSpan.join rh1524 (RowSpan.join rh1526 rh1528)) (RowSpan.join (RowSpan.join rh1530 rh1532) (RowSpan.join rh1534 rh1536))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh1538 (RowSpan.join rh1540 rh1542)) (RowSpan.join rh1544 (RowSpan.join rh1546 rh1548))) (RowSpan.join (RowSpan.join rh1550 (RowSpan.join rh1552 rh1554)) (RowSpan.join rh1556 (RowSpan.join rh1558 rh1560)))) (RowSpan.join (RowSpan.join (RowSpan.join rh1562 (RowSpan.join rh1564 rh1566)) (RowSpan.join rh1568 (RowSpan.join rh1570 rh1572))) (RowSpan.join (RowSpan.join rh1574 (RowSpan.join rh1576 rh1578)) (RowSpan.join (RowSpan.join rh1580 rh1582) (RowSpan.join rh1584 rh1586))))))))))

private theorem rSound : ∀ d t l b, rKnown d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ rAt rIx 1587 rAll

private def root (d t b : ℕ) := rKnown d t 29 b

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : sweep 4991679 144247125 root primes 12 384 1=true := by decide +kernel

def finish := lower_bound 4991679 144247125 root (fun d t b => rSound d t 29 b) covered

end A340230.PairedLeaf

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeaf.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
