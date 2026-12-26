module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic.Linarith

/-!
An exact identity for detecting primes using one cut in the Möbius sum.
No prime distribution estimate is used here.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace LeastSieve

/-- Small divisors in the first sum. -/
def small (n U : ℕ) : Finset ℕ := n.divisors.filter (· ≤ U)

/-- The second sum uses the two factors q and j = n / q.
The inequality between least prime factors allows equality. -/
def rest (n U : ℕ) : Finset ℕ :=
  n.divisors.filter fun q =>
    U < q ∧ 1 < n / q ∧ q / q.minFac ≤ U ∧ q.minFac ≤ (n / q).minFac

private def flip (p d : ℕ) : ℕ :=
  if p ∣ d then if p ∣ d / p then d else d / p else p * d

private theorem flip_twice {p : ℕ} (hp : p.Prime) (d : ℕ) :
    flip p (flip p d) = d := by
  by_cases h : p ∣ d
  · by_cases h' : p ∣ d / p
    · simp [flip, h, h']
    · simp [flip, h, h', Nat.mul_div_cancel' h]
  · simp [flip, h, Nat.mul_div_cancel_left d hp.pos]

private theorem flip_moebius {p : ℕ} (hp : p.Prime) (d : ℕ) :
    μ d + μ (flip p d) = 0 := by
  have neg : ∀ m : ℕ, ¬ p ∣ m → μ (p * m) = -μ m := by
    intro m hm
    have hc := hp.coprime_iff_not_dvd.mpr hm
    rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp]
    simp
  by_cases h : p ∣ d
  · by_cases h' : p ∣ d / p
    · have hz : ¬ Squarefree d := by
        intro hsq
        have hu := hsq p ((Nat.dvd_div_iff_mul_dvd h).mp h')
        exact hp.ne_one (Nat.isUnit_iff.mp hu)
      simp [flip, h, h', moebius_eq_zero_of_not_squarefree hz]
    · have he := neg (d / p) h'
      rw [Nat.mul_div_cancel' h] at he
      simp only [flip, ite_eq_left h, ite_eq_right h']
      omega
  · simp [flip, h, neg d h]

private theorem minFac_monotone {m n : ℕ} (hm : m ≠ 1) (h : m ∣ n) :
    n.minFac ≤ m.minFac :=
  Nat.minFac_le_of_dvd (Nat.minFac_prime hm).two_le ((Nat.minFac_dvd m).trans h)

private theorem least_factor_iff {q n : ℕ} (hq : 1 < q) (hdiv : q ∣ n)
    (hj : 1 < n / q) :
    q.minFac ≤ (n / q).minFac ↔ n.minFac ∣ q := by
  have pn := Nat.minFac_prime (n := n) (by
    intro hn
    rw [hn] at hj
    exact (not_lt_of_ge (Nat.div_le_self 1 q)) hj)
  constructor
  · intro hm
    have hd : n.minFac ∣ q * (n / q) := by
      rw [Nat.mul_div_cancel' hdiv]
      exact Nat.minFac_dvd n
    rcases pn.dvd_mul.mp hd with h | h
    · exact h
    · have he : n.minFac = q.minFac :=
        le_antisymm (minFac_monotone hq.ne' hdiv)
          (hm.trans (Nat.minFac_le_of_dvd pn.two_le h))
      rw [he]
      exact Nat.minFac_dvd q
  · intro hd
    exact (Nat.minFac_le_of_dvd pn.two_le hd).trans
      (minFac_monotone hj.ne' (Nat.div_dvd_of_dvd hdiv))

private theorem union_iff {n U d : ℕ} (hU : 0 < U) (hn : U^2 < n) (hc : ¬n.Prime) :
    d ∈ small n U ∪ rest n U ↔
      d ∣ n ∧ (d ≤ U ∨ (n.minFac ∣ d ∧ d / n.minFac ≤ U)) := by
  have hn1 : 1 < n := by nlinarith
  have hn0 : n ≠ 0 := by omega
  have hp := Nat.minFac_prime hn1.ne'
  have hdvd : d ∈ n.divisors ↔ d ∣ n := Nat.mem_divisors.trans (and_iff_left hn0)
  simp only [small, rest, mem_union, mem_filter, hdvd]
  constructor
  · rintro (⟨hd,hs⟩ | ⟨hd,hl,hj,hb,hcmp⟩)
    · exact ⟨hd, Or.inl hs⟩
    · have h1 : 1 < d := by omega
      have hpdiv := (least_factor_iff h1 hd hj).mp hcmp
      have he : n.minFac = d.minFac :=
        le_antisymm (minFac_monotone h1.ne' hd) (Nat.minFac_le_of_dvd hp.two_le hpdiv)
      exact ⟨hd, Or.inr ⟨hpdiv, he.symm ▸ hb⟩⟩
  · rintro ⟨hd, hs | ⟨hpdiv,hb⟩⟩
    · exact Or.inl ⟨hd, hs⟩
    by_cases hle : d ≤ U
    · exact Or.inl ⟨hd, hle⟩
    have h1 : 1 < d := by omega
    have hlt : d < n := by
      have hu : U < n / n.minFac := by
        by_contra! h'
        have hmin := Nat.minFac_le_div (n := n) (by omega) hc
        have hh := Nat.mul_le_mul (hmin.trans h') h'
        rw [Nat.mul_div_cancel' (Nat.minFac_dvd n)] at hh
        nlinarith
      have hmul := Nat.mul_lt_mul_of_pos_left (hb.trans_lt hu) hp.pos
      rw [Nat.mul_div_cancel' hpdiv, Nat.mul_div_cancel' (Nat.minFac_dvd n)] at hmul
      exact hmul
    have hj : 1 < n / d := by
      have hpos : 0 < n / d := Nat.div_pos hlt.le (by omega)
      have hne : n / d ≠ 1 := fun h => hlt.ne (Nat.eq_of_dvd_of_div_eq_one hd h)
      omega
    have he : n.minFac = d.minFac :=
      le_antisymm (minFac_monotone h1.ne' hd) (Nat.minFac_le_of_dvd hp.two_le hpdiv)
    exact Or.inr ⟨hd, by omega, hj, by rwa [← he], (least_factor_iff h1 hd hj).mpr hpdiv⟩

/-- Exact sieve identity, valid for every positive cutoff U and n > U². -/
theorem prime_identity {n U : ℕ} (hU : 0 < U) (hn : U^2 < n) :
    (if n.Prime then (1 : ℤ) else 0) =
      (∑ d ∈ small n U, μ d) + (∑ q ∈ rest n U, μ q) := by
  have hn1 : 1 < n := by nlinarith
  have hun : U < n := by nlinarith
  have hd : Disjoint (small n U) (rest n U) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (mem_filter.mp hx).2) (mem_filter.mp hy).2.1
  rw [← sum_union hd]
  split_ifs with h
  · have he : small n U ∪ rest n U = {1} := by
      ext x
      simp only [small, rest, mem_union, mem_filter, h.divisors, mem_insert, mem_singleton]
      constructor
      · rintro (⟨hx,hl⟩ | ⟨hx,_,hj,_⟩)
        · rcases hx with he | he
          · exact he
          · omega
        · rcases hx with he | he
          · exact he
          · subst x
            simp [Nat.div_self h.pos] at hj
      · rintro rfl
        exact Or.inl ⟨Or.inl rfl, hU⟩
    simp [he]
  · symm
    have hp := Nat.minFac_prime hn1.ne'
    apply sum_involution (fun d _ => flip n.minFac d)
    · exact fun d _ => flip_moebius hp d
    · intro d _ hne he
      have ht := flip_moebius hp d
      rw [he] at ht
      omega
    · intro d hd'
      rw [union_iff hU hn h] at hd' ⊢
      obtain ⟨hdn, hcut⟩ := hd'
      by_cases hv : n.minFac ∣ d
      · by_cases hv' : n.minFac ∣ d / n.minFac
        · simp only [flip, ite_eq_left hv, ite_eq_left hv']
          exact ⟨hdn, hcut⟩
        · simp only [flip, ite_eq_left hv, ite_eq_right hv']
          refine ⟨(Nat.div_dvd_of_dvd hv).trans hdn, Or.inl ?_⟩
          exact hcut.elim (fun hl => (Nat.div_le_self d _).trans hl) And.right
      · have hle := hcut.resolve_right (fun hpair => hv hpair.1)
        have hc := hp.coprime_iff_not_dvd.mpr hv
        simp only [flip, ite_eq_right hv]
        exact ⟨hc.mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd n) hdn, Or.inr
          ⟨Nat.dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left d hp.pos]⟩⟩
    · exact fun d _ => flip_twice hp d

private theorem prime_of_large_factor {L U m : ℕ}
    (hL : U < L^2) (hm : 1 < m) (hU : m ≤ U) (hl : L ≤ m.minFac) : m.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (n := m) (by omega) hn
  have hh := Nat.mul_le_mul hl hl
  nlinarith

/-- Each remaining term outside the bilinear range is a product of three primes.
Repeated primes are allowed. The Möbius coefficient vanishes if q is a square. -/
theorem small_remainder {n U L q : ℕ} (hU : 0 < U)
    (hL : U < L^2) (hn : L * U^2 ≤ n) (hq : q ∈ rest n U)
    (hj : n / q ≤ U) :
    let p := q.minFac
    let a := q / p
    let j := n / q
    p.Prime ∧ a.Prime ∧ j.Prime ∧
    L ≤ p ∧ p ≤ a ∧ p ≤ j ∧ a ≤ U ∧ j ≤ U ∧ p * a * j = n := by
  obtain ⟨hqdiv, hbig, hj1, ha, hcmp⟩ := mem_filter.mp hq
  have hd := (Nat.mem_divisors.mp hqdiv).1
  have hp := Nat.minFac_prime (n := q) (by omega)
  have hjp : q.minFac ≤ n / q := hcmp.trans (Nat.minFac_le (by omega))
  have hpU := hjp.trans hj
  have hpa : q.minFac * (q / q.minFac) = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have ha1 : 1 < q / q.minFac := by
    by_contra! hnle
    have ht := Nat.mul_le_mul_left q.minFac hnle
    rw [hpa, Nat.mul_one] at ht
    omega
  have hprod : q.minFac * (q / q.minFac) * (n / q) = n := by
    rw [hpa, Nat.mul_div_cancel' hd]
  have hlow : L ≤ q.minFac := by
    by_contra! hsmall
    have hlt := Nat.mul_lt_mul_of_lt_of_le hsmall (Nat.mul_le_mul ha hj)
      (Nat.mul_pos hU hU)
    rw [← Nat.mul_assoc, hprod, ← pow_two] at hlt
    omega
  have hacmp := minFac_monotone ha1.ne' (Nat.div_dvd_of_dvd (Nat.minFac_dvd q))
  have hap := prime_of_large_factor hL ha1 ha (hlow.trans hacmp)
  have hjpr := prime_of_large_factor hL hj1 hj (hlow.trans hcmp)
  exact ⟨hp, hap, hjpr, hlow, hacmp.trans (Nat.minFac_le (by omega)), hjp, ha, hj, hprod⟩

end LeastSieve
