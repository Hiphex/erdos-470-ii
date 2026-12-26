import LeastSieve
import UpperSieve

/-!
# Weighted prime sums on a finite integer interval

Theorem `PrimeReduction.weighted_bound` reduces the weighted prime sum on
[X-H,X+H] to two specified finite sums and an explicit error. The proof
uses the exact sieve identity from `LeastSieve` and the interval count
from `UpperSieve`. No estimate for either analytic sum is asserted here.
-/

open Finset
open scoped ArithmeticFunction.Moebius

noncomputable section
namespace PrimeReduction

/-- The sum of the absolute values of the progression sums. -/
def typeI (X H U : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 U, |∑ n ∈ Icc (X-H) (X+H) with d ∣ n, g n|

/-- The bilinear sum with a comparison of the two least prime factors. -/
def typeII (X H U : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Icc (U+1) (X+H) with q / q.minFac ≤ U,
    (μ q : ℝ) * ∑ j ∈ Icc (U+1) (X+H) with
      q.minFac ≤ j.minFac ∧ q * j ∈ Icc (X-H) (X+H), g (q*j)

private abbrev Pair := (Σ _ : ℕ, ℕ)

/-- These terms are precisely the part where the second factor is too
small to put both variables in the bilinear range. -/
def exceptional (X H U : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc (X-H) (X+H)).sigma fun n =>
    (LeastSieve.rest n U).filter (fun q => n / q ≤ U)

private lemma small_eq {n U : ℕ} (hn : 0 < n) :
    LeastSieve.small n U = (Icc 1 U).filter (· ∣ n) := by
  ext d
  simp only [LeastSieve.small, mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hd,hn0⟩,hU⟩
    exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn0⟩), hU⟩,hd⟩
  · exact fun h => ⟨⟨h.2,hn.ne'⟩,h.1.2⟩

private lemma small_sum {X H U : ℕ} (hx : U^2 < X-H) (g : ℕ → ℝ) :
    (∑ n ∈ Icc (X-H) (X+H), ∑ d ∈ LeastSieve.small n U, (μ d : ℝ) * g n) =
    ∑ d ∈ Icc 1 U, (μ d : ℝ) * ∑ n ∈ Icc (X-H) (X+H) with d ∣ n, g n := by
  simp only [mul_sum, sum_filter]
  rw [sum_comm (s := Icc 1 U)]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hx.trans_le (mem_Icc.mp hn).1)
  rw [small_eq hn0, sum_filter]
  simp only [mul_ite, mul_zero]

private lemma large_sum (X H : ℕ) {U : ℕ} (hu : 1 ≤ U) (g : ℕ → ℝ) :
    (∑ n ∈ Icc (X-H) (X+H), ∑ q ∈ LeastSieve.rest n U with U < n / q, (μ q : ℝ) * g n)
      = typeII X H U g := by
  let F : Pair → Pair := fun t => ⟨t.2, t.1 / t.2⟩
  let B : Pair → Pair := fun t => ⟨t.1 * t.2, t.1⟩
  rw [typeII]
  simp only [mul_sum]
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ), sum_sigma' (σ := fun _ : ℕ => ℕ)]
  apply sum_bij' (fun t _ => F t) (fun t _ => B t)
  · rintro ⟨n,q⟩ ht
    simp only [mem_sigma, mem_filter, mem_Icc, LeastSieve.rest, Nat.mem_divisors] at ht
    obtain ⟨⟨hlo,hhi⟩, ⟨⟨hd,hn⟩,hb,_,hcut,hcmp⟩,hj⟩ := ht
    have hq := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hhi
    have hju := (Nat.div_le_self n q).trans hhi
    simp only [F, mem_sigma, mem_filter, mem_Icc, Nat.mul_div_cancel' hd]
    exact ⟨⟨⟨hb,hq⟩,hcut⟩,⟨hj,hju⟩,hcmp,hlo,hhi⟩
  · rintro ⟨q,j⟩ ht
    simp only [mem_sigma, mem_filter, mem_Icc] at ht
    obtain ⟨⟨⟨hq,_⟩,hcut⟩,⟨hj,_⟩,hcmp,hlo,hhi⟩ := ht
    have hqp : 0 < q := by omega
    have hjp : 0 < j := by omega
    simp only [B, mem_sigma, mem_filter, mem_Icc, LeastSieve.rest, Nat.mem_divisors,
      Nat.mul_div_cancel_left j hqp]
    exact ⟨⟨hlo,hhi⟩,⟨⟨Nat.dvd_mul_right _ _,(Nat.mul_pos hqp hjp).ne'⟩,
      hq, by omega, hcut, hcmp⟩, hj⟩
  · rintro ⟨n,q⟩ ht
    have hd : q ∣ n := Nat.dvd_of_mem_divisors
      (mem_filter.mp (mem_filter.mp (mem_sigma.mp ht).2).1).1
    simp only [B, F, Nat.mul_div_cancel' hd]
  · rintro ⟨q,j⟩ ht
    have hq : U+1 ≤ q := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp ht).1).1).1
    have hqp : 0 < q := by omega
    simp only [B, F, Nat.mul_div_cancel_left j hqp]
  · rintro ⟨n,q⟩ ht
    have hd : q ∣ n := Nat.dvd_of_mem_divisors
      (mem_filter.mp (mem_filter.mp (mem_sigma.mp ht).2).1).1
    simp only [F, Nat.mul_div_cancel' hd]

/-- An exact weighted split. No upper bounds are needed for this identity. -/
theorem weighted_identity {X H U : ℕ} (hu : 1 ≤ U) (hx : U^2 < X-H) (g : ℕ → ℝ) :
    (∑ p ∈ Icc (X-H) (X+H) with Nat.Prime p, g p) =
      (∑ d ∈ Icc 1 U, (μ d : ℝ) * ∑ n ∈ Icc (X-H) (X+H) with d ∣ n, g n) +
      typeII X H U g + ∑ t ∈ exceptional X H U, (μ t.2 : ℝ) * g t.1 := by
  rw [← small_sum hx g, ← large_sum X H hu g, exceptional, sum_sigma, sum_filter Nat.Prime,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' := hx.trans_le (mem_Icc.mp hn).1
  have h0 := congrArg (fun a : ℤ => (a : ℝ)) (LeastSieve.prime_identity hu hn')
  have hsplit := sum_filter_add_sum_filter_not (LeastSieve.rest n U)
    (fun q => U < n / q) (fun q => (μ q : ℝ) * g n)
  simp only [not_lt] at hsplit
  rw [add_assoc, hsplit, ← sum_mul, ← sum_mul, ← add_mul]
  simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_add, Int.cast_sum,
    ite_mul, one_mul, zero_mul] using congrArg (fun a : ℝ => a * g n) h0

/-! ## Bounding the exceptional set by sifted intervals -/

private def span (H p : ℕ) : ℕ := 2 * H / p + 2

private def window (X H z p : ℕ) : Finset ℕ :=
  UpperSieve.sifted ((X-H-1)/p) (span H p) z

private lemma mem_window {X H z p v : ℕ} (hx : 0 < X-H) (hp : 0 < p)
    (hv : p * v ∈ Icc (X-H) (X+H)) (hr : ∀ r : ℕ, r.Prime → r ≤ z → ¬r ∣ v) :
    v ∈ window X H z p := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hv
  refine UpperSieve.mem_sifted.mpr ⟨?_,?_,hr⟩
  · rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
    omega
  · have h1 := Nat.lt_div_mul_add (a := X-H-1) hp
    have h2 := Nat.lt_div_mul_add (a := 2*H) hp
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.mul_comm p v] at hhi
    unfold span
    rw [Nat.add_mul, Nat.add_mul]
    omega

private lemma factors {X H U L : ℕ} (hu : 1 ≤ U) (hL : U < L^2)
    (hx : L * U^2 ≤ X-H) {t : Pair} (ht : t ∈ exceptional X H U) :
    let p := t.2.minFac
    let a := t.2 / p
    let j := t.1 / t.2
    p.Prime ∧ a.Prime ∧ j.Prime ∧ L ≤ p ∧ p ≤ a ∧ p ≤ j ∧
      a ≤ U ∧ j ≤ U ∧ p * a * j = t.1 := by
  obtain ⟨hn,hq⟩ := mem_sigma.mp ht
  obtain ⟨hrest,hj⟩ := mem_filter.mp hq
  exact LeastSieve.small_remainder hu hL (hx.trans (mem_Icc.mp hn).1) hrest hj

/-- A product of two primes and a bit recording their order determine both. -/
private lemma first_prime_eq {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (he : a*b = c*d) (hbit : a ≤ b ↔ c ≤ d) : a = c := by
  have hdiv : a ∣ c*d := by rw [← he]; exact Nat.dvd_mul_right _ _
  rcases ha.dvd_mul.mp hdiv with h | h
  · exact (Nat.prime_dvd_prime_iff_eq ha hc).mp h
  · have h' := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
    rw [← h', Nat.mul_comm c a] at he
    have hbc := Nat.eq_of_mul_eq_mul_left ha.pos he
    omega

private abbrev Code := (Σ _ : ℕ, ℕ × Bool)

private def encode (t : Pair) : Code :=
  let p := t.2.minFac
  let a := t.2 / p
  let j := t.1 / t.2
  ⟨p, a * j, decide (a ≤ j)⟩

private def targets (X H U L z : ℕ) : Finset Code :=
  ((Icc L U).filter Nat.Prime).sigma fun p => window X H z p ×ˢ (univ : Finset Bool)

private lemma encode_mem {X H U L z : ℕ} (hu : 1 ≤ U) (hL : U < L^2)
    (hx : L * U^2 ≤ X-H) (hzL : z < L) {t : Pair} (ht : t ∈ exceptional X H U) :
    encode t ∈ targets X H U L z := by
  obtain ⟨hp,ha,hj,hlo,hpa,hpj,hau,_,hprod⟩ := factors hu hL hx ht
  have h0 : 0 < X-H := (Nat.mul_pos (by omega) (pow_pos hu 2)).trans_le hx
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hpa.trans hau⟩, hp⟩,
    mem_product.mpr ⟨?_, mem_univ _⟩⟩
  apply mem_window h0 hp.pos
  · change t.2.minFac * (t.2 / t.2.minFac * (t.1 / t.2)) ∈ Icc (X-H) (X+H)
    rw [← Nat.mul_assoc, hprod]
    exact (mem_sigma.mp ht).1
  · intro r hr hrl hd
    change r ∣ t.2 / t.2.minFac * (t.1 / t.2) at hd
    rcases hr.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hr ha).mp h
      omega
    · have he := (Nat.prime_dvd_prime_iff_eq hr hj).mp h
      omega

private lemma encode_inj {X H U L : ℕ} (hu : 1 ≤ U) (hL : U < L^2)
    (hx : L * U^2 ≤ X-H) : Set.InjOn encode (exceptional X H U : Set Pair) := by
  rintro ⟨n,q⟩ ht ⟨m,r⟩ hs he
  obtain ⟨_,ha,_,_,_,_,_,_,he1⟩ := factors hu hL hx ht
  obtain ⟨_,hc,hd,_,_,_,_,_,he2⟩ := factors hu hL hx hs
  have hpr : q.minFac = r.minFac := congrArg Sigma.fst he
  have hv : q / q.minFac * (n / q) = r / r.minFac * (m / r) :=
    congrArg (fun t : Code => t.2.1) he
  have hb : decide (q / q.minFac ≤ n / q) = decide (r / r.minFac ≤ m / r) :=
    congrArg (fun t : Code => t.2.2) he
  have hac := first_prime_eq ha hc hd hv (decide_eq_decide.mp hb)
  have hqr : q = r := by
    calc
      q = q.minFac * (q / q.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd q)).symm
      _ = r := by rw [hac, hpr, Nat.mul_div_cancel' (Nat.minFac_dvd r)]
  have hnm : n = m := by
    calc
      n = q.minFac * (q / q.minFac * (n / q)) := by rw [← Nat.mul_assoc]; exact he1.symm
      _ = m := by rw [hv, hpr, ← Nat.mul_assoc]; exact he2
  subst m
  subst r
  rfl

private lemma exceptional_le_targets {X H U L z : ℕ} (hu : 1 ≤ U) (hL : U < L^2)
    (hx : L * U^2 ≤ X-H) (hzL : z < L) :
    (exceptional X H U).card ≤ (targets X H U L z).card :=
  card_le_card_of_injOn encode (fun _ ht => encode_mem hu hL hx hzL ht) (encode_inj hu hL hx)



private lemma log_pos {z : ℕ} (hz : 1 ≤ z) : 0 < Real.log ((z:ℝ)+1) := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast show 0 < z by omega
  exact Real.log_pos (by linarith)

private lemma window_card (X : ℕ) {H U z p : ℕ} (hz : 1 ≤ z)
    (hH : z^4 * U ≤ H) (hp : 0 < p) (hpu : p ≤ U) :
    ((window X H z p).card:ℝ) ≤ 16 * H / Real.log ((z:ℝ)+1) * (p:ℝ)⁻¹ := by
  have h : z^4 * p ≤ H := (Nat.mul_le_mul_left _ hpu).trans hH
  have h₀ : z^4 ≤ 2*H/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have h₁ : z^4 ≤ span H p := h₀.trans (Nat.le_add_right _ _)
  have hpH : p ≤ H := (Nat.le_mul_of_pos_left p (pow_pos hz 4)).trans h
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hs : (span H p:ℝ) ≤ 4 * H / (p:ℝ) := by
    apply (le_div_iff₀ hp').mpr
    norm_cast
    unfold span
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (2*H) p
    omega
  calc
    _ ≤ 4 * (span H p:ℝ) / Real.log ((z:ℝ)+1) :=
      UpperSieve.sifted_card_le ((X-H-1)/p) hz h₁
    _ ≤ 4 * (4 * (H:ℝ) / p) / Real.log ((z:ℝ)+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (log_pos hz).le
    _ = _ := by ring

private lemma dyadic {L z : ℕ} (hz : 1 ≤ z) (hzL : z < L) (hz4 : z^4 ≤ L) :
    (∑ p ∈ Ico L (2*L) with Nat.Prime p, (p:ℝ)⁻¹) ≤ 4 / Real.log ((z:ℝ)+1) := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hzL
  have hs : ((Ico L (2*L)).filter Nat.Prime) ⊆ UpperSieve.sifted (L-1) L z := by
    intro p hp
    obtain ⟨hp',hpr⟩ := mem_filter.mp hp
    obtain ⟨hl,hh⟩ := mem_Ico.mp hp'
    refine UpperSieve.mem_sifted.mpr ⟨by omega,by omega,?_⟩
    intro r hr hrl hd
    have := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hd
    omega
  have hc : (((Ico L (2*L)).filter Nat.Prime).card:ℝ) ≤
      4 * L / Real.log ((z:ℝ)+1) :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (UpperSieve.sifted_card_le (L-1) hz hz4)
  calc
    _ ≤ ((Ico L (2*L)).filter Nat.Prime).card • (L:ℝ)⁻¹ := by
      exact sum_le_card_nsmul _ _ _ fun p hp =>
        inv_anti₀ hL (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hp).1).1)
    _ ≤ 4 * L / Real.log ((z:ℝ)+1) * (L:ℝ)⁻¹ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

private lemma dyadic_sum {L z : ℕ} (hz : 1 ≤ z) (hzL : z < L) (hz4 : z^4 ≤ L) (D : ℕ) :
    (∑ p ∈ Ico L (2^D*L) with Nat.Prime p, (p:ℝ)⁻¹) ≤
    4 * D / Real.log ((z:ℝ)+1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h₁ : L ≤ 2^D*L := Nat.le_mul_of_pos_left L (by positivity)
    have h₂ : 2^D*L ≤ 2*(2^D*L) := by omega
    have hd : Disjoint ((Ico L (2^D*L)).filter Nat.Prime)
        ((Ico (2^D*L) (2*(2^D*L))).filter Nat.Prime) := by
      refine disjoint_left.mpr fun p hp hq => ?_
      exact (mem_Ico.mp (mem_filter.mp hp).1).2.not_ge (mem_Ico.mp (mem_filter.mp hq).1).1
    rw [show 2^(D+1)*L = 2*(2^D*L) by ring, ← Ico_union_Ico_eq_Ico h₁ h₂,
      filter_union, sum_union hd]
    refine (add_le_add ih (dyadic hz (hzL.trans_le h₁) (hz4.trans h₁))).trans_eq ?_
    rw [Nat.cast_succ]
    ring

/-- A dyadic estimate for the reciprocal primes with explicit integral endpoints. -/
theorem prime_reciprocals_le {L U z D : ℕ} (hz : 1 ≤ z) (hzL : z < L)
    (hz4 : z^4 ≤ L) (hD : U < 2^D * L) :
    (∑ p ∈ Icc L U with Nat.Prime p, (p:ℝ)⁻¹) ≤ 4 * D / Real.log ((z:ℝ)+1) := by
  apply le_trans _ (dyadic_sum hz hzL hz4 D)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp',hpr⟩ := mem_filter.mp hp
    obtain ⟨hl,hh⟩ := mem_Icc.mp hp'
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hh.trans_lt hD⟩,hpr⟩
  · intros; positivity



/-- A count of exceptional ordered pairs, including those with zero Möbius
coefficient and with repeated prime factors. -/
theorem exceptional_card_le {X H U L z D : ℕ} (hu : 1 ≤ U) (hL : U < L^2)
    (hx : L * U^2 ≤ X-H) (hz : 1 ≤ z) (hzL : z < L) (hz4 : z^4 ≤ L)
    (hH : z^4 * U ≤ H) (hD : U < 2^D * L) :
    ((exceptional X H U).card : ℝ) ≤ 128 * H * D / (Real.log ((z:ℝ)+1))^2 := by
  refine (Nat.cast_le.mpr (exceptional_le_targets hu hL hx hzL)).trans ?_
  rw [targets, card_sigma, Nat.cast_sum]
  simp only [card_product, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have hl := log_pos hz
  calc
    _ ≤ 32 * H / Real.log ((z:ℝ)+1) * ∑ p ∈ Icc L U with Nat.Prime p, (p:ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',hpr⟩ := mem_filter.mp hp
      have hw := window_card X hz hH hpr.pos (mem_Icc.mp hp').2
      refine (mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ 2 by norm_num)).trans_eq ?_
      ring
    _ ≤ 32 * H / Real.log ((z:ℝ)+1) * (4 * D / Real.log ((z:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (prime_reciprocals_le hz hzL hz4 hD) (by positivity)
    _ = _ := by ring

private lemma abs_mu_mul (d : ℕ) (a : ℝ) : |(μ d : ℝ) * a| ≤ |a| := by
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg a)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

/-- Reduction to the two finite analytic bounds. The weight is only required
to be bounded on the closed interval. -/
theorem weighted_bound {X H U L z D : ℕ} {K E1 E2 : ℝ} {g : ℕ → ℝ}
    (hK : 0 ≤ K) (hg : ∀ n ∈ Icc (X-H) (X+H), |g n| ≤ K)
    (hu : 1 ≤ U) (hL : U < L^2) (hx : L * U^2 ≤ X-H)
    (hz : 1 ≤ z) (hzL : z < L) (hz4 : z^4 ≤ L)
    (hH : z^4 * U ≤ H) (hD : U < 2^D * L)
    (h1 : typeI X H U g ≤ E1) (h2 : |typeII X H U g| ≤ E2) :
    |∑ p ∈ Icc (X-H) (X+H) with Nat.Prime p, g p| ≤
    E1 + E2 + 128 * K * H * D / (Real.log ((z:ℝ)+1))^2 := by
  have hu2 : U^2 < X-H := by
    have hlt := Nat.mul_lt_mul_of_pos_right (show 1 < L by omega) (pow_pos hu 2)
    rw [one_mul] at hlt
    exact hlt.trans_le hx
  rw [weighted_identity hu hu2 g]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ h2)) ?_
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => abs_mu_mul d _).trans h1)
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ (exceptional X H U).card • K :=
        sum_le_card_nsmul _ _ _ fun t ht =>
          (abs_mu_mul _ _).trans (hg t.1 (mem_sigma.mp ht).1)
      _ ≤ 128 * H * D / (Real.log ((z:ℝ)+1))^2 * K := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (exceptional_card_le hu hL hx hz hzL hz4 hH hD) hK
      _ = _ := by ring

#print axioms weighted_identity
#print axioms prime_reciprocals_le
#print axioms exceptional_card_le
#print axioms weighted_bound

end PrimeReduction
end
