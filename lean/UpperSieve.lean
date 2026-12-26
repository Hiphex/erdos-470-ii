import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A finite upper sieve on an arbitrary interval

For integer cutoff z ≥ 1 and integer interval (x, x+T], write S for the
integers avoiding every prime up to z. Write G for the sum of the reciprocals
of the squarefree integers up to z. The main results are

* `log_le_two_G`, which gives log(z+1) ≤ 2G,
* `sifted_mul_G_sq`, which gives |S| G² ≤ TG + z⁴,
* `sifted_mul_G`, which gives |S| G ≤ T + z⁴/G,
* `sifted_card_le`, which gives |S| ≤ 4T / log(z+1) when z⁴ ≤ T.

The proof uses a finite divisor sum, Möbius inversion and counts of multiples.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section
namespace UpperSieve

/-- The squarefree harmonic sum. -/
def G (z : ℕ) : ℝ := ∑ q ∈ Icc 1 z with Squarefree q, (q : ℝ)⁻¹

/-- The sifted set consists of the integers in (x,x+T] with no prime factor ≤ z. -/
def sifted (x T z : ℕ) : Finset ℕ := by
  classical
  exact (Ioc x (x + T)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ n

theorem mem_sifted {x T z n : ℕ} :
    n ∈ sifted x T z ↔ x < n ∧ n ≤ x + T ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ n := by
  simp only [sifted, mem_filter, mem_Ioc, and_assoc]

theorem one_le_G {z : ℕ} (hz : 1 ≤ z) : 1 ≤ G z := by
  have hh : 1 ∈ (Icc 1 z).filter Squarefree := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  unfold G
  simpa using single_le_sum (f := fun q : ℕ => (q : ℝ)⁻¹)
    (fun a _ => by positivity) hh

/-- Telescoping uses 1/(k+1)² ≤ 1/k - 1/(k+1) for k ≥ 1. -/
private theorem sum_inv_sq (z : ℕ) :
    (∑ b ∈ Icc 1 z, ((b : ℝ)^2)⁻¹) ≤ 2 - (z : ℝ)⁻¹ := by
  induction z with
  | zero => norm_num
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    by_cases hk : k = 0
    · subst k
      norm_num
    have hp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hstep : (((k : ℝ) + 1)^2)⁻¹ ≤ (k : ℝ)⁻¹ - (k + 1 : ℝ)⁻¹ := by
      field_simp
      nlinarith
    linarith

/-- A positive integer is a square times a squarefree number. Its reciprocal
therefore occurs in the product of two finite harmonic sums. -/
theorem log_le_two_G (z : ℕ) : Real.log ((z : ℝ) + 1) ≤ 2 * G z := by
  let Q := (Icc 1 z).filter Squarefree
  let B := Icc 1 z
  let g : ℕ × ℕ → ℕ := fun ab => ab.2^2 * ab.1
  have hsub : Icc 1 z ⊆ (Q ×ˢ B).image g := by
    intro n hn
    obtain ⟨hn1, hnz⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have ha' : a ∣ n := by rw [← he]; exact dvd_mul_left _ _
    have hb' : b ∣ n := by rw [← he, pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact mem_image.mpr ⟨(a,b), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_of_dvd hn1 ha').trans hnz⟩, hs⟩,
        mem_Icc.mpr ⟨hb, (Nat.le_of_dvd hn1 hb').trans hnz⟩⟩, he⟩
  have hg0 : 0 ≤ G z := sum_nonneg fun i _ => by positivity
  calc
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic z
    _ ≤ ∑ n ∈ (Q ×ˢ B).image g, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ ab ∈ Q ×ˢ B, (g ab : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = G z * ∑ b ∈ B, ((b : ℝ)^2)⁻¹ := by
      simp only [sum_product, G, sum_mul_sum, g, Q, Nat.cast_mul, Nat.cast_pow, mul_inv,
        mul_comm]
    _ ≤ G z * 2 := mul_le_mul_of_nonneg_left
      ((sum_inv_sq z).trans (sub_le_self _ (by positivity))) hg0
    _ = 2 * G z := mul_comm _ _

private theorem G_eq (z : ℕ) :
    G z = ∑ q ∈ Icc 1 z, (μ q : ℝ)^2 / q := by
  rw [G, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : Squarefree q
  · have he : (μ q : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hq
    rw [if_pos hq, he, one_div]
  · simp [hq, moebius_eq_zero_of_not_squarefree hq]

private lemma filter_dvd {q z : ℕ} (hq : q ∈ Icc 1 z) :
    (Icc 1 z).filter (· ∣ q) = q.divisors := by
  obtain ⟨hpos,hz⟩ := mem_Icc.mp hq
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · rintro ⟨hd, hn⟩
    exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn⟩),
      (Nat.le_of_dvd hpos hd).trans hz⟩, hd⟩

private lemma mu_sum (m : ℕ) :
    (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := by
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  split_ifs <;> simp

/-- The Möbius inversion needed for the coefficients is just
∑_{h | d | q} μ(q/d) = 1_{h=q}. -/
private lemma mu_chain {z q : ℕ} (hq : q ∈ Icc 1 z) (h : ℕ) :
    (∑ d ∈ Icc 1 z with h ∣ d, if d ∣ q then (μ (q / d) : ℝ) else 0) =
      if h = q then 1 else 0 := by
  have hq0 : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
  have hset : ((Icc 1 z).filter fun d => h ∣ d).filter (· ∣ q) =
      q.divisors.filter (fun d => h ∣ d) := by
    rw [← filter_dvd hq]
    ext d
    simp only [mem_filter]
    exact and_right_comm
  rw [← sum_filter, hset]
  by_cases hdiv : h ∣ q
  · rw [sum_filter, ← Nat.sum_div_divisors q
      (fun d => if h ∣ d then (μ (q / d) : ℝ) else 0)]
    calc
      _ = ∑ d ∈ q.divisors, if d ∣ q / h then (μ d : ℝ) else 0 := by
        refine sum_congr rfl fun d hd => ?_
        have hdq := Nat.dvd_of_mem_divisors hd
        simp only [Nat.div_div_self hdq hq0, Nat.dvd_div_iff_mul_dvd hdq,
          Nat.dvd_div_iff_mul_dvd hdiv, Nat.mul_comm d h]
      _ = _ := by
        rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hq0 (Nat.div_dvd_of_dvd hdiv), mu_sum]
        have he : q / h = 1 ↔ h = q := by
          refine ⟨Nat.eq_of_dvd_of_div_eq_one hdiv, ?_⟩
          rintro rfl
          exact Nat.div_self (Nat.pos_of_ne_zero hq0)
        simp only [he]
  · have hne : h ≠ q := fun he => hdiv (he ▸ dvd_refl _)
    rw [if_neg hne]
    refine sum_eq_zero fun d hd => ?_
    exact (hdiv ((mem_filter.mp hd).2.trans
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))).elim

/-- The coefficient of d times the divisibility indicator in the sieve weight. -/
private def coeff (z d : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 z, (μ q : ℝ) / q * (if d ∣ q then (μ (q / d) : ℝ) else 0)

private lemma coeff_one (z : ℕ) : coeff z 1 = G z := by
  rw [coeff, G_eq]
  refine sum_congr rfl fun q _ => ?_
  rw [if_pos (one_dvd q), Nat.div_one]
  ring

private lemma sum_coeff {z h : ℕ} (hh : h ∈ Icc 1 z) :
    (∑ d ∈ Icc 1 z with h ∣ d, coeff z d) = (μ h : ℝ) / h := by
  unfold coeff
  rw [sum_comm]
  calc
    _ = ∑ q ∈ Icc 1 z, if h = q then (μ q : ℝ) / q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [← mul_sum, mu_chain hq, mul_ite, mul_one, mul_zero]
    _ = _ := sum_ite_eq_of_mem _ _ _ hh

private lemma abs_mu (m : ℕ) : |(μ m : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := m))

private lemma abs_coeff (z d : ℕ) : |(d : ℝ) * coeff z d| ≤ z := by
  unfold coeff
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have hbound : ∀ q ∈ Icc 1 z,
      |(d : ℝ) * ((μ q : ℝ) / q * (if d ∣ q then (μ (q / d) : ℝ) else 0))| ≤ 1 := by
    intro q hq
    by_cases hdiv : d ∣ q
    · have hqpos := (mem_Icc.mp hq).1
      have hqr : 0 < (q : ℝ) := by exact_mod_cast hqpos
      have hle : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hqpos hdiv
      rw [if_pos hdiv, abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
      have hmu := abs_mu q
      have hmu' := abs_mu (q / d)
      calc
        _ ≤ (q : ℝ) * (1 / (q : ℝ) * 1) := by gcongr
        _ = 1 := by field_simp
    · simp [hdiv]
  simpa [Nat.card_Icc] using sum_le_card_nsmul _ _ 1 hbound

private def A (z n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z with d ∣ n, (d : ℝ) * coeff z d

private lemma A_eq_G {x T z n : ℕ} (hz : 1 ≤ z) (hn : n ∈ sifted x T z) :
    A z n = G z := by
  have hs := (mem_sifted.mp hn).2.2
  unfold A
  rw [sum_eq_single_of_mem 1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hz⟩, one_dvd n⟩)]
  · simp [coeff_one]
  · intro d hd hne
    obtain ⟨hdz,hdn⟩ := mem_filter.mp hd
    obtain ⟨hp,hle⟩ := mem_Icc.mp hdz
    exact (hs d.minFac (Nat.minFac_prime hne) ((Nat.minFac_le hp).trans hle)
      ((Nat.minFac_dvd d).trans hdn)).elim

/-- Decompose gcd(d,e) by grouping all common divisors. -/
private lemma gcd_sum {z d e : ℕ} (hd : d ∈ Icc 1 z) :
    (d.gcd e : ℝ) = ∑ h ∈ Icc 1 z, if h ∣ d ∧ h ∣ e then (h.totient : ℝ) else 0 := by
  obtain ⟨hp,hle⟩ := mem_Icc.mp hd
  have hg : d.gcd e ∈ Icc 1 z := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left e hp, (Nat.gcd_le_left e hp).trans hle⟩
  simp only [← Nat.dvd_gcd_iff]
  rw [← sum_filter, filter_dvd hg, ← Nat.cast_sum, Nat.sum_totient]

/-- Diagonalize the main term of the second moment. -/
private lemma main_term (z : ℕ) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
      coeff z d * coeff z e * (d.gcd e : ℝ)) ≤ G z := by
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ h ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        if h ∣ d ∧ h ∣ e then coeff z d * coeff z e * (h.totient : ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [gcd_sum hd, mul_sum]
      simp only [mul_ite, mul_zero]
    _ = ∑ h ∈ Icc 1 z, (∑ d ∈ Icc 1 z with h ∣ d, coeff z d)^2 * (h.totient : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [pow_two, sum_filter, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun e _ => ?_
      by_cases hd : h ∣ d <;> by_cases he : h ∣ e <;> simp [hd,he]
    _ ≤ G z := by
      rw [G_eq]
      refine sum_le_sum fun h hh => ?_
      rw [sum_coeff hh]
      have ht : (h.totient : ℝ) ≤ h := by exact_mod_cast Nat.totient_le h
      have hp : 0 < (h : ℝ) := by exact_mod_cast (mem_Icc.mp hh).1
      calc
        _ ≤ ((μ h : ℝ) / h)^2 * h := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
        _ = _ := by field_simp

/-- The discrepancy of the count of multiples on any integer interval is at most one. -/
private lemma count_multiples (x T : ℕ) {m : ℕ} (hm : 0 < m) :
    |(∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0) - (T : ℝ) / m| ≤ 1 := by
  have pref (b : ℕ) :
      (∑ n ∈ Ioc 0 b, if m ∣ n then (1 : ℝ) else 0) = ((b / m : ℕ) : ℝ) := by
    rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  have split : (∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0) =
      (((x + T) / m : ℕ) : ℝ) - ((x / m : ℕ) : ℝ) := by
    have hd : Disjoint (Ioc 0 x) (Ioc x (x + T)) := Ioc_disjoint_Ioc.mpr (by omega)
    rw [← pref, ← pref, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) (Nat.le_add_right x T),
      sum_union hd]
    ring
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have lo (b : ℕ) : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := by
    rw [le_div_iff₀ hm']
    exact_mod_cast Nat.div_mul_le_self b m
  have hi (b : ℕ) : (b : ℝ) / m ≤ ((b / m : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hm', mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ b hm).le
  have hs : ((↑(x+T : ℕ) : ℝ) / m) = (x : ℝ) / m + (T : ℝ) / m := by
    rw [Nat.cast_add, add_div]
  rw [split, abs_le]
  constructor <;> linarith only [hs, lo x, lo (x + T), hi x, hi (x + T)]

private def term (z d n : ℕ) : ℝ :=
  if d ∣ n then (d : ℝ) * coeff z d else 0

/-- The main term for a pair of divisibility conditions follows from
d e = gcd(d,e) lcm(d,e). The two coefficients cost at most z² in the error. -/
private lemma pair_bound (x T : ℕ) {z d e : ℕ} (hd : d ∈ Icc 1 z) (he : e ∈ Icc 1 z) :
    (∑ n ∈ Ioc x (x + T), term z d n * term z e n) ≤
      T * (coeff z d * coeff z e * (d.gcd e : ℝ)) + (z : ℝ)^2 := by
  let m := d.lcm e
  let w := ((d : ℝ) * coeff z d) * ((e : ℝ) * coeff z e)
  let R := ∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0
  have hm : 0 < m := Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have count : (∑ n ∈ Ioc x (x + T), term z d n * term z e n) = w * R := by
    unfold R
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold term m w
    by_cases hd' : d ∣ n <;> by_cases he' : e ∣ n <;>
      simp [Nat.lcm_dvd_iff, hd', he']
  have main : w * ((T : ℝ) / m) = T * (coeff z d * coeff z e * (d.gcd e : ℝ)) := by
    have hde : (d : ℝ) * e = (d.gcd e : ℝ) * m := by
      exact_mod_cast (Nat.gcd_mul_lcm d e).symm
    calc
      _ = ((d : ℝ) * e) * (coeff z d * coeff z e) * ((T : ℝ) / m) := by unfold w; ring
      _ = _ := by rw [hde]; field_simp
  have err : |w * (R - (T : ℝ) / m)| ≤ (z : ℝ)^2 := by
    rw [abs_mul]
    have hw : |w| ≤ (z : ℝ)^2 := by
      unfold w
      rw [abs_mul, pow_two]
      exact mul_le_mul (abs_coeff z d) (abs_coeff z e) (abs_nonneg _) (by positivity)
    exact (mul_le_mul hw (count_multiples x T hm) (abs_nonneg _) (sq_nonneg _)).trans
      (by rw [mul_one])
  rw [mul_sub, main] at err
  rw [count]
  exact sub_le_iff_le_add'.mp (abs_le.mp err).2

private lemma second_moment (x T z : ℕ) :
    (∑ n ∈ Ioc x (x + T), A z n ^ 2) ≤ T * G z + (z : ℝ)^4 := by
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, ∑ n ∈ Ioc x (x + T),
        term z d n * term z e n := by
      simp only [A, sum_filter, pow_two, sum_mul_sum, term]
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_comm
    _ ≤ ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        ((T : ℝ) * (coeff z d * coeff z e * (d.gcd e : ℝ)) + (z : ℝ)^2) :=
      sum_le_sum fun d hd => sum_le_sum fun e he => pair_bound x T hd he
    _ = T * (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        coeff z d * coeff z e * (d.gcd e : ℝ)) + (z : ℝ)^4 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (main_term z) (by positivity)) _

/-- A finite upper sieve inequality before division by G. -/
theorem sifted_mul_G_sq (x T : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ((sifted x T z).card : ℝ) * G z ^ 2 ≤ T * G z + (z : ℝ)^4 := by
  calc
    _ = ∑ n ∈ sifted x T z, A z n ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun _ hn => by rw [A_eq_G hz hn]
    _ ≤ ∑ n ∈ Ioc x (x + T), A z n ^ 2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun n hn => mem_Ioc.mpr ⟨(mem_sifted.mp hn).1, (mem_sifted.mp hn).2.1⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ _ := second_moment x T z

/-- A version with the error term divided by the squarefree harmonic sum. -/
theorem sifted_mul_G (x T : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ((sifted x T z).card : ℝ) * G z ≤ T + (z : ℝ)^4 / G z := by
  have hp : 0 < G z := lt_of_lt_of_le zero_lt_one (one_le_G hz)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', mul_assoc, ← pow_two]
  exact sifted_mul_G_sq x T hz

/-- If T ≥ z⁴ the sifted set in (x, x+T] has size at most 4T / log(z+1). -/
theorem sifted_card_le (x : ℕ) {T z : ℕ} (hz : 1 ≤ z) (hT : z^4 ≤ T) :
    ((sifted x T z).card : ℝ) ≤ 4 * T / Real.log ((z : ℝ) + 1) := by
  have hG := one_le_G hz
  have hp : 0 < G z := lt_of_lt_of_le zero_lt_one hG
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have hl : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by linarith)
  have hT' : (z : ℝ)^4 ≤ T := by exact_mod_cast hT
  have herr : (z : ℝ)^4 / G z ≤ T := by
    rw [div_le_iff₀ hp]
    exact hT'.trans (le_mul_of_one_le_right (by positivity) hG)
  rw [le_div_iff₀ hl]
  have hlog := mul_le_mul_of_nonneg_left (log_le_two_G z)
    (Nat.cast_nonneg (α := ℝ) (sifted x T z).card)
  linarith only [sifted_mul_G x T hz, herr, hlog]

/-- The scale used in the local prime argument, with no asymptotic notation. -/
theorem sifted_at_scale (x : ℕ) {T : ℕ} {X : ℝ} (hX : 1 < X)
    (hT : X ^ (1/4 : ℝ) ≤ T) :
    ((sifted x T ⌊X ^ (1/16 : ℝ)⌋₊).card : ℝ) ≤ 64 * T / Real.log X := by
  let z := ⌊X ^ (1/16 : ℝ)⌋₊
  have hx : 0 < X := zero_lt_one.trans hX
  have hz : 1 ≤ z := Nat.floor_pos.mpr (Real.one_le_rpow hX.le (by norm_num))
  have hzT : z^4 ≤ T := by
    have hreal : (z : ℝ)^4 ≤ T := by
      calc
        _ ≤ (X ^ (1/16 : ℝ))^4 := pow_le_pow_left₀ (by positivity)
          (Nat.floor_le (Real.rpow_pos_of_pos hx _).le) 4
        _ = X ^ (1/4 : ℝ) := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
        _ ≤ _ := hT
    exact_mod_cast hreal
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx (1/16 : ℝ))
    (Nat.lt_floor_add_one (X ^ (1/16 : ℝ))).le
  rw [Real.log_rpow hx] at hlog
  have hl : 0 < Real.log ((z : ℝ) + 1) := by
    have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
    exact Real.log_pos (by linarith)
  refine (sifted_card_le x hz hzT).trans ?_
  rw [div_le_div_iff₀ hl (Real.log_pos hX)]
  change 1/16 * Real.log X ≤ Real.log ((z : ℝ) + 1) at hlog
  linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) T)]

/-- In an interval starting at or above the cutoff every prime survives. -/
theorem prime_card_at_scale {x T : ℕ} {X : ℝ} (hX : 1 < X)
    (hx : ⌊X ^ (1/16 : ℝ)⌋₊ ≤ x) (hT : X ^ (1/4 : ℝ) ≤ T) :
    (((Ioc x (x + T)).filter Nat.Prime).card : ℝ) ≤ 64 * T / Real.log X := by
  refine le_trans ?_ (sifted_at_scale x hX hT)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hmem,hprime⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hmem
  refine mem_sifted.mpr ⟨hlo,hhi,?_⟩
  intro p hp hpz hd
  have he := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd
  exact (hpz.trans hx).not_gt (he.symm ▸ hlo)

#print axioms log_le_two_G
#print axioms sifted_mul_G_sq
#print axioms sifted_mul_G
#print axioms sifted_card_le
#print axioms sifted_at_scale
#print axioms prime_card_at_scale
end UpperSieve
end
