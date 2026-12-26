import LocalMulti
import Mathlib.Data.Nat.PrimeFin

/-!
# Counts for almost-perfect bases and exactly three prime factors

The variance hypothesis gives disjoint prime-pair families on every
sufficiently large almost-perfect base m. The two primes satisfy
(q-p)^3 ≤ m^2. Specializing to a single suitable power of two for
each N gives a lower bound for the count up to N.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open Abundance

variable {m X p q k N : ℕ}

def Family (m p q : ℕ) : Prop :=
    p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ 3*m < p ∧ p < 4*m ∧ 4*m-2 < q ∧ q < 5*m ∧
    (q-p)^3 ≤ m^2 ∧ PrimitiveWeird (m*p*q)

theorem Family.of_close (hm : 4 ≤ m) (hs : _root_.PrimitiveWeird.sigma m + 1 = 2*m)
    (hx : 2*_root_.PrimitiveWeird.sigma m = X) (h : Close X p q) : Family m p q := by
  obtain ⟨H,⟨hp,hq,hp2,hq2,hpx,hxq,_,ht,hu,w,b,hwin⟩,hshort,hc⟩ := h
  refine ⟨hp,hq,hp2,by omega,by omega,by omega,by omega,by omega,?_,
    (_root_.PrimitiveWeird.primitive_weird hs hx
      (Nat.prime_def.mp hp) (Nat.prime_def.mp hq) hwin).mathlib⟩
  have h₁ := Nat.pow_le_pow_left (by omega : q-p ≤ 5*H) 3
  have h₂ := Nat.mul_self_le_mul_self (by omega : X ≤ 4*m)
  linarith only [h₁,h₂,hc,Nat.zero_le (m^2)]

theorem count_bases (h : LocalVariance) :
    ∃ C : ℝ, 0 < C ∧ ∃ M, ∀ m : ℕ, M ≤ m → (∑ d ∈ m.divisors, d)+1 = 2*m →
      ∃ S : Finset (ℕ × ℕ), (m:ℝ) ≤ C * log (m:ℝ) * S.card ∧
        ∀ x ∈ S, Family m x.1 x.2 := by
  obtain ⟨C,hC,hnum⟩ := numerous h
  obtain ⟨M,hM⟩ := eventually_atTop.mp hnum
  refine ⟨C,hC,M+4,?_⟩
  intro m hm hs
  rw [← _root_.PrimitiveWeird.sigma_mathlib (show 0 < m by omega)] at hs
  let X := 2*_root_.PrimitiveWeird.sigma m
  have hx : X+2 = 4*m := by unfold X; omega
  obtain ⟨S,hS,hfam⟩ := hM X (by omega)
  refine ⟨S,?_,fun x h' => Family.of_close (by omega) hs rfl (hfam x h')⟩
  have h1 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h3 : (X:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show X ≤ m^2 by nlinarith only [hx,show 4 ≤ m by omega])
  have h4 := log_le_log h2 h3
  rw [log_pow,Nat.cast_ofNat] at h4
  have h5 : 2*(m:ℝ) ≤ X := by exact_mod_cast (show 2*m ≤ X by omega)
  have h6 : (X:ℝ) ≤ C * (2*log (m:ℝ)) * S.card := hS.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity))
      (by positivity))
  linarith only [h5,h6]

theorem count_three_support (hk : 0 < k) (h : Family (2^k) p q) :
    (2^k*p*q).primeFactors.card = 3 := by
  obtain ⟨hp,hq,hp2,hpq,_⟩ := h
  have hq2 : 2 < q := hp2.trans hpq
  rw [Nat.primeFactors_mul (by positivity) hq.ne_zero,
    Nat.primeFactors_mul (by positivity) hp.ne_zero,
    Nat.primeFactors_prime_pow hk.ne' Nat.prime_two,hp.primeFactors,hq.primeFactors]
  have h₂ : 2 ≠ p := hp2.ne
  have h₃ : 2 ≠ q := hq2.ne
  have h₄ : p ≠ q := hpq.ne
  rw [singleton_union, insert_union, singleton_union, card_insert_of_notMem,
    card_insert_of_notMem, card_singleton]
  · simp [h₄]
  · simp [h₂,h₃]

theorem Family.size (h : Family m p q) : m*p*q ≤ 25*m^3 := by
  obtain ⟨_,_,_,_,_,hp,_,hq,_⟩ := h
  calc
    _ ≤ m*(5*m)*(5*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hq.le
    _ = _ := by ring

theorem no_repetition {S : Finset (ℕ × ℕ)} (hm : 0 < m) (h : ∀ x ∈ S, Family m x.1 x.2) :
    Set.InjOn (fun x : ℕ × ℕ => m*x.1*x.2) (↑S) := by
  rintro ⟨p,q⟩ ha ⟨p',q'⟩ hb he
  obtain ⟨hp,hq,_,h₁,_⟩ := h _ ha
  obtain ⟨hp',hq',_,h₂,_⟩ := h _ hb
  change m*p*q = m*p'*q' at he
  rw [mul_assoc,mul_assoc] at he
  have he' := Nat.eq_of_mul_eq_mul_left hm he
  have hd : p ∣ p'*q' := he' ▸ dvd_mul_right _ _
  have hpq : p = p' ∨ p = q' := by
    simpa only [Nat.prime_dvd_prime_iff_eq hp hp',Nat.prime_dvd_prime_iff_eq hp hq'] using
      (hp.dvd_mul.mp hd)
  have hq'': q ∣ p'*q' := he' ▸ dvd_mul_left _ _
  have hqp : q = p' ∨ q = q' := by
    simpa only [Nat.prime_dvd_prime_iff_eq hq hp', Nat.prime_dvd_prime_iff_eq hq hq'] using
      (hq.dvd_mul.mp hq'')
  change p < q at h₁
  change p' < q' at h₂
  exact Prod.ext (by omega) (by omega)

def three (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n => PrimitiveWeird n ∧ n.primeFactors.card = 3

theorem count_in_range (hk : 0 < k) (hN : 25*(2^k)^3 ≤ N)
    {S : Finset (ℕ × ℕ)} (h : ∀ x ∈ S, Family (2^k) x.1 x.2) :
    S.card ≤ (three N).card := by
  classical
  refine card_le_card_of_injOn _ ?_ (no_repetition (by positivity) h)
  intro x hx
  have hx' := h x hx
  have hp := hx'.1.pos
  have hq := hx'.2.1.pos
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hx'.size.trans hN⟩,hx'.2.2.2.2.2.2.2.2.2,
    count_three_support hk hx'⟩
  exact Nat.succ_le_of_lt (by positivity)

theorem power_for_bound (B : ℕ) (hN : 25*8^(B+1) ≤ N) :
    ∃ k : ℕ, 0 < k ∧ B ≤ 2^k ∧ 25*(2^k)^3 ≤ N ∧ N ≤ (6*2^k)^3 := by
  let k := Nat.log 8 (N/25)
  have hl : 8^(B+1) ≤ N/25 := (Nat.le_div_iff_mul_le (by decide : 0 < 25)).mpr
    ((mul_comm _ _).trans_le hN)
  have he : B+1 ≤ k := Nat.le_log_of_pow_le (by decide) hl
  have hz : N/25 ≠ 0 := (lt_of_lt_of_le (by positivity) hl).ne'
  have ha : 8^k*25 ≤ N :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 25)).mp (Nat.pow_log_le_self 8 hz)
  have hb : N < 8^(k+1)*25 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 25)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 8) _)
  have ht : k < 2^k := Nat.lt_two_pow_self
  have hp : (2^k)^3 = 8^k := by
    rw [← pow_mul,mul_comm, pow_mul]
    rfl
  rw [pow_succ] at hb
  refine ⟨k,by omega,by omega,?_,?_⟩
  · rw [hp]
    omega
  · rw [mul_pow,hp]
    omega

theorem count_three (h : LocalVariance) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^((1:ℝ)/3) ≤ C*log (N:ℝ)*(three N).card := by
  obtain ⟨C,hC,M,hM⟩ := count_bases h
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (25*8^(M+1))] with N hN
  obtain ⟨k,hk,hlo,hhi,hr⟩ := power_for_bound M hN
  have hp : 0 < 2^k := by positivity
  have hm := _root_.PrimitiveWeird.sigma_two_pow k
  rw [_root_.PrimitiveWeird.sigma_mathlib hp] at hm
  obtain ⟨S,hS,hfam⟩ := hM (2^k) hlo hm
  have hc := count_in_range hk hhi hfam
  have hmn : 2^k ≤ N :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans ((Nat.le_mul_of_pos_left _ (by decide)).trans hhi)
  have hr' : (N:ℝ)^((1:ℝ)/3) ≤ 6*((2^k:ℕ):ℝ) := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    exact_mod_cast hr
  have hlog : log ((2^k:ℕ):ℝ) ≤ log (N:ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast hmn)
  have h0 := Real.log_nonneg (show 1 ≤ ((2^k:ℕ):ℝ) by exact_mod_cast hp)
  have hL : 0 ≤ log (N:ℝ) := h0.trans hlog
  calc
    _ ≤ 6*((2^k:ℕ):ℝ) := hr'
    _ ≤ 6*(C*log ((2^k:ℕ):ℝ)*S.card) := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 6*(C*log (N:ℝ)*(three N).card) := by gcongr
    _ = _ := by ring



/-- Count the actual products as well as the ordered prime pairs. -/
theorem count_values (h : LocalVariance) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, (∑ d ∈ m.divisors, d)+1 = 2*m →
      ∃ T : Finset ℕ, (m:ℝ) ≤ C * log (m:ℝ) * T.card ∧
        ∀ n ∈ T, PrimitiveWeird n ∧ n ≤ 25*m^3 ∧ ∃ p q, Family m p q ∧ m*p*q = n := by
  obtain ⟨C,hC,M,hM⟩ := count_bases h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with m hm hm'
  intro hs
  obtain ⟨S,hS,hfam⟩ := hM m hm hs
  refine ⟨S.image (fun x => m*x.1*x.2),?_,?_⟩
  · rwa [card_image_of_injOn (no_repetition hm' hfam)]
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have hf := hfam x hx
    exact ⟨hf.2.2.2.2.2.2.2.2.2,hf.size,_,_,hf,rfl⟩

lemma Family.gap (h : Family m p q) : (q:ℝ)-p ≤ (m:ℝ)^((2:ℝ)/3) := by
  obtain ⟨_,_,_,hpq,_,_,_,_,hgap,_⟩ := h
  rw [← Nat.cast_sub hpq.le]
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
  rw [pow_cast (by positivity)]
  norm_num
  exact_mod_cast hgap

/-- The integer cubic inequality implies every fixed logarithmic saving. -/
theorem logarithmic_gap (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ p q, Family m p q → ((q:ℝ)-p)*log (m:ℝ)^a ≤ m := by
  have hl := (isLittleO_log_rpow_rpow_atTop (a:ℝ)
    (by norm_num : (0:ℝ) < 1/3)).bound zero_lt_one
  filter_upwards [ev_pow_one,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl] with m hm h
  intro p q hF
  have hw := log_pos hm
  change ‖log (m:ℝ)^(a:ℝ)‖ ≤ 1 * ‖(m:ℝ)^((1:ℝ)/3)‖ at h
  rw [rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    one_mul] at h
  refine (mul_le_mul hF.gap h (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_add (by positivity),show (2:ℝ)/3+1/3=1 by norm_num,rpow_one]

#print axioms count_values
#print axioms logarithmic_gap

#check count_bases
#check count_three
#print axioms count_bases
#print axioms count_three

end Erdos470.Elementary.Transfer
end
