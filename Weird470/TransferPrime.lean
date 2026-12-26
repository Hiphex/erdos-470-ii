module

public import Weird470.TransferBounds

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


variable {D P : ℕ} {u v : ℕ → ℝ}

/-- We also keep the hypothesis X/C > z explicit so that all supporting
primes pass the preliminary sieve. -/
structure Located (X z K : ℕ) (C : ℝ) : Prop where
  pos : 1 ≤ C
  hx : 1 < (X:ℝ)
  lower : C*↑z < (X:ℝ)
  zlarge : 1 ≤ log ((z:ℝ)+1)
  hz : 2 ≤ z
  upper : X^2 < (z+1)^K

lemma Located.above (s : Located X z K C) (h : Envelope X C F G)
    {n : ℕ} (hf : F n ≠ 0) : z < n := by
  have ha := s.lower.trans_le (h.where hf).1
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left ha (zero_le_one.trans s.pos))

lemma Located.prime (s : Located X z K C) (h : Envelope X C F G)
    {n : ℕ} (hf : F n ≠ 0) (hs : n ∈ sample X) (hp : n.Prime) :
    expansion z K n = 1 := by
  have h₁ := s.above h hf
  have hr : Rough z n := by
    intro p hpp hle hd
    have he := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hd
    omega
  rw [formula ((mem_Ioc.mp hs).2.trans_lt s.upper) hp.one_lt,
    ArithmeticFunction.vonMangoldt_apply_prime hp,show rho z n = 1 from ite_eq_left hr,one_mul,
    div_self (log_pos (by exact_mod_cast hp.one_lt)).ne']

lemma Located.pow_bound (s : Located X z K C) (h : Envelope X C F G)
    {n : ℕ} (hs : n ∈ sample X) :
    ‖(expansion z K n:ℂ) * F n‖ ≤ ArithmeticFunction.vonMangoldt n *
       (C/(X:ℝ)^(0.65:ℝ)) := by
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hc := s.pos
  by_cases hf : F n = 0
  · rw [hf,mul_zero,norm_zero]
    positivity
  have h₁ := s.above h hf
  have hl : 1 ≤ log (n:ℝ) := s.zlarge.trans
    (log_le_log (by positivity) (show (z:ℝ)+1 ≤ n by exact_mod_cast h₁))
  have hn : 1 < n := (by have := s.hz; omega)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,formula ((mem_Ioc.mp hs).2.trans_lt s.upper) hn]
  refine mul_le_mul ?_ ((h.cover n).trans (h.size n)) (norm_nonneg _) hΛ
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (rho_nonneg _ _) hΛ) (zero_le_one.trans hl))]
  exact (div_le_self (mul_nonneg (rho_nonneg _ _) hΛ) hl).trans
    (mul_le_of_le_one_left hΛ (rho_le_one _ _))

def primeTail (X : ℕ) (C : ℝ) :=
  2 * √(C*X) * log (C*X) * (C/(X:ℝ)^(0.65:ℝ))

lemma Located.tail (s : Located X z K C) (h : Envelope X C F G) :
    ‖(∑ n ∈ sample X, (expansion z K n:ℂ) * F n) -
      ∑ n ∈ sample X with n.Prime, F n‖ ≤ primeTail X C := by
  let S := (sample X).filter fun n => ¬n.Prime
  let U := S.filter fun n => F n ≠ 0
  have hp : (∑ n ∈ sample X with n.Prime, (expansion z K n:ℂ) * F n) =
      ∑ n ∈ sample X with n.Prime, F n := by
    refine sum_congr rfl ?_
    intro n hn
    by_cases hf : F n = 0
    · simp [hf]
    rw [s.prime h hf (mem_filter.mp hn).1 (mem_filter.mp hn).2]
    simp
  have he : (∑ n ∈ U, (expansion z K n:ℂ) * F n) = ∑ n ∈ S, (expansion z K n:ℂ) * F n := by
    apply sum_subset (filter_subset _ _)
    intro n hn he
    have hf : F n = 0 := by exact not_ne_iff.mp (fun hh => he (mem_filter.mpr ⟨hn,hh⟩))
    rw [hf,mul_zero]
  have hh := sum_filter_add_sum_filter_not (sample X) Nat.Prime (fun n => (expansion z K n:ℂ)*F n)
  rw [hp] at hh
  rw [← hh,add_sub_cancel_left,← he]
  have ht : U ⊆ (Ioc 0 ⌊C*X⌋₊).filter (fun n => ¬n.Prime) := by
    intro n hn
    obtain ⟨hs,hf⟩ := mem_filter.mp hn
    obtain ⟨hm,hp⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,Nat.le_floor (h.where hf).2⟩,hp⟩
  have hc := s.pos
  have hX : 1 ≤ C*X := one_le_mul_of_one_le_of_one_le hc s.hx.le
  have ht' := Chebyshev.psi_sub_theta_le hX
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at ht'
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=U) (fun n hn =>
    s.pow_bound h (mem_filter.mp (mem_filter.mp hn).1).1)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ht')
    (by positivity)

def combined (X z M K : ℕ) (F : ℕ → ℂ) :=
  (log (X:ℝ):ℂ) * ∑ j ∈ range K, (coeff j:ℂ) * multilinear z M (j+1) F

lemma coeff_norm (k : ℕ) : ‖(coeff k:ℂ)‖ = 1/((k:ℝ)+1) := by
  rw [Complex.norm_real,Real.norm_eq_abs,coeff,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (by positivity)]

lemma Located.tail_estimate (s : Located X z K C) (h : Envelope X C F G) (hc : C ≤ X) :
    ‖against X F - combined X z (X^2) K F‖ ≤ log X * primeTail X C := by
  rw [against,combined,← expanded X z K F (fun n hn => h.zero s.hx hc hn),← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (log_pos s.hx),norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (s.tail h) (log_pos s.hx).le

lemma big_loss (s : Sizes X z K R D M P C) (r : Rule z R μ ν u v)
    (h : Envelope X C F G) :
    ‖combined X z (X^2) K F - combined X z M K F‖ ≤
      log X * K * cost X z K R D P μ ν C F := by
  rw [combined,combined,← mul_sub,← sum_sub_distrib,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (log_pos s.large),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (log_pos s.large).le
  apply (norm_sum_le _ _).trans
  have he : (K:ℝ) * cost X z K R D P μ ν C F =
      ∑ _ ∈ range K, cost X z K R D P μ ν C F := by simp
  rw [he]
  refine sum_le_sum ?_
  intro k hk
  rw [← mul_sub,norm_mul,coeff_norm,one_div,inv_mul_le_iff₀ (by positivity)]
  exact long_bound s r h (mem_range.mp hk).le

theorem reduction (t : Located X z K C) (s : Sizes X z K R D M P C)
    (r : Rule z R μ ν u v) (h : Envelope X C F G) :
    ‖against X F - combined X z M K F‖ ≤
      log X * primeTail X C + log X * K * cost X z K R D P μ ν C F :=
  (norm_sub_le_norm_sub_add_norm_sub _ (combined X z (X^2) K F) _).trans
    (add_le_add (t.tail_estimate h s.Csmall) (big_loss s r h))

lemma combined_bound {E : ℝ} (hX : 1 < (X:ℝ)) (hE : ∀ k < K,
    log (X:ℝ) * ‖multilinear z M (k+1) F‖ ≤ E) :
    ‖combined X z M K F‖ ≤ K*E := by
  rw [combined,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (log_pos hX)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (log_pos hX).le).trans
  rw [mul_sum,show K*E = ∑ _ ∈ range K, E by simp]
  apply sum_le_sum
  intro k hk
  rw [norm_mul,coeff_norm]
  have hu : 1/((k:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) hu) (log_pos hX).le).trans
    (hE k (mem_range.mp hk))


end Transfer
end Erdos470.Elementary
end
