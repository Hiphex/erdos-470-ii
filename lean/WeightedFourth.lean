import ShiftDensity

/-!
# Two Cauchy inequalities with a nonnegative divisor weight

Distribute a square root of each weight to the fourth moment. The
coefficient cost is then the mass of a short interval or of a pair
of nearby columns.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction

variable {X H M U R : ℕ} {C : ℝ} {g a b w c : ℕ → ℝ}

def wProduct (X H : ℕ) (g w : ℕ → ℝ) (m n : ℕ) :=
  Real.sqrt (w m) * Real.sqrt (w n) * productWeight X H g m n

def wMoment (X H M : ℕ) (g w : ℕ → ℝ) :=
  fourth (Ico M (2*M)) (Icc 1 (X+H)) (wProduct X H g w)

theorem wProduct_support {m n : ℕ} (h : wProduct X H g w m n ≠ 0) :
    m*n ∈ Icc (X-H) (X+H) :=
  productWeight_support (mul_ne_zero_iff.mp h).2

private def scaled (w a : ℕ → ℝ) (m : ℕ) := a m / Real.sqrt (w m)

private lemma scaled_mul (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    scaled w a m * Real.sqrt (w m) = a m := by
  rcases ((abs_nonneg _).trans (ha m)).eq_or_lt with he|he
  · have hm : a m = 0 := abs_nonpos_iff.mp ((ha _).trans_eq he.symm)
    simp [scaled,hm]
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr he).ne'

private lemma scaled_sq (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    scaled w a m ^ 2 ≤ w m := by
  have h0 := (abs_nonneg _).trans (ha m)
  rw [scaled,div_pow,Real.sq_sqrt h0]
  rcases h0.eq_or_lt with he|he
  · simp [← he]
  rw [div_le_iff₀ he,← sq]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha m) 2

private lemma row_expansion (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    (∑ m ∈ s, (∑ n ∈ t, b n * w m n)^2) =
    ∑ p ∈ t ×ˢ t, (b p.1 * b p.2) * ∑ m ∈ s, w m p.1 * w m p.2 := by
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := t ×ˢ t)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => ?_
  ring

theorem wRectangular {s t : Finset ℕ} {k : ℕ → ℕ → ℝ}
    (ha : ∀ m, |a m| ≤ w m) (hb : ∀ n, |b n| ≤ w n)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ m ∈ s, ∀ n ∈ t, ∀ v ∈ t, k m n ≠ 0 → k m v ≠ 0 → (n,v) ∈ P) :
    |∑ m ∈ s, ∑ n ∈ t, a m * b n * k m n| ^ 4 ≤
    (∑ m ∈ s, w m)^2 * (∑ p ∈ P, w p.1 * w p.2) *
      fourth s t (fun m n => Real.sqrt (w m) * Real.sqrt (w n) * k m n) := by
  let y (m n : ℕ) := Real.sqrt (w m) * Real.sqrt (w n) * k m n
  let v (p : ℕ × ℕ) := ∑ m ∈ s, y m p.1 * y m p.2
  let b₂ (p : ℕ × ℕ) := scaled w b p.1 * scaled w b p.2
  have hw (i : ℕ) : 0 ≤ w i := (abs_nonneg _).trans (ha i)
  have hb₂ (p : ℕ × ℕ) : (b₂ p)^2 ≤ w p.1 * w p.2 := by
    rw [show b₂ p = _ from rfl,mul_pow]
    exact mul_le_mul (scaled_sq hb _) (scaled_sq hb _) (sq_nonneg _) (hw _)
  have hfirst :
      (∑ m ∈ s, ∑ n ∈ t, a m * b n * k m n)^2 ≤
        (∑ m ∈ s, w m) * ∑ m ∈ s, (∑ n ∈ t, scaled w b n * y m n)^2 := by
    have he : ∑ m ∈ s, ∑ n ∈ t, a m * b n * k m n =
        ∑ m ∈ s, scaled w a m * ∑ n ∈ t, scaled w b n * y m n := by
      simp only [mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      calc
        _ = (scaled w a m * Real.sqrt (w m)) * (scaled w b n * Real.sqrt (w n)) * k m n :=
          by rw [scaled_mul ha, scaled_mul hb]
        _ = _ := by unfold y; ring
    rw [he]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right
      (sum_le_sum fun i _ => scaled_sq ha i) (sum_nonneg fun _ _ => sq_nonneg _))
  have he : (∑ m ∈ s, (∑ n ∈ t, scaled w b n * y m n)^2) =
      ∑ p ∈ (t ×ˢ t) ∩ P, b₂ p * v p := by
    rw [row_expansion]
    symm
    apply sum_subset inter_subset_left
    intro p hp h
    obtain ⟨hn,hv⟩ := mem_product.mp hp
    suffices v p = 0 by rw [this,mul_zero]
    refine sum_eq_zero fun m hm => ?_
    by_contra hne
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
    exact h (mem_inter.mpr ⟨hp,hP m hm p.1 hn p.2 hv
      (mul_ne_zero_iff.mp h₁).2 (mul_ne_zero_iff.mp h₂).2⟩)
  have hsecond : (∑ p ∈ (t ×ˢ t) ∩ P, b₂ p * v p)^2 ≤
      (∑ p ∈ P, w p.1 * w p.2) * fourth s t y := by
    refine (sum_mul_sq_le_sq_mul_sq _ b₂ v).trans ?_
    apply mul_le_mul _ _ (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => mul_nonneg (hw _) (hw _))
    · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => sq_nonneg _)).trans (sum_le_sum fun _ _ => hb₂ _)
    rw [fourth, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _)
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]
  apply (pow_le_pow_left₀ (sq_nonneg _) hfirst 2).trans
  rw [mul_pow, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)


/-- Pairs within distance d, with the first coordinate between 1 and L. -/
private def pairs (L d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 L ×ˢ Icc 1 (L+d)).filter fun p =>
    p.1 ≤ p.2 + d ∧ p.2 ≤ p.1 + d

private lemma pair_mem (hm : 1 ≤ M) (m : ℕ) (hm' : m ∈ Ico M (2*M))
    (n : ℕ) (hn : n ∈ Icc 1 (X+H)) (v : ℕ) (hv : v ∈ Icc 1 (X+H))
    (hwn : productWeight X H g m n ≠ 0) (hwv : productWeight X H g m v ≠ 0) :
    (n,v) ∈ pairs ((X+H)/M) (2*H/M) := by
  have hn' := mem_Icc.mp (productWeight_support hwn)
  have hv' := mem_Icc.mp (productWeight_support hwv)
  have hm₀ := (mem_Ico.mp hm').1
  have h₀ : ∀ u r, m*u ≤ r → u ≤ r/M := by
    intro u r h
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm]
    exact (Nat.mul_le_mul_right u hm₀).trans h
  have hn₀ := h₀ n _ hn'.2
  have hv₀ := h₀ v _ hv'.2
  have hnv := h₀ (n-v) (2*H) (by rw [Nat.mul_sub]; omega)
  have hvn := h₀ (v-n) (2*H) (by rw [Nat.mul_sub]; omega)
  simp only [pairs, mem_filter, mem_product, mem_Icc] at hn hv ⊢
  omega

private lemma pairs_mass (hc : Majorant R c C) (L d : ℕ) :
    ∑ p ∈ pairs L d, divisorSum R c p.1 * divisorSum R c p.2 ≤
      (L*C+R) * ((↑(2*d+1):ℝ)*C+R) := by
  let w := divisorSum R c
  have hw := hc.nonneg
  have he : ∑ n ∈ Icc 1 L, w n ≤ L*C + R := by
    have hs : Icc 1 L = Ioc 0 (0+L) := by ext; simp only [mem_Icc,mem_Ioc]; omega
    rw [hs]
    exact hc.interval _ _
  have hC := (sum_nonneg (s := Ioc 0 (0+(2*d+1))) (fun i _ => hw i)).trans (hc.interval 0 (2*d+1))
  apply le_trans _ (mul_le_mul_of_nonneg_right he hC)
  rw [pairs,sum_filter,sum_product,sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hfilter : ((Icc 1 (L+d)).filter fun j => n ≤ j+d ∧ j ≤ n+d) ⊆
      Ioc (n-1-d) (n-1-d + (2*d+1)) := by
    intro j hj
    simp only [mem_filter,mem_Icc,mem_Ioc] at hj ⊢
    omega
  simp only [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hfilter
    (fun _ _ _ => hw _)).trans (hc.interval _ _)) (hw _)

private lemma block_mass (hm : 1 ≤ M) (hRM : R ≤ M)
    (hRH : R*M ≤ H) (hMH : M ≤ H) (hHX : H ≤ X)
    (hC : 1 ≤ C) (hc : Majorant R c C) :
    (∑ m ∈ Ico M (2*M), divisorSum R c m)^2 *
      (∑ p ∈ pairs ((X+H)/M) (2*H/M), divisorSum R c p.1 * divisorSum R c p.2) ≤
      72 * C^4 * X * H := by
  have hcp := zero_lt_one.trans_le hC
  have h₁ : (↑((X+H)/M):ℝ)*M ≤ 2*X := by
    exact_mod_cast (Nat.div_mul_le_self (X+H) M).trans (by omega : X+H ≤ 2*X)
  have h₂ : (↑(2*(2*H/M)+1):ℝ)*M ≤ 5*H := by
    have he : (2*(2*H/M)+1)*M ≤ 5*H := by
      rw [Nat.add_mul, Nat.mul_assoc, one_mul]
      have := Nat.div_mul_le_self (2*H) M
      omega
    exact_mod_cast he
  have hrh : (R:ℝ)*M ≤ H := by exact_mod_cast hRH
  have hrm : (R:ℝ) ≤ M := by exact_mod_cast hRM
  have hhx : (H:ℝ) ≤ X := by exact_mod_cast hHX
  have hm₀ : ∑ m ∈ Ico M (2*M), divisorSum R c m ≤ 2*C*M := by
    have he : Ico M (2*M) = Ioc (M-1) (M-1+M) := by ext; simp only [mem_Ico,mem_Ioc]; omega
    rw [he]
    apply (hc.interval _ _).trans
    nlinarith only [hrm,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) M)]
  have hu : ((↑((X+H)/M):ℝ)*C+R)*M ≤ 3*C*X := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hcp.le,hrh,hhx,
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) X)]
  have hv : ((↑(2*(2*H/M)+1):ℝ)*C+R)*M ≤ 6*C*H := by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hcp.le,hrh,
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) H)]
  apply (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun i _ => hc.nonneg i) hm₀ 2)
    (pairs_mass hc _ _) (sum_nonneg (fun _ _ => mul_nonneg (hc.nonneg _) (hc.nonneg _)))
    (sq_nonneg _)).trans
  apply le_trans _ (le_of_eq (show (2*C)^2 * ((3*C*X)*(6*C*H)) = 72*C^4*X*H by ring))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv (by positivity) (by positivity)) (sq_nonneg (2*C)))

theorem wBlock_fourth (hm : 1 ≤ M) (hRM : R ≤ M)
    (hRH : R*M ≤ H) (hMH : M ≤ H) (hHX : H ≤ X)
    (hC : 1 ≤ C) (hc : Majorant R c C)
    (ha : ∀ m, |a m| ≤ divisorSum R c m) (hb : ∀ n, |b n| ≤ divisorSum R c n) :
    |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H),
       a m * b n * productWeight X H g m n| ^ 4 ≤
      72 * C^4 * X * H * wMoment X H M g (divisorSum R c) := by
  apply (wRectangular ha hb _ (pair_mem hm)).trans
  exact mul_le_mul_of_nonneg_right (block_mass hm hRM hRH hMH hHX hC hc) (fourth_nonneg _ _ _)

#print axioms wBlock_fourth
#print axioms wRectangular

end Erdos470.Elementary
end
