import TypeII

/-!
# A fourth-moment reduction on finite dyadic rectangles

All intervals, the product support and the two Cauchy--Schwarz bounds
are explicit. Only one factor needs a dyadic subdivision.
-/

open Finset
noncomputable section
namespace PrimeReduction

/-- A product weight with both endpoints included. -/
def productWeight (X H : ℕ) (g : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m*n ∈ Icc (X-H) (X+H) then g (m*n) else 0

/-- The fourth moment on a rectangle. This form is nonnegative. -/
def fourth (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ t, ∑ v ∈ t, (∑ m ∈ s, w m n * w m v)^2

theorem fourth_nonneg (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : 0 ≤ fourth s t w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The dyadic fourth moment has no coefficient restrictions on n or v. -/
def blockMoment (X H M : ℕ) (g : ℕ → ℝ) : ℝ :=
  fourth (Ico M (2*M)) (Icc 1 (X+H)) (productWeight X H g)

private lemma bounded_cauchy {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) :
    (∑ i ∈ s, a i * b i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, b i ^ 2 := by
  apply (sum_mul_sq_le_sq_mul_sq s a b).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have h : ∀ i ∈ s, (a i)^2 ≤ 1 := by
    intro i _
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  simpa using sum_le_card_nsmul s (fun i => (a i)^2) 1 h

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

/-- Only pairs of columns meeting a common row contribute to the second
Cauchy bound. The right side retains the entire nonnegative fourth moment. -/
theorem rectangular_fourth {s t : Finset ℕ} {w : ℕ → ℕ → ℝ}
    {a b : ℕ → ℝ} (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ m ∈ s, ∀ n ∈ t, ∀ v ∈ t, w m n ≠ 0 → w m v ≠ 0 → (n,v) ∈ P) :
    |∑ m ∈ s, ∑ n ∈ t, a m * b n * w m n| ^ 4 ≤
    (s.card : ℝ)^2 * P.card * fourth s t w := by
  let c (p : ℕ × ℕ) := ∑ m ∈ s, w m p.1 * w m p.2
  let b₂ (p : ℕ × ℕ) := b p.1 * b p.2
  have hb₂ : ∀ p, |b₂ p| ≤ 1 := by
    intro p
    unfold b₂
    rw [abs_mul]
    exact mul_le_one₀ (hb _) (abs_nonneg _) (hb _)
  have hfirst :
      (∑ m ∈ s, ∑ n ∈ t, a m * b n * w m n)^2 ≤
        (s.card:ℝ) * ∑ m ∈ s, (∑ n ∈ t, b n * w m n)^2 := by
    simpa only [mul_sum, mul_assoc] using
      bounded_cauchy s a (fun m => ∑ n ∈ t, b n * w m n) ha
  have he : (∑ m ∈ s, (∑ n ∈ t, b n * w m n)^2) =
      ∑ p ∈ (t ×ˢ t) ∩ P, b₂ p * c p := by
    rw [row_expansion]
    symm
    apply sum_subset inter_subset_left
    intro p hp h
    obtain ⟨hn,hv⟩ := mem_product.mp hp
    suffices c p = 0 by rw [this,mul_zero]
    refine sum_eq_zero fun m hm => ?_
    by_contra hne
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
    exact h (mem_inter.mpr ⟨hp,hP m hm p.1 hn p.2 hv h₁ h₂⟩)
  have hsecond : (∑ p ∈ (t ×ˢ t) ∩ P, b₂ p * c p)^2 ≤
      (P.card:ℝ) * fourth s t w := by
    refine (bounded_cauchy _ b₂ c hb₂).trans ?_
    apply mul_le_mul (Nat.cast_le.mpr (card_le_card inter_subset_right)) _
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [fourth, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _)
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]
  apply (pow_le_pow_left₀ (sq_nonneg _) hfirst 2).trans
  rw [mul_pow, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)



variable {X H M U : ℕ} {g a b : ℕ → ℝ}

/-- Pairs within distance d, with the first coordinate between 1 and L. -/
private def pairs (L d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 L ×ˢ Icc 1 (L+d)).filter fun p =>
    p.1 ≤ p.2 + d ∧ p.2 ≤ p.1 + d

private lemma pairs_card (L d : ℕ) :
    (pairs L d).card ≤ L * (2*d+1) := by
  have he : L * (2*d+1) = (Icc 1 L ×ˢ Icc 0 (2*d)).card := by
    rw [card_product, Nat.card_Icc, Nat.card_Icc]
    simp
  rw [he]
  apply card_le_card_of_injOn (fun p => (p.1,p.2 + d - p.1))
  · rintro ⟨n,v⟩ h
    simp only [pairs, mem_coe, mem_filter, mem_product, mem_Icc] at h ⊢
    omega
  · rintro ⟨n,v⟩ h ⟨n',v'⟩ h' he'
    simp only [pairs, mem_coe, mem_filter, mem_product, mem_Icc, Prod.mk.injEq] at h h' he' ⊢
    omega

theorem productWeight_support {m n : ℕ} (h : productWeight X H g m n ≠ 0) :
    m*n ∈ Icc (X-H) (X+H) := by
  by_contra hn
  exact h (if_neg hn)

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

private lemma scale_card (hMH : M ≤ H) (hHX : H ≤ X) :
    M^2 * (pairs ((X+H)/M) (2*H/M)).card ≤ 10*X*H := by
  have h₁ : ((X+H)/M)*M ≤ 2*X := (Nat.div_mul_le_self _ _).trans (by omega)
  have h₂ : (2*(2*H/M)+1)*M ≤ 5*H := by
    rw [Nat.add_mul, Nat.mul_assoc, one_mul]
    have := Nat.div_mul_le_self (2*H) M
    omega
  calc
    _ ≤ M^2 * (((X+H)/M) * (2*(2*H/M)+1)) := Nat.mul_le_mul_left _ (pairs_card _ _)
    _ = (((X+H)/M)*M) * ((2*(2*H/M)+1)*M) := by ring
    _ ≤ (2*X)*(5*H) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring

/-- Explicit fourth-moment bound for every contributing dyadic block. -/
theorem block_fourth (hm : 1 ≤ M) (hMH : M ≤ H) (hHX : H ≤ X)
    (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H),
       a m * b n * productWeight X H g m n| ^ 4 ≤ 10 * X * H * blockMoment X H M g := by
  apply (rectangular_fourth ha hb _ (pair_mem hm)).trans
  apply mul_le_mul_of_nonneg_right _ (fourth_nonneg _ _ _)
  rw [Nat.card_Ico, show 2*M-M = M by omega]
  exact_mod_cast scale_card hMH hHX



/-! ## Splitting one variable into dyadic intervals -/

variable {E : ℝ}

private lemma dyadic_abs_le (lo : ℕ) (f : ℕ → ℝ)
    (h : ∀ M, lo ≤ M → |∑ m ∈ Ico M (2*M), f m| ≤ E) (D : ℕ) :
    |∑ m ∈ Ico lo (2^D * lo), f m| ≤ D * E := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h₁ : lo ≤ 2^D * lo := Nat.le_mul_of_pos_left lo (by positivity)
    have h₂ : 2^D * lo ≤ 2 * (2^D * lo) := by omega
    rw [show 2^(D+1)*lo = 2*(2^D*lo) by ring, ← sum_Ico_consecutive f h₁ h₂,
      Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h _ h₁))

private def low (L : ℕ) (a : ℕ → ℝ) (m : ℕ) := if m ≤ L then a m else 0

private def high (L : ℕ) (a : ℕ → ℝ) (m : ℕ) := if L < m then a m else 0

private lemma low_bound (L : ℕ) (ha : ∀ m, |a m| ≤ 1) (m : ℕ) :
    |low L a m| ≤ 1 := by
  unfold low
  split
  · exact ha _
  · simp

private lemma high_bound (L : ℕ) (ha : ∀ m, |a m| ≤ 1) (m : ℕ) :
    |high L a m| ≤ 1 := by
  unfold high
  split
  · exact ha _
  · simp

private lemma one_side {D : ℕ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ 1) → (∀ n, |d n| ≤ 1) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    |∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H),
     low (X+H).sqrt a m * b n * productWeight X H g m n| ≤ D * E := by
  let f (m : ℕ) := ∑ n ∈ Icc 1 (X+H),
      low (X+H).sqrt a m * high U b n * productWeight X H g m n
  have he : (∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H),
       low (X+H).sqrt a m * b n * productWeight X H g m n) =
      ∑ m ∈ Ico (U+1) (2^D * (U+1)), f m := by
    calc
      _ = ∑ m ∈ Icc (U+1) (X+H), f m := by
        refine sum_congr rfl fun m _ => ?_
        unfold f
        simp only [high, mul_ite, ite_mul, zero_mul, mul_zero, ← sum_filter]
        have hset : (Icc 1 (X+H)).filter (U < ·) = Icc (U+1) (X+H) := by
          ext n
          simp only [mem_filter, mem_Icc]
          omega
        rw [hset]
      _ = _ := by
        apply sum_subset
        · intro m hm
          obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
          exact mem_Ico.mpr ⟨hlo,hhi.trans_lt hD⟩
        · intro m hm hnm
          simp only [mem_Icc,mem_Ico] at hm hnm
          have hs := Nat.sqrt_le_self (X+H)
          have hbig : ¬m ≤ (X+H).sqrt := by omega
          simp [f, low, hbig]
  rw [he]
  apply dyadic_abs_le
  intro M hM
  by_cases hsmall : M ≤ (X+H).sqrt
  · exact hblock M hM hsmall _ _ (low_bound _ ha) (high_bound _ hb)
  · have hzero : ∑ m ∈ Ico M (2*M), f m = 0 := by
      refine sum_eq_zero fun m hm => ?_
      have hbig : ¬m ≤ (X+H).sqrt := hsmall ∘ (mem_Ico.mp hm).1.trans
      simp [f, low, hbig]
    rwa [hzero, abs_zero]

theorem productWeight_comm (X H : ℕ) (g : ℕ → ℝ) (m n : ℕ) :
    productWeight X H g m n = productWeight X H g n m := by
  unfold productWeight
  rw [Nat.mul_comm]

private lemma split_entry (X H : ℕ) (g a b : ℕ → ℝ) (m n : ℕ) :
    a m * b n * productWeight X H g m n =
    low (X+H).sqrt a m * b n * productWeight X H g m n +
    low (X+H).sqrt b n * high (X+H).sqrt a m * productWeight X H g n m := by
  rw [productWeight_comm X H g n m]
  by_cases hm : m ≤ (X+H).sqrt
  · simp [low, high, hm, not_lt_of_ge hm]
  by_cases hn : n ≤ (X+H).sqrt
  · simp [low, high, hm, hn, lt_of_not_ge hm, mul_comm]
  have hz : productWeight X H g m n = 0 := by
    apply by_contradiction
    intro h
    have hmn := (mem_Icc.mp (productWeight_support h)).2
    exact (Nat.lt_succ_sqrt (X+H)).not_ge
      ((Nat.mul_le_mul (show (X+H).sqrt.succ ≤ m by omega)
        (show (X+H).sqrt.succ ≤ n by omega)).trans hmn)
  simp [hz]

/-- Only the shorter factor needs subdivision. The second coefficient
in each block may be arbitrary on the entire positive interval. -/
theorem bilinear_of_blocks {D : ℕ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ 1) → (∀ n, |d n| ≤ 1) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    BilinearBound X H U g (2 * D * E) := by
  intro c d hc hd
  have h₁ := one_side hD hE hc hd hblock
  have h₂ := one_side hD hE hd (high_bound (X+H).sqrt hc) hblock
  rw [mul_assoc, two_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
  rw [sum_comm (f := fun n m => low (X+H).sqrt d n * high (X+H).sqrt c m *
    productWeight X H g n m)]
  simp only [← sum_add_distrib, sum_filter]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [← split_entry]
  simp only [productWeight, mul_ite, mul_zero]

/-- A sufficient bound on the unrestricted fourth moment. If no further
cutoff is available, take D = 1 + Nat.log 2 (X+H). -/
theorem bilinear_of_moments {D : ℕ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (hsmall : (X+H).sqrt ≤ H) (hHX : H ≤ X)
    (hQ : ∀ M, U < M → M ≤ (X+H).sqrt →
       10 * (X:ℝ) * H * blockMoment X H M g ≤ E^4) :
    BilinearBound X H U g (2 * D * E) := by
  apply bilinear_of_blocks hD hE
  intro M hM hMs c d hc hd
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hE (by decide : (4:ℕ) ≠ 0)).mp
  exact (block_fourth (by omega) (hMs.trans hsmall) hHX hc hd).trans (hQ _ hM hMs)

theorem bilinear_of_moments_log (U : ℕ) (hE : 0 ≤ E) (hsmall : (X+H).sqrt ≤ H)
    (hHX : H ≤ X)
    (hQ : ∀ M, U < M → M ≤ (X+H).sqrt →
       10 * (X:ℝ) * H * blockMoment X H M g ≤ E^4) :
    BilinearBound X H U g (2 * ((Nat.log 2 (X+H) : ℝ)+1) * E) := by
  rw [← Nat.cast_succ]
  exact bilinear_of_moments ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X+H)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos U))) hE hsmall hHX hQ

#print axioms rectangular_fourth
#print axioms block_fourth
#print axioms bilinear_of_blocks
#print axioms bilinear_of_moments
#print axioms bilinear_of_moments_log

end PrimeReduction
end
