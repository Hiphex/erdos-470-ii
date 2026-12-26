import WeightedFourth

/-!
# Positive shifts in the weighted fourth moment

The fourth moment is that of the original product weight multiplied
by the square root of the majorant at each factor. All geometric
restrictions remain valid.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Lattice

variable {M X H A B : ℕ} {K : ℝ} {g μ : ℕ → ℝ}

private lemma horizontal {m k n : ℕ} (hX : H < X) (hA : 4*M*H/(X-H) ≤ A)
    (hm : m < 2*M) (h₁ : wProduct X H g μ m n ≠ 0)
    (h₂ : wProduct X H g μ k n ≠ 0) : k-m ≤ A := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp (wProduct_support h₁)
  obtain ⟨hlo',hhi'⟩ := mem_Icc.mp (wProduct_support h₂)
  have hN : X-H ≤ 2*M*n := hlo.trans (Nat.mul_le_mul_right n hm.le)
  have hd : (k-m)*n ≤ 2*H := by rw [Nat.sub_mul]; omega
  apply le_trans _ hA
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc
    _ ≤ (k-m)*(2*M*n) := Nat.mul_le_mul_left _ hN
    _ = 2*M*((k-m)*n) := by ring
    _ ≤ 2*M*(2*H) := Nat.mul_le_mul_left _ hd
    _ = _ := by ring

private lemma vertical {m n v : ℕ} (hM : 1 ≤ M) (hB : 2*H/M ≤ B)
    (hm : M ≤ m) (h₁ : wProduct X H g μ m n ≠ 0)
    (h₂ : wProduct X H g μ m v ≠ 0) : v-n ≤ B := by
  have hn := mem_Icc.mp (wProduct_support h₁)
  have hv := mem_Icc.mp (wProduct_support h₂)
  apply le_trans _ hB
  rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm]
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [Nat.mul_sub]
  omega

private lemma card_by_width {s : Finset ℕ} {B : ℕ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, j-i ≤ B) : s.card ≤ B+1 := by
  by_cases h : s.Nonempty
  · let r := s.min' h
    have hc : s ⊆ Icc r (r+B) := by
      intro j hj
      have hr : r ≤ j := s.min'_le _ hj
      have hd : j-r ≤ B := hs _ (s.min'_mem h) _ hj
      exact mem_Icc.mpr ⟨hr, by omega⟩
    apply (card_le_card hc).trans
    rw [Nat.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma sum_bound_by_width {s : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → j-i ≤ B)
    (hK : 0 ≤ K) (hf : ∀ i ∈ s, f i ≤ K) :
    ∑ i ∈ s, f i ≤ ((B:ℝ)+1) * K := by
  classical
  have hc : (s.filter (fun i => f i ≠ 0)).card ≤ B+1 := by
    apply card_by_width
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact hs i hi j hj hi' hj'
  rw [← sum_filter_ne_zero s]
  apply (sum_le_card_nsmul _ _ K fun i hi => hf i (mem_filter.mp hi).1).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hK

private lemma line_energy {s : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → j-i ≤ B)
    (hf : ∀ i, |f i| ≤ K) :
    ∑ i ∈ s, f i ^ 2 ≤ ((B:ℝ)+1) * K^2 := by
  apply sum_bound_by_width _ (sq_nonneg _)
  · intro i _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  · intro i hi j hj hi' hj'
    exact hs i hi j hj (fun h => hi' (by simp [h])) (fun h => hj' (by simp [h]))

private lemma repeated_le {s t : Finset ℕ} {w : ℕ → ℕ → ℝ}
    (h : ∀ m ∈ s, ∑ n ∈ t, w m n ^ 2 ≤ ((B:ℝ)+1) * K^2) :
    repeated s t w ≤ ((B:ℝ)+1) * K^2 * (∑ m ∈ s, ∑ n ∈ t, w m n ^ 2) := by
  rw [repeated, mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h m hm) (sum_nonneg fun _ _ => sq_nonneg _)

private lemma diagonals_bound (hM : 1 ≤ M) (hX : H < X) (hA : 4*M*H/(X-H) ≤ A)
    (hB : 2*H/M ≤ B) (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) :
    let w := wProduct X H g μ
    let s := Ico M (2*M)
    let t := Icc 1 (X+H)
    repeated s t w + repeated t s (fun n m => w m n) ≤
    M * ((B:ℝ)+1) * ((A:ℝ)+B+2) * K^4 := by
  intro w s t
  have hr : ∀ m ∈ s, ∑ n ∈ t, w m n ^ 2 ≤ ((B:ℝ)+1) * K^2 := by
    intro m hm
    exact line_energy (fun _ _ _ _ => vertical hM hB (mem_Ico.mp hm).1)
      (hg m)
  have hc : ∀ n ∈ t, ∑ m ∈ s, w m n ^ 2 ≤ ((A:ℝ)+1) * K^2 := by
    intro n _
    exact line_energy (fun _ hm _ _ => horizontal hX hA (mem_Ico.mp hm).2)
      (fun m => hg m n)
  have ht : (∑ m ∈ s, ∑ n ∈ t, w m n ^ 2) ≤ M * (((B:ℝ)+1) * K^2) := by
    have hs : s.card = M := by rw [show s = _ from rfl, Nat.card_Ico]; omega
    simpa only [nsmul_eq_mul, hs] using sum_le_card_nsmul s
      (fun m => ∑ n ∈ t, w m n ^ 2) _ hr
  apply (add_le_add (repeated_le hr)
    (repeated_le (w := fun n m => w m n) hc)).trans
  rw [sum_comm (s := t)]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (show 0 ≤ ((B:ℝ)+1) * K^2 by positivity))
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ ((A:ℝ)+1) * K^2 by positivity))).trans_eq ?_
  ring



/-! ## Reindexing positive differences -/

private lemma index_by_difference (s : Finset ℕ) (m A : ℕ) (f : ℕ → ℝ)
    (h : ∀ k ∈ s, m < k → f k ≠ 0 → k-m ≤ A) :
    (∑ k ∈ s with m < k, f k) =
    ∑ a ∈ Icc 1 A with m+a ∈ s, f (m+a) := by
  apply sum_bij_ne_zero (fun k _ _ => k-m)
  · intro k hk hne
    obtain ⟨hk',hkm⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h k hk' hkm hne⟩,
      by rwa [Nat.add_sub_of_le hkm.le]⟩
  · intro k hk _ r hr _ he
    have hm₁ := (mem_filter.mp hk).2
    have hm₂ := (mem_filter.mp hr).2
    omega
  · intro a ha hne
    obtain ⟨ha',hs⟩ := mem_filter.mp ha
    have hlo := (mem_Icc.mp ha').1
    exact ⟨m+a,mem_filter.mpr ⟨hs,by omega⟩,hne,by omega⟩
  · intro k hk _
    rw [Nat.add_sub_of_le (mem_filter.mp hk).2.le]

private lemma box_support {w : ℕ → ℕ → ℝ} {m k n v : ℕ} (h : box w m k n v ≠ 0) :
    w m n ≠ 0 ∧ w k n ≠ 0 ∧ w m v ≠ 0 ∧ w k v ≠ 0 := by
  simp only [box, mul_ne_zero_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private lemma columns_shifted {m k n : ℕ} (hM : 1 ≤ M) (hB : 2*H/M ≤ B)
    (hm : M ≤ m) :
    let w := wProduct X H g μ
    (∑ v ∈ Icc 1 (X+H) with n < v, box w m k n v) =
    ∑ b ∈ Icc 1 B, box w m k n (n+b) := by
  intro w
  rw [index_by_difference _ n B]
  · apply sum_filter_of_ne
    intro b hb hne
    have hi := (mem_Icc.mp (wProduct_support (box_support hne).2.2.1)).2
    have hl := (mem_Icc.mp hb).1
    have hu := Nat.le_mul_of_pos_left (n+b) (hM.trans hm)
    exact mem_Icc.mpr ⟨by omega,hu.trans hi⟩
  · intro v _ _ hne
    exact vertical hM hB hm (box_support hne).1 (box_support hne).2.2.1

/-- The sum over the full shift box, including rows with m+a outside
the original dyadic block. -/
def wShifted (X H M A B : ℕ) (g μ : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H),
    box (wProduct X H g μ) m (m+a) n (n+b)

/-- With the upper row restriction still present the change of variables is exact. -/
theorem wIncreasing_eq_shifts (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (g μ : ℕ → ℝ) :
    increasing (Ico M (2*M)) (Icc 1 (X+H)) (wProduct X H g μ) =
    ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M) with m+a < 2*M,
      ∑ n ∈ Icc 1 (X+H), box (wProduct X H g μ) m (m+a) n (n+b) := by
  let s := Ico M (2*M)
  let t := Icc 1 (X+H)
  let w := wProduct X H g μ
  have hs (m : ℕ) (hm : m ∈ s) :
      (∑ k ∈ s with m < k, ∑ n ∈ t, ∑ v ∈ t with n < v, box w m k n v) =
      ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B,
        if m+a < 2*M then ∑ n ∈ t, box w m (m+a) n (n+b) else 0 := by
    rw [index_by_difference _ m A, sum_filter]
    · refine sum_congr rfl fun a _ => ?_
      rw [sum_ite_irrel]
      have hm' := mem_Ico.mp hm
      have hiff : m+a ∈ s ↔ m+a < 2*M := by rw [show s = _ from rfl, mem_Ico]; omega
      simp only [hiff]
      split
      · rw [sum_comm (s := Icc 1 B)]
        exact sum_congr rfl fun n _ => columns_shifted hM hB hm'.1
      · simp
    · intro k _ _ hne
      by_contra hlarge
      apply hne
      refine sum_eq_zero fun n _ => sum_eq_zero fun v _ => ?_
      by_contra hne'
      exact hlarge (horizontal hX hA (mem_Ico.mp hm).2
        (box_support hne').1 (box_support hne').2.1)
  rw [increasing, sum_congr rfl hs, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (sum_filter _ _).symm



/-! ## The cost of extending the upper row boundary -/

theorem wShifted_row_le {s : Finset ℕ} (hM : 1 ≤ M) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) {m : ℕ} (hm : M ≤ m) (a b : ℕ) :
    |∑ n ∈ s, box (wProduct X H g μ) m (m+a) n (n+b)| ≤
    ((B:ℝ)+1) * K^4 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_bound_by_width _ (by positivity)
  · intro n _
    simp only [box, abs_mul]
    have h := hg
    rw [show K^4 = K*K*(K*K) by ring]
    exact mul_le_mul (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) hK)
      (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) hK) (by positivity) (by positivity)
  · intro n _ v _ hn hv
    exact vertical hM hB hm (box_support (abs_ne_zero.mp hn)).1
      (box_support (abs_ne_zero.mp hv)).1

private lemma extend_rows {R : ℝ} (hR : 0 ≤ R) {a : ℕ} (ha : a ≤ A)
    (f : ℕ → ℝ) (hf : ∀ m ∈ Ico M (2*M), |f m| ≤ R) :
    (∑ m ∈ Ico M (2*M) with m+a < 2*M, f m) ≤
    (∑ m ∈ Ico M (2*M), f m) + A * R := by
  let bad := (Ico M (2*M)).filter (fun m => ¬m+a < 2*M)
  have hcard : bad.card ≤ A := by
    have hs : bad ⊆ Ico (2*M-a) (2*M) := by
      intro m hm
      simp only [bad, mem_filter, mem_Ico] at hm ⊢
      omega
    apply (card_le_card hs).trans
    rw [Nat.card_Ico]
    omega
  have he : |∑ m ∈ bad, f m| ≤ A * R := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ R fun m hm => hf m (mem_filter.mp hm).1).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hR
  have hlow := (abs_le.mp he).1
  have hsplit := sum_filter_add_sum_filter_not (Ico M (2*M)) (fun m => m+a < 2*M) f
  unfold bad at hlow
  linarith

private lemma increasing_le (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) :
    increasing (Ico M (2*M)) (Icc 1 (X+H)) (wProduct X H g μ) ≤
    wShifted X H M A B g μ + (A:ℝ)^2 * B * (B+1) * K^4 := by
  rw [wIncreasing_eq_shifts hM hX hA hB]
  have he : (A:ℝ)^2 * B * (B+1) * K^4 =
      ∑ _ ∈ Icc 1 A, ∑ _ ∈ Icc 1 B, A * (((B:ℝ)+1) * K^4) := by
    simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  rw [he, wShifted, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => extend_rows (by positivity) (mem_Icc.mp ha).2 _
    (fun m hm => wShifted_row_le hM hB hK hg (mem_Ico.mp hm).1 a b)

/-- The fourth moment reduces to base rows and columns with positive shifts
in a fixed rectangle. The loss accounts for repeats and the final rows. -/
theorem wMoment_le_shifts (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) :
    wMoment X H M g μ ≤ 4 * wShifted X H M A B g μ + shiftError M A B K := by
  apply (fourth_le_diagonals _ _ _).trans
  apply (add_le_add (diagonals_bound hM hX hA hB hg)
    (mul_le_mul_of_nonneg_left (increasing_le hM hX hA hB hK hg)
      (show (0:ℝ) ≤ 4 by norm_num))).trans_eq
  rw [shiftError]
  ring

theorem wProduct_bound {R : ℕ} {c : ℕ → ℝ} {C F L : ℝ} (hc : Majorant R c C)
    (h : Window X H g F L) (m n : ℕ) :
    |wProduct X H g (divisorSum R c) m n| ≤ R*F := by
  have he (m : ℕ) : Real.sqrt (divisorSum R c m) ≤ Real.sqrt R :=
    Real.sqrt_le_sqrt (hc.upper m)
  rw [wProduct,abs_mul,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply mul_le_mul _ (productWeight_bound h.nonneg (fun i _ => h.size i) m n) (abs_nonneg _)
    (Nat.cast_nonneg R)
  exact (mul_le_mul (he m) (he n) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

theorem wBox_eq (hw : ∀ i, 0 ≤ μ i) (X H : ℕ) (g : ℕ → ℝ) (m k n v : ℕ) :
    box (wProduct X H g μ) m k n v =
    (μ m * μ k) * (μ n * μ v) * box (productWeight X H g) m k n v := by
  calc
    _ = (Real.sqrt (μ m)^2 * Real.sqrt (μ k)^2) *
        (Real.sqrt (μ n)^2 * Real.sqrt (μ v)^2) * box (productWeight X H g) m k n v := by
          unfold box wProduct
          ring
    _ = _ := by simp only [Real.sq_sqrt (hw _)]

#print axioms wMoment_le_shifts

theorem subset_row_le {s : Finset ℕ} {L : ℝ} (h : Window X H g K L)
    (hM : 1 ≤ M) (hB : 2*H/M ≤ B) {m : ℕ} (hm : M ≤ m) (a b : ℕ) :
    |∑ n ∈ s, box (productWeight X H g) m (m+a) n (n+b)| ≤ ((B:ℝ)+1)*K^4 := by
  have he : wProduct X H g (fun _ => 1) = productWeight X H g := by
    funext
    simp [wProduct]
  rw [← he]
  exact wShifted_row_le hM hB h.nonneg (by
    rw [he]
    exact productWeight_bound h.nonneg (fun i _ => h.size i)) hm a b

#print axioms subset_row_le

#print axioms wBox_eq

end Erdos470.Elementary
end
