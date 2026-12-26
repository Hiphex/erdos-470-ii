import FourthMoment

/-!
# Positive shifts in the fourth moment

First split both pairs by order, keeping the diagonals. The support of
the product weight bounds the two shifts. The final estimate allows
every base row in the dyadic block and accounts for the upper boundary.
-/

open Finset
noncomputable section
namespace PrimeReduction

/-- The four corners for two rows and two columns. -/
def box (w : ℕ → ℕ → ℝ) (m k n v : ℕ) : ℝ :=
  w m n * w k n * (w m v * w k v)

/-- The mass of the repeated-row terms. Transposing gives the
corresponding repeated-column terms. -/
def repeated (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, (∑ n ∈ t, w m n ^ 2) ^ 2

/-- The pairs with distinct rows and distinct columns, in increasing order. -/
def increasing (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, ∑ k ∈ s with m < k, ∑ n ∈ t, ∑ v ∈ t with n < v, box w m k n v

private lemma symmetric_split (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (h : ∀ i j, F i j = F j i) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) =
    (∑ i ∈ s, F i i) + 2 * (∑ i ∈ s, ∑ j ∈ s with i < j, F i j) := by
  have he (i j : ℕ) : F i j =
      (if i = j then F i j else 0) + (if i < j then F i j else 0) +
      (if j < i then F j i else 0) := by
    rcases lt_trichotomy i j with hl | he | hg
    · simp [hl, hl.ne, hl.not_gt]
    · simp [he]
    · simp [hg, hg.ne', hg.not_gt, h j i]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i = j then F i j else 0) +
          (if i < j then F i j else 0) + (if j < i then F j i else 0)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq]
      rw [sum_comm (f := fun i j => if j < i then F j i else 0), two_mul, ← add_assoc]
      simp only [sum_filter]
      congr 2
      exact sum_congr rfl fun i hi => if_pos hi

private lemma square_split (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i)^2 =
    (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, ∑ j ∈ s with i < j, f i * f j) := by
  simp only [sq, sum_mul_sum]
  exact symmetric_split s (fun i j => f i * f j) fun _ _ => mul_comm _ _

theorem fourth_transpose (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    fourth s t w = fourth t s (fun n m => w m n) := by
  simp only [fourth, sq, sum_mul_sum]
  simp_rw [← sum_product' (s := s) (t := s), ← sum_product' (s := t) (t := t)]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

private lemma ordered_diagonal_le (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    2 * (∑ m ∈ s, ∑ k ∈ s with m < k, ∑ n ∈ t, (w m n * w k n)^2) ≤
    repeated t s (fun n m => w m n) := by
  simp_rw [sum_comm (t := t)]
  rw [mul_sum, repeated]
  refine sum_le_sum fun n _ => ?_
  rw [square_split]
  simp only [mul_pow]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact ordering of the two off-diagonal pairs. The inequality counts
the common diagonal twice. -/
theorem fourth_le_diagonals (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    fourth s t w ≤ repeated s t w + repeated t s (fun n m => w m n) +
      4 * increasing s t w := by
  have hs (m k : ℕ) : (∑ n ∈ t, w m n * w k n)^2 =
      (∑ n ∈ t, w k n * w m n)^2 := by simp only [mul_comm (w m _)]
  have hdiag := ordered_diagonal_le s t w
  have hsq (m k : ℕ) : (∑ n ∈ t, w m n * w k n)^2 =
      (∑ n ∈ t, (w m n * w k n)^2) + 2 * ∑ n ∈ t, ∑ v ∈ t with n < v, box w m k n v :=
    square_split _ _
  rw [fourth_transpose, fourth,
    symmetric_split s (fun m k => (∑ n ∈ t, w m n * w k n)^2) hs]
  have he : (∑ m ∈ s, (∑ n ∈ t, w m n * w m n)^2) = repeated s t w := by
    simp only [repeated, sq]
  rw [he]
  simp only [hsq, sum_add_distrib, ← mul_sum, increasing]
  linarith



/-! ## Geometry of the support and diagonal estimates -/

variable {M X H A B : ℕ} {K : ℝ} {g : ℕ → ℝ}

private lemma horizontal {m k n : ℕ} (hX : H < X) (hA : 4*M*H/(X-H) ≤ A)
    (hm : m < 2*M) (h₁ : productWeight X H g m n ≠ 0)
    (h₂ : productWeight X H g k n ≠ 0) : k-m ≤ A := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp (productWeight_support h₁)
  obtain ⟨hlo',hhi'⟩ := mem_Icc.mp (productWeight_support h₂)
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
    (hm : M ≤ m) (h₁ : productWeight X H g m n ≠ 0)
    (h₂ : productWeight X H g m v ≠ 0) : v-n ≤ B := by
  have hn := mem_Icc.mp (productWeight_support h₁)
  have hv := mem_Icc.mp (productWeight_support h₂)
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

theorem productWeight_bound (hK : 0 ≤ K)
    (hg : ∀ x ∈ Icc (X-H) (X+H), |g x| ≤ K) (m n : ℕ) :
    |productWeight X H g m n| ≤ K := by
  unfold productWeight
  split
  · exact hg _ (by assumption)
  · rwa [abs_zero]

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
    (hB : 2*H/M ≤ B) (hK : 0 ≤ K) (hg : ∀ x ∈ Icc (X-H) (X+H), |g x| ≤ K) :
    let w := productWeight X H g
    let s := Ico M (2*M)
    let t := Icc 1 (X+H)
    repeated s t w + repeated t s (fun n m => w m n) ≤
    M * ((B:ℝ)+1) * ((A:ℝ)+B+2) * K^4 := by
  intro w s t
  have hr : ∀ m ∈ s, ∑ n ∈ t, w m n ^ 2 ≤ ((B:ℝ)+1) * K^2 := by
    intro m hm
    exact line_energy (fun _ _ _ _ => vertical hM hB (mem_Ico.mp hm).1)
      (productWeight_bound hK hg m)
  have hc : ∀ n ∈ t, ∑ m ∈ s, w m n ^ 2 ≤ ((A:ℝ)+1) * K^2 := by
    intro n _
    exact line_energy (fun _ hm _ _ => horizontal hX hA (mem_Ico.mp hm).2)
      (fun m => productWeight_bound hK hg m n)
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
    let w := productWeight X H g
    (∑ v ∈ Icc 1 (X+H) with n < v, box w m k n v) =
    ∑ b ∈ Icc 1 B, box w m k n (n+b) := by
  intro w
  rw [index_by_difference _ n B]
  · apply sum_filter_of_ne
    intro b hb hne
    have hi := (mem_Icc.mp (productWeight_support (box_support hne).2.2.1)).2
    have hl := (mem_Icc.mp hb).1
    have hu := Nat.le_mul_of_pos_left (n+b) (hM.trans hm)
    exact mem_Icc.mpr ⟨by omega,hu.trans hi⟩
  · intro v _ _ hne
    exact vertical hM hB hm (box_support hne).1 (box_support hne).2.2.1

/-- The sum over the full shift box, including rows with m+a outside
the original dyadic block. -/
def shifted (X H M A B : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H),
    box (productWeight X H g) m (m+a) n (n+b)

/-- With the upper row restriction still present the change of variables is exact. -/
theorem increasing_eq_shifts (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (g : ℕ → ℝ) :
    increasing (Ico M (2*M)) (Icc 1 (X+H)) (productWeight X H g) =
    ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M) with m+a < 2*M,
      ∑ n ∈ Icc 1 (X+H), box (productWeight X H g) m (m+a) n (n+b) := by
  let s := Ico M (2*M)
  let t := Icc 1 (X+H)
  let w := productWeight X H g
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

theorem shifted_row_le (hM : 1 ≤ M) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ x ∈ Icc (X-H) (X+H), |g x| ≤ K) {m : ℕ} (hm : M ≤ m) (a b : ℕ) :
    |∑ n ∈ Icc 1 (X+H), box (productWeight X H g) m (m+a) n (n+b)| ≤
    ((B:ℝ)+1) * K^4 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_bound_by_width _ (by positivity)
  · intro n _
    simp only [box, abs_mul]
    have h := productWeight_bound hK hg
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
    (hg : ∀ x ∈ Icc (X-H) (X+H), |g x| ≤ K) :
    increasing (Ico M (2*M)) (Icc 1 (X+H)) (productWeight X H g) ≤
    shifted X H M A B g + (A:ℝ)^2 * B * (B+1) * K^4 := by
  rw [increasing_eq_shifts hM hX hA hB]
  have he : (A:ℝ)^2 * B * (B+1) * K^4 =
      ∑ _ ∈ Icc 1 A, ∑ _ ∈ Icc 1 B, A * (((B:ℝ)+1) * K^4) := by
    simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  rw [he, shifted, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => extend_rows (by positivity) (mem_Icc.mp ha).2 _
    (fun m hm => shifted_row_le hM hB hK hg (mem_Ico.mp hm).1 a b)

/-- A deterministic boundary and diagonal error for the dyadic moment. -/
def shiftError (M A B : ℕ) (K : ℝ) : ℝ :=
  ((B:ℝ)+1) * K^4 * (M * ((A:ℝ)+B+2) + 4 * (A:ℝ)^2 * B)

/-- The fourth moment reduces to base rows and columns with positive shifts
in a fixed rectangle. The loss accounts for repeats and the final rows. -/
theorem blockMoment_le_shifts (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ x ∈ Icc (X-H) (X+H), |g x| ≤ K) :
    blockMoment X H M g ≤ 4 * shifted X H M A B g + shiftError M A B K := by
  apply (fourth_le_diagonals _ _ _).trans
  apply (add_le_add (diagonals_bound hM hX hA hB hK hg)
    (mul_le_mul_of_nonneg_left (increasing_le hM hX hA hB hK hg)
      (show (0:ℝ) ≤ 4 by norm_num))).trans_eq
  rw [shiftError]
  ring

/-- A sufficient positive-shift hypothesis for the unrestricted estimate.
The side lengths are free for each block, subject only to the listed bounds. -/
theorem bilinear_of_shifts {U D : ℕ} {E : ℝ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (hsmall : (X+H).sqrt ≤ H) (hX : H < X) (hK : 0 ≤ K)
    (hg : ∀ x ∈ Icc (X-H) (X+H), |g x| ≤ K)
    (hS : ∀ M, U < M → M ≤ (X+H).sqrt → ∃ A B : ℕ, 4*M*H/(X-H) ≤ A ∧ 2*H/M ≤ B ∧
      10 * (X:ℝ) * H * (4 * shifted X H M A B g + shiftError M A B K) ≤ E^4) :
    BilinearBound X H U g (2 * D * E) := by
  apply bilinear_of_moments hD hE hsmall hX.le
  intro M hM hMs
  obtain ⟨A,B,hA,hB,h⟩ := hS M hM hMs
  exact (mul_le_mul_of_nonneg_left (blockMoment_le_shifts (by omega) hX hA hB hK hg)
    (by positivity)).trans h

#print axioms fourth_le_diagonals
#print axioms increasing_eq_shifts
#print axioms blockMoment_le_shifts
#print axioms bilinear_of_shifts

end PrimeReduction
end
