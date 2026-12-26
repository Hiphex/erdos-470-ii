import Bridge
import TypeII
import Mathlib.Tactic.Positivity

/-!
# The finite variance identity and Erdos 470(ii)

Use real weights on [0,A]. A center y tests primes in [y-A,y].
The weight g in the prime reduction is the adjoint average of the
centered local prime counts. This file does not assume a prime count
in an individual short interval.
-/
open Finset
noncomputable section
namespace Erdos470.Smoothing

def outer (X H : ℕ) := Icc (X - 3*H) (X + 3*H)
def centers (X H : ℕ) := Icc (X - 2*H) (X + 2*H)

structure Kernel (A : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ i ∈ range (A+1), 0 ≤ w i
  bound : ∀ i ∈ range (A+1), w i ≤ 3 / ((A:ℝ)+1)
  total : ∑ i ∈ range (A+1), w i = 1

def entry (A : ℕ) (w : ℕ → ℝ) (y n : ℕ) :=
  ∑ i ∈ range (A+1), if n+i=y then w i else 0

def fluct (X H A : ℕ) (w : ℕ → ℝ) (y : ℕ) :=
  Real.log (X:ℝ) * (∑ n ∈ outer X H with Nat.Prime n, entry A w y n) - 1

def test (X H A : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ y ∈ centers X H, fluct X H A w y * entry A w y n

variable {A X H y n : ℕ} {w : ℕ → ℝ}

theorem entry_nonneg (hw : Kernel A w) (y n : ℕ) :
    0 ≤ entry A w y n := by
  unfold entry
  apply sum_nonneg
  intro i hi
  split
  · exact hw.nonneg i hi
  · exact le_rfl

theorem entry_support (h : entry A w y n ≠ 0) : n ≤ y ∧ y ≤ n + A := by
  by_contra he
  apply h
  unfold entry
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  rw [if_neg (show n+i ≠ y by omega)]

theorem entry_bound (hw : Kernel A w) (y n : ℕ) :
    entry A w y n ≤ 3 / ((A:ℝ)+1) := by
  by_cases h : entry A w y n = 0
  · rw [h]
    positivity
  have hs := entry_support h
  have hj : y-n ∈ range (A+1) := mem_range.mpr (by omega)
  unfold entry
  rw [sum_eq_single_of_mem (y-n) hj]
  · rw [if_pos (show n+(y-n)=y by omega)]
    exact hw.bound _ hj
  · intro i _ hne
    rw [if_neg (show n+i ≠ y by omega)]

theorem col_le (hw : Kernel A w) (X H n : ℕ) :
    ∑ y ∈ centers X H, entry A w y n ≤ 1 := by
  unfold entry
  rw [sum_comm, ← hw.total]
  apply sum_le_sum
  intro i hi
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact hw.nonneg i hi

theorem row_eq (hw : Kernel A w) (hy : y ∈ centers X H)
    (ha : A ≤ H) (hx : 3*H ≤ X) :
    ∑ n ∈ outer X H, entry A w y n = 1 := by
  simp only [centers, mem_Icc] at hy
  unfold entry
  rw [sum_comm, ← hw.total]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hn : y-i ∈ outer X H := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem (y-i) hn]
  · rw [if_pos (show y-i+i=y by omega)]
  · intro n _ hne
    rw [if_neg (show n+i ≠ y by omega)]

structure Scale (X H A : ℕ) : Prop where
  pos : 1 < (X:ℝ)
  width : A ≤ H
  large : 3*H ≤ X
  lower : ⌊(X:ℝ) ^ (1/16 : ℝ)⌋₊ + (A+1) + 2*H ≤ X
  length : (X:ℝ) ^ (1/4 : ℝ) ≤ ((A+1:ℕ):ℝ)

theorem fluct_bound (hw : Kernel A w) (hs : Scale X H A) (hy : y ∈ centers X H) :
    |fluct X H A w y| ≤ 192 := by
  have hxy := hs.lower
  have ha := hs.width
  have he := (show X-2*H ≤ y ∧ y ≤ X+2*H from mem_Icc.mp hy)
  have hpos := Real.log_pos hs.pos
  let x := y-(A+1)
  let P := (Ioc x (x+(A+1))).filter Nat.Prime
  have hc : (P.card : ℝ) ≤ 64 * ((A+1:ℕ):ℝ) / Real.log (X:ℝ) :=
    UpperSieve.prime_card_at_scale hs.pos (by dsimp [x]; omega) hs.length
  have hj : P ⊆ (outer X H).filter Nat.Prime := by
    intro p hp
    obtain ⟨ht,hp'⟩ := mem_filter.mp hp
    have hm := mem_Ioc.mp ht
    dsimp [x] at hm
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hp'⟩
  have hu : ∑ p ∈ P, entry A w y p =
      ∑ p ∈ outer X H with Nat.Prime p, entry A w y p := by
    apply sum_subset hj
    intro p hp hc'
    by_contra hn
    have hr := entry_support hn
    apply hc'
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp [x]; omega), (mem_filter.mp hp).2⟩
  unfold fluct
  rw [← hu]
  have hl : 0 ≤ ∑ p ∈ P, entry A w y p :=
    sum_nonneg fun _ _ => entry_nonneg hw _ _
  have hh : Real.log (X:ℝ) * (∑ p ∈ P, entry A w y p) ≤ 192 := by
    calc
      _ ≤ Real.log (X:ℝ) * (∑ _p ∈ P, 3 / ((A:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => entry_bound hw _ _) hpos.le
      _ = Real.log (X:ℝ) * ((P.card:ℝ) * (3 / ((A:ℝ)+1))) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.log (X:ℝ) * ((64 * ((A+1:ℕ):ℝ) / Real.log (X:ℝ)) * (3 / ((A:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hpos.le
      _ = 192 := by
        push_cast
        field_simp
        ring
  rw [abs_le]
  have hl' := mul_nonneg hpos.le hl
  constructor <;> linarith only [hl',hh]

theorem test_bound (hw : Kernel A w) (hs : Scale X H A) (n : ℕ) :
    |test X H A w n| ≤ 192 := by
  unfold test
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y ∈ centers X H, (192:ℝ)*entry A w y n := by
      apply sum_le_sum
      intro y hy
      rw [abs_mul, abs_of_nonneg (entry_nonneg hw y n)]
      exact mul_le_mul_of_nonneg_right (fluct_bound hw hs hy) (entry_nonneg hw y n)
    _ ≤ 192 := by
      rw [← mul_sum]
      linarith only [col_le hw X H n]

theorem mean_identity (hw : Kernel A w) (hs : Scale X H A) :
    ∑ n ∈ outer X H, test X H A w n = ∑ y ∈ centers X H, fluct X H A w y := by
  unfold test
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [← mul_sum, row_eq hw hy hs.width hs.large, mul_one]

theorem variance (hw : Kernel A w) (hs : Scale X H A) :
    ∑ y ∈ centers X H, (fluct X H A w y)^2 =
      Real.log (X:ℝ) * (∑ p ∈ outer X H with Nat.Prime p, test X H A w p) -
      ∑ n ∈ outer X H, test X H A w n := by
  rw [mean_identity hw hs]
  unfold test
  rw [sum_comm (s := (outer X H).filter Nat.Prime), mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum]
  unfold fluct
  ring

theorem bad_bound (h : 5000 * (∑ y ∈ centers X H, (fluct X H A w y)^2) ≤ (H:ℝ)) :
    ∃ B : Finset ℕ, 5000 * B.card ≤ H ∧
      ∀ y, X ≤ y + 2*H → y ≤ X + 2*H → y ∉ B → NearPrime A y := by
  classical
  let B := (centers X H).filter (fun y => ¬NearPrime A y)
  refine ⟨B, ?_, ?_⟩
  · have miss : ∀ y ∈ B, fluct X H A w y = -1 := by
      intro y hy
      have hz : (∑ n ∈ outer X H with Nat.Prime n, entry A w y n) = 0 := by
        apply sum_eq_zero
        intro n hn
        by_contra hh
        obtain ⟨hn₁,hn₂⟩ := entry_support hh
        exact (mem_filter.mp hy).2 ⟨n, (mem_filter.mp hn).2, hn₁, hn₂⟩
      simp [fluct,hz]
    have hc : (B.card:ℝ) ≤ ∑ y ∈ centers X H, (fluct X H A w y)^2 := by
      calc
        _ = ∑ _y ∈ B, (1:ℝ) := by simp
        _ = ∑ y ∈ B, (fluct X H A w y)^2 := by
          exact sum_congr rfl (fun y hy => by rw [miss y hy]; norm_num)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hb : 5000 * (B.card:ℝ) ≤ (H:ℝ) := by linarith only [h,hc]
    exact_mod_cast hb
  · intro y hy h' hB
    by_contra hn
    exact hB (mem_filter.mpr ⟨mem_Icc.mpr (by omega), hn⟩)

theorem mean_le_typeI {U : ℕ} (hu : 1 ≤ U) (g : ℕ → ℝ) :
    |∑ n ∈ outer X H, g n| ≤ PrimeReduction.typeI X (3*H) U g := by
  let f := fun d : ℕ => |∑ n ∈ outer X H with d ∣ n, g n|
  have hb : f 1 ≤ ∑ d ∈ Icc 1 U, f d :=
    single_le_sum (f := f) (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨le_rfl,hu⟩)
  have he : f 1 = |∑ n ∈ outer X H, g n| := by simp [f]
  rw [he] at hb
  exact hb

def sieveError (X H z D : ℕ) (e₁ e₂ : ℝ) :=
  Real.log (X:ℝ) * (e₁ + e₂ + 128 * 192 * ((3*H:ℕ):ℝ) * D /
    (Real.log ((z:ℝ)+1))^2) + e₁

theorem variance_bound {U L z D : ℕ} {e₁ e₂ : ℝ}
    (hw : Kernel A w) (hs : Scale X H A)
    (hu : 1 ≤ U) (hL : U < L^2) (hx : L * U^2 ≤ X-3*H)
    (hz : 1 ≤ z) (hzL : z < L) (hz4 : z^4 ≤ L)
    (hH : z^4 * U ≤ 3*H) (hD : U < 2^D * L)
    (h1 : PrimeReduction.typeI X (3*H) U (test X H A w) ≤ e₁)
    (h2 : |PrimeReduction.typeII X (3*H) U (test X H A w)| ≤ e₂) :
    ∑ y ∈ centers X H, (fluct X H A w y)^2 ≤ sieveError X H z D e₁ e₂ := by
  have ht := PrimeReduction.weighted_bound (show (0:ℝ) ≤ 192 by norm_num)
    (fun n _ => test_bound hw hs n) hu hL hx hz hzL hz4 hH hD h1 h2
  have hm := (mean_le_typeI hu _).trans h1
  rw [variance hw hs,sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht)
    (Real.log_pos hs.pos).le) ((neg_le_abs _).trans hm)

/-- Equal weights on pairs of shifts, added together. -/
def triangle (B i : ℕ) : ℝ :=
  (∑ j ∈ range B, ∑ k ∈ range B, if i = j+k then (1:ℝ) else 0) / ((B:ℝ)*B)

theorem triangle_kernel {B : ℕ}
    (hb : 0 < B) (ha : 2*B ≤ A+2) (hb' : A+1 ≤ 3*B) :
    Kernel A (triangle B) := by
  have hb0 : (0:ℝ) < B := by exact_mod_cast hb
  constructor
  · intro i _
    unfold triangle
    apply div_nonneg _ (mul_pos hb0 hb0).le
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro k _
    split <;> norm_num
  · intro i _
    have he : ∀ j : ℕ, (∑ k ∈ range B, if i = j+k then (1:ℝ) else 0) ≤ 1 := by
      intro j
      calc
        _ ≤ ∑ k ∈ range B, if i-j=k then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro k _
          split_ifs <;> norm_num
          omega
        _ ≤ 1 := by rw [sum_ite_eq]; split <;> norm_num
    unfold triangle
    apply le_trans (div_le_div_of_nonneg_right
      (sum_le_sum (s := range B) (fun j _ => he j)) (mul_pos hb0 hb0).le)
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [div_le_div_iff₀ (mul_pos hb0 hb0) (by positivity)]
    have hh : (A:ℝ)+1 ≤ 3*(B:ℝ) := by exact_mod_cast hb'
    nlinarith only [mul_le_mul_of_nonneg_left hh hb0.le]
  · unfold triangle
    rw [← sum_div, sum_comm]
    have h : (∑ j ∈ range B, ∑ i ∈ range (A+1), ∑ k ∈ range B,
        if i = j+k then (1:ℝ) else 0) = ∑ _j ∈ range B, ∑ _k ∈ range B, (1:ℝ) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))]
    rw [h]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact div_self (mul_pos hb0 hb0).ne'

/-- All the required parameter inequalities and analytic estimates at X. -/
structure Certificate (X : ℕ) where
  H : ℕ
  A : ℕ
  w : ℕ → ℝ
  U : ℕ
  L : ℕ
  z : ℕ
  D : ℕ
  e₁ : ℝ
  e₂ : ℝ
  kernel : Kernel A w
  scale : Scale X H A
  H_pos : 0 < H
  short : 10000*H ≤ X
  long : X ≤ H*H
  cubic : 2700*(H*H*H) ≤ X*X
  A_lo : 1000*H*A ≤ X
  A_hi : X < 1000*H*(A+1)
  U_lo : 1 ≤ U
  U_hi : U < L^2
  product : L * U^2 ≤ X-3*H
  z_lo : 1 ≤ z
  z_hi : z < L
  z_four : z^4 ≤ L
  z_width : z^4 * U ≤ 3*H
  bands : U < 2^D * L
  linear : PrimeReduction.typeI X (3*H) U (test X H A w) ≤ e₁
  bilinear : PrimeReduction.BilinearBound X (3*H) U (test X H A w) e₂
  saving : 5000 * sieveError X H z D e₁
    (((Nat.log 2 (X+3*H):ℝ)+2)*e₂) ≤ (H:ℝ)

/-- It remains to obtain these estimates uniformly in the indicated range.
This is an explicit hypothesis. -/
def Estimates : Prop := ∃ X₀, ∀ X : ℕ, X₀ ≤ X → Nonempty (Certificate X)

theorem local_of_estimates (h : Estimates) : LocalPrimes := by
  obtain ⟨X₀, h₀⟩ := h
  refine ⟨X₀,fun X hX => ?_⟩
  obtain ⟨c⟩ := h₀ X hX
  have hv := variance_bound c.kernel c.scale c.U_lo c.U_hi c.product
    c.z_lo c.z_hi c.z_four c.z_width c.bands c.linear
    (PrimeReduction.typeII_le_of_bilinear c.bilinear)
  obtain ⟨B,hB,hp⟩ := bad_bound
    ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 5000)).trans c.saving)
  exact ⟨c.H,c.A,B,c.H_pos,c.short,c.long,c.cubic,c.A_lo,c.A_hi,hB,hp⟩

theorem infinite_of_estimates (h : Estimates) :
    Set.Infinite Erdos470.PrimitiveWeird :=
  infinite_of_localPrimes (local_of_estimates h)

theorem odd_of_estimates (h : Estimates)
    (hb : ∀ M, ∃ m : ℕ, M ≤ m ∧ Odd m ∧ (∑ d ∈ m.divisors, d)+1 = 2*m) :
    ∃ n : ℕ, n.Weird ∧ Odd n := odd_of_localPrimes (local_of_estimates h) hb

#print axioms variance
#print axioms variance_bound
#print axioms triangle_kernel
#print axioms local_of_estimates
#print axioms infinite_of_estimates
#print axioms odd_of_estimates

end Erdos470.Smoothing
end
