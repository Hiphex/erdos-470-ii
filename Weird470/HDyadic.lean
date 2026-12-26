module

public import Weird470.HSlope

/-!
# Harmonic sums on dyadic ranges

A block with real endpoints (N,T] is written as a natural interval closed on
the left and open on the right. This permits both differencing and gluing.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def cut (x : ℝ) : ℕ := ⌊x⌋₊+1
def block (x y : ℝ) := Ico (cut x) (cut y)

theorem cut_mono {x y : ℝ} (h : x ≤ y) : cut x ≤ cut y :=
  Nat.succ_le_succ (Nat.floor_mono h)

theorem lt_cut (x : ℝ) : x < (cut x : ℝ) := by
  rw [cut, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem cut_le {x : ℝ} (hx : 0 ≤ x) : (cut x : ℝ) ≤ x + 1 := by
  rw [cut, Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le hx) le_rfl

theorem mem_block {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} :
    n ∈ block x y ↔ x < (n:ℝ) ∧ (n:ℝ) ≤ y := by
  rw [block, mem_Ico, cut, cut, Nat.lt_succ_iff, Nat.succ_le_iff, Nat.floor_lt hx,
    Nat.le_floor_iff hy]

theorem band_eq_block (X : ℕ) (a b : ℝ) : band X a b = block ((X:ℝ)^a) ((X:ℝ)^b) := by
  ext i
  simp only [band, block, mem_Ioc, mem_Ico, cut]
  omega

theorem dyadic_card {N T : ℝ} (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N) :
    ((block N T).card : ℝ) ≤ 3*N := by
  rw [block, Nat.card_Ico, Nat.cast_sub (cut_mono hT)]
  linarith [cut_le (show 0 ≤ T by linarith),lt_cut N]

theorem dyadic_sum {F : ℕ → ℂ} {B C N T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hN : 0 < N) (hT : N ≤ T)
    (H : ∀ D L, N ≤ D → D ≤ L → L ≤ T → L ≤ 2*D →
      ‖∑ n ∈ block D L, F n‖ ≤ B + C / D)
    (k : ℕ) (hk : T ≤ N * 2^k) :
    ‖∑ n ∈ block N T, F n‖ ≤ k*B + 2*C/N := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero, mul_one] at hk
    rw [hk.antisymm hT, block, Ico_self, sum_empty, norm_zero]
    positivity
  | succ k ih =>
    by_cases h : T ≤ 2*N
    · refine (H N T le_rfl hT le_rfl h).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, mul_div_assoc]
      linarith [show 0 ≤ (k:ℝ)*B by positivity, show 0 ≤ C/N by positivity]
    have h' := (lt_of_not_ge h).le
    have hn : N ≤ 2*N := by linarith
    have h₂ := ih (N := 2*N) (by positivity) h'
      (fun D L hd => H D L (hn.trans hd)) (by rw [pow_succ] at hk; linarith)
    have h₁ := H N (2*N) le_rfl hn h' le_rfl
    unfold block at *
    rw [← sum_Ico_consecutive F (cut_mono hn) (cut_mono h')]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [Nat.cast_succ]
    field_simp
    ring

theorem dyadic_sum_log {F : ℕ → ℂ} {B C N T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hN : 1 ≤ N) (hT : N ≤ T)
    (H : ∀ D L, N ≤ D → D ≤ L → L ≤ T → L ≤ 2*D →
      ‖∑ n ∈ block D L, F n‖ ≤ B + C / D) :
    ‖∑ n ∈ block N T, F n‖ ≤ (1 + log T / log 2)*B + 2*C/N := by
  have ht : 1 ≤ T := hN.trans hT
  have htp : 0 < T := by linarith
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  let k := cut (log T / log 2)
  have hkk : log T < k * log 2 := (div_lt_iff₀ hl).mp (lt_cut _)
  have hk : T ≤ N * 2^k := by
    rw [← log_pow] at hkk
    exact ((log_lt_log_iff htp (by positivity)).mp hkk).le.trans
      (le_mul_of_one_le_left (by positivity) hN)
  refine (dyadic_sum hB hC (by linarith : 0 < N) hT H k hk).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((cut_le (div_nonneg (log_nonneg ht) hl.le)).trans_eq (add_comm _ _)) hB) le_rfl


theorem reciprocal_amp {s : Finset ℕ} {N : ℝ} (hN : 0 < N)
    (hs : ∀ i ∈ s, N ≤ (i:ℝ)) :
    Amp s (fun i => (i:ℂ)⁻¹) N⁻¹ (N^2)⁻¹ := by
  constructor
  · intro i hi
    rw [norm_inv, Complex.norm_natCast]
    exact (inv_le_inv₀ (hN.trans_le (hs i hi)) hN).mpr (hs i hi)
  · intro i hi hi'
    have h₀ := hs i hi
    have h₁ := hs (i+1) hi'
    have hpos : 0 < i := Nat.cast_pos.mp (hN.trans_le h₀)
    rw [inv_sub_inv (a := ((i+1:ℕ):ℂ)) (b := (i:ℂ))
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (Nat.cast_ne_zero.mpr hpos.ne'), norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one,
      show (i:ℂ) - (i+1) = -1 by ring, norm_neg, norm_one, one_div]
    refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
    rw [sq]
    exact mul_le_mul h₁ h₀ hN.le (by positivity)

theorem reciprocal_block_amp {N T : ℝ} (hN : 0 < N) (hT : N ≤ T) :
    Amp (block N T) (fun i => (i:ℂ)⁻¹) N⁻¹ (N^2)⁻¹ :=
  reciprocal_amp hN (fun _ hi => ((mem_block hN.le (hN.le.trans hT)).mp hi).1.le)

theorem dyadic_trivial {N T : ℝ} (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (φ : ℕ → ℝ) :
    ‖∑ n ∈ block N T, (n:ℂ)⁻¹ * phase (φ n)‖ ≤ 3 := by
  have hp : 0 < N := by linarith
  exact (amp_trivial (reciprocal_block_amp hp hT) φ).trans
    ((mul_le_mul_of_nonneg_right (dyadic_card hN hT hT') (inv_nonneg.mpr hp.le)).trans_eq
      (by field_simp))

end Erdos470.Elementary
end
