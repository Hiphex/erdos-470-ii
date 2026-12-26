module

public import Weird470.ProgressionBessel
public import Weird470.ProgressionDivisors

/-!
# Fourier samples with a fixed positive numerator

The fractions j/q are distinct as q ranges over [2j,Q]. The kernel
between two different samples has norm at most Q² divided by the
denominator difference. This avoids reducing any fraction.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic PrimeReduction.Lattice Erdos470.Smoothing

variable {Q X H A j q r : ℕ}

def sampleDenoms (Q j : ℕ) := (Icc 1 Q).filter (fun q => 2*j ≤ q)

def samplePoint (j q : ℕ) := (j:ℝ)/q

theorem sample_bound (hq : q ∈ sampleDenoms Q j) :
    0 ≤ samplePoint j q ∧ samplePoint j q ≤ 1/2 := by
  obtain ⟨hq,hj⟩ := mem_filter.mp hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
  unfold samplePoint
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hp]
  linarith only [show 2*(j:ℝ) ≤ q by exact_mod_cast hj]

private lemma interval_wave {t : ℝ} (ht : |t| ≤ 1/2) (a b : ℕ) :
    ‖∑ n ∈ Icc a b, phase (t*n)‖ * |t| ≤ 1 := by
  have he : (∑ n ∈ Icc a b, phase (t*n)) =
      phase (t*a)*box (b+1-a) t := by
    rw [show Icc a b = Ico a (b+1) by ext; simp only [mem_Icc,mem_Ico]; omega,
      sum_Ico_eq_sum_range,box,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add,mul_add,phase_add]
  rw [he,norm_mul,norm_phase,one_mul]
  exact box_bound _ ht

private lemma sample_offdiag (hj : 1 ≤ j)
    (hq : q ∈ sampleDenoms Q j) (hr : r ∈ sampleDenoms Q j)
    (hqr : q < r) (X H : ℕ) :
    waveGram (centers X H) (samplePoint j) q r ≤ (Q:ℝ)^2 * (↑(r-q):ℝ)⁻¹ := by
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp (mem_filter.mp hr).1
  obtain ⟨ha,hb⟩ := sample_bound hq
  obtain ⟨hc,hd⟩ := sample_bound hr
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq₁
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr₁
  have hQ' := hq'.trans_le (Nat.cast_le.mpr hq₂)
  have hp : 0 < (↑(r-q):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hqr
  have he : (↑(r-q):ℝ)/(Q:ℝ)^2 ≤ |samplePoint j q - samplePoint j r| := by
    apply le_trans _ (le_abs_self _)
    calc
      _ ≤ (j:ℝ)*(↑(r-q):ℝ)/(q*(r:ℝ)) := by
        have hden : (q:ℝ)*r ≤ (Q:ℝ)^2 := by rw [sq]; gcongr
        exact div_le_div₀ (by positivity) (le_mul_of_one_le_left hp.le (by exact_mod_cast hj))
          (by positivity) hden
      _ = _ := by
        rw [Nat.cast_sub hqr.le]
        unfold samplePoint
        field_simp
  have hg : waveGram (centers X H) (samplePoint j) q r *
      |samplePoint j q - samplePoint j r| ≤ 1 :=
    interval_wave (by rw [abs_le]; constructor <;> linarith only [ha,hb,hc,hd]) _ _
  apply le_of_mul_le_mul_right _ (show 0 < (↑(r-q):ℝ)/(Q:ℝ)^2 by positivity)
  exact ((mul_le_mul_of_nonneg_left he (waveGram_nonneg _ _ _ _)).trans hg).trans_eq
    (by field_simp)

private lemma sample_row (hj : 1 ≤ j) (hQ : Q ≤ 2*X+2) (hs : Scale X H A)
    (hq : q ∈ sampleDenoms Q j) :
    ∑ r ∈ sampleDenoms Q j, waveGram (centers X H) (samplePoint j) q r ≤
      (4*(H:ℝ)+1) + 2*(Q:ℝ)^2*logScale X := by
  let s := sampleDenoms Q j
  let G (r : ℕ) := waveGram (centers X H) (samplePoint j) q r
  have hdiag : G q ≤ 4*(H:ℝ)+1 := by
    have hc : (centers X H).card = 4*H+1 := by rw [centers,Nat.card_Icc]; have := hs.large; omega
    unfold G waveGram
    exact (norm_sum_le _ _).trans_eq (by simp [hc])
  have hleft : ∑ r ∈ s with r < q, G r ≤ (Q:ℝ)^2*logScale X := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_reciprocals hQ) (sq_nonneg _))
    rw [mul_sum]
    apply le_trans _ (sum_injective_nat (s := s.filter fun r => r < q)
      (f := fun i => (Q:ℝ)^2*(i:ℝ)⁻¹) (fun r => q-r) ?_ ?_ (fun _ _ => by positivity))
    · refine sum_le_sum fun r hr => ?_
      obtain ⟨hr,hlt⟩ := mem_filter.mp hr
      unfold G
      rw [waveGram_symm]
      exact sample_offdiag hj hr hq hlt X H
    · intro r hr
      have := (mem_filter.mp hr).2
      have := (mem_Icc.mp (mem_filter.mp hq).1).2
      rw [mem_Icc]
      omega
    · intro i hi k hk hik
      simp only [mem_coe,mem_filter] at hi hk
      dsimp at hik
      omega
  have hright : ∑ r ∈ s with ¬r < q, G r ≤ 4*(H:ℝ)+1 + (Q:ℝ)^2*logScale X := by
    rw [← sum_filter_add_sum_filter_not _ (fun r => r = q)]
    apply add_le_add
    · rw [sum_filter,sum_ite_eq',ite_eq_left (mem_filter.mpr ⟨hq,by omega⟩)]
      exact hdiag
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_reciprocals hQ) (sq_nonneg _))
    rw [mul_sum]
    apply le_trans _ (sum_injective_nat (s := (s.filter fun r => ¬r < q).filter fun r => ¬r = q)
      (f := fun i => (Q:ℝ)^2*(i:ℝ)⁻¹) (fun r => r-q) ?_ ?_ (fun _ _ => by positivity))
    · refine sum_le_sum fun r hr => ?_
      obtain ⟨hr,hne⟩ := mem_filter.mp hr
      obtain ⟨hr,hge⟩ := mem_filter.mp hr
      exact sample_offdiag hj hq hr (by omega) X H
    · intro r hr
      obtain ⟨hr,hne⟩ := mem_filter.mp hr
      obtain ⟨hr,hge⟩ := mem_filter.mp hr
      have := (mem_Icc.mp (mem_filter.mp hr).1).2
      rw [mem_Icc]
      omega
    · intro i hi k hk hik
      simp only [mem_coe,mem_filter] at hi hk
      dsimp at hik
      omega
  change ∑ r ∈ s, G r ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun r => r < q)]
  exact (add_le_add hleft hright).trans_eq (by ring)

theorem sample_energy (hj : 1 ≤ j) (hQ : Q ≤ 2*X+2) (hs : Scale X H A)
    {k : ℕ → ℝ} (hk : Kernel A k) :
    ∑ q ∈ sampleDenoms Q j, ‖wave (centers X H) (fluct X H A k) (samplePoint j q)‖^2 ≤
      ((4*(H:ℝ)+1)*192^2) * ((4*(H:ℝ)+1) + 2*(Q:ℝ)^2*logScale X) := by
  have hlog := logScale_pos X
  apply (wave_bessel (by positivity) (fun _ hq => sample_row hj hQ hs hq) _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : (centers X H).card = 4*H+1 := by rw [centers,Nat.card_Icc]; have := hs.large; omega
  apply (sum_le_card_nsmul _ _ (192^2) ?_).trans_eq
  · rw [nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  intro y hy
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (fluct_bound hk hs hy) 2


end Erdos470.Elementary
end
