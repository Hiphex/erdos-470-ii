module

public import Weird470.RoughFactors
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

variable {n d m e z N : ℕ} {L : ℝ}

theorem Rough.coprime (h : Rough z n) (hd : 0 < d) (hz : d ≤ z) :
    n.Coprime d :=
  Nat.coprime_of_dvd fun p hp hpn hpd => h p hp ((Nat.le_of_dvd hd hpd).trans hz) hpn

theorem rough_decomp (h : Rough z n) (h' : Rough z m) (hn : 0 < n) (_hm : 0 < m)
    (hd : 0 < d) (he : 0 < e) (hd' : d ≤ z) (he' : e ≤ z)
    (hh : n*d = m*e) : n = m ∧ d = e := by
  have h₁ : n ∣ m := (h.coprime he he').dvd_of_dvd_mul_right
    (by rw [← hh]; exact dvd_mul_right _ _)
  have h₂ : m ∣ n := (h'.coprime hd hd').dvd_of_dvd_mul_right
    (by rw [hh]; exact dvd_mul_right _ _)
  have heq := Nat.dvd_antisymm h₁ h₂
  subst m
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hn hh⟩

def tilt (L : ℝ) (n : ℕ) := exp (-(log (n:ℝ))/L)
def recip (L : ℝ) (n : ℕ) := tilt L n / n

lemma tilt_pos (L : ℝ) (n : ℕ) : 0 < tilt L n := exp_pos _
lemma recip_nonneg (L : ℝ) (n : ℕ) : 0 ≤ recip L n :=
  div_nonneg (tilt_pos L n).le (by positivity)

lemma tilt_mul (L : ℝ) (hn : 0 < n) (hm : 0 < m) :
    tilt L (n*m) = tilt L n * tilt L m := by
  rw [tilt,tilt,tilt,Nat.cast_mul,log_mul (by positivity) (by positivity),neg_add,add_div,exp_add]

lemma recip_mul (L : ℝ) (n m : ℕ) : recip L (n*m) = recip L n * recip L m := by
  by_cases hn : n = 0
  · simp [recip,hn]
  by_cases hm : m = 0
  · simp [recip,hm]
  rw [recip,recip,recip,tilt_mul L (by omega) (by omega),Nat.cast_mul,div_mul_div_comm]

lemma tilt_drop (hL : 0 < L) (hn : 0 < n) :
    recip L (n+1) ≤ L*(tilt L n - tilt L (n+1)) := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  have hy : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hq := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hq
  have h' : 1/((n+1:ℕ):ℝ) ≤ log ((n+1:ℕ):ℝ) - log (n:ℝ) := by
    have he : 1/((n+1:ℕ):ℝ) + (n:ℝ)/((n+1:ℕ):ℝ) = 1 := by
      rw [← add_div,Nat.cast_succ,add_comm,div_self (by positivity)]
    linarith only [hq,he]
  have ha := (div_le_div_of_nonneg_right h' hL.le).trans
    (by linarith only [add_one_le_exp ((log ((n+1:ℕ):ℝ) - log (n:ℝ))/L)] :
      (log ((n+1:ℕ):ℝ) - log (n:ℝ))/L ≤
        exp ((log ((n+1:ℕ):ℝ) - log (n:ℝ))/L) - 1)
  have he := (div_le_iff₀ hL).mp ha
  have heq : tilt L (n+1) * exp ((log ((n+1:ℕ):ℝ) - log (n:ℝ))/L) = tilt L n := by
    unfold tilt
    rw [← exp_add]
    congr 1
    ring
  unfold recip
  have hg := mul_le_mul_of_nonneg_left he (tilt_pos L (n+1)).le
  rw [← mul_div_assoc,mul_one,← mul_assoc,mul_sub,heq,mul_one,mul_comm _ L] at hg
  exact hg

lemma sum_recip (hL : 0 < L) (N : ℕ) :
    (∑ n ∈ Icc 1 N, recip L n) ≤ 1+L := by
  by_cases hn : N = 0
  · simpa [hn] using (show (0:ℝ) ≤ 1+L by positivity)
  have he : (∑ n ∈ Icc 1 N, recip L n) ≤ 1 + L*(1 - tilt L N) := by
    induction N with
    | zero => contradiction
    | succ n ih =>
      by_cases h : n = 0
      · simp [h,recip,tilt]
      rw [sum_Icc_succ_top (by omega)]
      linarith only [ih h,tilt_drop hL (by omega : 0<n)]
  linarith only [he,mul_pos hL (tilt_pos L N)]

def sift (z N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (Rough z)

@[simp] theorem mem_sift : n ∈ sift z N ↔ 1 ≤ n ∧ n ≤ N ∧ Rough z n := by
  classical
  simp [sift,and_assoc]

theorem rough_inject (hL : 0 < L) (z N : ℕ) :
    (∑ n ∈ sift z N, recip L n) * (∑ d ∈ Icc 1 z, recip L d) ≤ 1+L := by
  let S := (sift z N) ×ˢ (Icc 1 z)
  let f (v : ℕ × ℕ) := v.1*v.2
  have hi : Set.InjOn f ↑S := by
    rintro ⟨n,d⟩ h ⟨m,e⟩ h' heq
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨h₃,h₄⟩ := mem_product.mp h'
    obtain ⟨hn,_,hN⟩ := mem_sift.mp h₁
    obtain ⟨hm,_,hM⟩ := mem_sift.mp h₃
    obtain ⟨hd,hd'⟩ := mem_Icc.mp h₂
    obtain ⟨he,he'⟩ := mem_Icc.mp h₄
    exact Prod.ext_iff.mpr (rough_decomp hN hM hn hm hd he hd' he' heq)
  have hu : S.image f ⊆ Icc 1 (N*z) := by
    intro r hr
    obtain ⟨⟨n,d⟩,h,rfl⟩ := mem_image.mp hr
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hn,hn',_⟩ := mem_sift.mp h₁
    obtain ⟨hd,hd'⟩ := mem_Icc.mp h₂
    exact mem_Icc.mpr ⟨Nat.mul_pos hn hd,Nat.mul_le_mul hn' hd'⟩
  have he := (sum_le_sum_of_subset_of_nonneg hu
    (fun i _ _ => recip_nonneg L i)).trans (sum_recip hL _)
  rw [sum_image hi,show S = _ from rfl,sum_product] at he
  simpa only [f,recip_mul,← mul_sum,← sum_mul] using he

lemma log_harmonic (z : ℕ) :
    log ((z:ℝ)+1) ≤ ∑ d ∈ Icc 1 z, 1/(d:ℝ) := by
  have h := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

lemma recip_lower (hL : 0 < L) (h : log ((z:ℝ)+1) ≤ L) :
    exp (-1) * log ((z:ℝ)+1) ≤ ∑ d ∈ Icc 1 z, recip L d := by
  apply (mul_le_mul_of_nonneg_left (log_harmonic z) (exp_pos _).le).trans
  rw [mul_sum]
  refine sum_le_sum ?_
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  rw [← mul_div_assoc,mul_one,recip]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [tilt,Real.exp_le_exp,le_div_iff₀ hL]
  have he := (log_le_log (by positivity : (0:ℝ)<d)
    (show (d:ℝ) ≤ (z:ℝ)+1 by exact (Nat.cast_le.mpr hd').trans (by linarith))).trans h
  linarith

theorem rough_mass {z : ℕ} (hz : 1 ≤ log ((z:ℝ)+1)) (N : ℕ) :
    (∑ n ∈ sift z N, recip (log ((z:ℝ)+1)) n) ≤ 2*exp 1 := by
  let L := log ((z:ℝ)+1)
  have hL : 0 < L := zero_lt_one.trans_le hz
  have h := rough_inject hL z N
  have hx := mul_le_mul_of_nonneg_left (recip_lower hL (z:=z) le_rfl)
    (sum_nonneg (s:=sift z N) (fun i _ => recip_nonneg L i))
  apply le_of_mul_le_mul_right _ (mul_pos (exp_pos (-1)) hL)
  apply (hx.trans h).trans
  rw [← mul_assoc, mul_assoc 2,← Real.exp_add]
  simp only [add_neg_cancel, Real.exp_zero, mul_one]
  linarith

end Erdos470.Elementary
end
