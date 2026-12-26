module

public import Weird470.HConvolution

/-!
# Removing the roughness condition on von Mangoldt sums
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

variable {X B₀ q z n d : ℕ} {a b δ ε x y u : ℝ} {ξ : ℕ → ℂ}

theorem band_subset_prefix (hx : 1 ≤ (X:ℝ)) (hy : y ≤ b) :
    band X x y ⊆ Icc 1 ⌊(X:ℝ)^b⌋₊ := by
  intro n hn
  exact mem_Icc.mpr ⟨positive_band hn,
    (mem_Ioc.mp hn).2.trans (Nat.floor_mono (rpow_le_rpow_of_exponent_le hx hy))⟩

theorem BandControl.prefix (hc : BandControl X ε) (hb : 0 ≤ b) :
    (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, vm X n) ≤ b + ε := by
  rw [← sum_zero_one hc.base.le hb (vm_one _)]
  simpa only [sub_zero] using hc.mass 0 b hb

theorem BandControl.slice (hc : BandControl X ε) (hb : 0 ≤ b) (hy : y ≤ b) :
    (∑ n ∈ band X x y, vm X n) ≤ b + ε :=
  (sum_le_sum_of_subset_of_nonneg (band_subset_prefix hc.base.le hy)
    (fun n _ _ => vm_nonneg _ n)).trans (hc.prefix hb)

theorem rho_prime_large (hp : n.Prime) (hz : z < n) : rho z n = 1 := by
  have hr : Rough z n := by
    intro p hpp hpz hpn
    have he := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hpn
    omega
  exact ite_eq_left hr

theorem rho_zero_small (hn : 1 < n) (hz : n ≤ z) : rho z n = 0 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact ite_eq_right (fun hr : Rough z n =>
    hr p hp ((Nat.le_of_dvd (by omega) hd).trans hz) hd)

def lostMass (X z n : ℕ) := (1-rho z n) * vm X n

theorem lostMass_nonneg (X z n : ℕ) : 0 ≤ lostMass X z n :=
  mul_nonneg (sub_nonneg.mpr (rho_le_one _ _)) (vm_nonneg _ _)

theorem lostMass_le (X z n : ℕ) : lostMass X z n ≤ vm X n :=
  mul_le_of_le_one_left (vm_nonneg _ _) (sub_le_self _ (rho_nonneg _ _))

theorem BandControl.loss_tail (hc : BandControl X ε) (hd : 0 ≤ δ) (hb : δ ≤ b) :
    (∑ n ∈ band X δ b, lostMass X ⌊(X:ℝ)^δ⌋₊ n) ≤ ε := by
  refine le_trans ?_ (hc.powers δ b hd hb)
  rw [sum_filter]
  apply sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · rw [ite_eq_right (not_not.mpr hp),lostMass,rho_prime_large hp (mem_Ioc.mp hn).1,
      sub_self,zero_mul]
  · rw [ite_eq_left hp]
    exact lostMass_le _ _ _

theorem BandControl.loss_prefix (hc : BandControl X ε) (hd : 0 ≤ δ) (hb : δ ≤ b) :
    (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, lostMass X ⌊(X:ℝ)^δ⌋₊ n) ≤ δ+2*ε := by
  rw [← band_prefix _ δ b _ hc.base.le hb]
  refine (add_le_add
    (sum_le_sum (fun i _ => lostMass_le _ _ i)) (hc.loss_tail hd hb)).trans ?_
  exact (add_le_add (hc.prefix hd) le_rfl).trans_eq (by ring)

theorem BandControl.loss_slice (hc : BandControl X ε) (hd : 0 ≤ δ) (hb : δ ≤ b)
    (hy : y ≤ b) :
    (∑ n ∈ band X x y, lostMass X ⌊(X:ℝ)^δ⌋₊ n) ≤ δ+2*ε :=
  (sum_le_sum_of_subset_of_nonneg (band_subset_prefix hc.base.le hy)
    (fun n _ _ => lostMass_nonneg _ _ n)).trans (hc.loss_prefix hd hb)


theorem sift_norm (hξ : Twist q ξ) (z n : ℕ) : ‖siftTwist z ξ n‖ ≤ 1 := by
  rw [siftTwist,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rho_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rho_le_one _ _)).trans (hξ.bound _)

theorem wave_loss_term (hξ : Twist q ξ) (X z n : ℕ) (u : ℝ) :
    ‖ξ n * wave X u n - siftTwist z ξ n * wave X u n‖ ≤ lostMass X z n := by
  rw [show ξ n * wave X u n - siftTwist z ξ n * wave X u n =
      ((1-rho z n:ℝ):ℂ) * (ξ n * wave X u n) by unfold siftTwist; push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (rho_le_one _ _))]
  exact mul_le_mul_of_nonneg_left (hξ.wave_le X u n) (sub_nonneg.mpr (rho_le_one _ _))

theorem wave_loss (hξ : Twist q ξ) (X z : ℕ) (a b u : ℝ) :
    ‖waveSum X a b ξ u - waveSum X a b (siftTwist z ξ) u‖ ≤
      ∑ n ∈ band X a b, lostMass X z n := by
  rw [waveSum,waveSum,← sum_sub_distrib]
  exact norm_sum_le_of_le _ (fun n _ => wave_loss_term hξ X z n u)

theorem BandControl.first_loss (hc : BandControl X ε)
    (hd : 0 ≤ δ) (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) :
    ‖firstWave X a b ξ u - firstWave X a b (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤ b*(δ+2*ε) := by
  have hb' := hd.trans hb
  rw [firstWave,firstWave,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hc.loss_slice (x := a) hd hb le_rfl) hb')
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logIndex_nonneg _ _)]
  exact mul_le_mul (mem_log_band hc.base hn).2.2 (wave_loss_term hξ X _ n u)
    (norm_nonneg _) hb'

private theorem section_sift (X z d : ℕ) (ξ : ℕ → ℂ) (a b x u : ℝ) :
    sectionWave X a b (siftTwist z ξ) u x d =
      (rho z d:ℂ) * waveSum X (a-x) (b-x) (siftTwist z (fun m => ξ (d*m))) u := by
  simp only [sectionWave,waveSum,mul_sum,siftTwist,rho_mul,Complex.ofReal_mul,mul_assoc]


private theorem BandControl.double_term_loss (hc : BandControl X ε)
    (hd : 0 ≤ δ) (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) (d : ℕ) :
    ‖doubleTerm X a b ξ u d - doubleTerm X a b (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u d‖ ≤
      (δ+2*ε) * vm X d + (b+ε) * lostMass X ⌊(X:ℝ)^δ⌋₊ d := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let A := sectionWave X a b ξ u (logIndex X d) d
  let B := waveSum X (a-logIndex X d) (b-logIndex X d)
    (siftTwist z (fun m => ξ (d*m))) u
  have hy : b-logIndex X d ≤ b := sub_le_self _ (logIndex_nonneg _ _)
  have h₁ : ‖A-B‖ ≤ δ+2*ε :=
    (wave_loss (hξ.scale d) X z _ _ _).trans (hc.loss_slice hd hb hy)
  have h₂ : ‖B‖ ≤ b+ε := by
    refine le_trans ?_ (hc.slice (x := a-logIndex X d) (hd.trans hb) hy)
    apply norm_sum_le_of_le
    intro m _
    rw [norm_mul,norm_wave]
    exact mul_le_of_le_one_left (vm_nonneg _ _) (sift_norm (hξ.scale d) z m)
  have h₃ : ‖A - (rho z d:ℂ) * B‖ ≤ δ+2*ε+(1-rho z d)*(b+ε) := by
    rw [show A - (rho z d:ℂ)*B = (A-B) + ((1-rho z d:ℝ):ℂ)*B by push_cast; ring]
    refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (rho_le_one _ _))]
    exact mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (rho_le_one _ _))
  rw [doubleTerm,doubleTerm, section_sift,← sub_mul,norm_mul,norm_wave]
  exact (mul_le_mul_of_nonneg_right h₃ (vm_nonneg _ _)).trans_eq
    (by unfold lostMass z; ring)

theorem BandControl.double_loss (hc : BandControl X ε) (he : 0 ≤ ε)
    (hd : 0 ≤ δ) (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) :
    ‖doubleWave X a b ξ u - doubleWave X a b (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤
      2*(b+ε)*(δ+2*ε) := by
  have hb' := hd.trans hb
  rw [doubleWave,doubleWave,← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (fun d _ => hc.double_term_loss hd hb hξ a u d)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hc.slice hb' le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left (hc.loss_slice hd hb le_rfl) (by positivity))).trans_eq (by ring)


theorem BandControl.selberg_loss (hc : BandControl X δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) :
    ‖firstWave X a b ξ u + doubleWave X a b ξ u‖ ≤
      (9*b+6)*δ + ‖roughRHS X ⌊(X:ℝ)^δ⌋₊ a b ξ u‖ := by
  have h₁ := hc.first_loss hd hb hξ a u
  have h₂ := hc.double_loss hd hd hb hξ a u
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_comm,rough_selberg_identity hc.base a (hd.trans hb)] at h₃
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (h₃.trans (by nlinarith)) le_rfl)

theorem sift_wave_small (X : ℕ) (δ x y : ℝ) (hy : y ≤ δ) (hx : 1 ≤ (X:ℝ))
    (ξ : ℕ → ℂ) (u : ℝ) :
    waveSum X x y (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u = 0 := by
  apply sum_eq_zero
  intro n hn
  rcases Nat.eq_or_lt_of_le (show 1 ≤ n from positive_band hn) with h | h
  · simp [← h]
  · have h₁ := (mem_Icc.mp (band_subset_prefix hx hy hn)).2
    simp [siftTwist,rho_zero_small h h₁]

theorem sift_wave_cancel {C t : ℝ} (hc : BandControl X ε)
    (h : UniformWave q C t 0 b ε X) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hξ : Twist q ξ) (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C)
    (hxy : x ≤ y) (hy : y ≤ b) :
    ‖waveSum X x y (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤ 2*ε := by
  have h₀ (r : ℝ) (hr : δ ≤ r) (hry : r ≤ y) :
      ‖waveSum X r y (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤ 2*ε := by
    have h₁ := h r y hry hy ξ hξ u ht hu
    have hsub : band X r y ⊆ band X δ y := by
      intro i hi
      exact mem_Ioc.mpr ⟨(Nat.floor_mono (rpow_le_rpow_of_exponent_le hc.base.le hr)).trans_lt
        (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
    have h₂ := (wave_loss hξ X ⌊(X:ℝ)^δ⌋₊ r y u).trans
      ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => lostMass_nonneg _ _ n)).trans
        (hc.loss_tail hd (hr.trans hry)))
    rw [norm_sub_rev] at h₂
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
  rcases le_total y δ with h | h
  · rw [sift_wave_small X δ x y h hc.base.le,norm_zero]
    positivity
  rcases le_total δ x with h' | h'
  · exact h₀ x h' hxy
  rw [← wave_add hc.base.le h' h,sift_wave_small X δ x δ le_rfl hc.base.le,zero_add]
  exact h₀ δ le_rfl h

end Erdos470.Elementary
end
