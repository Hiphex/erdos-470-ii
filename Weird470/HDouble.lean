module

public import Weird470.HUniform

/-!
# The bilinear estimate with arbitrary periodic coefficients

Freeze the first logarithmic coordinate on a short bin. The remaining
inner sum is a periodic function of the first integer. Dividing it by
its uniform bound makes it an admissible multiplier in the outer sum.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def sectionWave (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u x : ℝ) (d : ℕ) : ℂ :=
  waveSum X (a-x) (b-x) (fun m => ξ (d*m)) u

def doubleTerm (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) (d : ℕ) : ℂ :=
  sectionWave X a b ξ u (logIndex X d) d * wave X u d

def doubleWave (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ d ∈ band X 0 b, doubleTerm X a b ξ u d

def firstWave (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (logIndex X n:ℂ) * (ξ n * wave X u n)

variable {q X : ℕ} {C t D a b x y u ε : ℝ} {ξ : ℕ → ℂ}

private theorem section_wave_estimate (hξ : Twist q ξ) (hD : 0 ≤ D)
    (he : 0 < ε) (h : UniformWave q C t D b ε X)
    (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C) (hab : a ≤ b) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ b) :
    ‖∑ d ∈ band X x y, sectionWave X a b ξ u x d * wave X u d‖ ≤
      (D*(b-a)+ε)*(D*(y-x)+ε) := by
  let g := sectionWave X a b ξ u x
  let A := D*(b-a)+ε
  have ha : 0 < A := add_pos_of_nonneg_of_pos (mul_nonneg hD (sub_nonneg.mpr hab)) he
  have hac : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hg : Twist q (fun d => g d / (A:ℂ)) := by
    constructor
    · intro d
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_iff₀ ha,one_mul]
      exact (h (a-x) (b-x) (by linarith) (by linarith) _ (hξ.scale d) u ht hu).trans_eq
        (by unfold A; ring)
    · intro d e hde
      unfold g sectionWave waveSum
      refine congrArg (fun z : ℂ => z/(A:ℂ)) (sum_congr rfl ?_)
      intro m _
      dsimp only
      rw [hξ.congr (d*m) (e*m) (by rw [Nat.mul_mod,Nat.mul_mod e m,hde])]
  have h₁ := h x y hxy hy _ hg u ht hu
  have h₂ : (∑ d ∈ band X x y, sectionWave X a b ξ u x d * wave X u d) =
      (A:ℂ) * waveSum X x y (fun d => g d/(A:ℂ)) u := by
    rw [waveSum,mul_sum]
    refine sum_congr rfl (fun d _ => ?_)
    rw [← mul_assoc,mul_div_cancel₀ _ hac]
  rw [h₂,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left h₁ ha.le

private theorem section_wave_error (hξ : Twist q ξ) (h : BandControl X ε)
    (hab : a ≤ b) (hxy : x ≤ y) (u : ℝ) :
    ‖(∑ d ∈ band X x y, sectionWave X a b ξ u x d * wave X u d) -
       ∑ d ∈ band X x y, doubleTerm X a b ξ u d‖ ≤ 2*(y-x+ε)^2 := by
  have hm := h.mass x y hxy
  have hp := (sum_nonneg (fun n _ => vm_nonneg X n)).trans hm
  rw [← sum_sub_distrib]
  have he : ∀ d ∈ band X x y,
      ‖sectionWave X a b ξ u x d * wave X u d - doubleTerm X a b ξ u d‖ ≤
        2*(y-x+ε)*vm X d := by
    intro d hd
    obtain ⟨_,hl,hu⟩ := mem_log_band h.base hd
    change x < logIndex X d at hl
    change logIndex X d ≤ y at hu
    unfold doubleTerm sectionWave
    rw [← sub_mul,norm_mul,norm_wave]
    apply mul_le_mul_of_nonneg_right _ (vm_nonneg _ _)
    exact (h.displace (show a-logIndex X d ≤ a-x by linarith)
      (show b-logIndex X d ≤ b-x by linarith) (by linarith) (by linarith)
      (hξ.scale d) u).trans (by linarith)
  refine (norm_sum_le_of_le _ he).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(y-x+ε))).trans_eq (by ring)


private theorem bin_cost {L r : ℝ} (_hD : 0 ≤ D) (hD' : D ≤ 1)
    (hl : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    2*(r+r^2)^2 + (D*L+r^2)*(D*r+r^2) ≤ D^2 * L * r + (L+10)*r^2 := by
  have h₁ : r^2 ≤ r := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ r+r^2)
    (show r+r^2 ≤ 2*r by linarith) 2
  have h₃ : D*r ≤ 1 := (mul_le_of_le_one_left hr hD').trans hr'
  have h₄ := mul_le_mul_of_nonneg_right hD' (show 0 ≤ L*r^2 by positivity)
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_right h₃ (sq_nonneg r),
    mul_le_mul_of_nonneg_right (h₁.trans hr') (sq_nonneg r)]

private theorem uniform_double_bins {r : ℝ} (hξ : Twist q ξ) (hD : 0 ≤ D) (hD' : D ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hc : BandControl X (r^2))
    (h : UniformWave q C t D b (r^2) X)
    (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C) (hab : a ≤ b) (n : ℕ) (hn : n*r ≤ b) :
    ‖∑ d ∈ band X 0 (n*r), doubleTerm X a b ξ u d‖ ≤
      n * (D^2 * (b-a) * r + (b-a+10)*r^2) := by
  induction n with
  | zero => simp [band]
  | succ n ih =>
    have hx : (n:ℝ)*r ≤ (n.succ:ℝ)*r := by rw [Nat.cast_succ]; linarith
    have hx' : 0 ≤ (n:ℝ)*r := by positivity
    have he := section_wave_estimate hξ hD (sq_pos_of_pos hr) h ht hu hab hx' hx hn
    have he' := section_wave_error hξ hc hab hx u
    rw [norm_sub_rev] at he'
    have h₁ := (norm_le_norm_sub_add _ _).trans (add_le_add he' he)
    rw [show (n.succ:ℝ)*r-(n:ℝ)*r = r by rw [Nat.cast_succ]; ring] at h₁
    rw [← band_split _ hc.base.le hx' hx]
    exact (norm_add_le _ _).trans ((add_le_add (ih (hx.trans hn))
      (h₁.trans (bin_cost hD hD' (sub_nonneg.mpr hab) hr.le hr'))).trans_eq
        (by push_cast; ring))


theorem Slope.double_bound (h : Slope q C t D) (hD : 0 ≤ D) (hD' : D ≤ 1)
    (hab : a ≤ b) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ,
      t ≤ |u| → |u| ≤ (X:ℝ)^C →
        ‖doubleWave X a b ξ u‖ ≤ D^2 * b * (b-a) + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max b ((b-a+10)*b^2/ε))
  have hn₁ := (le_max_left _ _).trans_lt hn
  have hn₂ := (le_max_right _ _).trans_lt hn
  have hp := hb.trans hn₁
  let r := b/n
  have hr : 0 < r := div_pos hb hp
  have hr' : r ≤ 1 := (div_le_one hp).mpr hn₁.le
  have hnr : (n:ℝ)*r = b := mul_div_cancel₀ _ hp.ne'
  filter_upwards [h b _ hb (sq_pos_of_pos hr),band_control (sq_pos_of_pos hr)]
    with X hX hc
  intro ξ hξ u ht hu
  have h₁ := uniform_double_bins hξ hD hD' hr hr' hc hX ht hu hab n hnr.le
  rw [hnr] at h₁
  refine h₁.trans ?_
  have h₂ : (n:ℝ)*((b-a+10)*r^2) ≤ ε := by
    have h₃ : (n:ℝ)*((b-a+10)*r^2) = (b-a+10)*b^2/n := by
      unfold r
      field_simp
    rw [h₃,div_le_iff₀ hp]
    linarith only [(div_lt_iff₀ he).mp hn₂]
  rw [mul_add,show (n:ℝ)*(D^2*(b-a)*r) = D^2*b*(b-a) by
    linear_combination D^2*(b-a)*hnr]
  exact add_le_add le_rfl h₂

theorem first_wave_approx (hc : BandControl X ε) (hξ : Twist q ξ) (hab : a ≤ b) (u : ℝ) :
    ‖(a:ℂ)*waveSum X a b ξ u - firstWave X a b ξ u‖ ≤
      (b-a)*(b-a+ε) := by
  rw [waveSum,firstWave,mul_sum,← sum_sub_distrib]
  have h (n : ℕ) (hn : n ∈ band X a b) :
      ‖(a:ℂ)*(ξ n * wave X u n) - (logIndex X n:ℂ)*(ξ n * wave X u n)‖ ≤
        (b-a)*vm X n := by
    obtain ⟨_,hl,hu⟩ := mem_log_band hc.base hn
    change a < logIndex X n at hl
    change logIndex X n ≤ b at hu
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hl.le)]
    exact mul_le_mul (by linarith) (hξ.wave_le _ _ _) (norm_nonneg _)
      (sub_nonneg.mpr hab)
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hc.mass _ _ hab) (sub_nonneg.mpr hab)

end Erdos470.Elementary
end
