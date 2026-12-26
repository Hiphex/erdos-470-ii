module

public import Weird470.BrunEnergy

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}


variable {R : ℕ} {W a : ℝ}

def scale (W : ℝ) (c : ℕ → ℝ) (d : ℕ) := W*c d

lemma scale_sum (W : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    divisorSum R (scale W c) n = W * divisorSum R c n := by
  simp [scale,divisorSum,mul_sum]

lemma scale_mean (W : ℝ) (c : ℕ → ℝ) :
    average R (scale W c) = W * average R c := by
  simp only [scale,average,mul_sum,← mul_div_assoc]

lemma scale_denom (W : ℝ) (c : ℕ → ℝ) (r : ℕ) :
    atDenom R (scale W c) r = W * atDenom R c r := by
  simp only [scale,atDenom,mul_sum,← mul_div_assoc]

lemma scale_energy (W : ℝ) (c : ℕ → ℝ) :
    energy R (scale W c) = W^4 * energy R c := by
  unfold energy
  rw [mul_sum]
  exact sum_congr rfl (fun r _ => by rw [scale_denom,mul_pow]; ring)

def cost (a : ℝ) := max 1 (max (8/a) (energyConst * (8/a)^4))

lemma Pack.major (b : Pack z.primesLE z L 1 u v) (hL : 1 ≤ L) (hz : 2 ≤ z)
    (hR : z^(20*L) ≤ R) (ha : 0 < a) (hW : 0 < W) (hs : W ≤ z)
    (hh : a*W ≤ log ((z:ℝ)+1)) :
    Majorant R (scale W (encode z.primesLE u)) (cost a) ∧
    ∀ n, W * rho z n ≤ divisorSum R (scale W (encode z.primesLE u)) n := by
  have hp := primeSet_primesLE z
  have hw := b.weights hz hL le_rfl hR
  have h₁ := pack_range hz hL hR
  have hm : z^(4*L+6) ≤ R := (Nat.le_mul_of_pos_right _ (by omega)).trans h₁
  have h₂ : W * mean z.primesLE u ≤ 8/a := by
    rw [le_div_iff₀ ha,show W * mean z.primesLE u * a = mean z.primesLE u * (a*W) by ring]
    exact (le_div_iff₀ (by positivity : 0 < a*W)).mp
      ((b.sup_bounds (by omega) le_rfl).1.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh))
  have h₃ : ∀ n, W * rho z n ≤ divisorSum R (scale W (encode z.primesLE u)) n := by
    intro n
    rw [scale_sum]
    exact mul_le_mul_of_nonneg_left (hw.upper n) hW.le
  refine ⟨⟨fun n => (mul_nonneg hW.le (rho_nonneg z n)).trans (h₃ n),?_,?_,?_⟩,h₃⟩
  · simp only [scale,abs_mul,abs_of_pos hW,← mul_sum]
    have hh' := encode_mass hp b.supU hm (by norm_num) b.sizeU
    rw [mul_one] at hh'
    rw [mul_comm]
    exact (mul_le_mul hh' hs hW.le (by positivity)).trans (by exact_mod_cast h₁)
  · rw [scale_mean,encode_mean hp b.supU hm]
    exact h₂.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [scale_energy]
    have hmu := hp.nonneg.trans (b.bracket.bounds hp).1
    apply (mul_le_mul_of_nonneg_left (encode_energy hp b.supU hm b.specU)
      (by positivity : 0 ≤ W^4)).trans
    rw [mul_left_comm,← mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hW.le hmu) h₂ 4)
      energyConst_nonneg).trans ((le_max_right _ _).trans (le_max_right _ _))

end Brun

theorem eventually_log_floor {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ ⌊(X:ℝ)^a⌋₊ ∧ log (X:ℝ) ≤ (⌊(X:ℝ)^a⌋₊:ℝ) := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop ha).bound
    (by norm_num : (0:ℝ)<1/2)),(tendsto_rpow_atTop ha |>.comp ht).eventually
      (eventually_ge_atTop 2)] with X hX h
  change (2:ℝ) ≤ (X:ℝ)^a at h
  change ‖log (X:ℝ)‖ ≤ (1/2:ℝ)*‖(X:ℝ)^a‖ at hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ (X:ℝ)^a)] at hX
  exact ⟨Nat.le_floor (by simpa using h),
    by linarith [le_abs_self (log (X:ℝ)), Nat.lt_floor_add_one ((X:ℝ)^a)]⟩

theorem hasMajorant {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∃ c, Majorant ⌊(X:ℝ)^κ⌋₊ c C ∧
      ∀ n, log (X:ℝ) * rho ⌊(X:ℝ)^δ⌋₊ n ≤ divisorSum ⌊(X:ℝ)^κ⌋₊ c n := by
  let L := ⌈40+16*exp 1⌉₊
  have hL : 40+16*exp 1 ≤ L := Nat.le_ceil _
  have hl : 1 ≤ L := by
    have hr : (1:ℝ) ≤ L := by linarith [exp_pos 1]
    exact_mod_cast hr
  let a := min δ (κ/((20*L:ℕ):ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hs : a*((20*L:ℕ):ℝ) ≤ κ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨Brun.cost a,le_max_left _ _,?_⟩
  filter_upwards [eventually_log_floor ha,eventually_ge_atTop 2] with X hZ hX
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  obtain ⟨hz,hW⟩ := hZ
  have hR : ⌊(X:ℝ)^a⌋₊^(20*L) ≤ ⌊(X:ℝ)^κ⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^a)) _).trans
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hs
  obtain ⟨u,v,b⟩ := Brun.pack (by omega : 1 ≤ ⌊(X:ℝ)^a⌋₊) (le_refl (1:ℝ)) hL
  have hh : a*log (X:ℝ) ≤ log ((⌊(X:ℝ)^a⌋₊:ℝ)+1) := by
    rw [← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  have hpos := Real.log_pos hx
  obtain ⟨hm,hs'⟩ := b.major hl hz hR ha hpos hW hh
  have hz' : ⌊(X:ℝ)^a⌋₊ ≤ ⌊(X:ℝ)^δ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le (min_le_left _ _))
  exact ⟨_,hm,fun n => (mul_le_mul_of_nonneg_left (rho_mono hz' n) hpos.le).trans (hs' n)⟩


end Erdos470.Elementary
end
