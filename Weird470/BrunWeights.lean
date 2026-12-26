module

public import Weird470.BrunExpansion

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

variable {M R N : ℕ}

lemma aim_subsets (P : Finset ℕ) (x : ℕ → ℝ) :
    aim P x = ∑ S ∈ P.powerset, (-1:ℝ)^S.card * ∏ p ∈ S, x p := by
  unfold aim
  have h := prod_one_add (f:=fun p => -x p) P
  simpa only [sub_eq_add_neg,prod_neg] using h

lemma density_identity (z N : ℕ) (hd : rad z.primesLE ∣ N) :
    (∑ n ∈ Ioc 0 N, rho z n) = (N:ℝ)*density z.primesLE := by
  simp_rw [← aim_flag,aim_subsets]
  unfold density
  rw [aim_subsets,mul_sum,sum_comm]
  apply sum_congr rfl
  intro S hS
  have hp := (primeSet_primesLE z).sub (mem_powerset.mp hS)
  have hd' : rad S ∣ N := (rad_dvd (mem_powerset.mp hS)).trans hd
  simp_rw [prod_flag hp]
  rw [← mul_sum,sum_boole,Nat.Ioc_filter_dvd_card_eq_div,
      Nat.cast_div hd' (Nat.cast_ne_zero.mpr (rad_pos hp).ne'), prod_reci]
  ring

lemma density_upper (hz : 1 ≤ z) : density z.primesLE ≤ 4/log ((z:ℝ)+1) := by
  let N := rad z.primesLE * z^4
  have h₁ := rad_pos (primeSet_primesLE z)
  have h₂ : z^4 ≤ N := Nat.le_mul_of_pos_left _ h₁
  have h₃ : (0:ℝ)<N := by unfold N; positivity
  have hr := rho_upper 0 hz (le_refl z) h₂
  rw [zero_add,density_identity z N (dvd_mul_right _ _)] at hr
  apply le_of_mul_le_mul_left _ h₃
  rwa [← mul_div_assoc,mul_comm (N:ℝ) 4]

lemma Pack.sup_bounds (b : Pack z.primesLE z L A u v) (hz : 1 ≤ z) (ha : 1 ≤ A) :
    mean z.primesLE u ≤ 8/log ((z:ℝ)+1) ∧
      mean z.primesLE v ≤ 4*exp (-A*L)/log ((z:ℝ)+1) := by
  have hp := primeSet_primesLE z
  have hd := density_upper hz
  have he := b.tiny
  unfold small at he
  constructor
  · have h : mean z.primesLE v ≤ density z.primesLE :=
      he.trans (mul_le_of_le_one_left hp.nonneg (level_one ha L))
    linarith only [(b.bracket.bounds hp).2.1,h,hd,
      show 8/log ((z:ℝ)+1) = 2*(4/log ((z:ℝ)+1)) by ring]
  · refine he.trans ((mul_le_mul_of_nonneg_left hd (level_pos _ _).le).trans_eq ?_)
    unfold level
    ring

lemma pack_range (hz : 2 ≤ z) (hL : 1 ≤ L) (hR : z^(20*L) ≤ R) :
    z^(4*L+6)*z ≤ R := by
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right (by omega) (by omega : 4*L+6+1 ≤ 20*L)).trans hR

lemma Pack.weights (b : Pack z.primesLE z L A u v) (hz : 2 ≤ z) (hL : 1 ≤ L)
    (ha : 1 ≤ A) (hR : z^(20*L) ≤ R) :
    Weights z L R A (encode z.primesLE u) (encode z.primesLE v) := by
  have hp := primeSet_primesLE z
  have h₁ := pack_range hz hL hR
  have hm : z^(4*L+6) ≤ R := (Nat.le_mul_of_pos_right _ (by omega)).trans h₁
  have hcf : (z:ℝ) ≥ 1 := by exact_mod_cast (by omega : 1 ≤ z)
  have bounds := b.sup_bounds (by omega) ha
  constructor
  · intro n
    rw [encode_value hp b.supU hm,← aim_flag]
    exact (b.bracket.encloses _ (flag_reach _ n)).1
  · intro n
    rw [encode_value hp b.supU hm,encode_value hp b.supV hm,← aim_flag]
    exact (b.bracket.encloses _ (flag_reach _ n)).2
  · exact (encode_mass hp b.supU hm (by norm_num) b.sizeU).trans
      (by rw [mul_one]; exact_mod_cast hm)
  · exact (encode_mass hp b.supV hm (by positivity) b.sizeV).trans (by exact_mod_cast h₁)
  · rw [encode_mean hp b.supU hm]
    exact bounds.1
  · rw [encode_mean hp b.supV hm]
    exact bounds.2

end Brun

theorem hasWeights : HasWeights := by
  intro A hA
  let L₀ := ⌈40+16*exp A⌉₊
  have hL : 40+16*exp A ≤ L₀ := Nat.le_ceil _
  have hpos : 1 ≤ L₀ := by
    have hr : (1:ℝ) ≤ L₀ := by linarith [exp_pos A]
    exact_mod_cast hr
  refine ⟨L₀,hpos,?_⟩
  intro z L R hz hl hr
  have hL' := hL.trans (Nat.cast_le.mpr hl)
  obtain ⟨u,v,b⟩ := Brun.pack (by omega : 1 ≤ z) hA hL'
  exact ⟨_,_,b.weights hz (hpos.trans hl) hA hr⟩


end Erdos470.Elementary
end
