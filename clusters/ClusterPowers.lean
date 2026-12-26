import ClusterCounts

/-!
# Powers in a cluster of primitive weird numbers
-/

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary
namespace Transfer
namespace Cluster
open Abundance

variable {X H A B y w i j p q m n t u b : ℕ} {e C : ℝ} {k : ℕ → ℝ}

lemma band (hm : 1 < (m:ℝ)) (he : 0 < e) (he' : e ≤ 0.001)
    (h : onScale (4*m-2) H e) :
    (m:ℝ)^(2/3-e) ≤ H ∧ (H:ℝ) ≤ 4*(m:ℝ)^(2/3-e/2) := by
  have hm' : 1 < m := by exact_mod_cast hm
  constructor
  · exact le_trans (rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (by omega : m ≤ 4*m-2)) (by linarith)) h.1
  · calc
      _ ≤ ((4*m-2:ℕ):ℝ)^(2/3-e/2) := h.2
      _ ≤ (4*(m:ℝ))^(2/3-e/2) := rpow_le_rpow (by positivity)
        (by exact_mod_cast (show 4*m-2 ≤ 4*m by omega)) (by linarith)
      _ ≤ _ := by
        rw [mul_rpow (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_right
          ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4)
            (by linarith : 2/3-e/2 ≤ 1)).trans_eq (rpow_one _)) (by positivity)

lemma powers {r : ℕ} (hm : 1 < (m:ℝ)) (he : 0 < e) (he' : e ≤ 0.001)
    (hL : 2000 ≤ (m:ℝ)^(e/4)) (hs : onScale (4*m-2) H e)
    (hl : m^r ≤ 500*H*n) (hu : H*n ≤ m^r) :
    (m:ℝ)^((r:ℝ)-2/3+e/4) ≤ n ∧ (n:ℝ) ≤ (m:ℝ)^((r:ℝ)-2/3+e) := by
  obtain ⟨h₁,h₂⟩ := band hm he he' hs
  have hl' : (m:ℝ)^r ≤ 500*(H:ℝ)*n := by exact_mod_cast hl
  have hu' : (H:ℝ)*n ≤ (m:ℝ)^r := by exact_mod_cast hu
  constructor
  · have hv : (m:ℝ)^((r:ℝ)-2/3+e/2) ≤ 2000*n := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^(2/3-e/2))
      calc
        _ = (m:ℝ)^r := by
          rw [← rpow_add (by positivity),show 2/3-e/2+((r:ℝ)-2/3+e/2)=(r:ℝ) by ring,
            rpow_natCast]
        _ ≤ _ := by linarith only [hl',mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) n)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2000)
    apply le_trans (mul_le_mul_of_nonneg_right hL (by positivity))
    rwa [← rpow_add (by positivity),show e/4+((r:ℝ)-2/3+e/4)=(r:ℝ)-2/3+e/2 by ring]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^(2/3-e))
    rw [← rpow_add (by positivity),show 2/3-e+((r:ℝ)-2/3+e)=(r:ℝ) by ring,rpow_natCast]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hu'

def Range (m : ℕ) (e : ℝ) (n : ℕ) : Prop :=
  PrimitiveWeird n ∧ n < 16*m^3 ∧
  (m:ℝ)^(4/3+e/4) ≤ excessOf n ∧ (excessOf n:ℝ) ≤ (m:ℝ)^(4/3+e) ∧
  (m:ℝ)^(7/3+e/4) ≤ ((16*m^3-n:ℕ):ℝ) ∧ ((16*m^3-n:ℕ):ℝ) ≤ (m:ℝ)^(7/3+e) ∧
  ∃ p q, Family m p q ∧ m*p*q=n ∧
    (m:ℝ)^(2/3-e) ≤ ((q-p:ℕ):ℝ) ∧ ((q-p:ℕ):ℝ) ≤ (m:ℝ)^(2/3-e/4)

lemma in_range (hm : 1 < (m:ℝ)) (he : 0 < e) (he' : e ≤ 0.001)
    (hL : 2000 ≤ (m:ℝ)^(e/4)) (hs : onScale (4*m-2) H e)
    (h : At m H n) : Range m e n := by
  obtain ⟨hw,p,q,rfl,hl⟩ := h
  have hexc := powers hm he he' hL hs hl.large
    (by linarith only [hl.small,Nat.zero_le (m^2)])
  have hd := powers (r:=3) (n:=16*m^3-m*p*q) hm he he' hL hs
    (by linarith only [hl.far,Nat.zero_le (m^3)])
    (by linarith only [hl.near,Nat.zero_le (m^3)])
  rw [Nat.cast_ofNat,show (2:ℝ)-2/3=4/3 by norm_num] at hexc
  rw [Nat.cast_ofNat,show (3:ℝ)-2/3=7/3 by norm_num] at hd
  obtain ⟨h₁,h₂⟩ := band hm he he' hs
  refine ⟨hw,hl.below,hexc.1,hexc.2,hd.1,hd.2,_,_,hl.family,rfl,?_,?_⟩
  · exact h₁.trans (Nat.cast_le.mpr hl.gap_lo.le)
  · have hi : ((q-p:ℕ):ℝ) ≤ 5*H := by exact_mod_cast hl.gap_hi
    calc
      _ ≤ 20*(m:ℝ)^(2/3-e/2) := by linarith only [hi,h₂]
      _ ≤ (m:ℝ)^(e/4)*(m:ℝ)^(2/3-e/2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = _ := by rw [← rpow_add (by positivity)]; congr 1; ring

theorem ranges :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 0.001 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ᶠ m : ℕ in atTop, (∑ d ∈ m.divisors, d)+1=2*m →
        ∃ T : Finset ℕ, (m:ℝ) ≤ (16*180000000/e)*log (m:ℝ)*T.card ∧
          ∀ n ∈ T, Range m e n := by
  obtain ⟨e₀,h₀,h₁,hb⟩ := snapshots
  refine ⟨e₀,h₀,h₁,?_⟩
  intro e he he₀
  filter_upwards [hb e he he₀,ev_pow_one,ev_pow (by positivity : 0 < e/4) 2000] with m h hm hL
  intro hσ
  obtain ⟨T,hT,ht⟩ := (h hσ).2
  refine ⟨T,hT,?_⟩
  intro n hn
  obtain ⟨H,hs,ha⟩ := ht n hn
  exact in_range hm he (he₀.trans h₁) hL hs ha

lemma scaled {a ε : ℝ} (hm : 1 < (m:ℝ)) (hX : X=16*m^3) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 < e) (he' : e ≤ 3*ε) (hL : 16 ≤ (m:ℝ)^(e/4))
    (hl : (m:ℝ)^(3*a+e/4) ≤ (n:ℝ)) (hu : (n:ℝ) ≤ (m:ℝ)^(3*a+e)) :
    (X:ℝ)^a ≤ n ∧ (n:ℝ) ≤ (X:ℝ)^(a+ε) := by
  have hX' : (X:ℝ) = 16*(m:ℝ)^3 := by exact_mod_cast hX
  rw [hX']
  constructor
  · apply le_trans _ hl
    rw [mul_rpow (by norm_num) (by positivity),← rpow_natCast_mul (by positivity),
      Nat.cast_ofNat, rpow_add (by positivity : 0 < (m:ℝ)),mul_comm (_^(3*a))]
    have h₀ := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 16 by norm_num) ha'
    rw [rpow_one] at h₀
    exact mul_le_mul_of_nonneg_right (h₀.trans hL) (by positivity)
  · apply hu.trans
    calc
      _ ≤ (m:ℝ)^(3*(a+ε)) := rpow_le_rpow_of_exponent_le hm.le (by linarith)
      _ = ((m:ℝ)^3)^(a+ε) := by rw [← rpow_natCast_mul (by positivity),Nat.cast_ofNat]
      _ ≤ _ := rpow_le_rpow (by positivity) (by linarith only [show (0:ℝ)≤(m:ℝ)^3 by positivity])
        (by linarith)

lemma count_scaled (hm : 1 < (m:ℝ)) (hX : X=16*m^3) (hC : 0 < C)
    (hc : (m:ℝ) ≤ C*log (m:ℝ)*n) :
    (X:ℝ)^((1:ℝ)/3) ≤ (3*C)*log (X:ℝ)*n := by
  have hX' : (X:ℝ) = 16*(m:ℝ)^3 := by exact_mod_cast hX
  have hx : (X:ℝ)^((1:ℝ)/3) ≤ 3*m := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos (by rw [hX'];positivity)
      (by positivity) (by norm_num)]
    norm_num
    linarith only [hX',show (0:ℝ)≤(m:ℝ)^3 by positivity]
  have hlog : log (m:ℝ) ≤ log (X:ℝ) := by
    apply log_le_log (by positivity)
    rw [hX']
    have h := pow_le_pow_right₀ hm.le (show 1 ≤ 3 by decide)
    simp only [pow_one] at h
    linarith only [h,show (0:ℝ)≤(m:ℝ)^3 by positivity]
  linarith only [hx,hc,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le)
    (Nat.cast_nonneg (α:=ℝ) n)]

/-- A positive multiple of X^(1/3) / log X primitive weird numbers in a
short window immediately below every large X = 2^(3k+4). Both the distance
to X and the excess have sharply localized exponents. -/
theorem near_powers {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^(3*k+4)
      ∃ T : Finset ℕ, (X:ℝ)^((1:ℝ)/3) ≤ C*log (X:ℝ)*T.card ∧
        ∀ n ∈ T, PrimitiveWeird n ∧ n.primeFactors.card=3 ∧ n < X ∧
          (X:ℝ)^((7:ℝ)/9) ≤ ((X-n:ℕ):ℝ) ∧ ((X-n:ℕ):ℝ) ≤ (X:ℝ)^(7/9+ε) ∧
          (X:ℝ)^((4:ℝ)/9) ≤ excessOf n ∧ (excessOf n:ℝ) ≤ (X:ℝ)^(4/9+ε) := by
  obtain ⟨e₀,h₀,_,h⟩ := ranges
  let e := min e₀ (3*ε)
  have he : 0 < e := lt_min h₀ (by positivity)
  have he' : e ≤ 3*ε := min_le_right _ _
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  refine ⟨3*(16*180000000/e),by positivity,?_⟩
  filter_upwards [ht.eventually (h e he (min_le_left _ _)),ht.eventually ev_pow_one,
    ht.eventually (ev_pow (by positivity : 0 < e/4) 16),eventually_gt_atTop 0]
    with k hh hm hL hk
  let m : ℕ := 2^k
  let X : ℕ := 2^(3*k+4)
  have hX : X=16*m^3 := by
    unfold X m
    rw [pow_add,mul_comm 3 k,pow_mul]
    ring
  have hσ := _root_.PrimitiveWeird.sigma_two_pow k
  rw [_root_.PrimitiveWeird.sigma_mathlib (by positivity)] at hσ
  obtain ⟨T,hT,ha⟩ := hh hσ
  refine ⟨T,count_scaled hm hX (by positivity) hT,?_⟩
  intro n hn
  obtain ⟨hw,hb,he₁,he₂,hr₁,hr₂,p,q,hf,hpq,_⟩ := ha n hn
  have hq := count_three_support hk hf
  rw [hpq] at hq
  have hex := scaled (a:=4/9) (n:=excessOf n) hm hX (by norm_num) (by norm_num) he he' hL
    (by rw [show (3:ℝ)*(4/9)=4/3 by norm_num]; exact he₁)
    (by rw [show (3:ℝ)*(4/9)=4/3 by norm_num]; exact he₂)
  have hdist := scaled (a:=7/9) (n:=X-n) hm hX (by norm_num) (by norm_num) he he' hL
    (by rw [show (3:ℝ)*(7/9)=7/3 by norm_num,hX]; exact hr₁)
    (by rw [show (3:ℝ)*(7/9)=7/3 by norm_num,hX]; exact hr₂)
  exact ⟨hw,hq,show n < X by rw [hX];exact hb,hdist.1,hdist.2,hex⟩

#check near_powers
#print axioms near_powers

end Cluster

end Transfer
end Erdos470.Elementary
end
