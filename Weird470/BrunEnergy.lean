module

public import Weird470.BrunWeights

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}


variable {M R : ℕ}

def unitCost := (base ^ 4) ^ ⌈base ^ 4⌉₊
def energyConst := unitCost * ∑' r : ℕ, 1/(r:ℝ)^2

lemma unitCost_pos : 0 < unitCost :=
  pow_pos (pow_pos base_pos _) _

lemma energyConst_nonneg : 0 ≤ energyConst := mul_nonneg unitCost_pos.le (tsum_nonneg fun i => by positivity)

lemma card_cost (ht : primeSet T) :
    (base ^ T.card) ^ 4 ≤ unitCost * rad T := by
  let B := base ^ 4
  let S := T.filter (fun p : ℕ => (p:ℝ) ≤ B)
  have hS : S ⊆ T := filter_subset _ _
  have hB : 1 ≤ B := one_le_pow₀ base_ge
  have hs : S.card ≤ ⌈B⌉₊ := by
    have hin : S ⊆ Icc 1 ⌈B⌉₊ := by
      intro i hi
      exact mem_Icc.mpr ⟨(ht i (hS hi)).pos,
        Nat.cast_le.mp ((mem_filter.mp hi).2.trans (Nat.le_ceil B))⟩
    simpa using card_le_card hin
  have hu : (∏ p ∈ T \ S, B) ≤ ∏ p ∈ T, (p:ℝ) := by
    refine (prod_le_prod₀ (s:=T \ S) (g:=fun p : ℕ => (p:ℝ))
      (fun _ _ => zero_le_one.trans hB) ?_).trans ?_
    · intro i hi
      exact le_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
    · refine prod_le_prod_of_subset_of_one_le₀ sdiff_subset (fun i _ => by positivity) ?_
      intro i hi _
      exact_mod_cast (ht i hi).pos
  have he : (base ^ T.card)^4 = (∏ p ∈ S, B) * (∏ p ∈ T \ S, B) := by
    rw [mul_comm,prod_sdiff hS,prod_const,← pow_mul, Nat.mul_comm,pow_mul]
  rw [he,prod_const,rad,Nat.cast_prod]
  exact mul_le_mul (pow_le_pow_right₀ hB hs) hu (prod_nonneg fun i _ => zero_le_one.trans hB)
    unitCost_pos.le

lemma spec_cost (hp : primeSet P) (hr : regular P u) (ht : T ⊆ P) :
    ((rad T).totient:ℝ) * (spec P u T)^4 ≤
      (unitCost * (mean P u)^4) * (1/(rad T:ℝ)^2) := by
  have ht' := hp.sub ht
  have hpos : (0:ℝ) < rad T := by exact_mod_cast rad_pos ht'
  have ha := pow_le_pow_left₀ (by positivity) (hr T ht) 4
  rw [mul_pow,mul_pow,Even.pow_abs (by decide : Even 4)] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_right (card_cost ht') (by positivity))
  have hc : ((rad T).totient:ℝ) ≤ rad T := by exact_mod_cast Nat.totient_le (rad T)
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (spec P u T)^4)).trans
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hb]

lemma encode_empty (hp : primeSet P) (hs : supported P u M)
    {r : ℕ} (hr : ¬r ∣ rad P) :
    atDenom R (encode P u) r = 0 := by
  apply sum_eq_zero
  intro d hd
  have he : encode P u d = 0 := by
    by_contra h
    exact hr ((mem_filter.mp hd).2.trans ((code_iff hp).mp (encode_support hp hs h).2))
  simp [he]

lemma encode_energy (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R) (hr : regular P u) :
    energy R (encode P u) ≤ energyConst * (mean P u)^4 := by
  have hU : 0 ≤ unitCost * (mean P u)^4 := mul_nonneg unitCost_pos.le (by positivity)
  calc
    _ ≤ ∑ r ∈ Icc 1 R, unitCost * (mean P u)^4 * (1/(r:ℝ)^2) := by
      refine sum_le_sum ?_
      intro r _
      by_cases h : r ∣ rad P
      · obtain ⟨T, hT, rfl⟩ := mem_image.mp ((code_iff hp).mpr h)
        rw [encode_spec hp hs hm (mem_powerset.mp hT)]
        exact spec_cost hp hr (mem_powerset.mp hT)
      · rw [encode_empty hp hs h,zero_pow (by decide : 4 ≠ 0),mul_zero]
        exact mul_nonneg hU (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,energyConst,mul_right_comm unitCost (∑' r : ℕ, 1/(r:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left
        (Summable.sum_le_tsum _ (fun i _ => by positivity)
          (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))) hU

end Brun
end Erdos470.Elementary
end
